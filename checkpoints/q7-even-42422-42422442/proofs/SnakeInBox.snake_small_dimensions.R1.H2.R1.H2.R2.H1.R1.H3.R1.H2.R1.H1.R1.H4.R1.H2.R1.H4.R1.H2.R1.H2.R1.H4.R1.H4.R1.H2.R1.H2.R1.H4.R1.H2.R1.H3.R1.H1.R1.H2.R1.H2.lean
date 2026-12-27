import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s41182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 1153055654421626892) (lf 57349)) (node (lf 88255274378863047984037892) (lf 7822131135164449013776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 9150548923247225389096) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 137998104985612) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152083120300036) (lf 3490139) (lf 8707800041680603316260) (lf 9740205152083120300036)) (node (lf 127554691580040) (lf 9371846788543219826704) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724082829) (lf 100067235512366) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1130517865746268182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6420178585566483398790) (lf 783715955024183312) (lf 9076861048134287851600) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 1144019868938387520) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 112162400469046) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150688575524852891828) (lf 1130531062973005892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10256777044239291965446) (lf 900818892459933748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 9371810767442782191646) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 136353133035596) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 738665109437841416) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204363) (lf 3260709) (lf 1153055654555844622) (lf 1204363)) (node (lf 8412526037914533249156) (lf 9297915697060171284496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404100) (lf 7822230229749414133804) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 698139315632504846) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3260777) (lf 7674728331454972461094) (lf 1138699)) (node (lf 130303739125925) (lf 136349106503696) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 112161863598126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 936838890701586468) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731956873) (lf 92369916756008) (lf 1153056760509939822) (lf 9731956873)) (node (lf 134702322573461) (lf 15033663584) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 8265042170506912530496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672231) (lf 1130534362313244752) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10134659209) (lf 1135017065582231619) (lf 10134659209) (lf 10134659209)) (node (lf 8389140541) (lf 9371954882630858309662) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 139652339056726) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 140746615619592) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 7674584207470803320854) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 9150368766067990708240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899512329) (lf 9371810775139363586092) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915945) (lf 1130533258372415502) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112709673787525) (lf 3277173) (lf 1044949469739221048) (lf 112709673787525)) (node (lf 7449600047) (lf 810740302372831272) (lf 7449600047) (lf 7449600047)) (node (lf 1071978771065159822) (lf 7822239241346715402292) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 1130511269750145062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 10603749406) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 9371702681051725103134) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 9150548936441364922432) (lf 778315) (lf 778315)) (node (lf 9150697582724241866934) (lf 1099008061853302892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52228882882575) (lf 14227767363) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592311) (lf 9150368779262130241576) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 1130485978969063432) (lf 876647) (lf 876647)) (node (lf 141304224751809) (lf 1153052355618258952) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 747687701855387684) (lf 9597689991)) (node (lf 7046766629) (lf 9150404794865009737744) (lf 7046766629) (lf 7046766629)) (node (lf 1044949476249731208) (lf 9371909854331165917228) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1044920335634071572) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 3473789) (lf 8560226106682844512324) (lf 25840603766799)) (node (lf 4362461229) (lf 1135001674567352364) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 123157382692916) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 138001863180344) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 954857684640227372) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 7822203200455068467230) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 9298113886230101524552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 7674476113383164837896) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1843357) (lf 783712106733486096) (lf 1843357) (lf 1843357)) (node (lf 12819226783) (lf 7527172394363048755240) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8707610877302113878028) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3277079) (lf 1153011674090078222) (lf 90119)) (node (lf 95119098552453) (lf 9371657637358869921808) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 9372062974519473537064) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1130517865075179532) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3408225) (lf 1153035864822644772) (lf 13490004103)) (node (lf 11611234443) (lf 9298077826646756917264) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 7822284274044454305838) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1071941933532561430) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898509) (lf 819734301515366416) (lf 8781713156148537688168) (lf 44531361898509)) (node (lf 16308920467) (lf 1117002669220626504) (lf 16308920467) (lf 16308920467)) (node (lf 990909030104334484) (lf 9298113876334496874550) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827109511255) (lf 1130534361507938372) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (node (lf 1564827) (lf 112160789856286) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 9372081008709192351820) (lf 8523620447) (lf 8523620447)) (node (lf 141304224653533) (lf 1153011673687425032) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3211559) (lf 7674584206371291693076) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 6715389541134645952528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646727) (lf 9297969755648862617644) (lf 1646727) (lf 1646727)) (node (lf 2023655) (lf 1130493675953225742) (lf 2023655) (lf 2023655))) (node (node (lf 13624254603) (lf 3244397) (lf 1153035864956862502) (lf 13624254603)) (node (lf 130303739076749) (lf 9372062961325334003728) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730827) (lf 9150539919346505515054) (lf 16040730827) (lf 16040730827)) (node (lf 16040911023) (lf 1062939682415673380) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 1277987) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 1135043456009207928) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 7822338327135587500096) (lf 6510272585) (lf 6510272585)) (node (lf 136905775440055) (lf 140751448268880) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 253979) (lf 963882481382768716) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 9372062969021915398174) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 139653010145376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106334) (lf 9002893888271801679880) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 140747555143702) (lf 13221601413)) (node (lf 2751782949) (lf 7379508356586416799760) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874249) (lf 9150485875051465343020) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1107970730014720014) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95118293049477) (lf 3211639) (lf 140751447654456) (lf 95118293049477)) (node (lf 131403384971431) (lf 954855490448949288) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 8265006135112823734324) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867061) (lf 1130531060959739942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039678052057092) (lf 774711499381112872) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 100617327796375) (lf 7084324430306089467934) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 9298167925027583557696) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 140754334613612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399822) (lf 1117010363385823299) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 7379508369780556333096) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 1130494775062216712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482770506747171569856) (lf 1152999579327774732) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 8707610890496253411364) (lf 11208351879)) (node (lf 3825541129) (lf 7822284257551779889168) (lf 3825541129) (lf 3825541129)) (node (lf 13758980235) (lf 138550008840236) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1071941933398343700) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879765196806) (lf 3383707) (lf 1153035866970128452) (lf 9961448981879765196806)) (node (lf 4362461201) (lf 1116988375569465390) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 139650057355316) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 138004279394360) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136348821) (lf 1116987273641484332) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542185) (lf 6715425577628246376478) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 123158724870216) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437736) (lf 7674485120582419595272) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1008911880251736208) (lf 954848892573876240) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1581121) (lf 9150485872852442087464) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1130538755527983112) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1062926485121597452) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 7674728318260832927758) (lf 77978150488493595035746308)) (node (lf 125905424130181) (lf 6715371526736136437776) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111478853765) (lf 7822203208151649861676) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 1130533258238197772) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342520453) (lf 3539297) (lf 1153051257985663012) (lf 11342520453)) (node (lf 8633859947400709554314) (lf 9298113855443775946768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 9371810776238875213870) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 140747891458070) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 918813493921341456) (lf 1153055660595642472) (lf 1140957193)) (node (lf 31339638464533) (lf 13691486284) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 9150593966940080570422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 1130538759554515012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429642887) (lf 12886237248) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 116558836432926) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 136353669906516) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 8560036922513145774088) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 100617059377319) (lf 94567664025616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1761415) (lf 100067101294636) (lf 1761415) (lf 1761415)) (node (lf 66527500509225) (lf 137998239203342) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 3244399) (lf 1153051258119880742) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 864778000343236638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712271) (lf 9298122879135705120814) (lf 1712271) (lf 1712271)) (node (lf 7986913395) (lf 1098968479434702884) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 774708756708950046) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 6420223629252828135454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967253) (lf 9371864829330008408128) (lf 8120967253) (lf 8120967253)) (node (lf 135805995245751) (lf 1071984265065775208) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 13691543628) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 7527046293573482151976) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 139654889193596) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 9002947931467330224136) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 9002947939163911618582) (lf 7231862348606289805445)) (node (lf 3825541159) (lf 9150395787665754980368) (lf 3825541159) (lf 3825541159)) (node (lf 13490495625) (lf 9150503889449974857772) (lf 13490495625) (lf 13490495625)) (node (lf 9150634525732254580904) (lf 1130493676355878932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6346382602072256233604) (lf 3342711) (lf 140753058463800) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 1144006674798854184) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 9150485879449511854132) (lf 14027432137) (lf 14027432137)) (node (lf 112434676557187077582389332) (lf 1130534359494672422) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408787) (lf 11275624488) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 139650862661696) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 1130538762373087342) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191210140077751713934) (lf 16643981379) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7379517376979811090472) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 1130511267736879112) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7674521151578461880332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3424597) (lf 1044925280483213348) (lf 1368199)) (node (lf 92919941079177) (lf 9298023783451228373008) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 7822230230848925761582) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 140754333892628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745239183) (lf 3539327) (lf 1153051260133146692) (lf 11745239183)) (node (lf 4362412049) (lf 12215091254) (lf 4362412049) (lf 4362412049)) (node (lf 5704818709) (lf 105565330604086) (lf 5704818709) (lf 5704818709)) (node (lf 136905641074869) (lf 134150821412920) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 30238650327059) (lf 900815593925050414) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511308765289750364200) (lf 7379517371482252951582) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101305045) (lf 9298276015816687157320) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 6051198663690790535176) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 6198817656675055681552) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 8265060171711282511912) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 698139315498287116) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1153029266142167052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8707908115977032499214) (lf 1335429)) (node (lf 125906229436549) (lf 7822176171160722800656) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 9371729710346070769708) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798631) (lf 1107970729880502284) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 3342691) (lf 936839987327336486) (lf 13490069641)) (node (lf 7315234853) (lf 123154966773776) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629901) (lf 9150485876150976970798) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318318) (lf 137999715598372) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10035389073414974177288) (lf 9664225296) (lf 9076897092324469669996) (lf 10035389073414974177288)) (node (lf 93089501971846011145191444) (lf 1135023664799907924) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650899) (lf 138550679928886) (lf 16577650899) (lf 16577650899)) (node (lf 113039213253971785714155574) (lf 1130531063778312272) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 118209782210711) (lf 13423108168) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 9150548917749667250206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 9372081013107238862932) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 936823494652919816) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 8707908119275567382548) (lf 4630683653)) (node (lf 127005875314855) (lf 7379481334988652527632) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 7896071249239915102252) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 1130517865209397262) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95118293049483) (lf 3342703) (lf 1044942872669356088) (lf 95118293049483)) (node (lf 1433647) (lf 1116979579476443166) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 139649654702126) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 140754334023716) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 954849988058832926) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 7379454321087469649950) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549304248956272724) (lf 9150539929242110165056) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 135805189939383) (lf 140753058881640) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 121506572181645) (lf 1144026466477916236) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 9297933724652820332584) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 698136016694919176) (lf 876645) (lf 876645)) (node (lf 141304358969569) (lf 1153049057083326472) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9076861016248450646038) (lf 2617319431)) (node (lf 57728185999399) (lf 7527091316375616405520) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 9298113870836938735660) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 882790749048438804) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 140753461166136) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 918828892453175340) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027399313) (lf 116560312827956) (lf 14027399313) (lf 14027399313)) (node (lf 112434676557187076642734132) (lf 1130538757541249062) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537312389) (lf 810742495423397932) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161174) (lf 6641611579735509680158) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 112163608428616) (lf 2056403) (lf 2056403)) (node (lf 8121131065) (lf 140754334679156) (lf 8121131065) (lf 8121131065))) (node (node (lf 1843359) (lf 1135043453861691459) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 9150404808059149271080) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7674584201973245181964) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3293529) (lf 7674728330355460833316) (lf 9740205138888510980100)) (node (lf 92919873962120) (lf 8265042144118633463824) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 7527091332868290822190) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 137998776074262) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 756694357259911184) (lf 8707908152260916215888) (lf 96217938911367)) (node (lf 1369129474045837328) (lf 918839887569453120) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 134704470319301) (lf 109963377180726) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 17181925432) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256632915856606773254) (lf 11678277678) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178124558540946620442) (lf 7822284265248361283614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832804045) (lf 9298113888429124780108) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 1153002877594271752) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 6715326490739862650896) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 116559507521576) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1130493675819008012) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 1153035863212032012) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 7674512145478718750734) (lf 90117)) (node (lf 88255274414891845003001860) (lf 8264852992934283558928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 123156577386536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 882790748511567884) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907719) (lf 3539291) (lf 8781587017975575740452) (lf 9731907719)) (node (lf 127554691563656) (lf 7822338300747308433424) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886871749) (lf 9297978763947629002798) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1130531059885998102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 810737552788455440) (lf 1153052360450097232) (lf 1187857)) (node (lf 16308936883) (lf 918844285615964232) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206549) (lf 9371864823832450269238) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298262528114529304756) (lf 1062957274601717828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546515) (lf 1116991674574110772) (lf 10671546515) (lf 10671546515)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 138552156323916) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 7231862342004387381256) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1153056754067488782) (lf 1335435)) (node (lf 8412526040113556504708) (lf 9371702673355143708688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 8264952087519248678956) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 698140415144149006) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3309929) (lf 8560172046994641551398) (lf 1006739467)) (node (lf 130303739125901) (lf 138548129792016) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 9298077843139431333934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 1130517866685792292) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 94568940011564) (lf 1153056760912593012) (lf 114908697059465)) (node (lf 103915996881045) (lf 16644276344) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272597) (lf 109964048269376) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672215) (lf 1098992668690514000) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237129) (lf 1144024264971190339) (lf 1237129) (lf 1237129)) (node (lf 4094074925) (lf 136350046027806) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 9372062999808240975958) (lf 17114587295) (lf 17114587295)) (node (lf 141304358953199) (lf 7674728314962298044424) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 8707601875600417259542) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 9297942718657935556624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1071941932995690510) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293082253) (lf 3309941) (lf 1062963868517138488) (lf 95118293082253)) (node (lf 7449468943) (lf 864783497901375528) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 8264961099116549947444) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 936839992360697894) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 1116979577060089886) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 6420241643651337650206) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 9298122889031309770816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957162926262) (lf 1130537662727225452) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551816850382935736334) (lf 1117009263874179139) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 9297942731852075089960) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 738675560167014408) (lf 942183) (lf 942183)) (node (lf 141304224555201) (lf 1153055654153191432) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 7231871364596804927524) (lf 11208302727)) (node (lf 31338833158153) (lf 9371765723749927010320) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 123156845821996) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1130531059751780372) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 3506557) (lf 8707800059272789360708) (lf 25840603750411)) (node (lf 3154485265) (lf 864786796436258862) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 9150593965840568942644) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 114359611818040) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670933) (lf 963864884029186092) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136309) (lf 95668115193886) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 117661166649416) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 8707493781512778776584) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1581201) (lf 810733704497758224) (lf 1581201) (lf 1581201)) (node (lf 17114325167) (lf 7822320299542938452008) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1098963530357309448) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1153012773467504652) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3293463) (lf 1153012773601722382) (lf 155655)) (node (lf 125905692598437) (lf 6346436645261274316816) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 6641611587432091074604) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 1044920335097200652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731907717) (lf 3473761) (lf 8707908128071660404772) (lf 9731907717)) (node (lf 15772000427) (lf 8265096187314162008080) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 105564793733166) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 1130534358420930582) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1140973577) (lf 864770297789153296) (lf 9003074085033454960744) (lf 1140973577)) (node (lf 8929043885775664726162) (lf 1135017067730141256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 9371900852629469298742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511223) (lf 1098986071620747332) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12282224791) (lf 1116992771199623222) (lf 12282224791) (lf 12282224791)) (node (lf 2056383) (lf 9150503881753393463326) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 117661971955796) (lf 6510338079) (lf 6510338079)) (node (lf 141304224653501) (lf 747672308692598792) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 747678905762365460) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 7379472327789397770256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909065) (lf 9371756731943835041836) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 747682759824424974) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3309933) (lf 8707908129171172032550) (lf 11476787339)) (node (lf 130304812884109) (lf 9372080975723843518480) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415695) (lf 9298113871936450363438) (lf 14027415695) (lf 14027415695)) (node (lf 17114718383) (lf 1130533259848810532) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 1335452) (lf 14026940557) (lf 14026940557)) (node (lf 846776247694688404) (lf 1144050655263965304) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967255) (lf 8265060184905422045248) (lf 8120967255) (lf 8120967255)) (node (lf 136905775308983) (lf 140754334384208) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286299) (lf 963882476215304259) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 6420241649148895789096) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 9372081019704308629600) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881521099734106302) (lf 1153029265873731592) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7674728322658879438870) (lf 11074183301)) (node (lf 31338833174565) (lf 7822230214356251344912) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 9371846803936382615596) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 140747891392526) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 3252619) (lf 1062977062656868408) (lf 112710479093893)) (node (lf 131403384971407) (lf 11275567144) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 105565196386356) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528305913909) (lf 1062940781927301158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 783718705078321192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 7379472335485979164702) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 9371954901322555981888) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 1099009161364930670) (lf 8121147509) (lf 8121147509))) (node (node (lf 10671546511) (lf 1135024762163740739) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 7822230227550390878248) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 85221278416904) (lf 1892581) (lf 1892581)) (node (lf 1157564759124213952) (lf 7674512144379207122956) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1171591) (lf 3244369) (lf 1153012775078117412) (lf 1171591)) (node (lf 7046897705) (lf 8265006115321614434320) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 139649520484396) (lf 1925323) (lf 1925323)) (node (lf 68726792478797) (lf 1098963531162615828) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96216999387275) (lf 3408255) (lf 8707908145663846449220) (lf 96216999387275)) (node (lf 4362444841) (lf 1144009973333737518) (lf 4362444841) (lf 4362444841)) (node (lf 1089988771796639890) (lf 7822284278442500816950) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104933028021) (lf 129752774836280) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283269) (lf 1135001675037114412) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023605) (lf 7527082316872943042590) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 136352864600136) (lf 6241820749) (lf 6241820749)) (node (lf 140754200477928) (lf 8559928836122088685576) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 303139) (lf 1008892088102420496) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 9298059825442386935848) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 140747891343368) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1098955282677432332) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1153029266276384782) (lf 1106053)) (node (lf 99517413499013) (lf 7084306408210998558736) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 95669054717996) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1071941932861472780) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 3162467) (lf 1153052357497307172) (lf 13490004101)) (node (lf 1417261) (lf 9371900831738748370960) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 7527172397661583638574) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 140754333909014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361882121) (lf 954842291477438480) (lf 1153056760107286632) (lf 44531361882121)) (node (lf 64325255864357) (lf 1135019266753396812) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 9298167919530025418806) (lf 1761367) (lf 1761367)) (node (lf 113039213253971786519593014) (lf 140750642962500) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14429905047) (lf 12885450816) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 9150539910550412492830) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 138552693194836) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 8707610875103090622472) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 8560226080294565445652) (lf 2483134469)) (node (lf 96218610196615) (lf 9150359758868735950864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1892487) (lf 9150404810258172526636) (lf 1892487) (lf 1892487)) (node (lf 13282196222757368004680) (lf 882790748645785614) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017446539126980612) (lf 3260783) (lf 1153052357631524902) (lf 81000834017446539126980612)) (node (lf 1062952877763674252) (lf 900806797362266142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730767) (lf 123156980039726) (lf 16040730767) (lf 16040730767)) (node (lf 111830139851395719213236274) (lf 1130537657895387172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1543675923) (lf 900806791725080606) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 6641584558137745408030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120868937) (lf 7896161332227578953792) (lf 8120868937) (lf 8120868937)) (node (lf 140204310323415) (lf 1130534363923857512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312397) (lf 13690830915) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 7822194198753371848744) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 9372081032898448162936) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002361) (lf 9076734907762302648328) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1153035863883120662) (lf 1105927)) (node (lf 2751782921) (lf 9297969740255699828752) (lf 2751782921) (lf 2751782921)) (node (lf 15638077641) (lf 7896161321232462676012) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129196200) (lf 747682760227078164) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 1099008059235991608) (lf 7526974222789667537028)) (node (lf 855780147877691534) (lf 783720903631814700) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206733) (lf 7822338320538517733428) (lf 15101206733) (lf 15101206733)) (node (lf 112434676557187077582258228) (lf 1098969578946330662) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99516339626131) (lf 1144006675268616232) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 9150359766565317345310) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 9298276011418640646208) (lf 2056415) (lf 2056415)) (node (lf 8121147449) (lf 140753461534830) (lf 8121147449) (lf 8121147449))) (node (node (lf 1302685) (lf 16912449603) (lf 1302685) (lf 1302685)) (node (lf 12953575607) (lf 7822239234749645635624) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 936833943771676680) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 8707538819708075819020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3178841) (lf 1062939679261130788) (lf 1122313)) (node (lf 128104447402149) (lf 9371810759746200797200) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 98967723868206) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590572) (lf 738675561106538518) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911371) (lf 89620667826192) (lf 1153052359644790852) (lf 96217938911371)) (node (lf 11215908652483279650832) (lf 1116992773615976502) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 7852433429) (lf 9150449851752004452406) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 138005084799032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 900815587818102830) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308769138242404392) (lf 100066161770526) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101305037) (lf 9372062992111659581512) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 6124985639985762959368) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 6346391609265000529936) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 112161460944936) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1130484879725854732) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 8560226075896518934540) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 9076861011850404134926) (lf 1138823)) (node (lf 6641602578041397330052) (lf 7895963147455695224848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964864197) (lf 6715425585324827770924) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040927463) (lf 1130538755796418572) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 3178857) (lf 1044926379994841126) (lf 110512261177481)) (node (lf 7315234829) (lf 9150593946049359642640) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132676) (lf 9298059828740921819182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740300103726) (lf 882795697320525860) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 79724190736521) (lf 1116971880478695440) (lf 1153055660864077932) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 1144030864054665300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 139650191573046) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672243) (lf 1062963871671484496) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145159) (lf 13422362691) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 9371909846634584522782) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 123159664394326) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 1044909887320424456) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 1153049057888632852) (lf 4630814725)) (node (lf 100617059360903) (lf 7527055287578597376016) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 105564659515436) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 1044920335231418382) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112710479093899) (lf 3482023) (lf 1062957271447273528) (lf 112710479093899)) (node (lf 3154468879) (lf 1144001177240715294) (lf 3154468879) (lf 3154468879)) (node (lf 1958111) (lf 9298276001523035996206) (lf 1958111) (lf 1958111)) (node (lf 16577880275) (lf 91269867438118) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 963857187447529502) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7822176178857304195102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248285167688) (lf 9298113881832055013440) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968363734) (lf 140754334580840) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8117414155484147122316) (lf 963886874261880899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 6715398561528040243240) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 698139315229851656) (lf 942181) (lf 942181)) (node (lf 141304358969537) (lf 9003074032256896827400) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1153051257046138902) (lf 1543626759)) (node (lf 57727112241161) (lf 7822239221555506102288) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 9371900847131911159852) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1130511268542185492) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582788) (lf 3391869) (lf 1108019656671526968) (lf 7527046286980976582788)) (node (lf 1071961176664227982) (lf 954857689472204844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 9150539922645040398388) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028083) (lf 140748629696550) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147990677) (lf 819749701120606252) (lf 12147990677) (lf 12147990677)) (node (lf 1107986125593821334) (lf 7084333437505344225310) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 9150503904843137646664) (lf 1728667) (lf 1728667)) (node (lf 8121032761) (lf 140753998405750) (lf 8121032761) (lf 8121032761))) (node (node (lf 15101075615) (lf 1144050653250650179) (lf 15101075615) (lf 15101075615)) (node (lf 12819292335) (lf 7379562412976084877352) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1062934733338279944) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 8707601870102859120652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605864921497911300) (lf 3342681) (lf 8560172045895129923620) (lf 79791760605864921497911300)) (node (lf 127554691580068) (lf 109960827043856) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 7822239238048180518958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 882790749182656534) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480967) (lf 756683906732064784) (lf 9003056057440805912656) (lf 10671480967)) (node (lf 1466419) (lf 954868684588482624) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 9150485880549023481910) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 936856485035114564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777031044682629126) (lf 1116988373153112110) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564861) (lf 8265006123018195828766) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 9371900864724097204300) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 7674521149379438624776) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9298113868637915480104) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 747682759690207244) (lf 15638241477) (lf 15638241477)) (node (lf 3244303) (lf 8707908114877520871436) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 1153003977508569102) (lf 155653)) (node (lf 88255274414894044026257412) (lf 86871082516496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 138549740404776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1130511268005314572) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 3318163) (lf 9002947946860493013028) (lf 92918464454791)) (node (lf 3154485291) (lf 8265060158517142978576) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 7379562416274619760686) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 1062934734277804054) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 810727102260609040) (lf 9076897076931306881104) (lf 9346855575561)) (node (lf 12282388627) (lf 954873082634993736) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 116560447045686) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040562678857908) (lf 1130533261996294212) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282159251) (lf 900819991971561526) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 9150485867354883948574) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 139651667968076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719069) (lf 7674584199774221926408) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 729663413244969092) (lf 3326245) (lf 6125057704176870785044) (lf 729663413244969092)) (node (lf 1368103) (lf 6420241635954756255760) (lf 1368103) (lf 1368103)) (node (lf 1761481) (lf 98967589650476) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 1130485979371716622) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 3342697) (lf 1153029267886997542) (lf 9597722763)) (node (lf 103915460010125) (lf 139647641436176) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 9371864819434403758126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 1044925283906158628) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 95668451639342) (lf 14026940559) (lf 14026940559)) (node (lf 134702859460773) (lf 16912711804) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167561) (lf 9150485886046581620800) (lf 5839167561) (lf 5839167561)) (node (lf 140204444672183) (lf 1130537660848177232) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1220745) (lf 954875282128011340) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 138549069316126) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 136354475212896) (lf 1843297) (lf 1843297)) (node (lf 141304358953183) (lf 8560172030501967134728) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 1153011674626949142) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 9371729694952907980816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 7822320301741961707564) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1130534357884059662) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112710479126669) (lf 3342709) (lf 1098992666072973368) (lf 112710479126669)) (node (lf 61026049777679) (lf 900812294920405032) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 100067638165556) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415221) (lf 1130517866820010022) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 6641602572536254922782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 123158187999296) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 1108015261108060268) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960965571011592206) (lf 1135023662652096579) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 9371729708147047514152) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1130493675550572552) (lf 843843) (lf 843843)) (node (lf 1157564759124410592) (lf 1153056753664835592) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1122439) (lf 3342661) (lf 7674593222366639472676) (lf 1122439)) (node (lf 57728185999397) (lf 7379562399781945344016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679563) (lf 9371954890327439704108) (lf 1679563) (lf 1679563)) (node (lf 15772246187) (lf 1062934734143586324) (lf 15772246187) (lf 15772246187))) (node (node (lf 81604190059559036492267526) (lf 3539325) (lf 9002947964452679057476) (lf 81604190059559036492267526)) (node (lf 4362461225) (lf 963865988238589998) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 136351522422836) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 138002668585016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626117) (lf 1008900885470511148) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 9297942726354516951070) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 9150548940839411433544) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284712) (lf 1152998479547695112) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1843345) (lf 864776900026302480) (lf 1843345) (lf 1843345)) (node (lf 17114325151) (lf 7896107275837910876200) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130537656016338952) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 882782497342423052) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 936826793187803150) (lf 286739)) (node (lf 99517145063557) (lf 6420223621556246741008) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 7379481350381815316524) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1130531059214909452) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3490145) (lf 1153049058962374692) (lf 92918464454789)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 9150449847353957941294) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298226494919463764140) (lf 1130537656955863062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898505) (lf 900809545336029200) (lf 9076861061328427384936) (lf 44531361898505)) (node (lf 1482805) (lf 1144024266984898632) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 117659958689846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975260759) (lf 1130537660042870852) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429708439) (lf 954868679756505152) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 9298077834343338311710) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 9371909876321398472788) (lf 8523604055) (lf 8523604055)) (node (lf 139104664527069) (lf 7231871349203642138632) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 936830091722686484) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 7527046280379342618640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052487) (lf 7084369473998944649260) (lf 14430052487) (lf 14430052487)) (node (lf 1892519) (lf 1130494775464869902) (lf 1892519) (lf 1892519))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 1153049059096592422) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 756691609286148126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827025) (lf 9371900848231422787630) (lf 1827025) (lf 1827025)) (node (lf 1144045712696983726) (lf 1071946881670430756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940553) (lf 1278019) (lf 14026940553) (lf 14026940553)) (node (lf 1098981675319574692) (lf 1144052854287220860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120885321) (lf 112163071557696) (lf 8120885321) (lf 8120885321)) (node (lf 140204310421719) (lf 1062977065811017832) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 1008918473160097859) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 6641602578033813061672) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 138555109113976) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099733975230) (lf 8560226073697495678984) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1153029266813255702) (lf 13221666949)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 7822338316140471222316) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129425576) (lf 140754333843470) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112711552835717) (lf 3277175) (lf 1099005860212703288) (lf 112711552835717)) (node (lf 105015105872015) (lf 1116985077034582056) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513254010118275088) (lf 7822320306140008218676) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 68727329300533) (lf 1130533259983028262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537312403) (lf 819747502097350696) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 7527046288075924013086) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 136352327729216) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 1130537662861443182) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14966579351) (lf 15033720928) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 98967321215016) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 137997836550152) (lf 1925349) (lf 1925349)) (node (lf 1157564758855778496) (lf 8707529812508821061644) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 882795691481956388) (lf 11208417415)) (node (lf 7046766601) (lf 105562780467216) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 9298276000423524368428) (lf 1663115) (lf 1663115)) (node (lf 68726792478765) (lf 1130537656821645332) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956875) (lf 3441023) (lf 1153049061109858372) (lf 9731956875)) (node (lf 3020234769) (lf 12080873524) (lf 3020234769) (lf 3020234769)) (node (lf 1744981) (lf 7896071254737473241142) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 138004547862584) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7822230220957683957892) (lf 1144008874291871788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 98966650126366) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369941) (lf 138551887888456) (lf 8389369941) (lf 8389369941)) (node (lf 140754200461544) (lf 8707502788712033533960) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 319523) (lf 10470162448) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 9371846801737359360040) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 140754333794312) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 140746884055052) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 8560226076996030562318) (lf 1138821)) (node (lf 125906229502117) (lf 7379454313390888255504) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 9150368781461153497132) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 1098963530625744908) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261111941) (lf 3195235) (lf 1153055656032239652) (lf 110512261111941)) (node (lf 59926403964965) (lf 117657408552976) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 7822320302841473335342) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 747687708499165220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 963849490866397200) (lf 9076870070726705397868) (lf 5435957261)) (node (lf 64325255864341) (lf 14228357204) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667603) (lf 9371954895824997842998) (lf 7986667603) (lf 7986667603)) (node (lf 113039213253971786519461942) (lf 140754334285892) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 118208171532435) (lf 918844280247222339) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 9371900839435329765406) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 139652204838996) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 1153012773199069192) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 9002947938064399990804) (lf 4630618117)) (node (lf 127005338443943) (lf 9297933711458680799248) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200129670) (lf 7379562415175108132908) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282196222757368004648) (lf 1130511268139532302) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 95117487743115) (lf 3285391) (lf 1153055656166457382) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 963857192145567774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958091) (lf 136351119769646) (lf 1958091) (lf 1958091)) (node (lf 16577896691) (lf 1107975678689460260) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 918823944785068062) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319459988) (lf 6715371534432717832222) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120967241) (lf 8265096213702441074752) (lf 8120967241) (lf 8120967241)) (node (lf 140204310323383) (lf 1130537662458789992) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12684861581) (lf 1117004865827602499) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 94569274638376) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 698134917183275016) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002337) (lf 1153035862943596552) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8707908120375079010326) (lf 1006706695)) (node (lf 7046766631) (lf 7084369458605781860368) (lf 7046766631) (lf 7046766631)) (node (lf 14027399305) (lf 116559775957036) (lf 14027399305) (lf 14027399305)) (node (lf 1117020815994978472) (lf 1130494775867523092) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 1108015258624950328) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 864785696924631084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432081) (lf 112162266251316) (lf 14027432081) (lf 14027432081)) (node (lf 112434528969722038816768052) (lf 1130537658029604902) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108525670547) (lf 783720904101576748) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 9297933719155262193694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 9372062987713613070400) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 140754334629998) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302673) (lf 17046986878) (lf 1302673) (lf 1302673)) (node (lf 12953575599) (lf 7896026211044618059816) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1130517864806744072) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1153003977374351372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3211609) (lf 1098968476816965668) (lf 40134926016521)) (node (lf 128104447402121) (lf 7527172381168909221904) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 747682760361295894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480971) (lf 711647910458277904) (lf 1153055658179723332) (lf 10671480971)) (node (lf 1369119578441187344) (lf 1135007172125491254) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327135043605) (lf 9371810780636921724982) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 138005219033144) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327047) (lf 954858789453594670) (lf 30238650327047) (lf 30238650327047)) (node (lf 11511308769138242388008) (lf 9150404802561591132190) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16980386013) (lf 116561923440716) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 666607515399782408) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 6420178585559972954128) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9298077839840896450600) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 698140415009931276) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 8707800028486463782924) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1153051256509267982) (lf 1204359)) (node (lf 8412526040113757855906) (lf 92368640737296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954875284611965060) (lf 7379508371979579588652) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 140747891376140) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490266249) (lf 3211625) (lf 1062940778772758566) (lf 13490266249)) (node (lf 59926403915789) (lf 9298167898639304491024) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 9371846805035894243374) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740300070958) (lf 1130511269615927332) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 9731956877) (lf 1144003925214478352) (lf 1153056760375722092) (lf 9731956877)) (node (lf 99517816152213) (lf 14362574934) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577716439) (lf 7822320312737077985344) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538391) (lf 1130533262801600592) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7896026205551422750854) (lf 1117002669690388552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 136353804124246) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 1062924286098341896) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9076861015148939018260) (lf 9463472261)) (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9150449846254446313516) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757233557544) (lf 1130531059349127182) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112711552835723) (lf 3391859) (lf 1098986069003108408) (lf 112711552835723)) (node (lf 3154436111) (lf 774711505353801768) (lf 3154436111) (lf 3154436111)) (node (lf 1826959) (lf 9372062977818008420398) (lf 1826959) (lf 1826959)) (node (lf 16577880243) (lf 137999849816102) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 963857187447791646) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 92369580261406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956272712) (lf 9371900858127027437632) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372063017957968363702) (lf 1071986464089030764) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 1008922871206674499) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 7379481348182792060968) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827459) (lf 1130484879457419272) (lf 827459) (lf 827459)) (node (lf 141304358772929) (lf 9076861008551869251592) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 1153052356557783062) (lf 2617368583)) (node (lf 3825541157) (lf 8264961079325340647440) (lf 3825541157) (lf 3825541157)) (node (lf 128106595131529) (lf 117659287601196) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 936833944576983060) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3416479) (lf 140753863868472) (lf 1171471)) (node (lf 8781505959233624260750) (lf 11544002604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 9298113875234985246772) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641320661) (lf 140754334040102) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295474325) (lf 900814494413422636) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974220062870) (lf 7379481342685233922078) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 116561655005256) (lf 2056395) (lf 2056395)) (node (lf 141303956300021) (lf 140754334695542) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1286289) (lf 756690508969213968) (lf 1286289) (lf 1286289)) (node (lf 12819292319) (lf 105564391079976) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1130533257969762312) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 1153011673955860492) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 1153029267752779812) (lf 9740205152082650513412)) (node (lf 1044928033423917192) (lf 9150485859658302554128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7896026214343152943150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130511268676403222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 774708755769425936) (lf 9076843033735778336848) (lf 11745222791)) (node (lf 3691421747) (lf 12886179904) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319253) (lf 9371846809433940754486) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513076) (lf 1130517868833275972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256777044239291965458) (lf 1144009973803499566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548467) (lf 105563719991326) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 117661435084876) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675347516) (lf 8707538817509052563464) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 9371900844932887904296) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130494775330652172) (lf 15638241445) (lf 15638241445)) (node (lf 3260687) (lf 1153049057351761932) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 7674584203072756809742) (lf 286725)) (node (lf 99517413531813) (lf 9150296708473952649232) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 139649252048936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 936833944040112140) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520455) (lf 3375457) (lf 9076734923155465437220) (lf 11342520455)) (node (lf 11745468587) (lf 112159850332176) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 7527136368864564609070) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598572) (lf 1130533258909286422) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973581) (lf 819744752043212816) (lf 1153055658985029712) (lf 1140973581)) (node (lf 16308953267) (lf 13423050824) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 9150539923744552026166) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 1071964473856475204) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 918834390481076278) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 7822338308443889827870) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 9372062994310682837068) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719037) (lf 8707601867903835865096) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3162407) (lf 738671706507608084) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 6641602564839673528336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1892553) (lf 9150395803058917769260) (lf 1892553) (lf 1892553)) (node (lf 16040911015) (lf 738675560569667598) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3195245) (lf 8560226090190170095654) (lf 11476770955)) (node (lf 130304812884133) (lf 9298275985030361579536) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712331) (lf 116559910174766) (lf 1712331) (lf 1712331)) (node (lf 140203773452463) (lf 1130531060825522212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 100066498150454) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460757) (lf 17046929534) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120885333) (lf 9371846814931498893376) (lf 8120885333) (lf 8120885333)) (node (lf 136905775440087) (lf 1130538760359821392) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10067542152) (lf 954875276826345539) (lf 10067542152) (lf 10067542152)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 6510321745) (lf 138553498501216) (lf 6510321745) (lf 6510321745)) (node (lf 141304358953151) (lf 8707745983091911983112) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074117765) (lf 3309881) (lf 936831191234314262) (lf 11074117765)) (node (lf 1384489) (lf 7084360451406527102992) (lf 1384489) (lf 1384489)) (node (lf 5436416009) (lf 109962706092076) (lf 5436416009) (lf 5436416009)) (node (lf 128108474212521) (lf 1130537656418992142) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 3162487) (lf 1107999865461932088) (lf 112711552868493)) (node (lf 96218744414351) (lf 918826693429919784) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 9371765743541136310324) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867093) (lf 1044926383417786406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 774711505823563816) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 6715389548831227346974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 9150593972437638709312) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 1130538762238869612) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 14362001475) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 6715425583125804515368) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 747682759421771784) (lf 942187) (lf 942187)) (node (lf 1157564759124410560) (lf 7674485122781442850828) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 8560036937906308562980) (lf 10134610055)) (node (lf 57727112224777) (lf 7527136352371890192400) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 136350985551916) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130533258775068692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9076734940747651481668) (lf 9961448974183116652550)) (node (lf 3154452497) (lf 11678220334) (lf 3154452497) (lf 3154452497)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 127553751547960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108525670533) (lf 11544059948) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023607) (lf 9371729702649489375262) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 9371909869724328706120) (lf 6510321741) (lf 6510321741)) (node (lf 140754200477940) (lf 7231763262812585050120) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1843393) (lf 900805697045331984) (lf 1843393) (lf 1843393)) (node (lf 9371810785588483047582) (lf 109962437656616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1107970729612066824) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 936825693676175372) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3359007) (lf 140747018272782) (lf 548883)) (node (lf 125906229469349) (lf 6641584550441164013584) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 7527055302971760164908) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 1062934733606715404) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 3514795) (lf 9076861023945032040484) (lf 110510650499205)) (node (lf 15772016811) (lf 9150539902853831098384) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 9298023799943902789678) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413527748780) (lf 1130538756467507222) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5435957263) (lf 900799095143686160) (lf 9076897090125446414440) (lf 5435957263)) (node (lf 64325255864371) (lf 954875281658249292) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 123157516910646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162455) (lf 1107993270875504708) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12282159239) (lf 12885426211) (lf 12282159239) (lf 12282159239)) (node (lf 1466523) (lf 7896161313535881281566) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 123159530176596) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527037) (lf 7674593206973476683784) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 140747420925972) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 7822194185559232315408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892567) (lf 7822239236948668891180) (lf 1892567) (lf 1892567)) (node (lf 1908841) (lf 85221681070094) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3211631) (lf 9076861025044543668262) (lf 1155085)) (node (lf 1062952877763674276) (lf 819742004069449758) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958097) (lf 117659421818926) (lf 1958097) (lf 1958097)) (node (lf 1990771) (lf 1130534359360454692) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 139648916750462) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098981675319574676) (lf 6346436652957855711262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510256201) (lf 9298077853035035983936) (lf 6510256201) (lf 6510256201)) (node (lf 140204310421687) (lf 1130533264412213352) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 13690830883) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 7379472340983537303592) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 139654620758136) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099197104318) (lf 8707800026287440527368) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 8560226081394077073430) (lf 13221798021)) (node (lf 57727112241189) (lf 98965710602256) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 112161729380396) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 738675560972320788) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552966797) (lf 3309943) (lf 1108013059601662008) (lf 112711552966797)) (node (lf 131404458746023) (lf 1134999475544096808) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791027728) (lf 109963242962996) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 68727329169461) (lf 1071947981182058534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 11274616867) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 7895981169550786134046) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 138551351017536) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 1108016360619688046) (lf 8121147497) (lf 8121147497))) (node (node (lf 14966579343) (lf 15033172035) (lf 14966579343) (lf 14966579343)) (node (lf 8523341871) (lf 9150395800859894513704) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 882790748243132424) (lf 1990885) (lf 1990885)) (node (lf 1157563659344150720) (lf 1153002877862707212) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1237127) (lf 3342673) (lf 936838887815708708) (lf 1237127)) (node (lf 57728185999369) (lf 9150449830861283524624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1107970730417373204) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 96216999387271) (lf 3506559) (lf 9076861041537218084932) (lf 96216999387271)) (node (lf 4362444817) (lf 954863187030343734) (lf 4362444817) (lf 4362444817)) (node (lf 7852433477) (lf 8265006136212335362102) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205941) (lf 138004682096696) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 900815587817930787) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 9150395795362336374814) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369933) (lf 139651399532616) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 1152999579059339272) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 1116978479159509008) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 7822338313941447966760) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 698136016963354636) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 7674728317161321299980) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1153035863346249742) (lf 1204357)) (node (lf 125905692565637) (lf 7527028265980833103888) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 9297942734051098345516) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 1130537656284774412) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342585993) (lf 3228003) (lf 882796790993584166) (lf 11342585993)) (node (lf 3020201997) (lf 9150548910053085855760) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 109962840309806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103782) (lf 90170355810340) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 5435957257) (lf 10939924496) (lf 1153052362329145452) (lf 5435957257)) (node (lf 64324987297813) (lf 1117009266290393172) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 136351656640566) (lf 7986667543) (lf 7986667543)) (node (lf 113038991888536552793096246) (lf 1044949473161969744) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 963880277192015939) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 117658348077086) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 9372062998708729348180) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 882780298319167496) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 1153035863748902932) (lf 2483200005)) (node (lf 100616656707719) (lf 9371720687753653223440) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 7822284272944942678060) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 936833944174329870) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787531) (lf 3309935) (lf 936856480001851448) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 10604478494) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663119) (lf 138550143057966) (lf 1663119) (lf 1663119)) (node (lf 16443662547) (lf 140748495478820) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 918821190502998046) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 12691900407449786155080) (lf 116561118134336) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204310192311) (lf 1130538761970434152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 1135019264605519939) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 9150359772062875484200) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1130480481410842632) (lf 843877) (lf 843877)) (node (lf 141304359002305) (lf 8707908112678497615880) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1153049058022850582) (lf 1543577607)) (node (lf 31338833174537) (lf 7379517363785671557136) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 9150539918246993887276) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 137998641856532) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 140753326932024) (lf 7527046286980976582794)) (node (lf 1071952929991475342) (lf 900814493943660588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206729) (lf 9371864822732938641460) (lf 15101206729) (lf 15101206729)) (node (lf 112434676543674628493180980) (lf 1107976778201088038) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 9371720695450234617886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 7822338331533634011208) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 140753864188020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1581215) (lf 17046683715) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 100066832859176) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 1044920334828765192) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 6125057699778824273932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 140748494667812) (lf 9740061023700435124228)) (node (lf 128104447385737) (lf 7822320286348798918672) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625468997) (lf 7379517380278345973806) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 1130494776001740822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 756683904920084496) (lf 1153056757691367492) (lf 11745222795)) (node (lf 1369129474180055056) (lf 900825489059938368) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 102762974726246480931749908) (lf 7896107283534492270646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 17181139000) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 963865983540813870) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 7379562407478526738462) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 9150539935839179931724) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 8707529810309797806088) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 6641539514444890226704) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 7896161319033439420456) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 738675560435449868) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 9002947933666353479692) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1153052356020912142) (lf 1335431)) (node (lf 8412490009117514285188) (lf 9150341744470226436112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 7527082324569524437036) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908967) (lf 140754333827084) (lf 1908967) (lf 1908967))) (node (node (lf 7379454313395251101828) (lf 3228009) (lf 140748628885542) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 9371954874934276915216) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 7822338317239982850094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718443) (lf 936838892849070116) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 89620802142238) (lf 1153055660998295662) (lf 114908697059469)) (node (lf 134702322573477) (lf 1117010365802020950) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650839) (lf 7896107289032050409536) (lf 16577650839) (lf 16577650839)) (node (lf 136905775538359) (lf 1071971070926241872) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237141) (lf 1117002666804314179) (lf 1237141) (lf 1237141)) (node (lf 4362575917) (lf 9298167906335885885470) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 138552827412566) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1098953083654176776) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 1153055654958497812) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028805) (lf 9298023798844391161900) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 1062934733740933134) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743109) (lf 3195253) (lf 140750642249784) (lf 95117487743109)) (node (lf 7449468967) (lf 783718704608559144) (lf 7449468967) (lf 7449468967)) (node (lf 1958031) (lf 9372080992216517935150) (lf 1958031) (lf 1958031)) (node (lf 16309182643) (lf 882796796832153638) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 10940039198) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 9150341752166807830558) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549304248956256328) (lf 117660629778496) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9372063017957968232630) (lf 1130534364192292972) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 34636696838159) (lf 14227767331) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 95668786282536) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 698140414741495816) (lf 827427) (lf 827427)) (node (lf 141304224751841) (lf 1153051256106614792) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 1153055655092715542) (lf 2617434119)) (node (lf 2751766537) (lf 100065222246416) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035209) (lf 9150548925446248644652) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1130517865612050452) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204103) (lf 3441021) (lf 140753998102584) (lf 17043571204103)) (node (lf 3154485289) (lf 1116987276057837612) (lf 3154485289) (lf 3154485289)) (node (lf 1728595) (lf 117659824472116) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 107762541953080) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 954857684640038947) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 7527055295275178770462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 9150539933640156676168) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 5239505895649074839560) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581213) (lf 774704907478728720) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 9298023796645367906344) (lf 17114325175) (lf 17114325175)) (node (lf 1089999768121016482) (lf 1071941932593037320) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3293443) (lf 7674593209172499939340) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205152083120300038) (lf 3391835) (lf 8560226089090658467876) (lf 9740205152083120300038)) (node (lf 1044928033423917192) (lf 9298059812248247402512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 8264961095818015064110) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 936833944711200790) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745353871) (lf 774698305241579536) (lf 1153049061915164752) (lf 11745353871)) (node (lf 12282405043) (lf 1135012669683630144) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 7822338321638029361206) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618382004) (lf 1044942876092203076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256777044238822162438) (lf 819754099167117364) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 9150449838557864919070) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 123158993305676) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 1153003977105915912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88253503491431971867082756) (lf 7526983229984559317008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336097181701) (lf 117659019165736) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443613413) (lf 85221546852364) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 9076861010750892507148) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p41182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c0fa82470c5e1d6c95d853b10ea21dc43988d7116a235445f88a1100e47b484184bf0d46401c0d2902923fa410402d813302fe0cfc84392bd210a179418a86d50b8618e295ec6b50c0a177a95dc09d012213b42108605210a13cc95cc1a520514ade2788406a56b112c46388070c22145c38b85bb0c72228c44287f100ae05fc002807ca56700bc03e52b1808a4abe0d99260a55b21344528634a55700b40148fd8a55322143f852a78c520d76032843486b70d6c1c2835ca54b00f408d926ea5471384286521f83d6487a950c6fb06061a3a94fc1ed25254a760f6833d04b208b491d863aa53720ac3fdc8cb0ff54a660f68257252f08ac94ad24900f94a4e309805f04594a460f68133067608b40bf928f905a4a3645a8808866b08340b58331866a0df4198528b83521dc42c483d10f3a44b40e3517b80e245ea944c18d0b3a14828f4c15d0afa142a8c4c3e3231130a622c85fb0c951c161d0839d073e30a237fc72523d11a3e38285cf0dfd1a2e34785cd0d154a1e3048222a50b13ec2b05283814a0342940c6b50df949f61ed8354a4f317740125275a4ea49e493e527f8b961734356527da4ea430293dc601092e1a3a93cc75921f549de42688a4840307ac019829d040149d63ad8755218949ce0b4832ea4e30294080526f814a0352936c7750ee61f223a1c6b50e011cfe39f85d50e8549ae0fa92698c560912933c3d5231d234e2b88573084520fe469883ea4cb188c3d1873ca4c70abc15b828901a5498605280d2a4bf06c40d580d2a4bb138c360525b91ae22fa92cc1f70512009292bc7a30d59495619e822ca4a7013428550db8eaa1d6c86d46d78be6081436b92519042230645a88c0a49f0bfc1cc524d83ea189c2ef524b845a492642b87e8a48f018490b4a53a48e294c3638a4aa48f1b243658a90a48b01ec40ec81d2487235c3f55241913e20de4658836a47f18dc91ec22b2477215c44d486d910a21b291cc8d5106548de46a87e8a46b0a1c16948df9de60c44736487191be234c438523380861082918c5df0eee1aec2b0522f809a1082916c61b0c9948ae008881b11aa1f42914c3f50809489e2a6855f093948960f582008efb1dbc3be46b78eee1ada911c3f50bce10ec20252218fee207a35bc6b70ac1487e18885e9006e080a90ec5e7087e18e290dc1ed00be0cec115921986e2209c46a8840a42f0a1c0558100a42b1bdc3ca5213831a16740e840db8b460f943d740d781ae005406d52118af2102c24e520f87b21dd438d87bb0f591b8637986e10bbd48361d386710f011e5e3ba83d90b2e1ef43d68623075e15d43cb920b8cb647fa903c597240d48263b9857b0dd21e62903c7750f7a48161ec87aea40715fc3cb520188d61de42cf869f0f5e0e1c33351ff8ee61e543cb86b50bfe177a3ebc04d08391f5600887d70fa947f60d18282a3f71dd438d87ad0a9e1b028fcc5a90f3e47de4738886a3eb0f8c3d851f38bf6106a8f8c5fd04e6193a8f7c0810a7646ac3f751ed8c1e18ea8f5c5e9040147a61ef87aaa3cf0d6429082ff09c205b28f2c4f909fe15828f1c5a503d1478631082428fbb02ac16381008fa7210442287d30fba231c45091df8e2e16ec31c51dd860e0e628edc579094147663788768a3af114c8eac61f0869474e17f8356a1fb43f4860874f218d43f63ad875321f947468d98842a2df06ac8b747b18eea1ec28e7c8b5108947360f9804f0049472e2708560a393108c2688420a38f107c21091c58af215828e1c8d71001470646a88ac91870ea40f447e18fc2230a8dfc4a7095a146c2b051bd9c8a390c2b051bb8c12013c20f51b9910a218a8dbc4f1001600048d651b590ea46ce46b881ca363144c29d482582760e623f1c7e3104946be0d880aca35b14ec43a88d7100205228d5c8b510ed336e18a8cdaa2df15841c181ba901f45bc40751a98ae61194269849ca34f0c7c30386b90e0546961048024a34712c48ce5197a32e203a8d0c69105b11f9e40787e7233f221c2d4519d895e0b628cdc0ad004946660fa8244a32f23a4443519582ce0554012519382a20584012519181fe463e14382d8a31b15e4284518ba2f216a28c4c7750b3e1aac3d7518783ea18b4122518590be1fde46587f6a30722d440148a9919622a28c0c6b50df545fe3b98796a2fb235c42e517b8c5a090a8bcc8db111145be47488d8957745bc5c081df157545be0eb916ea2ef218c4428822a2eb15fc25151738756454a8b8c53b10ba235c43a516f83a62c028b6c28722911eae3ba87aaa2d7217446b889ca2d30f1c1e78c84a2cf1b241d2877ea2cb196c3435163850e0b528b0c61d0c95457e143868122bb082c15746558b961cf2329c6530b9619528adc6230e79456647388d8a2af0e3416e515583ee07e41cc5153850e0aca8a8ca7b05de311a8a7c4690ac145363b983b90d061e6289fc3c1227d452e8a083eca293081c1d882ac9077237441d490d921a00928a3c4150049451617f9143850e0ec41cc514191b6214289fc2fd068d44f63028420a277206c42bc8d5104d1f963f2885691271f4c44985c8a2730f8c1ea87c6a26f04e4012513589c2142a899c20d04fd236e46e88daa263213c897c8e9101d44b64778817911e205a473c8e911cd44ae1d882aea253239c474884ea24f06a42c583c5038d449633383930ac1) (ReplayFast.packedGroup 6 0x48bc29d51ef8ec642223d3c4ed0f4d0b063a382c106e51a5e09a92dd210e02043f88885108e1fcc42688d110f61fac46b885d0e8e187c2fb833706e60b04327844f20f200bc84483f5080e13bc3b1908485831d1c30f8649086a0fac28990890d6614ec29e85890aca1a5a09ac13520dd01fe03f87f1110a20bc1604137a10612fc8034135826a421c04087f1110a20bc09b906503da01643d2c61924a904de04087eb11ae217409a90870ea6187c2fb8ea31d3e07d409b8337230e090c3d2844f20f20fd401792c7080e421427682a321111c6632d868885471c54966878305560a8c95091390731020603f8001010104de30f85f70fd61fc446b888510ba211c1b8830d0c9604dc22783f520f104de30f85f70c96113c83c802f258e101c84284ed21121e0c3474135826e419402c807f0fd61fc446b888510ba20bc423906f23de1c6402c81ed0c3e17dc1b8822d061a171409a90791317113c3254137a0de04dc0008057010241043f5851f06a6235c42e88bc826f187c2fb807f0fd61fcc46b884d10ba21ec38c8137117a144c29d84ed0c96113c83c802f258e42140db9088826f01fc3f488d5100e1fc444288470fe6213443d87eb11ae2174039833706a641041b8830d026e41e41fa81348e33187c2fb8759211242140db864b09da113c83c83f5005e101a38ad2cd0f060a1c8a4868e8ccb0a4c3444503a5921a120dbc6b50f061bea007d07f2102003c83281b720dd0b0611582c1057e420a160c4bf057a401a0dbc0590c3e01fc3f587f111ae221442e882f036e0b0419d833d2082421c28f8502858307b4116861925ba421a0dbc66500b201fc3f588d710ba1fc4442882f036e211c16090410e2a0cf4843851f11791c5602c81ed045a262c1b88cfb0c320c342279087026a41e2160c05900fe1fac46b885d0fe2221441781b70fd2235440388470fe6213443d833b06e20c34160466580b201fc3f588d710ba1fc4442882f036e211c0f6861f066e1c5411683712082171430c830d210e199438c813525cd06de02c87470ea61d648449087210a1ad42fc81b723df0cdc19d88bd064f147c82041b783da187c116861721061e8c32584250e75003e83781f52102187c007917b230e06dc19386450c9210d428991ef0002009c017807f20f21fcc210884d09da21ec29d51efa3de48be27690890ec642143d3c4ef09e641e49179028864f0c9c82087a5089e41e401780810fd6235c42e83f525bd1e9653e81dd16110c9e0fa800f22f6461c30f80731d463a7c0b7805700fe1fac3f987f10fd2235c426888511aa217443d88390ff242243d2833f210e1d8445e85130a7614f42d29243089e191c83c83f5005e04d496384f125ca421481483e90d6a0c9c19087cd0bbe1e9c932c28f0731490e15c8a7d034e03c40f19007025e3494073804506be0284012814f19a122f630f84350e82113c35a907909fa42123d2c1f5001e45ec02b807f0fe2221484487e911aa201c42387f3109a21ec3f588d710ba05bc30f807306e20c3416086490ec21d8c21a90850a264afc29d84ef20f106de30f8ea30e8e1d4c3ac9089210e42142fc86b524ca177c147846b0ccd003e0fa861f066e003c38a904106920d3c0db9079089e1c620dbc02f036e02043c2d24310b91c660c98434836f3a8c74f83f5005e101c20284f1010213b423c90290fe23f6409c8885008a211c0128371014e0c341cc81b702d91c5619b805700fe1fac3f987f10fd2235c426888511aa217443d88d1108e201c1b98371061a0b0433290870a2e14ec29e81810aca162c1e2869721111ace38c85c30e291a5e7508763210a1ac438b87150c2a47e2332c61f0e56140e3af8435210a113c83c84fd805e4b1a160c05700e604dc83c83f5005e101c202813509da13c423c908720523f6428b804502fe04c40d9816c826f05bc30f844f086a29f428981a70a7605fc0ee804d09da04c40b64135805e101c96384ed210a17e43a1400f866e07d430f87470ea61d648449087210a0d4c1a583510bf21ad482085df00ae01fc3f587f30fd2235c42688d5112a217445c8807001e171409a817f0a264ba421a802f25cd04d635a8ea31d3e04c409990290a0604d428c851d0ac219941cc83270f0e1bf209ac6b50e761e94235856109fa13aa007c657210e421435a85f92112187c7518e9f25d6144c28c851d030205fc0068133026e04d481485030ac21984841800f1d42172435988bd11ba23ac34c8697058216443ce45038a061e1437d52eb8e761e6c3d1869721054ba630f85130a4e10d420392e7889e41e2972c62103ea091415c82f6a5c707b419d924ba49601fa970c2bd04554b7e20384f125a14b763b09088a55b4ab4418529f8c260cec3ad929f24764b5296dc8d50fd201f296cc6230f46499496bc5d90d594b562f18638a5a700ac968c19f20514b3e15f822aa59b1e0c965c6872593176437d52c787ea17c4962c4ef080d48ce2289232a57f4afc961c04d034d4b062c483c723f14afe2cc8f85210e14843a984e1084218142fd907f0ed209bc225828317d147f60d280710c5a114421a90852052068c2cc85130086421c820906f23fa41fc2fd84212577138429051fd8c221d2409986b1062a0cfc38b88c711a223544268841101a0dc40bf824700b6027c078900690e7019404e862d086a)) (q (ReplayFast.packedGroup 6 0x2f445de927d07b646b61c682d290030c5466845bfa472209a2dec62104ea117492142cd807213c4099840702fe216c03fc8d5100d003e83f800f25f241bc134807f080a187c16685bf0b6e16f4832805900fa1fc4442882f093208b484383270ebe10d4842844f0be241e22dec07f059a07d49768ea31d3e029425e84b725e216f203fc26925f20b34202861f0bc2040c03f90411002421c3a991b100b201548329007039649c425e84bf23ea193474f8ea30206072c25e81f5014a12dc978907924e2002c118819f205213c468b91ad0e2236ba8d8c2cd00fe410420285b70b72040c03e87f3109a22e40859007039649c425f82b90d32420a400c4050c3e16fc2db851f086a113c83c85f1210a1ad43a0833706a6419402c92f480ff0b3420285bb0b6e015c03e87eb0fe61fc446b884d110a2004468882f10c6419403f90870ea6145c19f871690c716fc2db8149867608b203fc10b200e101430f82cd0bc2040c7518e9f03ea01fc83c85ed0be2420484286b50bbe218c81484f102660522431c10b200e040c02281b306a219ec941469780924ba2166c69705991e9623284c0893307b43d24405a5e64aaa193c33d06760c9c84342cd90c604447ec810b200e029424c87471d463a7c83792dd210e46c415c861f25e648bc83281f504860b3419b83e906e6210c46b885d080a12f425b92f120f148be02c861925310b3630f91b10932218c96e810b200e07d412182cd058e07d40888fd925e6042c80392fd2082015c03e87eb11ae217491752fd83ea04447ec810b200e029424c874702063a8c74f81cb06920e6425e84b7036a4bc40f49079033e1694202902925f7217427888d710ea14fa8d8c49910c64b74843906f02223f6408590070e8e040c93881cb2082015c19f92f300fa1fc4442884706e60ba45df4863a11201cc13c81f509321904324864502223f640859007014a1d1c7518e9f0ec642148d884b7097a21d497888d710c641e297cc1111fb14bde32c8674a52f06cc06948bda052200e099817e89331a5c7518e9f0932016402b80550222419482090071fb207d405284b7097a4bc483c840510c222d440188bd20524a560229136917b002c00084f10291126624c9087117a419494b92ab252a18640f6822d067a41ba94bd2ed25e6126484388bd20ca18640f6810325ee41040e5927105724a5a97bd2f30c3207b41a192f5a52a08b245ec1111fb222f4979c61f1d463a7c013802f005641e481485fb089e107c2108495090a10d427d9138917b4bb40888fd903ea3a8c74f80a5096e12f445e92f18bf60124227841f0842125401292ef89ca1582976c10b200d48be052861f080a41e4024844f004a10d425e84e90a411c4e2eb802489331c4c9738499245d4bae2fb8049089e4ba624b841e89331c4c97381111fb2042c803861d02063a8c74f807f20f2101442e88d70fd61264820878b80ae01f224cc1f506a6147c0e58245096e12f43a0873f0fba0b3435a86bd0d7646240cf83990ac214343c581b50b6212642c2407f80fe4952973c1111fb200bc015907920524b9624b8350a55f12542428560931717ec4c547138c3a3a8c74f810b0222401c7ec8713005e00ac83c9029089e0d4421a8495090a12f4925c5190ac11c4e389922fa0ca0164039827924aa22f603e88bd20f144e62cc85608e27420430e81f50e26090c92a835320f24104017805700fa22f63f588d710c72174202471383ea18740818ea31d3e042c08890071fb201fc83c802f080a218c42e888511ae22dc3f5807d00ae41041a9851f048a12fc39f82b921061e6c32c869a880b00bc1fa81111fb21014203846f09e20d44814407f8bf6113c03f4351808a040c08592af200d073e0d9804501a501fe05281f50092107c2108025092a121427285610b32073c938859f04621cfa007d07f001e1a5c03f42c18c42193203fc5bf0b6e0d44843807f20ca41bc02c833d249501fe837835100fe02043f987f1109a221443d88d1108e421c31081f50e8e17841608337245d0b0631085e10582193c22785bda11241e43b185f121090d4696e807e85471c6c2ef407f8b7e16dc03f85e125ca187c1a8906f01021fc444288470fe6213446890870ea616f47518e9f0c9a192c22790790be242143898337230e0a8c844478f8d720e62151c02f01021fcc426887b0fd6235c42e8783054644e427684030a7e11bc2d286850f8a196c2cf87b08e2716ec2db871306e61e6c1f490890f061f1a1a8c5b70b7e0d4403fd06500b201fa1a8c0810fe2221441c87eb11ae21740fa85e125ca187c7518e9f0c96113c83c802f0be2421435a85df0cb6197432f878f0696461c45e873d0572146428e83e305ee1ebc2b083e9036e1e0c2b887ce86970d2c1a883988f1f17842de878f0dfa1bec1d884ed0d1611bc20152e58bc242042f690790c3e262a007c697001d4b7e227864ea59b213446852c991ae22542e452c583ea090a3f0c7e110c54afe46a88c6a4ab187c22792438bf6194234bc26920dd0016002817e826b008406c400fa0fe003c83781350e8e17dc04087eb0fe61fc446b884d110a217443d882f0d2e41940f68059248642143af87a5210d490e30f91b1089e41e41fa802f258946c621a87a723611a5e04087f3109a21ec09a87470c3e17dc0fa8697245f090c32484350a26) (q (ReplayFast.packedGroup 6 0x49ea94ccf8520de003c3ad862f0506112c1368be525a24104037819f086a40a4316802b20ca016494c52d1801e112c136851700ae421c314843500e201ac83290070c26042c97152cf83da4b3a94cc00f04da01f43f987f1109a2214452882f23da4a6484192c18c4a10d294cc00f00e201ac8329277200d4a460fa835322f549de30991b0a4ab179c3078636a4a719742b04351809a07d47518e9f021604448038fd900d202941a88025092a121409e9138a4973a8c74f81111fb24abc1a851fd8cb61e0c34251efa4ee1fca83fc6ab23e9278e28e924a933b01dc14d87f105ea221441c4899906217244268898918b209c46a88958fd201da402c4bd0ac11e9e037851f086910160858076848b1a642e488af11ae2252121c66b0da1003e837824320ca09441219065100a421c30c84050e8e41bc83f861f001e10dc1228065086a0c9c28981ed21121d8c84286b10e2e233445a882d0f4d22fe02f9290917b15e42854805a5fa10123d3c22d0452017415f8136880b41bc20290850eb241fc12293010bf64c0a202d07f0c3e003c21b9298848b090c832906f001e10dc83f8f8500b2095c202801300de410419d87a7210e186428b8441048a4a4483c9085205217ec28284208f4f41fc96e9254880b3e14121906520de41fc30f800f086e3a8c74f84350a260c9c2cc8405210a0914843851f0a32110483c85fb034e16f60268421083e140497c4405a0fe47bc92a424584ae016430c874d1339090e837907f0c3e003c21b81f500e210d42de8747048a09d412082430e56421c20290850d620694814831523fa40a4842907925ea23140c9884d208220148db4405a3de41fa122c5bd0e8e41fc30f800f086e01c421a851303ea41bc7508f85080a110483c85fb260e42143d39309210e1ac445e8691097e12d4803826900aa042c03b87eb0fe61fc43f488d7109a221446a88bf10f6234442387f90a72278c07382b9048a0cdc38b86b30b6e15a436849e3801e10dc83f861f00e210d42cc81f51d463a7c05080a326091ace35992c106e5231e2c491f8917b4c248438f85260e41fc007844120f217ec2de8747086e187c03884350b3241bc45e833f2082146c929907f20de16f43a38f85260e4c2445e83370c3e003c21b8071086a421c19f90410a3616640fa8245088241e42fd90850f4e3a8c74f84b701ee03c42b092f11fb204445468f851fb20444842906f0a0215f48148331062a278a45ed0872106185484286b120fe003c22090790bf601c430f8437086a144c38b88d1109a203446384e10a361084820804d00ae22f2463d0872106185483f861f001e10dc03884350a2642143588717118e235442085990a4209a41b8831525a14c2683f92dd0b794c1e83f91ef0b794c169788fd88b7b003c21b907f0c3e41bc92a85bd04ea19442fc90850eb24c0e0d28cdaa4ab41fc0078f8508824952929c4c10a92119420f925323e5003630a800ca60341fc007843725ff187c32548a791ae229a97ed2dd20fd4be62328560a5eb17c427a86d4a433095c19e921909314bce07392ed91aa1fe2458c8cb11614ba614d85ed08f24bda970c5bf05e94b3694892b891731a64424c831109a22e20bfc8e910920de2006c6590e2e232446888d7109a225440685c9001a05fa917c809116a1fba007d22f001d49564c59078a45f01c4035900700ca3e140378053245d490e32285dea45f4194837825720820cec8e3498b8c3e262a8e3c1ed02160af40409249044d46de09984f10072052a8d8c1ed04a64b82400c5950b6914462fb8718815b40a4837908506620c5427a8bca801f41fc0078f85015a068c30f8457086a144c82091c720de040c04f8511008600fc83c902907ea46c48db87470ca217e440051c7a0de410430f8457086a09d40489065064e06948e3836d19f1471e13a906500be41bc19382470b32144c22b8ea31d3e40a4400922f252217e484385b70b8a185c28c82cd210641e425a91c6a45f091c13a906500be186494851b1a3621d1c9214cdba0f240a4278906f210a0cc42868cda8a230cdc19d8510a363490c16685e1245d2006814906f210a0cc43ac8800815b003c7c2907f0c3e115c21a80ad24aa41bc0c9919b20ca0c9c1288bd0a33707d48bd40ada4aa02b430f8457034a10d4837919b20ca0db419391b114ad466e21a90290b323a7c0fa824122f60f6c39583590a420e34182855709c2466c04f8a77008613c483c519b8116049c090919aa4ab41bc056861f08ae10d413a9065064e068c92a52a3a536039a92ac27506da478604b8a56933b12643588717259a20c21b6c72b06b502b6837861f08ae10d41b6851f210e1d4c53e80ad24aa194483c85f9210a13bc6af81a1254502b622b861f086a147c8438753133a3a7c13a808d20ca0cf467d8197024e0484012900708da0af4056828d19310db683790410c3e115c8f0906506760db404b8a7d0eb2421494cc5f90c954786837861f08ae10d413a85bd0ca241e42fc90850eb213bc6af81a52545144683281f523c1143628685470a21233e27880390a7621d443c88d7110a217446784070b761c5a921c13309e205fc29d880d109a21ea91cc17f02664ae2917c753210e1874326436da0de46c404f8a1514fa295c01f836d06de292453282ff07520caa8d8d06520de04848038251057a) (ReplayFast.packedGroup 6 0x3c21f928482eb003c8379041015a2034316813700c60ac421a833f210e1d6c28c805b200e12fc841860f0b3209ac00580011d3e3a8c0ba82ab087e40a483c833910e6421431a84f3062a22748e1814a82eb003c8379041015a203409b806305620cfc843875b00b6401c19b918701fe05d442e8b8485634104056805b200e12fc841813708a241e421b928520dd0706158837f056d05ee2a484c0815b04dc95c8ea3026e3a7c0568437101a18b403184350b32003c21f9079067242140e0900702f6010c837875b0a26410440183151012202c45a88850ffa211c167824706e10ce602186052466107c27f84f925f10b3e316813700c607d4120809f0572040c0938826838304dc95c800f101a18b409b8063015a10dc25f90830c1e05ec21f9079008641bc3ad84350b32144c82088031012202c09088b5110a027c4508847048e0dc418a90850c6a181443984e1246505ee09b92b9015a10dc406862d026e018c21a8599001e10fc83c906f20820cfc8438519066e461c19c81f51d3e3a8c75081470f0e401c0bd860f210612d435586a3059e158495e81d10ac6421419884f3062a2db466c8ce9038215c48fc8ce082f7051c3c39007208204cc0568437101a18b409b8063086a1664007843f20f241bc19f90870a3221cc19b919b230e0ae4123833900861d6c28981f51d3e3a8c75086351136228446a88b5100e22b443b817b038221d484184b50d561a8c2b092bd0ac6421419884f3062a14e48fc8ce890eb1a4434c84c10cae152423292bd0a161072439c13700863a7c75185e110e64be420f4787901a04dc19b919b0c5a018c0568437086a41bc820833f210e14648c382b9048e003c21f907900861d6c2cc81f51d3e3a8c16884b701ee420c2b080250c1e051435e88730c6a226c46a88ad0d32195c32c87870bbd21ce09b800f0bc2179491984ff210920c602f81ed10064a3c94947f9887e1fe2406c1372082419402f800f0c2641bc0568259086e4b344068136815b410409b800f20de1d6c056906503da184c12c833b252620c4426887b114a487431c90790bc2114491984ed0a7620362898517254e421a155c1a5026d02b6316904120de003c3ad813700ca09ac05684350a26233c42e9087067e0aac426880d24712176316813700ca10d4289800f20de1cac8cd918710e641e4837800f0eb604dc844875d210a13bc29d887511ae217493492b8919f003c3ad8d6a815b003c83781f520821d6c09b809d08a245ec83c833707ea4224942908319b6233c83c800f20de09ac09b875d034a14340564cdb83ea04dc83c83f522f60cdc007906f20821d6c66d88cfa10e184428b88cf25714a16007826b0eb604dc3078f852571336e007906f0eb641040fa917b066e41e42f3908907ea04dc0d2902919b60b3435a851306a549a601c87f8a3bf09548ef524b8cb61a1234bc6010d2d45161ed9144a47f2134418523d84d618da0a4c259029148de12a81ed23da0afc91e522f88ca12821a9c62306a5477e0f682bf247d420691d86369fb3166c8fa4f85807248748b587f8981348ec31c482781ce028c7ec47f987ea179c95b47f18d6e15840a084ea8fa704f42b047878c024202359c50125090aae30882aa8a7b07b4162822a880f0fd420343eb83da08b20a4c1ed0c2605221a9c7a30e750d46082807a864f01b40fa835324d106de2ff81b68593000c03d42ab914a23448ef41379f0a04dc289800f089609b43178ea120de0a0c15590410a3e421c1a8919b20ca01641938499106221341644351a0de0aac0c9904085931d6c30887d310f62294468853b0a7a47b42b286b28557003c225826d00ae0aac83281ed0c260c9c94f92e3045a420441392e725b50aae02b8513001e112c13681f522f60cdc15590290592020403e8351005e41e2164c33700ae003c3ad8513089609b475087f30fe21fa4426888511aa21ec45288d1108e201c29d853d23da0dcc0c0856507d6162c35991f9210e1cac39b8c088557015c0da922f100506d6015807c826f003c7c2844b0c5e41bc141875b253211840da804d055641040378139026e016402a9065200e07d43168241058f03dc0124137827201bc0078137210e1844163929d20c90b1e02681f50c5a090401282b9014203dc16390070fd2042c9794137801e09b49489065026e4b4c03e4137801e09b43f987f1109a2214452882f23da49dc09b42ab801e1d6c225826d00ae0b2483281f522f601c41558337210e0b1c91b92b48593015c007844b04da184c94f92e3210204449728fd8855718a4007826d03ea01c412082c70fe6213445282ab0b6e18f2163c04d001e09b4040807d02164aac80380a5097a009409e924a8557003c8f686392106179435192bd210906d6007862f253211847c2906f0eb60a0c225826d1d463a7c81481a700de0b2402c805520ca401c0fa917b0c5a090494882d1058e0cdc1a783490572421c84183990c2247b444d88a11146235445a8885115a21143f8869906e60dc4040865921120fa41868315022242048428fd90f060aac0da83bc859301bc015800f04da3a8c74f807d0fe61fc43f4884d110a2354452882f108e1fe48f690830c4a12fc803810b24ee41940fa917b04824a4419b834f06920ae4164908706e2039c1cc861121120c5405192d5210a3f6484087870556)))) (q (q (ReplayFast.packedGroup 6 0x423c12380610c5e17a413d92fb222a183c31a91b1913a46cc8bdc845261923de1b883112619052612380a500c23d1c7a2827104ee4354857910d00be184c0a4875b10ae226c90e90ef0c1247342289233096e12f48dd857925dd1f7e82c87df203623dc98f932322f609c413b90d5215e0d6c88691b1088a4c2a8bdd323263e091c057908f038200cc14b8a2b22f643bc86a8043034a423c81e81330622289c0ff8331104218148c1842109da052a991c11526154c862fa922522ee101a98fc061015e027c021804121de423c0e0829722f62ebc12e90d4a2f710e498548f7815e23dc228845521de440424f8473150d23ee13590d491ef045422a91008fbf1f7c82c81a5207a04cc01890d5013a041c051805b11ee115c88648f784d61d6c47d917b11ee1f428bdc43722f54c7631085fd26374b141208221228a087a98cc60904411f7e3ef930c91ff0e1c15947df8062416409981070146016c86a88ff211e01043ef931780ca027a3efd0d520b2091c1388277215e0d6c886833b0c261f7a47fc031015e07ec0f5825d052e0c440e088ff245748ac0ff53158c12087a97ec45125f94c4e01c83f5026600448db53118b321e92987c06508ae027a986c1a520794c2e2589100a613460c4104bd586b60cec5ea5307807617a431b889d22fa46cc914922508de0a4c952530583464162981c4bf22294c063099065113a226c8be885710b240f40d090d524d2416297ed0ef25fa406c02e861321aa1d6c90c82b1067640f40d09058a0f3184c83c52fd84b24352252c61304b608aa24fc49f0a92129294dc03925352a6e31680f104812a5e54b8a9b0a462a3a97dc2d10c4e4662604c2d1181141fe83f902882f304cc0bc52f18db6177a973c5b925994b9617f832aa5c718ac12052dd860e21ca96dc28f0bbd4b562a7855709814a5e232846d252d4b4e28b8716a5a3227431952cd85861a62965c50508454ae62e98684a56f16840e852b5a05211cc8e152aba2d618ca8c2c5ed014600d414d80b3230a48a294fc61b0bee193291cc25524714a762389222a387470c266502589e2409294dc4f108054a663b18876a527119424d528f87be0e62943c49508454a162ba8790a4ef178c319526980be052292ed2fb10b148f62b88508a0f341e48335239a0ce215c8bd5237a2fa487e44e863ca433179c3ad80aca42b055c0a252138bca1d5c31c5029806a40a2906c5f1080d481e2d083dd03a1481615e822a8fb31f640735203808641062fd841e81d341040744e9f857a3a7a8fcd2a3044d47c626084650152034a837c4f120dd47ae13a8063013d41c652f81771529336e66d907104aa41828f0c5b724511f663fd87d8a3bf119424e51c789e229da8e1c86b10bd46c619d825923c22f428c3c41f083a1814285517b913618f631e85b70c75459e43584cca29b1804917513f8a0a44f2892c06523a9422630d864ea10f168c0e8490988d246ba3efc1ed12120fac3ef882ea10b11cc91450838bee193a83fd16b20c941e691d9064a0df41942f38039113a45f4203506780ba0af4309822aa0cb179c31b5041a536089a814c4732445401e3b686b50ed53e162f287570c793a8e300841e9d4311b40124e9f81ce4a6c1154cdb84d609448334c098c4e0902474c5e30c6900468c1801091bb18b421a48d781c61f5238ac5ff0e290ce6228833891ab094c8e348cf84ae4b8a36bc1eb0dad233630991de9197178c91e48bb8c2648da45ac059243122b612c929e914b1de4892489780aa49da447c0592361218e02f8862911b07ac8f548858ede4832441c77324291e5e3cb9206838706a40e141c983520722102c1eb040907fe0f581fe840707ac101440187ea1002201c3f5080510261fa840891030d7c89f41c78352071a0e2c1a9038908be0f6822e844f07b4113422b83da08aa114c1ed04511e863b887a08f3b1dc43ce487f8ede459a3bfc76f0efd1e063b787808f3f1dc43cf4859887e49a20dbc75d036d206642c88189097223c425484d911e22323f9c84d0fe51f7e44287de90f3221443c480b910a202a434c8bb10d11ffe45d87fe8fb723743ed437991ba0de2433c8dd10cd21ee474887a907b23a441e487d916a2332435c8cb10d51fd646b87f48fa323543e845c9912e17222a1c8830a8521ee43e8542909722042a147db90fe150a1bcc84b06f100463ed80108fb31f6400847d18fa200423efc7df002121de3c185ff259521d60f9928690e71ddc92e42018bde080242ec1ad2425211e3b99202908b099490f48278eea4812406c62123e11f7603487dc828b06bc0a246c18eee1b02148c1f705211ea63ba87a88f5b1dd43d647af8eea1eba120c1f5048106ee0d581ba844707cc111422183e6088210ec1f30439087e0f9821e847f07d411f46678ef2199a3cac7730f291e4e3b987928f231dcc3c8430b83f20c2a10dc1f3043507460d681d08f331dcc3cc48098b3e41fa3d3c6290f4d036e3ba80da900f01c48c347fd8afe45323c3c48b083d0b3e1c6838706ad0ade0c18024856310fc7c242ab8c6a08b62dc869882eb1f3437487ca801f04dc0d1800e815b184c0f68c090459003e0ba9041015a016c803880d0c5a04dc03182b1097e420c21a859920de003c3ad860f04d63a7c09b8ea3055641e419c90850bca18d445088b5108a0dc418a92b88557) (q (ReplayFast.packedGroup 6 0x18ea25ed309097a3ffc98f81491f7a4d5e0888080a6ab013c21053538292112c7de530982923ef409c844b221912f609c910d02923ef422584bca5cf4c24101528788de48a225ec4bd263e05247de92872036015403e92872036445409c910d0c1e4c7c3f492a92382228c9738636a50f047488a8139221a12c4880931f02923ef408b8a7b084a2a5408b80810fda4aa443588a3099e14ac8f644bd82923ef47a38f450002009c001802d005e00ac84790ef207a18249a8910126a612f480d9115263e05247de82c301ce1fec3f68080897b1824052806b239a04f425b84bd100a1acc94353538292045c7de5351889a4a529a5c63705ef228c9548080827305247de8139022e440425882f6a67f17ec22c9294a65f013489f529580921e1a09cc2f7263e05247de8f471e8a01ac25891010272000402b805920b242bc22380810fd61fb499f917d10d643bc94a908f263a011c9978ffea52b12c488081491f7a111c0fa806b267a4d2c7ff903d014a4a5209cc2f7096244040a48fbd088e04e29a7c29705e904e688a931f02923ef409c903d005601dc3f48857259e42bc3f6886b0fd645f417b84b1220201ac7a38f45267e43bc9978fff26964d36847804726394d2e0a48fbd00564d262fa82aaa67f1fb443587eb236612c4880806b1e8e3d142fd844f23aa12dc266846f23e646ec9928949211e012427f8fff223217cc985413985ee12c4880806b02923ef47a38f45266604e4013802d005e00a484790ef1ffe17f42278421237647542808485129104e688a82f709624404035931f02923ef403d87eb0fd21fb48be8857106e21ac96790af03ea4d247ff80a5008a4cfc012813920b14d269a4804b009a423c99e90eea6934d24266531d84e64c729a4c46f08e643bc9a3c5fb26494cfe0b79115263e4b3c85781f505ee12c4880806b0c3e0294022933f233209040128273060a06cc1ac837b070e0abc266846f01b1201625b8804a59f185c967533f808a0bdc98f82b905ea0a4c994c1b3023a4a0a17bd01b05ee4352979c4cd0d3b21ac3f642f782923ef4085931f222a4ca47ff82f7004e000c016802f211e43bc2fe869d0fd2020421b84470f0e440234ec1491f7a042c161805525e50bde0a48fbd0216445402a931f268a1fac3f491b310ae1a74857862105ee203488e908f0b821a6c88c469d8c2e223a34dc313267d17062fc87630c950bde98f81491f7a015408593450fd2445416187ed10d620dc8e087eb22fa10dc229844f220243bc96384cf05ee44642d283e9223a1d8c2e0879b0f99170634d85c10d394ca60a48fbd021644541618055263e00a40519329268b052403b8fbca68711bc9a0c5f524514cfe2f98202a67b17d4842533b82c60cba99cc4670ccd4cde17f8358a3a347441b85309a612052a99ac76322394cce0a484471f794cc603d924904554cbe0a48fbd02224cb623984cca657028c16280e6a6534bcc3f4532780da4c72992c44f083d4c8e3168240a63f43540a482691f794c362618473093e2ec28b5d16b0c6d4bbe02e92eea61700cc14b9224a60b00e41888202a607017c19d83eaa5df028c0838e9ea483181c11048fb85fe0f6c1ac480385ea490431e42cd8a8a14820a4c2cd01320522166c803221a0b3497788fb17cd4c061d8915290070b34401908f0bfa115c97e52ef859a200c847843725de443497fc5fd25fb187c32752fb82c644d2977c803211e10dc0a4843f088a4bba946c18702890b36401908f029209dc886928d088a0b32946c1491006423c13b910d21aa1d6c13890af048e18f444d885720ce4a32977d0ef220213548dd523b8bfa087a90ec255240a48ec90e528d8242406a915d17b0c7946c68d9889d0c6d200e0a4812110064c124a4c4e12271200e0a481272036016c0f581fb02923ffc0e08033052e028c0d2903d0266025c86a825d0622252491547df807617d415583110b7321943f18202859b04b488042ab89e2101a0a4c1a320b21f7c7ff803d0292406c02d80650556443422b91eb23aa027c8578513048e0af486a833b044e20b4946880326190aae032814920363d1c7a2862f0556184c30790af222a23ec86a875b059a23742cc84af22021114087863d14fa16e43b4833921dd0b3647d90d50eb610dc22890ef0b7218f2155d0590292406c02d82cd055642bc8d8843708a243bc2dc88fb20c916e644e917d25f50aae289806520360af412a92ef04564b044158857222a22c444d92cd055616e429688cc859b416416690af04aa069481e88bf21a94bbe21b92fc859b41640a4901b00b646c421b845121de0fd42f3809d23360cdc166930ca36301943ef8fff007a237404f82710b324354847852109c246c4138908f0bd243543ad8247007a4bbc31c90ef088a10742459100a5f7216498652ef848e48748bdc75b21a905263ef8fff007a01840a4809f22f642bc21b845108ae43bc8868255260145ee03087df1ffe00f40a480a503ea18b48cd802504820f6c47bc30506b1052604e87df1ffe43540a487470eb61d6488691190bf24bfa31ac61b0c95052601e90590292423c12388f7108621048e791b310ae228431a917b221a09d4857805f044e0afc981517ba2f6423a31ac061066e0cec85791eb25f6443488a85e90c1e18d247bd08f048e23dc19b92ef0676443413a90aea5df) (ReplayFast.packedGroup 6 0x13a40a253c38a8e14829e0c069047d4efe3d388dd06ad4ef60c98358a7770f442c8879ea773166c41353b788da46ba96bc5d525ad4ed635e8fbca34303748d053b386fe0dec1be823105aa1e8c1ab534d8b124d329d8c3bb22fd22162b78884a75f1efc9d6c6eb0f291c662ff871881db11b407691aea75708ec93e53838b1a4e0a9d4c3c70f394e9e1d286cf0efd4e6e05f939aa7470a1c07886ab27454e9614393a387c60b629d0c14906b54e7e103832aa73b1884325539b816a00929ccc0ef03394e5e1038278a72b0bfc197538f8dd24e3a9c9c60108414e462c89352a71f0ee43df938d8aea1e529c5c1630a15204e41f8812a713181420f538789ca05129c2c0ef05a54e0e384879ca7030acc156860304414dfe0ad832ea6fb1e0c157537b840e0cb29bcc42f0bbd4dde0348024a6eb021c1415373818e0aca5aec3cf07a22d729b8c3d10f3a44b40e4536f8d6e1c029b6c70b0e2236729b5c38d055d4da62708506a6cf0e1c15753658ada1b1c3bf5159a2b21dfa425c84b11dd4d66388879ca6a70f2c9a6c70b0f390876303821c91c32384434847ca6670ab496fc28b0d0948b628585071d470134751522b8bfe1bf42ec8684a41b05bc3838358a3a308c416948158bfa08723ffc7ff102945c62fa930aa27f097482c512589e200e48b88406a23b17f488cc041043d443612e930aa203115c89250ef8bf64b7a86ac69b06264742857c5f911a9101602a8404a0b300ec34d9177258d40f6022816d035606e42b045bd8bf616f280dc11701013ffe2db822a9f7b04ec1854139805a0444922931e826b04d425f81389813184c2f4863691ab186c3b1864c8ff3228c31b4375805606d43c287f882f313d4906414980d2302209ad0d506ea05247de901b00aa04d4857817920b20cec46a4179833e05e21bac37526ca43ba7a3c0a3044e1f56072850182e21f521bac50106e9235e3f48857112d17963f980808a0304d485781491f7a095c86a437586ea3ffc80d81491f7a1794886933f2202043499985008bcb05247de901b0896042c280d359026a42bc0a48fbd20361fa442b8501112e4432280c3751ffe05e402681391e8e3d142fd844f264a108424284bb0d650dd60bc804d026a42bc80d81491f7a0dd4886825b0c26140489f91190bca112c3aa835123de18e2280c135215e05247de8375221a184c80d825b086e0d443f4885700aa0fac86a8135215e05e419d819f20b10dd62fd8179009a4c9423281790bf6013422784210a024c9409c80af095e12820bcc135215e05247de901b00aa04e47a38f45207a00ac86a825706ea040c03b87eb02f245f482c88d70b6e184c886806f14f243bc2fd844f258212bc25d84b50a361584097908f8092125420f4a798056110415548d7a03605247de8055026a42bc81e802b21aa095c9b34635808e087a1bad03d02923ef486a8135215e095c015901b00aa4d34880810d00ee1fa442b9205203605247de8055026a42bc81e802b21aa095c9a69101021a01dc3f5917d0b6e111c1ba922a82f31fa403f88570fd607b4981833b0266171411388d702f10dd61ba910d0bf605247de813520364d34880810d245a04e4227908f02de01bc960818d03ce27f453c928b223a2a043dd8634a11f4354857905906b60cec52b437582923ef481e802b026a42bc86a8257203601549a69101021a01dc3f791cf0fd646cc9a9922d07d22114847804f10ea0c343ad8374a6a74d4c149922d07d240f40a48fbd21aa04d485782570056406c02a810d00ee1fb441b82bd05e548b681e81491f7a435409a90af04ae00ac80d8055245a16dc9b3d34d2202043403b87e910ae48129aac31103fd48b69169353a2024d362578138a45b05247de903d005604d485790d504ae406c02a810d00ee1fa442b87eb22fa04e4916910d0c360af41138447055643bc2fd844f0c9e299413c835f22a2081c524522da45a40f29a2c60926a948b609a90af02923ef412d802b2036015408588c520cd48ae15590eea363097c2f9831700ee20741014135a456443480d81390c4e04d487790d52362423c227880ca36317ec9a98311062640f488c8505009a113c2104135a45644340a48fbd2036042c02a8135223243540a48fbd005e09a49a287eb22fa46cc34d908f101a10dc9634135a456443480d81390c4e43549168273211e4d4c0a48fbd005e406c02a810b245644349b280790fd645f48d9922d04e6423c2fa922908de4354134930b1ffe48941498311207a04d4022801b236148b609c85f9245904d6915910d1e8e3d1409a85f5269904d618681491f7a00bc80d8055021648ac886936500f21fac8d9917d1e8e3d14203922909da11bc155903d008a4c74847825f244a0a4c0d9813502d94d960a484411f794d8e35c830aa6a705247de8269005a042c02a80770fd646cc34d9119040617d4877844f0b82447299ac7ef239e0dc2916d335245948ae80d935324554d861209145258948ae0a48fbd04da042c04092a9114648aa9afd2a900ed4d760258607065208829adc04908394d660a480811f794c7e2f4930aa61318240278422a36306cc06c517ba552198e451863c8523198c1485115833e0d622e6c5d90b9a1c0231dc5e90c1e46c49854351805201541a844bd80b24b3a09cc4bd2552228c984911502724434307931f22f6))) (q (ReplayFast.packedGroup 6 0x17b40138299244a207c45484bd1c26377c607c47901222ec225ec5ed07f6196417c86748403009c25e82011b6a010c0208e03281237dc2f682f5244a26768d9883484030a6c17a8835114e46cc97482010b7f16fc02780431b8516fe6e780411d3512f62af854d1c26377c14d804309463c1c23c8bb1011a28b2092c3930712038c16c82b9283a009c25e9409024a17bc912881f106e0bd41c983890b7d12f61c9838901c60b64a0e84bd0b7f045c08891a31c0d12f602581b1035e473415c8027097a303c4ce85be981f06c40d791cd181e01ea25ec1b1035e473425e8081181f1fac3f6917d106e0bd414d8e031be217b453c44bd801212f42df48b989623c7a2dfce03087a12c470344bd85360bd441a87f501660be62589414824b009ca048df702220bd441a88390fea4aa403b8009016611d4258800e81c750741c08393056622e4a0480e3181e12f417c8dc30222501c09285bf1d29049645c8c0f05f2501c25e8dc302220e041c982b3283a038ca0481b1035a18b48cc8e730fda20dc435942f1c4e0404092800f08ea111c2664e73a6ae0444013843700ee015c739819311b9501e6e18247282609b412086211d490be660788b905f2091ca09825f04c209043108dd685f317bc25e8c0f07020e4c159941d1172038c32c9409036206b4100881f115220dc33a942f08ea0be46e986af1b710be625e838107260acca0e88b901c61964a0485ef0402207c454867508ea20dca1786731046044417a82f9057e501ca19942d282950ce0889409283a009ca198807286a10dc227863b1e2d50d695488dd032601dc02b8e7ea8670e041c982b3285b28c409283e90ef60e241c784d909b6237440393bd0f96392aa03c1b1035a38ac76186af824a040225ecc0f07020e4c159941d1172038ca04854d0aaa157c2ad88a5004e37dc6da85ef04be489440d88570d5e12f46fd46af8cb237dc2f7802704be489440f88a90cea46cc44e88232552206ca038e0b0c4246643579405282925662028dee8d5f37fc6fb81eb00320e041c7804d0bf637c419585df06221abc4ac8c0b1126185434a8e190e5e30aaa03c60f089618da607c38107260acca0e88b901c650246078df7285a091c13082491c16501c6fd542d8bde010c32c8027244a207c4548675282a503c6f782c301222eaaa07c1b1035a503a607c54d0abe507402184a307020e4c15988b901c61964a0481b1035a50b460785ef0402207c454883725d219d4a0a942f281e38caa17c2c3020e0bd2607c043036206b474d8479181e2ec4161808d0202389aa16c043285a50bc74d542d848e010c1308249285a11e477f94071d7d50b660782e7169b022c51640e3a812157c2a68e131d5a038c5a68ddf0086128c783847917620984124942c969b038c70980270222097c5058201103e208c3fb8b4ca86311e45d84b4da552384c0888b4d024a10147214b4d969a384a071c5ef1c26009c1238201103e208c3fb92a92372038c0218ddf022250c45a6cf1f08ea2d32a18c2470abe15542a6855b080a50c25a6c0b3001201da071ce13004e157c2a681ad09463c1c23c8c0f169a48a407180911bbd038e2af85550a9a156c088843d01663c7c0719431896246f245cc38107260acc2af81af035615340d891cd094622e47838e1308f20a6c56c542d9d9e3cc4a03c621048122e62a6855f036206bc8e684a3283a01041c0839305661964a03942d1b6a22e49918dfa9173094c45c542d853650b4a17c479189d50b614d8dcf285a3afc12086211dfe09b45da542d857e094c5d55407808206c40d791cd048e501c14d942d1b9e0444a178ebf0b7f0afc30b805905ea16fc115542f848e06c40d791cd04e63b7c77f860f0896232c8f79356a85b0a6ca15c1ab08f22b62a03c2470cb201040d881af239a009c7018db50bda22e46fd82731bfe382c221860f280e232c703889d22fa4a7245cc2bf0c2e016445c822aa83b507ca0e542980f6509e8f79064a83b0e041c982b3281206bc0d8941ca813509ca048e0ea84f0a5c14d8ea8a84b509416182bd1d9d50962af85550a9a156c71582bf2379508e0d881ad09aa0402a10cebf057a38caa0fc1af03625062a0ec9670049506e924807aa83307cc0125417878a0fb2a0ad41508ea11c470154159c0e11e477d5413a826092412f8dc6a8273a541298dc2a823504413082551d29504675282491d8d503e0918100a81b07d4012540b835e06c44aa8024a8130a646fb5407836206bc8e68e03004e01046da84430c6e228c9549405880a12c46f748838af60ed4441540384620a02a00c163034d4ffe297853114f94ff630085ff0a0d4fee2b4914b0f014fe62ce872b03321482429c83f10a519863bc86610ac14fde0fb81f505a54fd62708508a7e70a3416c53f18dc61bd42ef534d87964d329f7c605265e10849f6c0cb037515462ab85510a414fae2c4858b17014fa623284a2a7cf10f421d8fb8a7cb43a47d5844921d908de11b835aa7c70eec3ca53b18b064ec29f0c15b06614e161bf837b04664e129efcf872116096c83453dd8c0e088a9edc23304f14f6635582d6a7af0f8c16dc7230b361eb216bc2db070e0b5a9eac59927a7061c29053d18e4620229e7c23106b54ef639b93bca79b057428442cf84620b3c16a53cb87c61eba9e4c11f05b14f1e2b4887ea78b) (q (ReplayFast.packedGroup 6 0x47341368f4b1c3a049475b4f4b8f063d2a7adc08126ae045c7034f4b8c0206bc0d886870d16176c8a347efa86a1d6c6e5826d001250d43ad8f4b287645f444e925520361fba7a5c74f0eaa1fac954917d11464954a138613005e179c20384ed245211bc7a58f5b20523852a1ad43904da45eca1c826d286a48dca1d47efa87a381c78f83510fdd50f625784b11c260d44721543b84da37fc1a890291c5e12c477154399b9650d62f381af035609aca1a863905622274451917d23664aa48fe8db51b7600d48b88407258e370c2768de3009650de194816ca86b09ac90f861304d606bc0d8917d2366216431e88a3255247f46da8dc71b7645c40fa8dc3009600928fec02f01024d5c08b94051c0d3d2e01784fd2452101c23784ed1eb63d2c2578f229eb717fc7a98f4f23fa3d6a7a9c5ff0d6a06dc7a98edb2863196c926542b8c024c32a0ec6110e9e18e2a0ac78307260e0443b868f280f084c1565279835e06c493c530d8912107a83fc25700f91c4e0d781b10e252d362788bee945b0cf45e349598dd2142a199c11508e628b2004c00907020e4c159941d06663c0c4ac8ddb008250242a6855f0946383c5a684bf1c7e041c83f84af1e3611cc21c8c42a0ff023c22a8a2d08e63c6a739c4b11c7d2d36004941d12b2376c0208ea907020e4c15983331e06383c7399171103e1fdc0139409007e399479e8b4d071215342ad907f1e3612c48d18e3f0586313428483fd182141fe048930c9ce709747754b4d89e24c824acc009283a0ccc7818e0f004e2d34754804b1ce63cb41368443280e12fc79e860f20fe2562a03c009283a0ccc78180271c1e2d34754804b1ce63cb4221826d1cca38fc02a83749ce73c0ca0384411ce5501e1348eea9ce739cc3f5917d1cca3c0c0d5854d0ab6142494d84f108e63c6c2298b04969b097c8b8882325524d5c202843d16990cce7078027009e010c02694091d52376c732825f066639ca8c2c05700ed39ce9ab8405088e2d3671f895989623c6a199c25f0fd646cc9aa8eea81c710dc0404009a83a0e041c982b301c600244ac854d0086157c2518333053650ac021829b095e3beca0a8115169925661c08393056650740718009066612bc4ac4c4d8146041c059495985360e041c982b30abe15342508dd308ea313a25ed10d1b950cce013855f0a9a36d40218041007e128c70194091bee25647058333097a50546f88e030a9a156c28484f1189912f630d845f0b823872199cdf11bee380c1c0854d071e156c70a83330a1e12f24acc261111a208c8dc929d095e381a004c0e30012507401381af036212bc703811712b2473470194150bda10f48e1922892b30024071941d004e37dc2f7825f1ce6208c95484bf12b139cea0492251bed002607184af0012038ca0e80271ce611d4a0a8f17009e09b4007931f10464aa425f84051c6d39ce2af854d0942044414d807301c60e041c982b3145a303e25f812e824b4c7c41192a926ad0026071941d024a303c12f85ef2616208c954881f0fee044414d802700ee002402a80b308ea1fba607c4af01c51fbe25f8e36824b044414d941d004e0e041c982b30abe06bc2a6855b036204943f78247181e473402585fd041a128c739820108f23b7c75f805900ee1fa442b84991e1e1ad43af85090e0139ce2a6855f094606ac56c84791dbe3c2c72c83151849303e039827891ab1e1403d47ef824a0a6c039838107260acc3f7941317691fbe071941d07020e4c159855f035e15340d891cd009617f440a84a30fde0a6c75d8edf04a650c23f7c29b07020e3c13488d4824b0a6c071941d07020e4c159855f035e15341c781b1181e09a409287ef239a012c2fe8815094623561978bb111aa11e478947ef8c36090415c92c5029209a4088829b07020e3c7138e731d6e028c3f690af0fde20dc1968bb705e60dac5d64125981e038c30d8111053601cca0e80270a9a156c13984bf1c4e0494a0380a3230a1fac3fa80b308de11e474d804d0bf6116461491f3249a1b742855407981e038c30d8111053601cca0e80271c4e049405191850fd61fd405984791d3630a43f786a323314616134802708091fbe3a3826902220a6c01383371ce61fac3f787f5239e02cc23c8e9b009a393c1b883151d6e1d8c7584c0f981e09cc74b4c0f81c604440d781b102923a5c8e6880d086e38bc76f82f988f24612092c38107260acc2af854d094204bc00784751459038e0928c0f04d237fc2a6855f283a0e4c1c480e3024a303c12f8269280e128c16c83810566044417c829b01e228b2a19c8ab237248a2a03c04f1d2d303e092941d280e303c1fd85bf285b09746e54c0fa80e36d414d838107260acc1c480e305b2157c2a684a31b9e11e40788c0f1459501e1c9838901c60b64090941d00860494a0385bf04ba3b7aa03c3930712038ca0e8041281215342af8043094604941c082b3280e37dc23c8a2d022a468c007540784ba080423c8dfe897b13d418b8c20840306ac56c41258726038c15c941d004e0e041598125040212f42df82990bde489440f88a9280e377c0218f06a80f16fc2f7829907260e2432c8675181e010c8d19414981f0e4c1c49406897b0e041c982b3057208041c482d90abe15341fd84a3097a303ca03cdb5022a468c6e94c0f8a9a157c1fd84a3008250246078df6897b) (ReplayFast.packedGroup 6 0x7d4012804d239a0fec6da85bf052e36ec1c0838f1b960cac1888c248067039c0d781b1181e36d46e98dc7022a1c543fd86d71bbe0afc30b8a0b239a370c019829705ea20d441991b3238208b49124a0b9ba610e46e746d78ff610dc07386d70c3e386450592268ff71c540738c0f1ba636d436b80090bee157c0d7854d0ab606c4721865b0ff607cc8e68025093a373c025868908e636ec104850916991fee00486d71c86196c07385f70abe0e4c1c0854d055a1fec24e86889c87303c6e380e71b6a1b5c1c981af07020e240d882d51bbe0afc72191cd089e0ab46e182971819390e6e98db50abe153424e8dcf08e6328238acc0f0e2a371a607cea301ce392436b861f001217dc2af8393035e0e042a681b1181e37ec02c8e43141612743578e0300f61fac3f4917d10ae4b3c709865b0d121a1415681f3258e00942ef8e1504121b6c94f4e43981e039c703843d1416380a607cc0f0dae187c50584370052039c724855f0a9a127470c8e43118a3d3a886d34f1d353d3e761843d1d7d231602c88c5259d390e78f843d1e0d386600485f7072606bc1c081b10cb61a2432782ad04125062607c0e71c921b5c30f80090bee157c1c981af070215341c7855b0362282c24e8c0f0cb61a2434282ad03e600942ef8209253e1b6c36087610f29303e01481af0362303c0f980250096386402c807b0fd61fa48be8857259e3c7c7838e6908e64a6a70ccec31d7e11cc9798080981f00a46078ec31d7e3a548b891772679303e014805900f61fac3f491b310ae4b3c75691711e0d282e36b81af036247343fdc61f04f243ba36bc0e7024a0e4c0d783810362382c6eb8f171d8e044412986d71e621fec77f91cd055a3a9413e8297181e282a3fdc6d71e6201641298111005211cc21e807b0fd61fa48be8857245216dc3f6c88f22f51b5e02c8253022200a40d781b1057e4b3c415882f106e4aa417a807b052e10f475291cd1dfd12f62588e3a81cf049425e8dd7072612bc1c484b105b21b5c7058e3b01463cc41618055022200a407387fb0fda101236bc24704a64c8c76344bd8c3e0e4c1c084bd055a00242fb81f3035e06c422980250412193a357c029005e380a25ec0090dae12f435784b11c311abe257839307121abc25882d88d5f12bc00486af09a217dc0d594231c863d3c886942513c144361c08389071e18848cc864b07e61d841ac819323ad3d3e26a86ae9d47094c1348eba9c871abc26a8de7947e29b4605c2e114611abe004868b0bee12bc1c981ab07121abc6f382d50962509457346af88a60e0435780090dae06c40d785f70d12176c012868b0a9a1e542e984af07260e24327864b04f21d8425882d9181530a612f82691d2d1abe22986ae98170e241c78de72332445402846af80121a2c3c181b1035e17dc34485db004a009c2e986d7095e0e4c1c4838f0c9e192c123875f0d5e379c02884b105b244548cc4959a2a2348a357c0090dae12f42578393071206c40d682d50d5e38646058f4f1d9e390c30c89589817386476d86171c96256602a888f12b220bc05192a91c06110403d495980aa3a7a36bc5f70a9a156c24484591d46106c344868b0ba6256461444bd895e377c6da800907260e2425e868b0dae371c16a8617284636e4051810700ba3a7c38ac2511b951b5e25780090bee36d425e868b0d0e174c0d881af0bb6009436b8dcf1816134432781b1035e00242fb86870bb600942ec827300a237ac3b1871502d61bf2605c46f006a0904a1182731b72370c6e580a3020e0a5c2fa910d244202ca36bcddf07260e2436b84b11b720b641618de307020e3c12082731b86372c19682970626302a36bcdcf1bc617c46ef839307020e242a6838f0ab6371c16a82bf284636e402e86d7009636ec287832f09ea372a36bcdc71b86504c985913b259d12f66e78ddf0bee0e4c1c484bd1bce0b542fb8de71b8e0afc6f587831b9607cc6e7854d0ab6378c36b8815009608346dd850f09eb13d418a8c70902b06bc0d880248daf0e041c788150dae507a6f3c381071e1884139864d102a507c37586d780960cba25ecdc3097a0a5c3bd803507020e3c6e58deb0f06379c6f1832d06261b5c1fe84531839379e6e58dc307020e3c3c18de3065a1ac41898de70ec21d64613521fa27608aa25ec5f5097a0a5c01a881f0fee313490f535784be45c28bdc4bf1c7504968bd84af02494c7e98f844308923bea98fcdd30876373a8bdd17b024b049422584451ba545ee092844b22f636d46ef8dc3052e098498f881f106e50bc90fc4b11b7145ee0928393071245ec6ef84b11b720b6416181ab15cd45ee0d881af239a110c25891479e0e0e4c0d5838905b238cc1618ae69ea711cc6ac4f4b8bb21a32724c1170222381a70cc10b022237ba3f7c261263d04960048393035e0e040d887ef024a36d46e78601239a0ab46e18261263e18ec8d98ddf113a196c70c87551bc637ac3c186869c3306c40d791cd1b86098431e412584da049470c8e491c05386613681af036247347a58df7005a18f445192a91c313d2e1368e49a2f64d5a70cd4051eb504e68d9921e824b00241c981af070206c43ad87550e9e3b7c8e682ad02720494778413984da386475a81390c7601547a784bf1c9104960d881af239a09b409281b71c3a3adc09c863b00b23d4a092c1b1035e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c046822d011e04541c981af070206c40128041055a0ccc95a8041035638548a389dd175d0cce21d8e15228e2ed2100c0090242157c2a6803303ea3d4c24e808d045a023c1c981af070206c477f8473004a01041568ea5052e0802047c121011a002404a808f045a382a047c121011a02540a4803303ea06bc0d88a9b03ea3d4c701843b1bde043c0d781b1004a37dc130803f1be237dc1c0838f1bfe0cac1888bc9011e283a04ac033024207d40488814811b00cc09081f51ea606bc0d58e43181e091c138910d011a37dc7058e131c0637fc01d85e90876495444e917d2366101c101884509da0c346f8803f02d90236019812103ea3d4c7218c0f048e09c4886838107260ab42af854d093a045413881f51ea6157c0d781ab0aaa06c40d68025011a02544f384c102020ae43f7833308764542886ce071df63c7c78b800f087e18ea607ce43006604840fa8393035e0e040d581b1181e443478b802500820ab4007826115794436019812103ea06bc0d88a9b006604847218c0f0abe15340fa8f53093a0e4c1c08389055a205401f932305720b6488a81150fde03c419947ef9dfe3a6c8a3910d133a1fba88ace0b1c0610ec88a51479dfe098474d4c0f981e39240fa8f531c2a451c21d8e0b22a30a5c752514783ea3d4c70a81af03620094013803f222a045414b84731d4a470c91151159bee382c7098df104c23bc6307906e9c8700cc09080090bee09d43108e43258939267038297001d385670a8e029c870e241c7910108ae1944625c19302d71cac1ac412182d6282c0b58121006505ae1c0839318960ab40b5803300120e241698e431de250947248f4f052e3d6c3f78823237244548149420a22b259c7a94f5b9c760af47634f4f9d2a0af47134e498cb60e042a685f70a22186c91386870d5a48cc724898a9de30e241c982d3035624940b58e43022a0e241c982d30702312c15680330012157c0d7854d03623d4c24e8ef1004a3d3ca088f5b052e3a6c21d8ea49eb728940468baa9e9f157c2aa8f4e9ea706bc0d8804300493bc60b58e43022a0e241c982d30702312c15680330012157c0d781ab0aaa15340d8849d004a3bc4a088f4f8a221302778c9dd13ce02345de4e4387260e0462582ad02d600cc004855f035e15542a681b11bf637bc6fb824909823bc40128043093a380c721851120f2382a778c03302d60e241c982d3189637dc6fd82491bde043c15e894b012e2402724c6e90f661e52721c55f0a9a127470185110876382a4eec095011e277270cc097122d385614b8e9a989700cc607c1af03622d320b5c033035e06c40b58b4d83e62a6e020802482d705ac7618e0700660e4c1c08389055a003c14b824902420b4c71b82bd17560234a05416b9c0e282c71b810702d5282e1c98389036206b408084bf05a91fee0d781b1128e009238ac2ad0d1105ae7618e0700660e4c0d78381071206c41698e37057a24040128041055a003c14b8a24824b0c4c5d640e784f2193a019c0e7024a06bc0d8803303ea0094013816b1c16375c78b8715239a01347528e6104be0a5c2238f5b0fd646cc9aa8ee68e2b0494073816b1bae3bfc7058f1708e610f47248ee704d21c520b5c1b1035e00cc0fa802501ce00241c98381071e156c2fb816b0cb649341168273055a1a243439227081a262c46e871d0db61b02116c5f70cb64934316855f0a9a0e3c2ad919b21de4a7c38f849d0d821b6c342416b845a039c0b58a0b036f11042238efa82d7039c3fd8e490abe1534116849d006605ac70e8ef704d2020479487eb236609a4789847326ae2fcc1398eb682d71fec2af80e70a9a08b424e81b1035e00cc0fa8025004e00242ad81b71bfe380c13491fd0fd645f49638e150ec61e0ca0a922b02d614220dbc7fb045a00242fb81b1035e00cc0fa8025004e18b407381b71df63b8c13491fd0fd645f48d992c726ae3c8c007876304e619320dbc0e70ff639240db855f0a9a08b424e81b1035e00cc0fa8025004e18b40048b4d1dbe09a47ad87eb2366303c139914715362872607c39307020ab474d868b0d361e0c7854b4d88e615342ad8b4d1b0219243b18bf30a0e09a46ba84ef1de12d3600485f707260e043a3864d04e60ab4627868b052e1e0c74b87591d611fee0db855f01ce1534116849d001217dc019862d07260e046da8dd31b9e372c08a8473150e04bc6f587fb0e8e1d643268de304e61e0c156868a8ff736043248a9a836f157c073854d045a12740db8db51ba63d4c6e741b780662034073803311ba08b40d881af03ea0094013800907260e041568051033e30a472485550abe13042ad8b4d0ff637dc6fa8dff1c06015c2fa807d0fd645f48d984070d3613b470a8521036e38723fdc2970ff52d3606e81ad07120e3c5158b4b01e2201c1ac87370e0e312c419c59126e11fee6148e49001e3a6c2398715a5e63d6a116c1b1035e00cc0fa802501ce157c1c983810aaa4734227804d055a13041168e490e2a1fec3d381a68ff723742aa855b0a421fec0d580f113cd1c56073803307020e4c0d881af239a0ab41168e490e2a111c70347158aaa157c22784c111ba06c40d781f5004a01348e6802707020e3c223800f1cba0a5c38a832b1dc60c4451380f10ff7064c403471584be39fc8c287eb23664d5477146d78326069a116c1b1035e) (q (ReplayFast.packedGroup 6 0x19421ec00902e23c6c095843d1e5a05c478d8db51e06179c2578f3d1592009c01e80471bb63aa422182671be248a42378a9a9be305c478d8db51e0645f444e9254959310f479681711e3612bc79e860f1b6a3c0c2f381af035606c40688c0f004a12c41498ecb03e638fc754805d058a00ec1278ac89b7f44ec9124db58092122c92f4a9b87260e040d581b101a6035c02382ae887b05c478d80091536376c21e8a2a9537002454d8db51d96094c0b88f1b267e3c0c1c98389096212bc71f8f3d05ba0b142208bbc9b6b2a6c0b88f1b07260e2431091a304812a6e0b88f1b00124cfc781802f048e2a6c73285c51d5217d4775930510464aa42028e72989b07cc0238024953705c478d8393035e0e040d88045153650641574a9b835606c406884d501b128ae09489e7807a027a21ec393070206ac0d8827700660abc094803d01a105c621e81711c1e279c261839307020abc0938a2a887b279c7548ddb005a097c54d8e3f021a0154223807b0fd2215c0b88e0f072610f40248389181e3b2c169827920ce0af45de844f1e59303e0d781b103ea01c4012443d93ce3aa478185f50076130c2a6855f09362a6c71f81711c1e06ac0d88c0f020636d46ed843d00aa313403d8b4d0fd60a4c8be80d9008a29e47324db587260e040d581b1007a0abc06c4c4d93ce097c7544c0f8986279c0b88e0f07260e045d8c2af14552d362fa803b248a4892564d21f24492a6e4f381711c1e130c1c98381055e0474515c55f035615340d880d701a2012424d49e782e2383c0d781b103e6011c012805313ce28ac765806500d601bc6ed8e3f1d0a043454d8f03005e0af4129807b0fd2215c113833b1dd52a6e037806b00ca376c0298e3f021a3a144f38a2b1d962a6c7968613119e3baa54dce851c7e3b2c1c98389071e113c1698eeb06aa0af419d8c7693cf279c2238dda93cf01944f34a2b80e2279a507c26f0101279e0b88e0f0b8b011ca0f417182e238fc057806b001105c60b88ddb015e01940044171815e05c4038803282e33b2c12980af02e2130c2af854d0942112421e8f2d1e0617ec9928351802600220b8c0a30212015476581711d0a00a41a887e9057a03920b8cecb005201540b8844706a21fac3f4917d13ce215c1f583370b89279e2db86130c323cb47a287a7089e421478145c580aa06bc0d6806f033a147c09a84991dd505c61298eca81cb07b497688570456089c07285c502e21f424eec2bd147526762c881c892eb3b2c12d8f2c92bb178c12d8636921b4c7ca148efa903f3c7c9678ec2902b44c41f6480b80e24c8a3fdc1ab035a07a23fbc3e903d11fbe4ce82f48b7f0afc640422f806608bc0358db886670afc97092ce845f00cc038806f071203741c982d31b8e0af41178dbf1b8e0e241c78dcb06aa094419d8bba802300440a5422f848e00cc0388dc700de36d4051822d00a6372c15e8dbf067647e2116c08d045a041c0858db4845b00cc116806b1bdd08b604681111b7201ac019408f901620bc1f582e7045d02360328033811a00cc1168009012a0274047422d801200cc0468095011e0e041c98333055a0824389820b03e649e4116867b0bbd0cce01981af03622d340048033011a025404781af03621fec2df8e15025a23f419945bf8b7e00d4019808d0012025404787fb048e08b440a890d08de45c414b881f0fee31343f7490d848e12c4713843f01463a9413a84af1d2a3ab430b845a902b06bc2ad81b1025a2434515803f1c2a0a5c8c691c71c9d1fee2df80090066023404a808f035e06c408387fb102a0a5c4ae8332902b0e4c0d783890362389ca0784b305aa07d41994201807617d410091708ff716fc08387ef806602340048095011e12c47198091034a0024019808d012a156c116918d087e1c5427884bd001200cc0468095011e09d41c981af071206c425784b1004a0b54a1289748e2b12c471045bf845a0024019808d012a023c1c081ab0aaa0e242ad81ad1c0637dc09685bf087e382c2fb861f2202192c26981e903460fcc3b085208b7f380c12381a51bfe1f7c6f8422d811a0024019822d012a0244047422d835e06c4116850f8ba20092116c1af036208b4012445b80ba3a7a116c00907260e040f985db0e290256300804308b64c32047c08f012a07cc0fa94110356248204ac22d07020e4c019881500820ab404a850f007e06ac2df8df1052e2af22dfc55b0a9a00fc28480410b7e385421f84f101262f8a2dfc1ab1579143e01f804100e606ac2a6855b0b7e393c28484f1159108b601988150082025413582611d2d0256019822d1ea60252116c08f1c160e4c1c081f3003207d41568ea528220a5c3fd4095811e3bfc04a8e0b006602342598e3b020e15342ad812d034a142473084f1151902560478e0b011a00cc04a84b107260e2416c93228243069419740959e620e4c1c48ec705aa0afca078e3b020e02541288ee6812b04b4506408f811a00cc00485f708be4bf2046c03300120484046808f012a3c5c13a822c812b00cc09081f5035e06c454d808f1c0e04840468095029238dc083803303ea3d4c77d80090cb6157c2a6849d07260e040d5855b055a392400782610ff62ec401f89dd175e0ff43448bb30bfe143a047c033024207d40d781b1011e0cce0488024840345dc914408f84020024090803303ea) (ReplayFast.packedGroup 6 0x40c02c807b0fd61fa48d98857244a4b3c2db87ed1e6104de2248073001206ac0d887430cca009c017802d181e382c61480d9121a0aa409b46658e86112433287151812303c02484af1df51c5622487430cca0d4438a8c0f0092011c77d8e3f021612c4719471588921d0c332889706a200240d781b10e2a4734486800f1e3e3b0c2f488b88e2b3afc38a80591c66042c46b807a921b18049a848d7a84a243244bc0091c160d44009805300e201ac92f8a0d0206113403d8ebf11ae38ca332c74308920d4400481ab03620fec33288970026014c0358a0d092212bc0b880d902060a4c154807b169a3d3c4864a0d941a3b0a44bc6650e86225c604c4af1d8601641a884af097e283671b810b1b69225e33285e707f61d0c22483510e2a509444b8055121a042c03d490d8fd24aa442b88a3094a283244bce2b112e22e602c88cc8e2b01cc06e8a0b112e040c08f860f1d86016448646658e86112460780450cca042c45c87151cb922e645c835102163bc444b48b9897e12bc446c10b1c6d19962248c0f008a1d0c1a882f70cca397492a84af1cd119961a88c0f0892011c17b8743001202043f5917d236638840bc88b90cb612bc0078f23111a17fc33248b9981e011c0398393071222e416c8283101522e606e9255112f157c2aa854d0ab622e48de474388920d446fb8897009201140238c09022e1d0c25f8e3f05ee49547348e1510b138fe74d85e91e0e183c9a547438092045c023804506a200243a18e9b1cb238cc2f4805500f61fac95491b31146080c31b83170c22183c7858f0f1c7e3c1a3a1c117008e01141a887431c2b1794432474386a238541a882f72366179c20384ed06a20024832863d0c221d1c42c8e4f1cde080c18686cb1cd617fc3a14e3f8cb61ad42ff924c9813045c1a880810892225c0238045009200646fb83512552228c71f8c092552228c3f5917d06a2002475f8a0d1ca6196c312817920ca3b4c30885ff1dae1ad42ef4c0986a24aa44518c089c7f3a6c74a8e038bce184c31b48979bee11241a88009035e06c46078e3f08de125c08b8e431c9201ec3f587e922fa215c9118e9b1d7e07cc44b802500d6380a724c1af0362014c02c802503e63a52721c4491bee38fc08b8c0f00e60d440fd827d1c9201ec02a8e4300f53926004849708de0d443f592a922fa228c9118c091d7d390e0d781b100a601640128e2b023a23e271fcc0f1bee11241a881ab0362036492f8293020638fc4468823255201ec02c8055023a38aa71fd25f020600240d881ab01b20aa41498c0f06a23a5402c8613066601ec75687e92552215c451889720ca38fa6fbc44900e60d4400481ab03620004013802f005a00ac60781171852180424b842301b20a4c1548e4f1d2a14141998eb11bee1d5491c8e3f897e380a614cc291d3538862378bab1c1538563f580809c1f0a4c06c4e0b8922125c77d4df7835606c47838df71d59380e0d581b11c66389c6fbc4971bb70aa406c4db591ae01ea614c2810a1d2b266148ac923fd30a62aa8389071e156c36087830f592eae2f392289593196c92b444d889a50aa224c03300e201cc1408448941b3b1c76792551d7d1f8622687e092eb462c3c047e1891246ea224c03300d601c4116807306a21f847ad9425089201ac21484af025e2852224d425089212bc76182bd1c6d1f861c4803300d60e4c03882d303562afa1a8c00906a2091c3f0850f006608bc0388ea28a1f011c28747e186a230a4a168dc28f0f1f8497a450f8c060aa410f435186a2091c1ba8457262e10f6093808300650d461a88375802600f4019435186ea3b9c1a882511d8d0dd61a8826b04aa3aea1a8c1af036207d4031802482e3124492f40e5835e06c42874077835e06c42ed8024801301dc0b88f1b0f0e039478180091d5200ec03b843702e23c6c2298f2d04ce10f403e83751cca002475481711e3601dc2298f2d04ce039478185f5007610dc1cb855f035e06ac2aa855b0fd645f48d98407040613b4186816d207a0d4221ec171087a3c6a1bac0091d5205c478d807708a63cb413380e51e0610dc1ba843d80aa39ca004c43d0026011c004443d80ee05c478d843d08a63cb221ec07702e23c6c21e878788aa376a21ec0e51e06179c31781f300ee10dc0d781ab036200bc607802512ea014c1ba8e6500fa1fac8be840709fa13b4a1b8f4081cb05c478d844d00ef10f403b8e20810b17cc18b92e680ef10f470a8df71e0610f400981711e3601dc5648ddb005a00a47548e0f0c121e1a03bcdf71e0605c478d8077020636d41164077941a10f404381711e3637dc78180851b6a383c0518a0d048e38fc765843d00a6376c03b87e91756039203bc43d00a601da042ca0d048e38fc7658df71e0610f4029801302e23c6c0428ddb1c06383c44ac0a3057a039444a4e03a67e1e1c304827c941b10f47018df71e0605c478d8a0d020604146da8e0e97570b147054a0d81ba38fc7658df71e0610f400981711e360e4c1c0838905a6094c15e8a0d02560acc98a9409175538fe038843c9c4301ac71f4e1580de3a12705c4af1e79380e0328dda9bef10f40388ecb1592376c129802f1bee10f402981711e360e4c1c4806b00de38fc1698e85057a042c03d8a390fd204ac07280a31c1d37de56484411bb537c612982bd0676101492482269593))) (q (ReplayFast.packedGroup 6 0x282c1a88713086e00241ba87d5006605c4280925f08de125c0d881ab01a20a4c0db81af122e00920dbc353089206da3eac0890e2702341ba87d500ca1c4a3eac00906ea14043ea8065013e303c13d44498bea11223eac37524be00240d881ab01a219ec34081710c960dd48f5855f072615541c4855b00ca10d450582d309821ab439186af834614822dcc12b09b914060d581b105520342224c03b111d100e0bc83170b710d4e77d810f1c6506de007810f1c4d05c60948170836b00ec2fa9224826f06bc0d8894b0049014e0da81370012157c1c985550712303c0db803300d60b4c40f84c1036a303c004813700a611641a984411d7d0d4e1a8813700a606d460781b7045a00cc035800907120e4c169881f08b229e422088c51e0d06de0da8c0f036e01ac22441b780a610dc004869706a612bc0db43538abe15542608009036a12f2029c1b5001204dc1a88393035e0e240d8835314f2303c22984b105a612bca128971004a014c03784bd07120e4c169942512de25cc1c7822d00f61fac3f4885725da100c9678dfb1c5639d43ea835518ed100e2af85550a9a156c7098ecf237a3d1c74443538a0206d46078403089206d4607835300b201547154353871206d4607839305a622340d881af080600940f992790a0204dc00492eb06a21abc3f68e331d7e3a6c15e802d12e2252c03d84250c921fa4789885706a6481430c8f0e8fdb07cc09b800925d606d46078351005e01ec3f587e922fa215c3f6889708de4d049148f4f1ffd225e1a881b5181e04dc00492eb03e61fb4017807b0fd2215c1c4839305a6187c2fb8073035606c406c829301ce2d342128f4f129608ac11386490c320cdc3a08eb48fdb06ac0d88e9511aa1fb45a644038a0204dc00492eb036a303c1a8839303560e240d8805300de01ac44682d3103e509435782a901b211bc467802f00f61fac3f4917d10ae100c914889709da16dc94c822b1db5233e73d8ebf1e0e3b7c30b88ce912f00bc91485b70be208ac769481f803e187c2fb865b0d5a177c21488970c951abe44689110d5e3bec40f802f283524460d581b11d5a3c1c0168b4d00f60a4c3f580d922fa4d0a357c1ab03621abc14980d908de235496791671055235674a8ebf005a23549a046af86663a545a68ebe8a030d440da8033045a2b244c58053001204dc2fb807307260e24607806f00d64c94169812f0d5e01ec3f585011bf637d46f78df11bfd14061c7838906aa06b44ee8ebf1cea38ac1fa8473014624444ff850114b127766148c091cf627747114c299dbe38bc4eec47313b930261c4838f067637c41aa8e3308e62962564c0531c0e303c037806b00523b0c73f8e371be23b8a4c5d2270066007c11681b5001204dc2fb807307260e24564861f181e01ac169812f1472509432d86ad0bbe225c4c54ac9a44e113c09b4a79805a00bc0d581b108b21abc74d84911bb52836139850e85a306c40d682d100d20402446c11711191f5605187d491af08cc16948978aaa0e241c7855b0e361eb42e086c0911f48a48bb922488b31164a1547ed88de383a155c61f002600cc1c983890e8612fc16941b5802600cc09b807300120aac11286650369112608e8a0a836b016430f8047008a01240138019001217dc1a881b7089206d47278e5d022e01ec5a687eb0fd20a4c8be885726824b3c23785111cd106d602481b700b20d440da87eb0fd245f442b92cf14f2011c1a880090b6e17d41158ead05721d0e00c85f70702153432d85df0d5a2b2438ac685019a1a1a224c1b700b20d440048e591d363bec08b81b5118a46c43f48f071e16215c32d85df0d6a3c3c30c888f097e38ca155c1370c3e004c00485f7072615541c4855b0556112422991d72346192c403872b03261482224c449002600cc023804500920d4438a81170e851c5609b80130066011c2248049004e0d4438a80810fd645f48d987ed1dbe4d2474b47ed802600cc0248045008e0e041c7832b0ab61534284802700121fb474d817925363ac42378eb70ec61e0c91547ed86a200243f693550d360a4c78592991e251fb62fa93048e2b11240098033008e011472780491cb217d4013813706a200242af81ab0aaa02043f5917d23664d04912846f0526144438a80d68e873bec72e800f0fbe3b8a155c449026e004c0198047008a0124013807306a2002475f8e531d2a17d43328ec3022e02043f5917d05551c5608e84c08ccb187c0098033008e114c13c908288931104009803300923afc0098033008e012474d80451cb204dc21b861f004e00242fb835107260e240db84b123463b7c3258e33100e0c443a38405066e4cd209bc137089604dc2248009086e1a5c2208efe897b04ac0b84137826e1fb476380590892199477f802f06a200240d581b1097a004c03587150e8638ec03d8ea50fd61fa4154917d10ae0364902846f23c112f609b8449035e06c425e8c4d1d4912f622487ed026e3b1c1a880590cca3bfc01784bd00f61fac8be85f50e8601141558e608fdb04dc22486651dfe0d446078045008e398475285f5097a02043f5917d14f112f608b810b097a3c5a3a1c6651dfe17d40178351001206ac0d8871500f62d343f5829322fa4a1c06c47158206045c0b88f168ccb0d4400481ab0362012424b80d924be0a4c1548ea50cca303c7634665805a) (q (ReplayFast.packedGroup 6 0x44361e681c8858f03f416350ef835e0c048a14f3d81f23cf286dd0a920a60cec864508782ca4fb2842c0e1079a3a52840c065034d41fe20593f4848301b412050798df60cba837c15302ca009235dc1ab0b3e11942c086baa0cf062c1904ec38af23b0a832c3311b9e143281ec3b324e53ffe0b781a69fb30ec41c6831d05593d6e07a80249e9f192491d4f4785d232ca7a2c38d06fe0e4c7714f41871a0dfc1964f3d81e60092798c14f00493cb618186c08f0f1e1c01c4f23865a0cbc025821e9e3f27342ef4f1b87c64642787c7231fb13c2e23586669e0f0c040124f038762450c8aa83030bbd39a62bc840b1cd2141a77fc58103753a9639a8ea49df70b5476f82d88d771dd48fa85610c521aec28c87409de30a3416e4eeb87c61dd439a872f1dc53b9e02484609dc7455496d83989dbf01a496248b786060e62436c86d116d3b5e07081c89da7173c2e587409d9f01242114ecb8d76177a763c063047d3b0e205849a9d7f0bbc6314ebb87620ba47548cb3040e38fa75ac5a307ca1ec2758c16903753ab635385de9d530bc46014ea58e5e177a751c28b26713a7e39288089d370f048a54e978fca0fb274ac58f03913a2626892109d0b13449174e7f876e033c8a94e7b87ba0e6273ac28b0ccd39ce0bb8e6f8b1e071a735c40b1cc139a62ab849a9ccb0ec40b480cf037539860b1850c9cbb0bfc0c583589cb3373c10f804108c1394e205850c9c9f177c394823d06ad1ca638f87290bbd392610382829c8716642604e3f850e0aba71dc037236138de309921c81d3017407448c78ee2231a1a9c44b06a537c602c8df092bb184c4ae4e3387424fea717c05920fd38ae13993269c4f10ec83c4e23887e49720dbc43f036d30263788c0893ff18144ff49718afa25c24b7c46512dd303e30792768557303c15541378be604da605c2e9181538861ef93bc9c2713a49ea4e0f89c24f32015c02b23090be608382f89c170ecc9bf4e0787624dea6ffc03726a918ee130863a9bf7011494b4df780764c826fac05d24092b262c88ac894570f2c5154a0b8b2a282a467c595119d1fb61da87ec8aab167c2aa45038ae6140a1a8c06506a137be2b693a689fb187c8774179888213f201cc03902f1378e12a90669bbf0b0c6edc6590d31262e3a790da864316844c5413b864204ea17ac60505e9373e02793149b97160c9f14dc784ee447222ec45d2405237603888dc90eb013c43a4dc38ee606ac1dd87990cfa19dc2b084e70bbd36ee1e8912f11ce164456481c70e0e05bc2904db987c61a9c11a91629b6b46ec34b82ac989b16cc26e4c2982ce06ea604c2ff24e52d362c888d9225e239c0e482c327752b261e8879c94f30ed40b186f7065d2966118927c945716349ac4a0d8b2e0f7c3d64a0b88ca134c26049ff883616049f749dd8b2244bc47381c7067e1e724c5c3e101fe07424b9c6290a3210d24b8c1690de2142a4b7d14d093924461808742921b4f4446ac7cf231106660cc9206919f15cc26985b4918b0dec15740318b460f943d8818b2742114a008c0a30062004244bc4650afe1ff4341917509420704302804f23921bdc110488fa3ee1e72446c3db23a120de2a2854f103f1bc49c547ed8dd61e4a3eac38d06fa081c157474385aa0b6405293768e270ec49b5832c8ccb0ec4103936b26f517d61d093648aab1a9439087a88a07119426984a08a031c8c3b344838906130227ac04d0d664e4a25ec683108d129634f85de89271f9c0e4448380d649c2151c7210545114e1f290868893120c2498560887b17fca184403823a4ac209dc13b26c50dd602c84a486a7179c27e875525550d4622a8a2a85eb013496542d1a202166422b85fb2466480c2bc84e125f10aae2fd844f264a01c421091d5045f15e42328948836f096490c41718bfe140a09bc3170405039e840822a815b0cec05640d98dd21e52029c0090abe0e4c0d78555071206c40298171045e06dc6dc80e71ba603649758dcf08720b446e382d3057a0aac09b8971004a207c2604137836e0b4406c80e7001206bc0d882ab026e07cc17a413780a605c406c8009036e0b446dc8dc7057a039c155835108520e241c982d304f204da17ac42900490aae2af855505561302168c05302e2039c6e980d9045e00249758dcf08720d446078a0d008a370c6dd87df1b950366029817101ce374c6eb8445036e36e4087822f06a200240d581b105a2303c6e382bd20f2419c6e7882b092e20dc06c829305e90b466e98dd7088a08bc2a6855b009201146e784611b7614242788d5c81cf06dc1c98389233a06dc0298171045e002407382d10c4228341a9874309790d4e1178db91bbe0b0c6f58dcb267e373c31083810a9a0e3c2ad8c0f08a601142e08dbb0a120cac27a8de285a3039c0298171045e0d440048dd7095e377c3078c0f121a01146e78dbb087e41ba073c2d100a605c40db8db90012371c02e8dc7045e24342578dcf1bbe0d4c6eb845301cd0d4e2f3843f1199039e0d781b10bee187c332802503e6039a168c17100a608bc0048013097906de03581b7141612c40db82d102e2014c6ef822f06a200242a6855b1ba6303c0138049008a011c6e78dbb0a12370c21c84f10bea4c842038403052645f46f1889d24aa375c94c8dea836f014c0b8811d045d05c621e8375035e06c43ea940d0faa) (ReplayFast.packedGroup 6 0x4e0a671c35f06ce338a688c36b1a2152966d48a2b1b35527689788e7133a4eec06e949ca9470a8ca4dc57f29355286022803d034d527e1af8d0ea93b1a4416e549b8cfa1b9c3c8520d87be4832978c57f108e1e5433b867d25e152661e983f2a92f187c2ef54958dd21e42a49c61d06b552463248280863752444464295852a0c6aa48c38d14b10b2e1828a5885230b2c148548f8f764622018c7250061523611d82d2a9170c141cc5489850e454c1578047290f17f4110548581ba4e9635593a4a90706942305481834a05128ded12f11ce46f41c6918aa8ff064c405836ca8fb17f40e05211a882155c908547b8326166495d54798dda1b7475654778bf21c0a76fc6211dbd51d6376876ca8e70f041f6547187aa51c28c5c3d1231551c614394709ce70f247395471a6821aac8b1542387c2508a98cc61d0e89204e0279318868f05dc2c783471026071aa37c5f90df951b61ea83f2a8d71bb42ef524185660abc0239240a8d3008c00c80d2a813336ca04826104be3e6aa04c25d19b51b66023804506551b4ea04884e8b771b642dd86d29d5b1a847565467884a1372488d42712213c8e1da8f230f315196197804b0659518e0d98634a8c3006c00980d4a8bf1edc8c451d1841a4742a2ec59107a2071aa2dc3b50dee15ec3cc49dd87a22772a2cc1a528ad26761e8899ca8af50b4020832a8d771aac35d5455a3360b72778c6231de20092a29c2591f2951462d180ff064211943558809098213443d3544f851a02ec484544d8bfa17e4198544b9d7e3512a24c69101ba0b5aa23d19b05ad51162ec85d30e81510e270944188164632a1fc5ff0d0d1df6a1b877c8433059410c8330a87b18ac3a0543b851a4edaa1cc1f703ea0b52a1bc1df164150d62cd87b0a85f0ecc75881690c6950b619587f1043d50ae3018686a8530bfc37786df1c9d49963bc9264a84f1a8c35485dea84b13842bc840b0a0d508e07f8321283e01b41694341879616445648341038d22de3bb88b6a84301140238330a83f0b6416986272589472e2bc91ca852302ac148541b87ca168c3d8851f08a5506637587b31b95421e2c083b3210d50562748560a3f30ecc0b291f8a82707cc0fc832ca6f313042359378a8231bc481e540f8de215f4a0746358fe218d419551bd8b220f4489788e723791fc61958607065d07360e687f09cf70bfc73d540f82d244d2791c32d0c063c8aa06c27b0506018c8cc540b81c220caa04c8e7159147d60af91f4a80b1c941ac5283a4e2004c94153fb8af2126a9fac6290e794fbe17f8e20a7c715642a58508a7ab081c9f0537581724dd401253218c364c829ded27100264982754cea91a894eae454889ea74f018403182d2a743063c9d5538b871a0c7c157537f85b250c41695367a6ce0fca9bdc42326120124156537782de0c82939c3b1042649ca9b8c3b104264b2a9b2c6270d594d663db83f2a38f1c1c0b791c6a6af09a4136825321353cb6273871d0dbe3cb29aacf0b0bbd4d3e3b187c48efb1df46a25177876245da8e1c3d10b22470c9dd534b9f7209847c45349834a0a0a9a1c4250c954d0635588090c563bea94bc3d1252d4cf617f8354a66b485c1cc53279bda042c7265325834609e2991cdcd04d63762990c61d0f614c7e90b92710565495e92b8f949ccb15f473253159c9637ac0828e1ca43b48747f6530d8c3a1cf2982c061013e005408052f580e6069a979c4f300214bae2cf8555094a1eba973c58f07a228ac0bb91c2a5c30c741cc4ea18b4203ec0e884c103123a8296dd09f1f2a098c83552cb807a0ab2958c067242d4a5e14382d322c60374348929713394aae16c82d30c4e4a7e03192c4a53706941955299850609ec031926a8efb0fa43be5297a25a4eea781c3e31e054a1e27790bea4f336942fa8d8ea4e703241564eb18afa3ac292ec0cf0b0248ba92bcf89049e3ee291cc2ff22ce45143bb9238a493494436a524587421dfa906c7370f611df6590877d1d7e056c7a38287076a160c0dd80c90172483437186f51d52081c19582af03f20c0433c85df12224914012520d82b60ed490652458c364dd291dc19f064148e617f914507b61de472752238b322372910c6f1243f058c198521d820a3e8290cc207038148362c193e103760aa43cc4f038d4e1a8478152078dde083c198520588ca128c7429344886710cc0125203851e3c2a8ffc46b0d3e199a5cfc1d3173d47f64048efb0c560b528fcc20d065547d610683308efb1df46d351e18f060cc28e8c15f06551df63be8ebe9d2f19243b648f19d2e23c2488c385071a24428e3cac9238744b40e351bd959248340e351b18a8e155c2514c6585de31928cec1a308a607a275dc1f91e0d1df61d883a11d762c840ad8ea9040e1df40e9832b173a0bfc68788e5878e23928c5d3bb234226728bdc18d06413aee6d48f47050e0ec43bd877507c643bc8bd81ab02b6455477f8ea91d76081c8a493e1019217fc3a186a10d09461623c90b6a2f7040c0f48f471e371aac78d517782b63bfa8b8c77905160e628b3c3b1042a1bbc1964ed78b223b5a472c8d911ca45464ee8e96856f062415b514d80c2027a3bec3b1040e1df277fc0cf1dfd451e0d283309eb70854377833081f703ec7ad477d86560cc43ea86c30cd21df2898c20704f54476361911589c247a274fce9f11a9)))) (q (q (ReplayFast.packedGroup 6 0x15a42b38bf4aa5715a45855529871a0bfc77d4eb187663ac2991c3d117894856272921490e70c0c4394e7b835a39ea946c2a927c134a6991826904da3ba2597c049084127ce0fb82ae93e3159c2b28d2887830f044f882f113e527c659789f08d1b180c3464ae38cd2014a4f0c4e92519277e4ef82e113c12b4e5718ad505d22b4a571c2ef05c62b8aa93c5670aca2a0a562cac50a6a2b32a92c5670aca0bc45f755238532003aa90c19326792f8614c82971fe9285e26584c91aae14c46ad4a15942e2f8450a551fa376106c3eb860506612cd659a934d167d54762fc85fd0659546e2fd8420a71715a42b28d3a948b28dc52282e114e52e662b38565161d2e3e5cc852b0a622e3a5cccb930a462e626d1c3b1271536366d1852b0a6236326d1cda30a46365a9abcf611f5e11e47d14f9b876a4fc43cc4f91a6ae3e4412a826b1f153e469ab8f9104a23e6a7a5c5cf1e9554661d98ebb065e0cb40f9906eaa2707cca8941c58b161f9c0e24051841a01426a0c41f0032177a68fcd1f0a6a3502060c0c1004948561809214a233180c88c528d86024a32436c86d0999545e94882d6aa231be41964b138ad2159c58949f393e60bac1e048738dca21ca642c0692a212a262b4856715112f6e00a8013020128e65ed8a3905e20b9c6424a3994ca0b9451c4bdb942a2ef41748bdaaa2b15a42b28b18a30b4614861551383ea09e2a88c59f100e4b8c1ef87b0aa1f180420d4ecf8c023b3a798c03f1e611cbe1ef872f299d310e23c8c42aa1b0e7c1d08ae0aa170194020809ea32f465c0e3550980824532947c77505fe4a3a0e5c1cb034d54060af9500942f132c2628a16aa03053c07d4b49aa022d22a35c2150bf21c4a699d46b1a8214c46995507829e057c16355058c060cc2033c06700d24cf2597c2ef165d2e362b485671719540e2b49244a9f3129c4a44d2f8ad2159c69753ff876606ac783d1551e0e0e628a5c84d0b512f0e9ff8a8f0a6a29da5adc2f117852d265a494f916b52cde2ea85cb0df52cc60338061034d27d64fa8b3705d20bc459849f593ea27ec17289f0966f2d6c1738b368beb17d41d0914aaa0354045a182e913e5540617082ef13e934e62c583c509250f061e08b369a3b347469c852f1a490f065a482ed13f50d161e08344a9f30b8c4fd4d1d8a6a14c468e4be189922f826bcc5690ace15946bc4a1b943614ac50f546b8a56148c69c4b8b970e14c45c55079865e1ad43f89078a317239c897828707b6462a36ec6dd28d5476e23280c709aa476aa4ac57b2929528e2aa859f294619dc90054a3a5e2528c1bd87ac8e33372c38c93b0a9db063c11d835aa9674ed41cc41fb964207ec8c494b3075a5382a75c15d037553861ec83f29c1f15f4707407d80fa2074912434da9c2177a09fc34d027d487690e900ea94b00f4930549f804200740804ecb9d961582a25c67f0dce1e4a09fc13f24f14dde106809104f149e635e830a868f0bf41e48346a37b17fc38142cb830a0b2a77fc6f126753aa61db8efe83f707eca1b8ea89daf05bc38380dd0d2236a62a894ee985315f41db80c91851363e1e78ed698c7167495d49cd87b646f2440cc0303fa318a41ec3af01b107ee6d494ed03f62c843be92791b1e540c4e68ce11b4a343c1ce94ab0e16213c473883d159222049bb8b9c939b0a1c9d88dcb0bfe0eec3b981ab29960f6c4e68399060e509a93cd4ed03f62c846c783b70efa33846d38da5073a52ac42888db24f221fc2b794eb1afd363e75f94ec83f736a4a76877d2a02527c59081fb2a0653b46e586db0dce0eec06c93b107d2040c6c7944b097a0a1c33c937b1afe3c7c3208235050202746b484dd29f107eea8094ed0efa527c0fd431980960ab20fdd4ed2a02540c590877d19c2343c1ce947305fa213c42888e71076236ca52877d19c2369c6f78d8f0afa0e7475f83b7050e07ec6bf856f0f021dfc33486c322a606cc89a41fb876e033c77f82ad028e07ec18c5501aa0653b459083db04620fa4a2592972a0122660f688990451527ea4f8ce0aa073d1ca76550183a62e72a7fc3a10f0153f62388d58a9f715f44a454f9898e0ff485b54f789d205141c88560a46318a491854f5850a0e8c1bc54f38ade21faa78c5cb0c065032a77d4671c8553b6a1b8d44a9d7057477f51c78d9e437252cc3db04620f442c88a59238e0d5a25ec3b90979214e17e83c128e6214c1a24d478412351aa74c3b90db61e52a73c691299553961dc8398a9c7180c34254e18046007c08054df87be167ca69869f0f61537633c867f1d49536e39192baa9b31c943d854d78f6e53561d583f2a9a7167c2ef8ea50d4a1ec2a68c7372575351e06682ac9a230f643dd83f299df1afc274830a99c70d7ca394cc387721a0c92087fc8da71c2c369436386c633246718cc286c70d8c6718d1086c7351c1b18ceea99f0c1c1ab54cd84620f6c94b417b8a8a05eaa65c23107b6458aa64d4c5022a045c7b254c7a02e042c7da54c59ff204447da54c386161af43b454c18eee0c241cc54bf8042005c0694181a25e239c8c5417d873a52aa005c181001605f2a5ec6e90ff94ade0c592b6a97708240488282a9731b1496454b783e607d413d54b58e561daaa59cf471a8903662bd80d8a9631f041f954af807a034aa56c5cb0d5952ae1e394a986d60fb2a53c84f11ce) (q (ReplayFast.packedGroup 6 0xcc43b085fb0c8a17dc440815f217e435c21c844121923fac7d0930f09aa35d2440c5fd24421e463af85fb0f222204286815d15d922063228791179a467c66587610c8617ec66c8c05250e33644408cce980b190c3c88ccf0c8a2f348cf8ccb212a22061b28cc50e56149466f47918ec21d7c32185fd0bee17ec322919f0f2230144408be71a460da46d391c71ab923c647893a89b4f14340ae8b0691031d843af86430bfa17dc2fd8645233e22046d394371f163e7c83a90bd06261104aa88f86a17b41cc21c844103fa430c7ce8c3b06a2070283ac7610bfa17ec3218645233e3e7c85e8439088241d47f58d2ca17b1d848cf8361062633c439590d29f3f42fc189907c9f1714347c5836119e21cac7cf81a52b013e7e2868441034a4b6a7c5d5971f1642f469684410af24fec7cf8351094550de6d387610ebe0da486e87610ebe17dc32185fd0bf619146d383692b2e42fc86b907729fa11047f581fd2afe3e8483a83510382313a869c5fb0bfa41f422091011f11369e32285fb0ebe14340ae8aca91031d843af86430bfa17dc2fd8645233e1e44602888117ba2fe43678da717ae0d7c84a4da78e5614945ff488191021d848cf8da71a6e14bc4678d449b4f1d843af85f70bf6467c32185fd0c8a1e446028da711020da421c844120ea42563b0875f21b941d67d090c920ee0c5c032902f007e135404f4da79b4e34dc1b490be91031d843af86430bfa17dc2fd8645233e1e4460288811a6e2fe46ba8369217e17dc32287610872110486b8feb88f23e8486483511fd93e2e86990bd0872110423c90c51f3e0d447f548818d9e42544404da78d9e42f4292836906c234fc3958cf091031b3c5ee8bf307fa42f4292835f17fe1cac5eb4791a7621fb4a4a944b0f2215d44408d451adb348c2978d3691032c1c565888106d23e2c67048819b4e35b44408f8b8a5e33626d3d07520da13bc1758c54910322046704d6d83fa22042978c54980b467c32285fb0bfa190c3af8d4f180a35b4abc8da71b2648846738f8b1a321cac6cf8529286d3e2e60283691ada0cdcabd8f81233609247c5557b8882466c836824d212d369e6b6852f0a4a369c6cf872b1a320d94abd807503ca2a8aabdcf9709de3e7aabcc75f0c8617ec322919f1a9e35b460295511b2614bca1bcda703ca0bc4551519fa86e1d7c2fb8761233e17f40f1957915464d9c1768c68a3ef162c2d491f7159150dea1b95870a5e566284ad09521ba43d4292824b07fa35f4abd90b4a86f1d843af86430bfa17ec8cf95872b1a50dc8a386cf199d50de3b0875f0c8617f42fd919f2b0e56348a38ccf03ce50dc2918d6321ba1cac1b08cf8ab1b56042778fc3212a098c86e5587a33e19142fd85fd0c861d7c3b0958d03c6561aa7ec4c327f610e4a7e5581ab023eaaac3d58703be2c1c0f3943703be566c03a89ecab374b6c7c4872b09c2141c2bc84dd2b1e466c7c7824b1f314b6e96d8f8904963e8296dc8dd25b5561e6ae870703ce50dc2948d8b0e561c8cac3559983ce50daacbc5570a92141aacacc550ce235d2ac6c1df2b1a2c52ac9c5710a0e56462a785b4ab1f563c53d84c5150d563e26584c91ab1561e6ae8a8d099615a46ca95871a0956362fd875f2aa3069428649e7aaa2279a84ed09d1f0e3e741258f92a13b4274131825720d14276839824d2139562e18b81a5205d56260d28fc2ab0f0f2cac2c589111d560e2bc8506ab0341f413190beaaff003c8838313219155f646e957b8e56466a8cfc6450bf6190c3af87612afa467c467957aa6cf0eac9b3557b8ebe190c2fd86452afa467c5f38c030a5e14a45fc957b17fd467e0f3957f17e615bc5f38bf9180613142948bff03ae1c8c2709563167a467c603557f97ce14bc601519f8a0e15148cf45bba4a216eaabec6450ebe17dc3b09579180955ee2bc9368aaf30ebc3c955778aee06ea9fec5712269494e9fe86850ef2494aabac2ff267524461818910aae71baca9c54a38f66528a41ec7c1107955c61f187aaaadf19dc99c556d8cfa1bcc3cc556b87a24e0aa54c39d295146461f09190a79b15f49e64e2784aa389aa25c3b9289530261d98c08826f00dc09b543b81ee50ea901c6a3240550e61c980530cd20e0415953bf805a003a6e1c5831b851d0ea1c874297ab05bc5ea49758ad225d2037c06f277d31d61e58c74aad3098412490a6a98306bca604b4d87862d32ab3c32d265e0caaab2c3a70efd26962b385651349558e2c4858b168155861bd8358aabf1d143b4555d84260caaaadc51b100927860a789e0aab304f40d34b2f8bf62cba886c0e12219555ea8986509ec3042c083810f1ec155562a9855d09813d7e08b81151ebd554e0378434aaa3006c00980d0a33f36ec8cf5197a32e16a2aa7c62d0bbd32c66558523196134ee69d85231a85553661692e71871552e0e4810f0b514d560fc9354aa93142c28486f92a8f012420f55459c8610d2767c4971d9d4d561c6830326a92ff65f6852f17f9550e9a68cfeaa83172c21a553d8aae15242855539876a1e628a5d5392a7a16248a588ee911f223c2d4553f85c63102a9ed5392a7716249d45539948a306617482ef18314ade1ee92b6aa6f0e141bd832caa6b008400b80d4aa67092412f8f8e93e707cc4f955318b061e62480c8fd05be2402a97c3c7118d54b68dd850c97eb) (ReplayFast.packedGroup 6 0x411475b800f1f120cec25884ad22024024257872b0a320af425382d718f615841178571012e53ba002c247086e130c0dc827704ea44043d38513044610e487a907d1f3e4134420833b00be01fc00290d4844710e4852408d890a00ac3af8761011a116411184bb086e1e9c28e45bd84ee09cc7ca451d8a3a09d476d82d08a3b111c7ca92c3055512ee1238437220e42a413a880d1f6a4efc00787a705561a6c3f180491046015ca64935e8447116404684850ebe1d843fa867504463ca475b844704ee37aa111c7610ebe023422c87f50cea10dc3d387e3090a091c01587910c3a1d1c1118447001e07cc9a291bb09da1fa418a903709f6147421a806b0b7a12ec80b9103021637c430b800308b5088e22c82d10ec21d7c04687f50cea10dc3d387e300be1214123802b0f2218743a38fb51f1207cc0279345237613b43f4830d062a088c7bc829309f6218c28ec71d0a3a1b442ef486385a210d403585bd09763dbc7e0810f06651fa619d837110821fa442b88628feb441c7ab844705a23f0a33ac02b0ec2023422c84370f4e1f8c19d8485048e1e443a383130be619d421084ed06e21fa6421884124b6215c7c547e3a0a63a4422382d11efd1b4623386b28ceb009c86a4459811a10dc01587910ebe18743b083830eee1de47ac8f2b0bbe111c0f981f5282637b475c8edd22021e9c189872b1d2602ce19d897e811b10dc3c8861d0ec24cfc2588459011a0e2c1c18777072a1de472684af0bbe35047aa81f303ea122415a8eb91dba0b747a4829d058a2552046c459096210dc3d3933f00561d840598e911c96121c1558edb0cea02346f54675805237c2243c04d08ff010c0d340b3886e11fc15580b288ff0b4421b87a72585116625884370f4e4cfc3af87611c3e400470e8fd51f920b4402d8f6508b23f8c40682ab1fba01340858e3b1f9d116699f8761005610dc3d38fd51c3a1d7c8008e1f090a091c3a38225067602cc013804f21aa3f72059c4ad0f4e1e443af861d0ec2108420f8459090e11fc359913523ae007c25780b2890b10dc22fc7910c3a193a227c311062640fa226c4f3179508ae16182510c2e08ac42492cc837306e47d584391f6906e6223844121d102ce2bc88bd226a153c2ac84e31d964ce41c6838706aa1ebc3a240799ff2041c80b402b8f22187403c84370c9e01e421b81b90ebe1d8486e8791048e1134026804f0092010c81790771f4204dc41192a90f4e02cc0159048889b091c21b8ef9089a3e8422390c926a212c43d382ab1fda02cc8079049213e00a402a8894889b3bdc77c82d080f31d8477c81b91dee01e41688fa080f31d8422f807303723bdc77c87910c3a113c9618421268e01e4059933f21920434807806b045e10d2059c0731fda4874089867480f31d8477c81b900e6117c82492c30556427c9a3846f00ae1e4424290c926a211342588fed21ae403c01480a300f21fac3fa829b016512163b0861d0f2206e422f844f00e64b0c9a384c325ea11bc2108ef71df21b4424b848521ae1acc28e843500d612ec80790d90c2e1964162886d0d311b460dc8791089e1d84039845f20924b0c210861d268e4bd427d857900ae3bdc77c8fed245e00a422480790a3a1fa421a92ed00d612ec807932b21b1117e0dc844f0f4d06e63b0845f1f4206e40858117201e19d625890c883731d8485f875f21ba117c7d0817910ca1fcc01781b90b8e427c03c805720921e9c32492908b8f0164129807a88bf06e43af876121ba42fc2f88da708be43242e38fed08e6100442f886b022a4cb22e3c76103721d7c86e90bf0be2369c3c88747007a171c86b867520ee00ec963885b10c2219442b88c10fc6371c123864904ea37dc84f82930da24364967805f0f4e359a368c85722ca1dec36884bf0b8637d48074dc7a1ba19d483b803b258e21943f18861230617c46e382030492427c94881a5209246dc8174dc7a1ba19d4ac590768ceb09dc28745c78ec2117c86481b90ebe437485f85f11b4e1d1c238840110be218445488c11b8e19d42e386d5061a3fac83b8277290d3fae3b0875f1b4e42fc0dc8dc70c3a37dc1238249213e4a7c39591009b8f0a4c14c8dc720ed117e3c8861d08be3fac327507588f200d4a1992e89fd706e43b0875f1b4e42fc123827720ee37dc1498299052e435c7f6849102521a2c6e580d683731d7c3b090dd217e17c46d38ef71df21e4430e8437088210e47d090c909621e9c880900f209212bc28c851d00b6129c86c85610c9e091c13b827520ee427c01d92cf105245f48d98409261606d409b846f1fda0a4c81781290372035a7cfd0bf21ea41f48268f9f2149359e82f90491ace41127cfc33b06260dc27c5c6d50b864c0a6b3c03b0d35357614c81b48b7700ec27783130b761a6a67ed2510405301618b902c9103220439587251acd220667b872319f91e462fe86430ebe1e4444093e1160d22063b0875f0bfa17ec32286430f22220460291472b023e2c5ff85251ab93e2e3958bd70f4e466c826833b21493016602875f0bfa1e441988761088213bcac44c058f2219142fe8c051abb48845fc4c058bfa467c3c888811aba0d9460292211a0930163b088810e5609748694881980a22026aed2211a6d22063b0875f0bf6190c4408da71ab930163b0875f0bf630146d3d28721b930163c8875f0bfa))) (q (ReplayFast.packedGroup 6 0x14fe2db8477805e11c4914885f10d6045c266437398f209cc11587790eee07cc6ec862d0fea177c2f086030c0e082c1088ddd048e37346f287570c7a22848d591cf113a45f46e883f500e218b43f184ef258e37542008007006a11bc23b8db7095e37843078dd5048e1dd4348865925921ac467b9199066e0dcc1f4853f0256452a67bc39507160b649e4926e97571de43b9942b0d0a0aa42378db7006a2eaa64ac7770eea18ac39d42f7822e0bda63fc7770eea4fd263ec4451ba931ee3aa8f0c905f12bc784445b8c6e47bc2e342c980b212bc2588f331c7a185c967810b105e116c95482c886670a4c3fa860900b218947998c7b1c1a4d4478c8117066531ee3fa86251e660a4c02c8111066531e6115828112eb07cc4ba4c778eea1f144bfc1e70f8d25d62fe89558ef21ddca4b48cb8ef215741cb85530a9648c478848c18c3e0a0245fc479245122662588e3c90b718943fa885a90c712bc6f046d588864aca2f8c7111dea3b6419d8e8e84571de42ae8777072e154c1c5854b0eea0e440f982710be21b540d1835510c618a491887f50e7a180c3a3886d095e12c41158e311d7a3b8444ac05d1c6d08ae21f84451cfa3b047828f091dfa017c32c84b1045638d2431c27103461b542f884370082091c2a9855903e6019429092c110c62076222881c90db10fc2228efc90c710dc03285530ab2148421a85cb0c1a0e542ae8391096206940a28025235e4a5421f8f111cfa3b047708e5b0a2e22fa42dc4af1df916fe1ca838b05aa0e441ab8f111d823b842df8f0890831d3c3ad8ef4905b319c65a82e11a9920761ca838b05aa0e441ab8f271d8a3b9479085bf867a16fa36ac27704e23b242f8824703461b547648ee91d0610dc40e84bf1e66185c0d28e63117e144c28b92a71e6d20767648ee91d060cec1c8838b06aa10dc1ca82d3103a3cccaaa81a51cc620b430b88bf0a264a9a416c5530ab23cec2d98c7f0a4214a463e481d8ef21ddc2a581f30c4a12bc3fa85df1e323c0430192931e5e11c463c46d5857e20722f8c27704e217c412386d510ae3ba4764882d03463a0a416c05f06764b3c113881d905a3cca2f8c6d510ae09c412385f1113a45f40d1881d0c26378c420805f26064b3c71884bf1ddd210673c8e2510823a3c3bc855d072e154c2a581f30c5248c43fa86030c0e39f47438e8d0fc612c47404841867a08a415f84bf1d1520760d182711cee3af41c8838b06aa091c36a85f1114246ac95f85530ab220743148ed90a42145c19f809d19ed207642087790eee07cc3fa85df1d82181c76a8757103a3b6419f86b125a520763bb87750e8a144c40e48418ef21ddc3ba81f30c1a18443fa85df1db23b0430387450e7a3b542898747103b13bc29d46d59136216c13882470be21b523fac7790eee07cc30485de8fc717ac277847108011b5613b82711d921de41ca855d072e154c1c5854b0ab207cc36a8f010fc63cdc91885e10c06181c10585071e5e3cd427792c7080200d423784711c1a3c64952845505a638f415e8c948fc709dc13886d51e020fd47648ee9048e1de43bb838b072207cc3838619067a0d5c3f185df0bc2180c3038f2f1e6a1d3435887f51e662074416c2bd097e38f240ecec9067a18640328247045220b443e87170a26027496047f5857e196444c47e39d920cf41ca838b0c4a0b5479982bf013a31da36acec91dd21de41ca855d0eee0e5c2a9838b0a960e440f9860908a248c42ef8f3706ae189419e82d51e660afc63b45f18ef215741cb85530a9607cc31c8609246217c433ac75b0c7918e631c8ebd1c063b8231cc7790aba1ddc1cb85530a9607cc33a92310bbe183431286391e123c443a891ec8c73179c92a86390ea23d42368cf3f24aa3c1233ac6030c0e195c3098f851da9195e46592131e8517c677a874f0c7916f677680951dc916ee14c922481cf017412a82bd01cd16e6031804104e2027a28ec60527f912ee5518671150d123627785f10da912165188a1d05d629b2073c61301cd117ea7c88dc88b31dd478142238b1625d2102c45f0ca506e61da8575275d02361b3947280ff11948e2407d806e17cc10240058532097c03e400380561d7c3b08747086e1214123808d000a000c03f827704ea42a485290b520d617c4277803b0d36440441088230a2646ac8dc853908121694237812d09b901fe24295130ec21d7c0158437011a000c0dc807f048e1e4430e8747095a11047ca85bd1bda3f0c6f588dd00e23e2427784a70a261c74395851924d600ec2dd869b0bbe1584901828f23461dec410848d06f61a2c8d582ad0a7216942dc407f848e43d48528fab101a12c483e9013005a101440e869a80071d1c3b0875f00561214046807f000a43a412384370962404c02e82bd04463eac08587a7209a0cec6f8822700064a8a111d0f504ee41f418982470f4e4134257921b0c2e43ca03fc4370f4e1d840158485011a11043c8822300fe07cc13b81b91efe12c4257805f06763dbc1128fc105ae0af464087290cae08aa111c7470ec21d7c0158485011a00142208225220e417c7e184b10676440481084af0e560af416b8c8080ff1d1c3b0875f00561214046800509de17c4220824700fe00ec189869b0fd2206c410905310ae230425886d5200a170c6fa407f8e8e1d843af802b090a023400282251d72) (q (ReplayFast.packedGroup 6 0xe2c03d821d05923b2203dc97504a61844764401180f6004442d8f08802301ec0038011023e218a008c0730c5e001c17b87790eee07cc69480110c1a177c303837322fa0d4c094863c86e718bc0398d2905ee227431e83538eaa1d6c77940118c5e01cc69480110bc60bdc8b5862f00e634a400885e305ee18dc094c8a325520bdc017817910b204a4717840510de08440f9860726ba0d4a094c2111dc23bcc42c935d1cad048e8be8755113a303a08fc2110b7d01ee00380110cd2084403d804100ca1154a85812302520dccaa0821e80f7001c30780110bc60bdc1088395071601ec6e8826d0c6e226c42b811f043a3b0208fc2bf06e901ee003801105ee178c83a862f042234a492a889b238201ec08f82b9057e202c6fe411f8c1e376c008407b85ee18bc694925511364704003860f00221964108807b0d320ae415f880b1b9101ee10882f7000e004492a802f0d22228c954807b143a042c44d91c10c1e196408f43539142395208fc39507161a6425891a3057e0d4a03dc3950716040c08f85c700f60b6402a8353901638b201ac7850b8d004617b82110ef21ddc0f9897506a63c04797850f0c06383445085df006a3b2430686251e660afc3358dd90082019422a950b00220882335c253022201649984353895e08441ca838b06a60874108825504da37242dfc455025a542a1a9c35305ee08441ca838b03e63c1478486031142232c76082d50bca0afc45d8bbd00b211546e8435385ee07cc1a986d10c06228431c43539136215c0f983531e7e180c4508ed11bc612c47224353913a45f42f382f70422183c5f3845506a6180c3f58bab08de00bc91443538422377442c83530b7d184610882b1872a0e2c10ed1a31015001e3bc87730a7e369c10e82931dfa25d478c85e707ea0bdc10887790aba0e5c2a9854b03e60ac479287551dca001c79086590c1e303c44e889b114e19cc135894f11261ac43628f27179a08549184007843a07cc3bb87790c4a177c10a89751e323b9413582b11e4a1d5477e82f7042218f444e88a322fa4aa401c8e5f000e184c3088ec51e4e4a4474086d5034a3752003cf251dfa45f478c85e707ea152c3b985590a0e4b1c277800708022fec5e5866b29710ac64ba8f191dfa08443bc855d0eee0e5c2a9854b03e6181c9ae88a12462177c72f860d1e4e3b1477282590ea20ac210ecefd12ea3c642f3853f05ee08441c1839103e62fbc704868d1e3a22fc8be889d0f0e3c94303935d043a2284a2b8ec512ba37523c3c6c30f0d1a363bc87730d192fbe4ba8f190422011c10f86070a1e3c7429f87879bc23c9477e854b0ee6156428384ef17de2ecc3388bfa8b87179c01c878722fa170c9684de184d63b926e3ce3d04aa38b26d3d4e31e39359e1088f430a1e385a45fc035117d1fae3bc877329c519d603d86750fd533de108847108e631e6733850f1be51f8630387e097b306947314bbb97d62f8c3678bc891333b24383838b07223ba41ab8257067a2f5a40ec4f11cd91f8610887770ee64d749f186fa8b7f399c9ae8f4282530e541c181288a7f08442ae854b093a143c24d412982520aca17bc43705ee1f8429f821100820194a8583950aba0e2c0f9881d06a212bc09182d9235e202c012889913c24a9c26a91bb0b7d226610883950706086c11086030565207617b87f910da0bdc3fc87790aba0e5c2a9854b03e618243fa88a12462189440e47f9842225d41ca838b03e63c0430487f5114218947648f3305aa0afc5df82511dd11f8617b897508963c04199c97503e618244508ec90422373c12983328bcb1d4477045b7867a2f6229fc2f71ba210dc4ba8dd9088a37541088dcf0c120e541c187e1252a0aca115cde11b920e541c582d504aa08aa17bc43f05ed0dce10883950aba0e0c0f98351235e0acc01289e104350bde4ba843704220e541c1838b08823764a8582f70c063cbc09884af024604a47998e3d1c1a468c159829b0586304a17bc21112ea11046ec843700ca0104a8581f3114208847648011026310e478c401183da0c341fa83950aba048c0948e3d1c1a46bc02e80251e6204c473184f1002108ae15f8bba842308ac63c8273042218b43fa82f7087e11046ec42f79ba2112c78042118b6e14fc17b837318f209cc12381f31142180c303820b04221fe42f246d580ae1b523fcc7f91e32042c44c47f9820615742a5811102161fe424d8e0924de38e23fcc86f0ff212c4718486f8962391a3fcc7570c7a227433ad17d02f117961238c7904e60dcc0f988a10c0e16dc2f2802f1e6a385496345e5805e17947798755246e4b1a2f2c0812552228c33a45b78a7e0bdc1b98c7904e6091c0f98efd1dc23c0445086071e1a1d5c31e88a32552020408584b11c6914fe63c81f30b6d0bde63c81f305ee181c45042f786e631e413981f30a7e0bdc31687f51142178412381170bca1334040847125521fe478045e58bca21ba32bc02f253916de30488a085ef16dc29f8373048e33dc3018eed05ee195a67bcc7903e622863bc87772a9d16de63c82730ef21ddc0f98f2f0c5a228229fc37318f209cc3bc877703e618343fa853f0b6e228479745b7848e31e413983730c1a1fd40f9853f0ef21ddc08b85b71143180c2ef45b79dda16dc7a1453f848e14fc42fcee11e023c3408b85b78eae18f445192a9141d) (ReplayFast.packedGroup 6 0x218e37593e090bf1f3444145978b2e1ea242dc0c3055921661d5946c904f162429f481d8f6e209a401c7c10fd91fe692b824d04ce42b23faccdb04ba0984124909a8fe7001c74e84ef1d651fae00395228e9f0e543a747e3aa66003a3f0d06104a63e023c3c2991fb90f2e1e588c68e931e1c3a491130e9a43423a4c7490eae437a3c3d0dd22461d44888478587b253523a7c007055d1b569f393e48da30ed49d6468d87b21a32362c007072a0e0c157468d875e4d6233ac869111519ce1f282da82530984094466ba25e39ca32bd32506a918e6003931a8c6f0f7472e463382ba3aa2318c2ff0bdd18968a094168bcb0f1c2f246118b0604ac306c3bb037518261d493948bdf1bac1da832e8bdb0bfc1ef94048bcb0e74a5394aa8b8f1f340fd45c387a60d522dfc207066116ee1d494e08b57236c6f7453f899216a227fc6f11cc113363e083af07e5088613b8220891b1c0c3b6447787aa48d222dc3d522c511562f785ba889b1d7406d412d825a027a200c19f0a190dd62c583c9232d0dce17f83b1273d0cce1d58d1085f3078c3e541f183de07c41bc42f7807a3b9a002c5ef00090b2632d865f05b108ae2e585d30d11087e2f9803b19fa123210ec6f72ae908062398200843714249c4850a84231d5c86a412984ba4302090c4890bfe106c27f84f90f06494c342868b0b56197c2cf8175075636d208fc65b295a1a12073cda5180618c46b4407b8c524af201ccef90eb63cea008c04f0c124722003c0070fea18a40088039000e18240f988a100e5004601c884100f6084400388130c5e476400882f708a22fa203dc011000e1824919407384aa09ac75e4039800e0fec3fc4011800e1fd430482110ef215741cb85530716152c1c881f3002237344ba88a1246218946ec8dc906ae37a419e822a806b13246c04011800e0ccc03980070fea18bc21382f7042234a45f3400783e600d445085e1007225d4008800705ee01ec23b8f0080f700e4008800705ee01ec32b88650fe609b480d407b800e07cc01a88a10c0e25d400882f704da217a01ac03912ea004400382f7006a178c03d8ec101ce016471a88cd097e3c2203dc00700720bdc0088975006a195c8be889d04da18e201acf011d9200bc2f68471022e00d4914403992ea004400382f7043a3c14797802f0bce00e4766825b0c26045c22d4039843a07cc3bb877900f63cfc31285df0c0e3d0c0088f05005e001c17b8211029200e4720811700aa19d203dc21d0022001c108839507161a4403d8ecd101600e416c811701e2287203dc21d1e0a25d479785e700220bdc45c403992ea004400384c30a7e09b43f58f2e802325d400384c30a7e004403d80390fd6377201cc007098614fc17b82110ef21ddc1c8855903e6010403280390252048410e8f3f0c4a177c3038f43023e384410f8e41021e389c766880b05720b2410d8293100609ac77642c985ee0c342e181a51ccd047e01c8129043a07cc3bb87791e7e18942ef86071e8613bc08f8007098614fc2398d74843b001c261853f0fd504a63bc877703e63c147848603024718942ef4039800e130c29f82f7042207cc01c8f050a1e180c3468e051142232c1498ec10bca095408a82bf100500e6307800705ee08442f381210c6622748be902910b200e46b3935d18f100e617b860f000e179c0908633113a45f401c84ef0802069467b4121800e130c29f87470fc21d543f58f42823f08442a5855927c64d74283407b8022001c261853f05ee08443bc83950eee0e2c0f98f2f1e02376428786031c1a22842ef84731d92189408a8f3305aa0afc64980991475004600382f70ef21ddc0f98011024601ec7808f330c4a177c3038f350fc621848c181a3034a3a0c7318ee9062a46da03dc07b1e1207cc3bb87790c4a177c3038f0d05ee08442a585590a0e047c7608ee104b222b473e81a11dc20e0c1c88e5b0fe20c54226411f83e61ddc3bc86250bbe181c63d80070422202c0a482b91c6a043c02082f704220e0c1c88ee104d6200c1498121043501ee0f9811f1142181c0038471098614fc17b82110a961564283807b1e9a052472382f9021e385c09381a5103a2a0a03dc1f3023e228430385590a96141c0038471098614fc03d411f800e11c4261853f05ee08443bc87770a9615640f981290c4a177c303821d023e3b5210ec2550c2611c42f18637113a227c8be886b097e1f8c266810f1c8d04a6768825517e5048e09180068023001c00881239ba211c4261853f042234a45f94011800e130c29f82f704220e442ac81f30082019400885e3043a11c483a82c9043e04a430381231c2d0b265f98691072a0e2c16c880b19420b0c6e3421d8bc60194348839507160e442ac821d043e0b6471a880b01ce3b0210fc11b014a4984012814d0346051210ec669072a0e0c1598e0508ea0a6c627412382461f8a094c0410422087c14985e3000e0bdc0f98129119638142f28475181e4eac97b41298082084410f82930aa607cc2a587790aba0e5c918860f0bc6001c17b847125ee22ac45391b9113a40a493b874f1c3500460038f0108e23c0400384c30a7e152c2ac80110c0e3cd408fc50700f713bc6ba401185ee001c261853f1ab21a44108838b03e6228472c8ec922c60afc6504007800e004403d8975023e376203dc9750022001c17b8211072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19404f81e505f104b61c58391000a04940d18355000e18bc13d80730ef20e541c18773025a097410f886d06a20ab4a1f80ad176909763ae8c7e843f1dd45f6838b07220d545e885530ab214842f88be4825b0e2c1c8812503460d54003862f04f601cc1c1854b0ee615641968507025a2f445dd8ef31daa0cec746412d800e0494317827b00e621b4032821f007e04b210fc00707220e0c19687eb179908463bb854b0ee6156437e868f0c0a14220a5c445042104c66f480071b8a37341c583911b920d5c1258a2c824b04c40a5812484233b941898f2483433b841898f0c824b1dcc3bb8005043e15740038779072a0e0c2f481a1108a17ec2fb82af0ab2152c28380070ee6097409285b704223acc74e8441177516de2ac854b0a0e1dcc77985b71775084610882991e0a3d0c220913e84232ebc5d6831308823c32092c25d000e37346e28211024a379212ec007105a373412e8dc4908b1ddc3bc81a112aa175c327482d800e097c1348e988343544c0d045e98ee631dc00245b79dc211046e6421f800e1de43bb838307220cb4a8e8763043e177c31082790ca5087e2eb9556829704c4002855307160e442ac81a3034a087c01e812723d60d540a58521220115763b1946e843f001c1c88383065600143bc83950aba152c3b987750ab20ab42f480ad043e16dc22e8509105a17e43f58c1d18420ff478684f31cb51fae00387eb1d323acc18a8e50905b1dcc3bb800707220e0c19585590a9614243818c550fe630943f5c8df06260c5c72b45e98bee1a1a2dbc54b0ab2154c2ae916f072a0e0c00382ad000a1dcc3ba80ad15b2087e25184a10bf6010c21085b3269e142a0d0c6412485052e3b081a082630014003838307223ba42f48131296e09ec03185b70fd60cac0038ea71cc600dc12e839507060e442ac81a3012e024474181450266009410f8e0d055a0a5c6ff8c1d144e208408a91831e32052c2d9852f1845087e0508e63000e3a9c0f580a51c7a016c9898f0102f21a5c10f8f2f09160a6478c810f144d1fae0d285e88b6f17a40038ea70fd63ba2098c5e9000e3a9c774825d026216dc3f58bc88b6f16dc2f441318bd2001c7538ee90b6e04c43f5c31117b116de003838307224a6a098c0071d4e3ba412e877707161dd41c885b71e0204c43f587a70c520d5439e875d1e02152c2ac8f350a0e13bc5e547eb9d923ba41c583911e6e0d5c5164131856204c22dbc0071d4e05e45d68299052e16da2f4c007050637647538ee904ba17a478c844717cd17a600382831bb20e2c1c887eb056217a41ab47eb800e0a0c6ec919b0bd23b2479b80070506376411288988bd33b240038ea7005a3ba4131877707161dd41c887a70c523a0c1aa833b0e7a1d1c3ae90d51e6916de70686971e5d113e2258c7c843f152c2ac91868423001c6e282991bb906de3f58f1c815b001c0db80ad1d5506de14c82971c2105e6003839507060ab434b874e815b0a6c6fc40958c0a228202bc12b01ad00160038eb91df202546f68263000a00e40bc8f3b0bd206dc63f87a71d26112c02b80ad1dba0a0cabe41b782f23d743b58179000a025400381b70506466a0dbc0391df2001c75c8ded04c63b7413f85b682f3001401c8ef9000e3ae404a8ded04c60e0c1c881791eba06dc7ac832d0ece0c4c3588983116a087c76e8f150bf622820dbc5f912aa05e47ae80951bda3be40028039000e3ae40fa8edd067a22d44c28311088239c49978f1482f3001477c80071d721de43bb8383072218740d087910ebe000c2ef8f59065a0c4c4c040399df21d1c01c81a10ea63d72002c0951bda05e479d81b703ea22840038eb91df200b4131833704223d643028f15088617fc7a488dd03263a4c02b800482f306dc0fa88a11df2001c75c80951bda098c01685f90bf63d6478a869b104646e40bc41b787160e441ab87a706a90256032809483431ddc3ba930c812b0e0c1c583f31df2001c1ca81b71dba21144558f5d0ea6068479d876b088a10fc7958f1523460254157882c83433be47ae87530ab223742a9852103ea22840038eb904ba0e0c1c882750bf254740d08767089e2f3a455c1b71dba211445582750006194a455c1b71dba21140fa838307160fcc0038779072a3cec01c8445087e3cac78a91a3012a01ec157876d105921160fa88a111ba18b40038eb91df209741c1838b07e61de41ca85530ab2211429088ad007222e43b692bd0bfe22ac157812712b122e63bb877517d21cf46928231012e32641748a7c915b001c75c8ef904ba0e0c3b9839104ea1e442fc951d17d62fa47ac86c9179121160fa88a10bc2001c75c8ef904ba1e9c7ae8753108a09d42fc876717d1211677c8f5d000e3ae412e8f3b283a22748d98845033e39c20dbc1a31d26017c77c833b07160e4411283550ef21ddc4568c7f0c5206dc0018791130a177a0dbc225000e3ae477c825d0ef23cec13d876d036e253495e8f14915b3a4c11280071d723be412e85530ab23d74290851723aa09ec5ea48ab9e2a3d240038eb9072a15741c1854b1c3e0ad4251829d1885229e15982af014a4692033c3db050e0bfc8a290ef036250e436c802500ce523244fc3d92869224e1c6837f0655222e3c8864e818302dc060486f8c0650c2435c5c5006521a635a94ce8e5f1cbc75644d989b21182432c15b273d) (ReplayFast.packedGroup 6 0x72404384af1ec116de5b9863b1a02053475444a58b0605340dd4355850e0ab4104943b01fe0f8416c853729820d52062c4a503c2343c0ef8cf10ad2159c68c8d01018a16dc52f44a583be33c42528c3105de18f60ee8a5e894b077c67881d316e60f140d981e11a1e030c7548a5f1a020ba42648c811a720d4c06e8d1b094a1a44463463b83c2343c2b384c91902162c0ef8cf1078a16a469c888701ba4e944738d1b0f3e1a4425246238bf24602307c6ab24cd065627481950a4117c6399872d0bbd17a62c5910c82cf0eec2c1816727d916f623283bb0b061a0c3fe80cf1d0a27fc8ba45b785d20bbc6408c310abb1a0c73f454b8e461b6c15383568a6f0a1c29b453b850e463c29bc2d322a621bc156444f850e02e407b93b686a70a1c35583e30eea0b6407e80f70a6e1dd41f182870d560b6407e80f70a7603741db81ab2746297c8c88b73231233141a9854b1d52236c680844f1a1e1ed43dc8d1929e6345a2a5c3c5102221440e494170b160dac68787b91a2d14ee1ce8cc515e214de93993fe894b32049338cf1050e0b641f08b73021e16442b385a9110e239c5648707225e449c0b7810308de16946d485171a19113e2c583e90992159c2d2810308de16a469c888701ba0384177912f11ce3204618912702de4e9468d93bb1592113c34887071b523432227c4c90b1e159c2d48887225e33c41e281c711ce103628b8ac8880f19248ec43eb881633e21abc59b0f510d5601282c711ad0d4e3ba94b310110d4626b8800854f1a942524059805a093402c8dbf07d50a8615082a707310be630e86bd0bbd0ac634d86b110364afc38b42658b3e483a049c09301120092040c441010109862e982ff0baa172c727425d877253a4a25917f0cf2177a11fc623241645fa110c7251419087e14388c522c5080630d90828247196c09141798b2205e20dbc40d019612720bcc3d1225e239c4ce879f01ba1a44505415587221dcc1c1800706561c0a0a5c6b50eba1d0209cc59f08d61a7c26041318e824a3c39d412d80923b3c21186050f310496021806508a210d4919822f083d0486025931c812b01041104073808a4ca2017c04308390016092877900e607d4002802f108201ec1a9402f805e091c0028073024a18bc09080952afa1da204ac1f50129048600280070eee0e0c3b9839102421814997832b0df904860028121000e0e441c1832d19a21fac026807303ea04b4098806d226d04c6090800707220e0c1968cd10eea35cc017855307161564098852106b2359467d871106c23bd2098c1210aa604b4002800707220e0c1968cd10fd601343b98d710eea35cc017824700e607d42ac8c9500e2202c0128321170a36ec46c8def161205546af412d8242001c1c88383065a33443f5802f048e01cc1c5801b033e04b4a1d81b3161104b69718359047d00be002807303ea22843028121024a0d4c003839107060cb4317802f0ed233443f5855911ba154c0cf8520805f0494002807303ea22843028353000e0e441c1832d0242333c3d388dd03ea2284302802f0c7a228c954812d1d1a0c4c73c412d8fd604b40988313034a3792098c7eb034a3732096c02d0f1500be3f5800707220e0c19685130c5e1dcc759802f0a7621e4331402f89da4d245dd4005824201cc0fa8125000e228446e85e10a26001474c8e9d0eb6449472880071d3209ac74e81f5114218f444e889b22fa4704096802f034a3712096c0071d3a178420387f30bfe3aac94e800f095e12c47578e290c1e377a002c073024204940028ee104c204b40988ee104c21de43ba9365192e3bbc161860f0c7638c49838e00826309841ca838b23463b941008e01026212fc718810f024e29ea098ceef2aaa183c983412d8c5e001c1418be6800b01cc46e862d024207d4092862f000e1de42a9838b0ee61dd42ac875b04ca0014141919b10162fac5f68be927f21cac59c87691b7650a436e88d9179237bc5f14005824a09943ad807303ea22842f08121026204b401d80050272080a002c12504ca048403981f511421d6c098812d0fbe2374002830d02960694736414b80761d6c28985e10ee61dd40a5868f09da101c43091ab0a6e16943e2414b8eba15642a986ae825b001c1ca83831e1a17fc10f8299055e31243778c1d062204b2098c0070706152c1c885590d860c4c82c832d0a0e3334279812d834a396a090c073024a0014003839507060e2c1c8812d0d860cb412e812110da12c421f8e9d026238d418991a3058631ca090c005024a01cc22281f51142180409686c3000e0e441c1832d024205e40db800f0296309212ec12d0d860d4c3178007072a0e2c1c88e9905f2111421f862d11ba3b947708179095e12c415891a30b7a0a647778e31281a0b0c6258c14843f18142ff8f04826320bc436412d888a07d445081211e4a18144364121800e0e5446e862d0c5e0e2c15891a3281a0e2c3b98775072216cc62587c480e704943178005000e0e541cb8383072201cc096827f043e113c12e82f90262112c6e28de5087e3744302932f02424a541958dbd1bba36dc15a8311053a2eb217cc44b1b9909762258dc88263001c1c883830d860cb4317827f00e60e2c2258dc5062604c43d383551b820cec5e3421f824a18bc003812d04fe01cc5f3412d824a00140968043000e18bc13d87730eea)) (q (ReplayFast.packedGroup 6 0x15bca7f402383ee07cc495801f876e216a00cc01902061dcc11183b9003e455443087fa803f040c01183ef003e077c3f9402380460f8405640238032176c2eb85d10bba02b41ed8f1f0032040c0f4893f0446008c312865703ea088c01186570bb6175c2e885dd0ace269438a8e0f084a35020fac58b03ea16a4443912f11ce0eb44ea478781c234e232bc2230cae0f64a6b465784460ee400c81030ee607dc0fc87fb07320f8c056c99105d225e2011c3b903ee07cc34180cf056900660f0810300321fcc32b401982061f0c00c80230cae02b442280d28e2b261c4dc893525ce26a232bc1f703e6007c3ef80ac803f07dc0f983af055a007a312c4c91361183625f8eb48b874f0c2da43f18f720b6a1ebc3a11d361dfa1b5c56907420dac312887e875b2674a2493ba8737236c9e343618b2616d216fc5890f3d0a6e1d99576852f001411742238206007c05641fd8b061832068c01f105a02b64c8882f122d007e0fc81f3003e0dec056832b01a2007c1ea81e303fa1c5448041fd9296251c17188f881a30694a8940ad803e0f5c05681df123d02b600f83d507b202b44b6897d05be254c41682e3123902b60f180d1003e0f4c0ef81fd015a256c171890683fb255c1718902815b078c3b881a9003e0efc17e81fd1022363c05688fc83fb007c1df94f51245034600f83d503be2492059c2c3057e402a056c2fd03521dc4a7a88111b1e078c479401f803e259c0f181df0ba21dcc2ed80190046034434380ac803f07dc0fc801f075e07f200fc967044602cc0fb801f03f20e640d58297006502ce1f883ad044602cc14b81f305361e1a14bc0190046049c06842238166088ca898297128e078c38a88fc852f544c1d680190046254414d829703c6034214bc1f503e60a643f082511fad088e0fb81f903fb0e640f1886c8167014c8aa80b30752088c1f882970736078c0f988fd034607f42e1890706c241da1cdc22303e607d42ed85d10d0e427214bc1e31205088e14b8e1904450a5e0fa81f304f2088e0f188f88167014c8aa80b32a261c544a840b3875a02cc38a8920816721bc1d683a9073607cc0598115001e0a5c0f381d7044502ce00c8023020603440fa81f903e6027432b81e7034606940598b2109962662059c1f503e6003c7ef8fe71fa202cc7e5486f875a0064011810301a20ea41cd81f503f207cc261886f0346069432b81e703ae21e47ed8fe11fd23f4c0598fcc90f307d40f98223052e41a483990430676249a111c96b12ca088c498486f8bb6174434340b3862202ca436c019003e008c0d580d1006521860fb81f9075627cc5718398908b1a0c1dc89f29083107c284482f85de259a416c0972a25170e0fa81f90b852056002807e900319243b447f38032008c06884bd28d11f7e1dc82ac8fab064c1b6478b8f7e15d4400474f8b36536a3a0c7cd22fd1cee39b88088e2b0bb44b3434786be0d1a2e9c73306ad12ee1ed828705b206ac1db8399060a0c1c29b80b90192009218ec091041209e2109c6f725f5076e11891d282cb3d847af8f6902223f1a0a9c4bb146101ce039943907aa0a1c1d4838f02a6076c195407380e60f5414383a922aa450c109873b07aa0ea41f9815304260aa41988783050e22dc2ff8073228605942d2937f063a43bc3a180cd26e21c548a286850f8a174ca948e490b82202421294448e2b17fc1ea83a907e61e0c3b186851c92174ca94431d814a0aa419885ff0f060a1c32d871516623c1a0b2c21302a60f541d483f302ca0c7415491e0863b0f541d48165042601cc8a29143050e44ac3ea8da30f32011c3fe858303c60c720b2c21307aa01cc8a183a922aa0a1c0b2873ba25608540238910863b4984331941e82cb084c1ea8287075201cc18e80bd019a0594783431d82a6084c15483310bfe0f54039828721de1a1432d82c90e860474064831d03ce1df218ec1e713d5084e039914507aa450c14383a922920ab4109831d1d7603dca0f45c5a336116a248c52b16450c761d48287055a0f5403993010c0622dc8aa942724ce01a422d4153850e01cc1d483d502a63f64a1c839882a701cc1ea82870752054c895831d0732076e2e2816580d601c4169415380e619a4029914507aa06cc14381530b961a0420182d302ca4b140f1866282cb054c2fb81a51c91054e1ea80730cd2014c8a183a922aa0114488407387aa0ea41f983910ee61ddc1ca8779000e0014196832b00e61d3c15685ff02a61bec76787630d0a1244a41415387520e44003832b07aa0e5403982ad03661b64196874f0bfe0fcc3bc87770ee61dd437881570e8649343e281db0246247c94b892e80e7079c1d48391000e0cac1968779072a1ddc3b9877507aa0fcc0a9807305b20b4c92686ef0f89054e1c883a9000e0cb419587790ee61dd41ea83f30f8a4d3ca1f86ef015a1e2c3a0816502a61f7c0fa873a8fbf0e543ef82c705a51f7e3bc8777072a493416382d88f17001c3bc877704f652dc11a85de8e832af40d28d288e771fd44a346fd85fe019c3bb80070e9e10f419646638036004c069463d902a071a31dc4ff237648822dbc271253d0d56147956e86a7135491740c58c7a03140f08d0f03be33c44c482e905de0bc46408c3117ae0a1ca1d8353076e0ab468d8209078e16241aa8b730b6e0b1c012823305ae1a449dd88ef102e) (q (ReplayFast.packedGroup 6 0x264e70791150c0a05744d089a3057307f415c9546928307740ef89411326162c3b785690352253440883f707f221ec44389191353162c2b48871878a552a27bc87109ed212e42589c90a6226ea425c52b0a46270a2a1c3f907ee06a442583d10a85269e48a852312252696026932f272604aa4b0c2ef0b7a25824cccecf025526462c19134931308bc4da42b98ee60ae40ae81fc82d3160c27086f702d2142a4c3cdcb276217fc2a5498587ca21722b5c959130a26f42b589ac930b15942b389a6928b074c4a2498392b2273a4a0c1d312810bd63e581fa825b0eec2c1812d03fa013417a84230c0204aa4c0c7b5231125f6232894909c206c40d78431082b1e5c01284150a1125e637b87fc92eb00140604543881a150a4b6c41f115914ce4cd853313a125ae20e841b002655024b3c84f02f9259636187810cd239a240cc57706a1150e0d483f907ee150c40c81c692bb0e84a0b495ba25e205c42788ef282e1d4c9d4495983c224b24abc3a9249d0496314812492ab0bfc3f88729266d226646d950283a322640e84953853e03524a8d0d11f72095c856443387b608c416a838d14b1059e23283bb1156059c0d5857b0ee6158421e88f306aa13940fb82c7289e10ca4a7c20725310066217857d035610942188005129211ac2368018929b0fdc1fc87da929719dc0fb494780d6475249fc5750f31126612584988e271904103912b105a1c4c14586df03ed1226244950e859f0f6c1674935878e0e842b483ed0ea61d648ac953a926316242c58b94925f16a42c4858b175214c45ca492b8ace209a493c8130de24d12492c7fd0f95165e1c29156857b1ee42cb4227857a01741134923862e080a3e8c6b10e964b4a101d249040519762ff865d03ed006600c87d08f4300643d048c580322312094c0190251030600c80c08127006404942a780320a9a2f8c0190be1048e00c8122847f006411f425d803209722a5c0190a9512ee00c84ba84c3006413040678032019a453c019114d1cbe00c872e80f7006403d491180322442490c01912a9247e00c8f9a923b0064a8049178032541a483c01920dd240e00c94a28dbb006436e49018032537215bc019056d20be00c882e91fb0064a6f48f980324bc2315c0190c55218600c886091e70064a1348df80323ab246bc01928f1233600c8ea090b7006442d48cb80324baa437c01910dd0b1e00c82c681f7006407d489980323cf243fc019247121e600c8ea48547006415148398032370a394c0190e5120d600c8f528f2f00648c9478f80324fc2370c01927351b5600c92bc8bbf006437042b180321e5a0fbc0190bbd009600c802481a31d3415840238f1e1e5200cc1f7132200641758022810b13cc01b80848033254400c80d0849f4f7c12790ab049a3eda127c267049e3e4a221d3e50daa43fc2218fb48ff33d9414e8fbe8fdf1fe492b906b04b642323f5c20b1c7d1f4636e87d08fb3373c025850c81cb1acc20c80e48fa315f48ca91348f431f041d792f08ef315fc3cc46398f7e4a121a7c0630082181c31c4349869e0d241cc471f8266016c3e840a380b6028c3ec46fd8f0605c22a9c3052789115622a82990fdd021609980848a771c7c1838358887b138c03f42f38f2251d215cc1ab0b3613849578e0e83431d9c001876c82570eeca984129835e4e6ca1c401f87b64fdc14382d30476007c25d888d159502b6094800e803f1b143bc83db231e0a1c1698777249a17dc1c1853b003e049c694401f87b64fdc3bb918f050e0b4c362843d000e007c37e888d015a154c56087eb033e074455640ad87060f6c3bb853b0d8a1de48c7828705a6493434086010bee10f43348007003e1dd49fb86fd0476232c34888c5111a04ac56087eb033e0d643838ad1078a16443d088eb11b62b1c0568ace82570a1c003801f05260ae4560800702060684093812b05e620d441c91b3255206d443c887f1132003c21d8a0e91970f6c1be8305060e4e6c29d48c587b60a1c169823b0ee60ee4462939b035e522a462c3b90ee60f6c143943923ba14ea37ec3b10df922fe2cd88be913b1caca3d4853873a214a0aac77702a90a8600382a0836f16040db41a183422272090c007024122fe0c994d09177001c71548b9800e4c721b0c57106c10be62b8835083f307e417c41958b3a065245ac3d323a522b62b89368843b0ed410e48ab8afe55b203ec31700f91fce1c387f29147031457842218f72088204ac5fd0129228633d8ea2913b001c74e4899800e371243fc0071d4d21e60038e9890df03249ba462b8c563bc2429c35f10a521b61d9946290c30f6ca14485b8b324de2422c3e3268120be1ef94d28baf17dca7844338bae10ca416c5f728d51fce1ca8f448183135411781b1035e10c40608025082a489a3f0c3070d811f7e2658be68caf159c32b8bf28f871ecc06c46578aca195c5fc4715939a213a32bc65703be2b2a32bc6250c662b2a312cbdd05de2ed22eec6e9077605749048e530a1a1a5c0fe45db8ad2176c510856517f62fd456781df02ba2f7c75482ef17710b6e1ec87bb05b50a5e21282968bb715a40ee8ace8ba348846e784fe84470ee43419372816702cc80f82bd216507de0ef892a83eb1dcca72402392ce0066011801883e70f8c1cc4019925607dc0f983b7055a033c4f985db0ba21a1400c8916815b) (ReplayFast.packedGroup 6 0x239c564912f224e540ca7f895d0d6217ac4ee800c9287162c8868d2d225e250a4d5c7cd1b95269e44488db29fe540c17486690d8627d43328b58934b0a1c15649a396f214c45bf49a18aca159c5c3499f8ace35ea4cdc3a11bde1dfc5b786c305e24f5459f499985d22d9a4cbc2e916c50f5e1af86cf07ad207e2708579103d26562978b769327061c012498d855a07042fb92de90cb0edc432498992f62c724c3c89326fa0cc24c1c207229207043c18f4092f7077c37f4941a882153c0b3413b8b0604ea459c23d1dc51bfe58e81e10dfd22bea2582a2915314c462946ff8dfe366a43ec0c900491bfe37f8b1c90a70b1c16c46ff952a22cc42981ab0dfe052c3b98a9503a6157469f8da1172e35f4454892b110e239c564887d228a24b4457487d9afa24ac44887e5172e34fc66f839d10fa0fb4a66835f1a1924b62c1815b0dd655cc94681fc8dff1bfc58e48f98c0e0ad237fc14b152a250449688b2827725f41f183bb03561dcca0c87b311f2372c9d886db0dce08ac46f8ee30dfe04ec185953503f923e61dd87b31b96526c47c86db12f525de4bb87a492832a544598d3f0296074c429855d172e35f42b3894092fb1ecca25825d29d225ee46f87212ae125de2688972927b1ecc49e4945854e120a49dc67f0cf207da496c3411289052e0a58d9e916722cc62e48af9b424db4686414b8296078458e487d92ee34fa429c8af1529052e58e81df1276052c0f441ef86961af4a1e414b92762a5443e88af1166317469f83a105e2366c5cb8bff0ad20f142c5814b1b4224b4a668cdf11460d7c1eb83ed1c6607bc427414b889e0f8c6dc93a51d3e1aac8c4880901fa228c0a591630f9e1c1c3b082252976214ca8c8cde9277074c58e48b385de34fa457ccaf10fb0ba469f453f8bd244bc443858b0ace14fa30ac767040a1db217bc2f724c107be47385eb2a761e7c3a586b10c2a196434c88af1166259443e81ef127605fc38b45a78b4e500a018c18b00621c949e7471f8e3e4bda4aac5690b5245e4442491d876206b417f818b07ba4adc8b8891d12a909be13794528fcf081c13f8763066119be2c587e70bd1172632c86150d6219bc34c88b10b9125de1788bfe92d31ddc8ee48a9878e0f145cd471f9152172209ec13d0e3d028e09e80a292cf04f4979400d827a00322e4c13d0b91259609e92c892c3140c9c991a88fff140c4b091a8823326743ff811892c704547e4496197b64e4a4acc6ab129b4b5427282c6916f1ee48c44131916e04c24a2c4c91af919b64b2877e848b04f41d383d10ad216a446388871112239c46d8ac92aca1e0435886150bd619b41224943910e24aa465c7b328961eb438d88ca9283521469c493d8aaa097249cc2150659141642788d907da1d64a8143418b061a0c3fe84650b7a033c7548505094505fe1e88771035244bc473834102fd24de17f8a5892670e849a99129011924b61db82071c7e0a1c939914902b60cc4195838506020c0c2ff929728621d0a48dc605083524662128a1692274eec4ce945d15921a4448949158de25092489c0dd02de1c1c30846098de21822132c3d90b3e099446582f30f59243e393871d03ed135626a87a492171b0c9ca490588ca3a2247ac67f0f3122962358679114921ee0c6874e90971d2c3bf47a98af225f233ac0a9004918363e781fa827b04f44c145a781220b2c04380248ad71344761454b8e4614ce3068452827b04f449641758de239aa09ec175027a270429189c6827b25040ba854b0b4e04f42b2856b03be25844c6413d82ea04f42a585890ee210940e986750f5206a429947a9927214bc49946758996266a308c5511c85169e4e2852f0a46268421289ca8a9705d42a581dd122614bc212890e8a9707744d3413d93ae25040ba813d13a5150e3d989868a6716a44a6888889d70eec0fe84a509b30564012440b877626944ff899903f90fe60c880cb07ef067c0fe43f58ee606ac2c184650ac213a427383bb084a10bc218883913fe032c0fe917502b617fc38040cb8176032c012423f8f4608fa15cc431004904f608e884b084a14cc4e0411d8b3e160c3b981ab0f66240c6e593b10aaa097409686db0dce1974153854b0ac21ea4275875f0042005c00e813d03fa0354308811d024e1364aa24175928205d415c89d307761f0c4eb42b982ea25042c482b902ba07742ee81fd123226cc0578674857325142c4879b0ee225641fa8019139614a44d081df0a86159c2d389b7081613443e590e882eb25040ba82b913b214d421289a0857325040ba82b907ee1dcc2c481ab02ba07740fe891b015e19d44c443f7928205d40b48773057216242be81ab0a6a077c0ae81dd03a607f405788f503520fdc117842513290fde2c4877107f20fdc2b3867510f6242c4b3890491eb24cc47a907f0cea24da0bac2b9132624542c4879b0ee225641fa89c90a52267c0ef815d03ba074c0fe891b128602bc2a186750b4e26d42058e5309a205d487442b982ba0ae44c981dd03a607f405789151286272448d858b0a52267c49e8675136924f6a208ea90a9e25a4171816712f524560ae81fd015e074c0ee85350a56265c48a893d0b1619d44d594411d52153c4b182e302ce25da33ac3f507ee159c264847b0cea16a24c9c9cb0a56276215cc4251c1e4454302815d132614d44ec82b913b5)))) (q (q (ReplayFast.packedGroup 6 0x1cac0c987d5059a01c4709887d0376056492c8025276e03744fb958f1a710f5e1eb89f913fa0e842c488e5147616a42628a771bde292251dc3c7110e45444484a2d801a285c2c4849d1512299c2128a65098a16a444488db141a00645054a1794160034212940f14f614bc5464a0f952214bc53f49fd94b614bc52b49f9950614bc53a49f793fa14bc50043d7940227e41eb89f6941b29a45388def148d282e24e842513b6282a4e5c9cb1c1d282e212800d178527fe5548531152527261db815b13c22722166c547059927ce55386cf14a127ae33381f693b7383c61489cba712445224ec49d1d52033c0ac814d08621e1a4e3c6810cf607da3c3c787004926e65a68dee936f15a42b28a90893b0d0475480cf0b0206ac2d2806b136e05640a687cb004a11a4212800513c61d9c99784b1093926de0068633084a2f0a137c26f12a126c608781071ff113d624e84f50941269e00392e093330f3c63a494381f613a440246438c7e190c0fb49198e3a1d7406f41d187c2074244cc4e70a4121be9b18768869b318c1a69208904f08bc48280048cc319844504787a4b224221a6c67f0cf2243a15cc72b24f105a601f81fc81bf24ec095400d869a45dc00680df0ad2159c4cf81691b11037e1a6917713c2056c06f84e10afa30a475895490172024c4c981a681bf00346a881d3069a45dc00680df05721e1c41389431a7203844374827925a4f5436188270b1634e42d480e11112226465f478785720d3400689e10f0e24624a1c4c905d2329248cc2e910df0bc45e2478782b61694103886527aa0bfc3c38b3725425134a06478790ca0e441c2815b040e224c9ea81fd017203243e693ff2762021c33c886f0f1e18849cb42b983a60d348bb800d01be056c15c8f2d1eb61e1c413c4c91b091e1e479844f13c2162c0ad85a51a7216a406e888710b644bc893816f034e024c26e42b9869a074c8bb800d057224bc2648d7b0a62361a15cc44f069a27844cd81d30b4a45dc00680df02b6221c897912702de0ae43e481a70f0e024cac74787834e024ca8f84dd0ca640dc87490c921fe13c43ad8d968573113c4f0815b057207f206fcb8113322e044f0899b05e22d02006c34d02b645dc1db800d0ac606ec06f878713e1037e0ad84e101bd1e1e1a69177001a159c2b2878705d2327a3c3c34d22ee00344f0899b2a4900361a6815b22ee0034270857d1d62037e2129548801b0d348bb800d136e037c3c388871256250c64347878b4a44bc473899d28ba2b2476b93ba81bf0d3406f800d136e27848bb81ab13361e1c44389b88f0f21fc1d640df939600361a691770f0e246449689a7001a24ac1748ca0801b1d1c28988871112224489788e711b61f942f4899d2776037c00688271945269e0ad8f5b1e5a16244f081ab050e266c4d385a9098623cc42d9273058d269e43f8887075b44bc47383ac92331e1c1a681d322ee24640ad83b7110e269c0dd85470a8a36ea4d3c0b913c20ae248cc919125d0eb68cd83ac8f0f0d340e99177061a1e1c49689b1134e24ac1748b5e934f269c4ed49b193c2266c1788b3c93370a1c4d8478783a645dc4e388891122236c3f289d90f0e266c4edc2e916c91e1e44388e72a761c1c4f0828713b61e1c4d8d149136a49cc4d849db832623ea4ecc9e102b607f44e8c0b90573032415c49c792562e2a4dac207010e4f6a3c3c88711ce0bc459a434d869a1e1c4e785650ad2267c6cc8d3d05d215746564787939e0d346a8834d0f0e0ba465c47878f0e0d344da855d19d236546d889c3938237ba4dac787069a26d41a68ce8936b0a1c4da49c191b2238c897884d135126d62c5839d1b0a132469c85a905e203744488c070fca2234a0b835f11451e1e1a685eb83a62e9a2dec72b03264f3a1a6c9cf069a15942b485eb13861e1c2de8d928f0f159c2b285a51aee334c6bc817d05d2213c64f88e7138e550a1a6c9cf03a606ac2cc87870b02033c754846502b205344e08431084a10bc0129259000a46bc2b084bf0962139c450896f06991e1e4e889c30bd626d44ec89db0a6231c466984c90f0d27661748ca9084a14bc64c49b593a2270c2f5828713b2276c4da83c70b1227ac1d089330a0a14c40c083db198127ae2988cdc936b16943e68dcb276219fc38084e71369276e0be88550a6214d4426892b084a355a4ecc9c30bd627444138d8093af0e74671499b926a266c5c945eb803217aa4c9c191132517ae0d585a50bd6158c2b4856513ae033c75481590b7a166423284250f9600146b085610342139c381913d0bfe4fa24ebc5670aca35d22f5c9c313a2275c7548159029a27043a385130b7a10942f582e9196d17ae17485eb0996325a4ebc9d313ab1094ac749d38b3216242d2952f1a72274c2d448278b32169426488272a5e34e44e9c8870d2203746dd855729dd27460e98425172214bc5c149c39386273e7078633185244543028425083d270e4e189cb884a34724e4c1bb10fb02e443e49c7876e06ac14383db12d21f346e593b1138b19fc38049c3803226f24e0c431089e00924dec4251ad926ee06e869129dd26e64958d2c936f074c5be44eb9c26113c43e84ea933f15944cf49b58b3206f46dd8425110e285c49749b3860a07d24d8c0b9004926b62b485671b1117ae2c5952f0b5234e444388891122037c46d87e5001b) (q (ReplayFast.packedGroup 6 0xad63e688831626138494484250e0e0ad2092c1ad09c20ec40b184ff031a3bfc9448f5b034e0e4409248a5801a16940f4800d22f621ea27ac4f50ed1223e2648b1090f70ba4573485d90ba14bc29a8b1690bb2c142988b088f5f2ca429a8b0a8f0f1cdc1ad46738ad22bfa305c0cd093d174e1dc854709ce1e544e2917e8b1317f4325453385d2329a20bca6f0a6a29921eec04724c10656529819484ff1324337400b801a002c13f8417084a13842cc85a5000a1fec21784310a6615ec1ee85608a67169400287a903d2110c27092890e0e45ec58982b5856a14d4251caa1092b12746a6444381b612fc4c244178b4a1f343e7926d069a07a21eec57b08d611b42ef87970a150ce61dc857b09c2166439687330f4624ec4528338869b0ee42bd84e10b3206b44c2856108d612e475a872d0e6624ec19cc5df0f3109fe005827f084a00342d281e9000a10bc270800d0b4a06b4339822f2b1e1374944917b0e0e000c15a856304ba2c4a15ad58f0b1229ea001c00321fe10fc22590e91f6a0bcc092427f8b4a002c00691e310f606343e583b9069906564f98a8e8017002c047c00d13d9017e066846507721a0c3fe857f22ea481420b82b50e020e4c35b400b801a16940f4917b084a017c00685a503d21694006800b011e0f7419c8425000a10c421784bd08ca16648bd84a3032a1284395871d24d614cc24784950ba6271c25f88a103ee1e44305860704fe09ec8a6427f888609fc51c460b8c16082ca8484431471174e0ca871d22f619cc0bd927f0e0606845834533885e10c425181950e3a271c212854b093e12c4299454ba68a0702251c0fb09490ce621780cd06721c744e384a303d214ce24d885c8947271c06684b1097e127c450841703ed126e1bd88fe867303342cc82cd0a4213642738417138e07dc91784af1141023e00584650b3200342d283dd067249b43e687cf0d061ff42bf85cd094211942128431011e44f425284b1093512860d79414811f0334251807b011d0ce621785990a66148427389c70ab60b347098465084a10c40028339094a0b1c258894324e2128219cc33903d114ce391875d12491366166852127d2139c4e34339819a11942cc81ad0a961f2c34187fd22ea0ce4961400b884a002a1eec00d0b4a06340f441bd9a160dd45ca40f587721b9c47a408f8a6607a2005c5a5001600340f4917b00bf1ebc68e400b8b4a003407a81e922f60634217800b0e564fe4a5a947f059a139c3b3864504ba1c0a005c00d0b4a03d40f486730b4a1374ac781e9031a414c8bd81bd0a26201c85485d300be18641a1808f0015066637381f681eb169426e800d03d245ec0c6854b0f960ee426c81990e564fe41ee8c4b28fe12fc07a8e1309ce10bc466838d1276082404882b50ccf073c0d344d9801a16940f487fb031a152c3e5818d0a9645ecac7800d1732199c38384d90b13162469382e91939199e1dc818d0a9645ecac7800d1732154416692891c2610bc273830b12761e6437381f70516199c8b88691077e231c3c3852f1619174e5cc85d309b314bc26c87879a7a0ba465645d3961a16262c49169111d13d61dc863f0ec624ec3cc44d98b1216a444388e70f3a4ea44cc44a58f0e02f4012400d939e00321abc28b056507ce3ba828703e500661db802510fa0062006c425001900660ac81ba801b00640068bc2829b3e641299098801b003439181d30032166c2d293d1023a26dc2128357094a0534796815b22ee3d6cac782a70f62216c1c283bf01ba219424989f4894b1c8c709859b076e48341ef8193189612fc25a8431059a0e3443e91af09b206ea1abce1309ba033c7548159086212c43c3414d801a166c3ba83571d5210940a64357884a003408e81d30032283cac789b713ee162c2d488891122236c3f28a0d12ba228c1af8a4e8113177c4c840198112006400680890e46166c3ba83b727a2074c709811d06ae1094166843110fa06ec0ac802524b24edc06e84b1097e05343d8958f1af20efc25284938b16124a1abc425033e003404487231c2605bc08e81d327a2169475484dd2b1e35e41ab80dd038a12964cb899516f10d5e0c8887d034605920a6c1ab0b02033c23284f48113273c04483f7001a166c4868357094a174c0068089121a0d5c25280c901720fdc1db872d0e6617c449d812b0c0e10c4012814d26d64f122e9c52109d22742252c3f70b360edc0fe84a502b2174c29084e7085e10c449d81f724b223e409545d38e5a1ccc2f8893b0256181c2e943f78322061c43e83f6921b276404445d38e5a1ccc207c93b03810d5e33c85cd02550226006859b076e0d5c2be8c290c66383c0ae91151396103c0dd80b913264aec044928086af00342d287cf03a624341ab8d790ba61ebe174849d0a62329a2e9c9a307ae162c2d48887225e17a4646853119110d5e006859b0eea0edc0d58581019e11942b084e706ae0a9c257896e86af166c3d7838706ae174c39689c7056512761748cb487af1324696400d801a2a9424e801907ae12742c18773035616944d5894908d610bc2ef449d93b6127400681d3084a549c4fb958f13a524662c18727123209724e4ca610a62296a044c15b1392064404481a693b7003453643d7893a003421283d71502276c2978a9287af285c2128a0b001a127451681d313b62a2450783b707ae) (ReplayFast.packedGroup 6 0x64c7099223034e01148f3460ba33611da056c16b00161f0448682db015a03740eb93050ec20d5c258947f100e182a3b0c7df0bb6184659e866f2646124a305cf9125fe1f8a056c16b0b4a02b426e860b0ec2384c218861f094a193c84180cd28f9182e005890d0f8205ac0eb947f015a130c00285a509ba1ea415488071f221366a8587f48553545426c40ad80160b6c48687c102d6075c056860b05524c42305c00b05b624343e0816b03ae02b4a3f8807000a182c3ef85e71f21182e00582db121a1f040b581d7015a51fc40380050f524c442f395150d223e445fc8bfd0a5e182a056c0ad05521d84ac7853728fe201c308861f0346193c2fe87e2815b563c29b947f100e3e44a8580ac8c172d7446345e78f524c4493f92d700ca48cc091860b013d14de58984d9967a19bc55f42a9a4fe42220dfc11f10b505ae002800b121a0eac0b5828707aa06fc154915f09b2033405e8993058e13a42cc94c10a4223cc450890e89b30eac8af9173134a19ec104890f1c260b1a154c3d500e60a1c3e083ab039e198c930801729760c744538645046219a434280530bb20c2c93241cf87aa0a1c1d59173045a269449886850732176432d94cb08b60c2c7de8271030e069a0dfc3d5050e00141d5926708ee189c11981bf039e033405e84a513260aa4a6081a7138e16e471f41cf850e269429b89090412530401241bf850e223423b83d500e600143e083ab039e1364322880d037e38fa26cd4bb24be034c1cc802126c6530a0e7c3d5050e0eac8b98931037f0b24342416b801600141d5816b039e06fc03081d7293e491c98f810124e224c48a482ad0cf606c413b8271121e1f543b4936307de0e620dfc1cf02d6024404384a5037e1d8470941bf89b2073c048816b010e129400581d70f82243416d81a5030e13a40a28305035e00143a385130b32119470987a929ee4abc383875d091e05ec34881bd099635bc5c1940b192d06f6a8a81bd156e06fc8019011202a10fc2f39124837f19bc0df85d5918e2baa0ded051209613bc0de44d9839e06940e7809102d6021c252818709d2002c1d58145071a0c24159829f885e271a0e7c16b001600143e0890d039e03740eb8bdb0b321ea414f87610c8a19044c8842109b20c9e0b7832706af132c5834327aa2a071455b429f83ae2f6ca4f83ab1c920a0c140816d00d21f740d3886b07de0c9c1cc41cf82d6002c16d83ab039e1d8414f80cd1c260d2621884a4853f190432287610ec60d5c4508e1303ee10c427386c1060e1294403831c839f00141d58283050252ec0e780bd053e264c0d383ef055201c425242a9835e20920e7c28304160a0472480050f820eac11683ef045e0d24403416b80161f0448683ab02d619140e7827705525294200d33303810aa60b581cf04ee191400585a509ba1f0448682db075602444ca9262839f05ac32287610ec6169400580050f8224341d581d7039e4ef45ed8599045a107c1f782b90552100495d42a997b6527c2c2816d0552069a15cc2071e824522154c59917b6064c0cf92b11326201c3f3846d10d215820e7c16b0ec21d8c2d284dd02ca073c27082a9034e0b3402293470a0d0aa60e785a509ba05940b586450ec600140cf82a9211e14320e7c90d0b4a002c26e816502d61d843b180050f820b6c2c282a9034e154402281cf00421664260816d023e1992154c00b07de24340b286630756064c0cf88070fce09e418e886b053e034c43480a9227105ae00587c1121a00141d581d702d64ef4a4f822d0552491c8a482ad056624c413886850faa176418583ef22e10aa611681d7293e52ec1d58e4905021f741f7886f073105ae00585a5121a52ec26e82a902d606940d182b90e561d74a969298857313843b482cd0dda21020b5c00b07de1694005890d09ba0aa41d581a502d6081c898832b05fe201a0b5c00b121a169426e82a90756068ca5d8087000a1f0416d816b24be52bc010828907320ae43b485d50bfe45720b5c89d0b96082c498940d071a05aa44ec5d5121e0a2c4cc45d58ed2154438185d525ae5512154d4bb000a0eac7248283050205941548a9b053e034c1f78399004221be19381a702da2274403432783260c9c437448da00e1232088c9ab1ede04447e449ab8216041c7b240cf8b02033c92e939323bd09461288f8e9347181c48742559f1e09547d6499992620acc4cac11f0d0a176442d49438ece1dac2fc89428cc309447ca41bd8cc206f48e18b60932310c49384985921e1daa0ffd1b303fd250e3b58425085e193a498c2b30c060ab2492c7670ed615441b6c6b728ed0d5e96b86ad138e0d5a0cdc23b03360db2486c1df001521a62ac8cef073114ee012887d235d0d2639587690e0610c443483490a7523fe2738cef22e207da47cc4c919410d260cb92590691198649885a9110e44bc2f48b90811f13245f9400d889610fc7d1400b811e198400685a503d2023c8bd800a8b3b322c2f48b7c888735342988d36811f0034047842508862bda0e8c59d031a0742452cd3d0a623552221c52f15f5084e2bd8212869b128416342b582c6510a092c93b0fd9023e452808e8017002c2d2800d03d2049415a800d0b4a002c0f481250eea110c1a687ce8cc300342d281e9001615e427081ad0b3a198427081632512463403d88bc91eb0ba4466c2f1177d))) (q (ReplayFast.packedGroup 6 0x2b429a80888293052464243598b9e1952135c06104d6002c0ef80031016542c32987f5158909ae2cc800500c2000c2d283590f8a09ac6268465112e15fc1a4c4a1069109ae03080030ca60fbc001835900c2194c12883070a6e09ac32b8b3d011219bc3a891f717890d6603080030ca6002c3db83dd189a14dc28d8f9106b2201a28dc0050f52130c2ed80890a1314c45fc4349819a0d221eec0610006194c1ee83ef904a1f7a1eec0610006194c128830704d6002c18380610006194c12887b70bb614dc3ad8088860f40340858f9884a33eb40859014837f075c98240ad977a19bc59c4089978219bc59f40618016000c1d585a507de0224128806103ae02740d1949f248e4c7c9388005045a45241568271037e25a41ad80ad0e7224ec3e241bf90d206fa179c93b04c71ce41ad42518112002c00185a504a2075c1d58263117e51ec21887c50e621ce449d931e84c7109415042518112002c00183ab0b4a09440eb84250542064c179931f24e21a0c13187c484a31094044800b000616940ef81d7277a527c5ed825105410bce0348761292605ea131c599241a388434f838d060e24c441742518326069c056816d13061f12117c893229106fe2cc8521086249e499a40ad8b3212fc90640898112027400280ad0112098c0488087094a06bc11740ad81120274056808904c6000c2d284e1117e02440d287c50af6142428586f3083d02b600585a50006098c0568088807f010c01f8508815b16640ef809d03464aec26e92d9037e02b4a7741bf87de0eac032842f084a09440df408984c6000c2d2808905e622fc3e287730f510bce044800304c60bcc116882685e7033405e8993034e1e5c21682a08113098c00185a505e6109426e8165117e1f142bd83dd24be15ec0028949085e11b42358dfb0112034a1eec4e10092011428442f3884a002c00185a509ba0bcc0b243598b3212bc9064327871a0a2c1ac873103ed09be273826e8633081c4c342a1900e0a82179c1df0cc610bc17941b390fa06cc184c1970aa50bce8cc817a854323040bd4263884a098a137c7310fc106fe96a8431085e201c0df8599098211b42af85d70c96216c13d860b05420c2401241bf886210bc2cc81bf03820acc28f8209071a520492c42638016000c0ef885c84a30fbc1d592d904a206fc01e8a9b03be068c06992630a420a241038868837f08b40df42518bae196c34287b70d5906fe0e082b3040e0824105925911fe4f4a0bdc2810b1209e20a6d259114d02b623694ae8007002c1d580ad28da000a092d17307ba0aba001c0ad029a000c212826e80070534056800b07560fcc1c385a5121a075c001944b097a0b6c324864109ba563c12e8125277a0acc33c878d121e1d9a092c25d289605ec96b8123024a4d9c04a94c6829b002c001883d015a12f4a2583ab07e60e1c9bd85a5121a075ca4c87470ed6401c393893b0566109433193bd09ba563c8cc90ff21d242a444a901680071094001411f829a09a41284003815a002c1d583f307160e242d2890d0006130c26e822f023e09bc1d583f3077e075c16d876b200e1c9c4e3936704c62284348951505520b9c2ea411f87560fcc1c58389045e0e1ca4c8d47023e19142588431095e1294450890f1c25047e3b5894f1211000e056800b07560fcc1c58387070a24340eb81bf085e1ea477f800304de250c445876d200e0bcc36e92410cb6216a001c0ad00160eac1f9838b121a06fc3d4958f070a3bfc1df8389070e075ca4c811f01ba4ef41568003012a5312001c80716261dac28f958f21b6000c2498b70823f02b400583ab07e60e2c4868599037e1ea41c28eff085e0efc1c4838729320b6c4cc866323320c74069846d09821a4408f936706322c4c289876b0a3e563c86d8003118e22020dfc0ad00160eac1f98387037e0c9c137876b0eda401c39389c726ce0acc920804726ba02f44f0899321020092193c1bf015a002c1d583f3070e0c9c7968207053e44aa193c00b015a0eac48681d70a36527c06e83f3070e06fc6a38599293224240b686450c822cc42109271263e477c4e385470e3a0c9c290451b80160eac05681bf121a526416d931124fe4b5c0919367040e242418cc09506ae531a0dfc0ad00160eac1f9838b07120e1c1c285a5121a075ca4c82db2b1e16140df880704de0c620dfc1bf277a2f6ca4f8931055a45240b6848d012a556c0d341bf9332146c79682072256459c0df451b8cc61664484864123320c74069846d0ac2146c4f1892492131dac3b6848d0c0e4a62445d3bd17b64e02200c5ff080121be3bb89c70d8909be445894284c71dac4d1876c84af095c27784f1034a40d212bd0e5034a13cc818424d849a095c131824b1ee613c47c642639f0613c47b8425784c6095c8129062849b09bc437824d1f2e13c47ba486f90de40aa137c26f204d222e393888a913b156c47f486f89e2425a137c4f120d9096e4a8826f1f42096c84f4841aad2003a18cd0c921520c6412c90fe904b202c7c847e78f021f8e1d28aec8ec301a403082808c17082413d45c5a98207da29bc1d700150c660478536815b1094056416b8b964ae2056c00b121a0eac0b580ad07aa1d8430585c5050e1cac0c98e13034e0b1c02283188b8b12fc2e24761850e4e9c04f80412595182e93384af08ee0f540b2860b0e56) (q (ReplayFast.packedGroup 6 0x24ec3c683d90d8117560ee8b208ba71c8477d45c58e4a23f22dbc947098105f6369817c823b0eec06c811c8b13129c4f1456391e6511a2afd0e108823eb22a9c3b90cfe1faa2a0c6a90c5a14ee25882d68a6f0a1c1ed89b28a3f06ac1db81f28a371ee49eb42bd8e460af226cc5f3124512f6146802489770b845a844b9837e379a064c015002603240de44b5ab2a364a191c7bb29310aa6146848084c30e341bf832e843328ac557406790fe0e5c033419b87420f1c49a850510a2239c46d884b2a75065e39583db03560ecc13082ff1e5a23ec0cd926503ee065c43087f104320094196828d06450236154808c89671f0436844ab8d5603fca0d44a9873e0e74513449389922552247d20303ed12061ed924e88ef03ac22dc0ef0049026e118809b292110f607888c48503159c14044019546221451842418c4e090215cc2070dc2486420082b888471b6c0fb42178dc224ec15981c10516496410b81f687f3496429d43ef8a9e25da135c1af29ed00d601a8aa0837f09ac08181be82474b5c09143dd835653ea191c323134d0f663d988ae87a7167c46543cb830e0fe21abc3d312ad0d3e138834e869b1ddc21e434b800626221a4c28711190c763af862283b70f6c0ed426187b609820a4c10302910c1e1e2863c80cf0ec403342a9a2524d32150c8eb1022244a140c955110a19c42a088e084db1b848a4426b9916094e1718c3a845b54fc64841cf9e5a1bbc0fb41bf98160bbc60941bd920e07f20b4c03d02d103ee2cc80fb26dd048e93f8122823f014c08f9438812b025484f82531f410256134866080f3010c211400ba37636d415740038016000c0ef89ec80bf09b412f908c80471dcc9d885830045000e005800300be2162001c095001606f40018425037d000e212800b00be01e404a81bd000a073c26187a90006194c1d594991d8e077c0eb84bd09b20aa20e7c3ab07e60f642f341bd884a14dc0de8079000a1ea400180950ca6002c1d5805f29324f040ef84bd039e096c3ef41cf8ca64f0412d82a8837b017c03c8111024a4c9c240848f0b320d2204ac42500f2017c005846507560fcc1c485990716472c1df81df03ae025406e84bd06ae54542498ab6812b01e4212800b0756017ca4c80030862201c1f982a1063a0e140d181a5278a129203cc4250016075c03c80dd00be02540de93b9000606fc11640798016017c0ef81bd0b4a53bc23685a500f252bca33812480f3519c03c40958016077c0eb805f29aa0e1c12383ab0a2609ac9de82ad2292073c0d181a5013a025413885a509ba563c854905321fe436c4189036839f002c0ef81d700be09ac9de84250b4a13740e7426b8016169402f94d5070a06f413581a3034a021c04893c5004a11b4a77426b8b4a06f402f8125094e53ba116c5a509ba563c329822d1f6a09b487f422d811e0f72011c023127506f625f81bc839f563ca6241bd8016017c1d583f307b206f430d800324fe4d0a0dec00b0756017ca4c81bd039e12bc005805f00f200f40ef8663084a027a0e7c05f095e04920dec00b00be077ca5d822d0b32075c34880030a26169493f92d722b6073c8988281013a06940d184dd2b1e107c95d852121fa174c37d81bc839f189ca1891990cc6073a116c00b00be1e120e7c3ab05660e1ca6a4125a98e045c0878f6e80f326c44b1807880c30c4c602405f8b4a002c0018061024a017c03983d50756073c22d88a1050e16641168cc30f8a4834422422d850e457c6a382350b8a0b1a0e7c5a50016000c030812500be01cc14383ab039e1f143b9857f1986351c2cc84b90699073e355806080bf499c23b862710de01cc14385990c1e11943d487c500be15fc66184a104661292092c00b00c20f541438003075616940a481cf0326077c4b4822d04d6049449d873b0f8909ae030800b039e0a1c4468477032608b40a483ab07aa25a403980030b4a183c3e2877312760d2c92082cd0f31073e005806103be09ac09281cf0292000c2d287c50ee61e241d58073050e0f54434880484d7002c03083d5050e05242d28003039e1f1493383ab00e621a418391a304d50c1e2cc87730f1212d42b0426b80c2002c1ea828703be05241d5807310d2169400181cf0f8a16641358663283e499c35181f508ee189c34881d7055e1fac02385b7117207dc06986b90d7a11b43cc80fb0ac61094ac7830704a224bc44383ef165606041e543ef8ea21d5c88243cb96560f2c5ba426b8ee6499c23b8627050e0eac8b982ad0f1216dc2b084a902c9073e005806104d605241d581f30f6e1dd40ef807328e2202407b9279002e034c0e7426b8016183c030426388ee08ec25d422d847a098a092c287075604920a4c053045a047e3348a9a81f71dcc2bd8948815b159c2b28d7681130f2424940698bee51f2030c4250016018413581bf01ba001400185a50b3202b426184ab01121edc32984dd112e15fc05280cd094203ec01280691f220f72044c0030b4a1f14005826b015a12cc261859900c206fc001920d0ca6201c7c885db03ae0222056c061000a0524056958f0d06225c3fe857f252603343d4913c815b018413585371016002c05681bf01ba047c1eec6570c2105262d280030f8a02b6005806104d606fc3db806104d605240018653015a3e443ef40ad80c209ac0a480030016075c08f85db0113) (ReplayFast.packedGroup 6 0xc848bd923b0306062416484bd283e00541c6837f11261b646e791b1082a1e322b1c5db0ac616a211ac773076a08d417f818b274239ec93e828d047a179c4504235846a1bac44a91f5064248ec15b85ef240e2444a1d4895846a1bac1da83e101fe0c840c181891195158e44388e7115e158c55e478d8dfe1694699852b0a462a5c1778c568cbb30dc2988c3c8aff287c2988a188ac70bbc5614235876a1dcc0eb83e10b4a1f34441917b0ac615fc06b80ff064250ec15b91f523a21bd4371838d11e60b7411a93550cba1e340e6457f91060ed43b9857e8ac70ed41f080ff064248eca11818303120e3446587f10dc6158a2f8cb1b25ce2bba234c4af05ad02de14680eb08d202dc8d7456b8d4e1ccc44f439988ca15aa148c3a907c61dd445c9265073217c4148889e837b03dc07e81bc81b71bbc44a88df01b5231636f83251189017e02f934a8fe70b5c169861b0fe5225637786df0eba225246ac20f11bd232ea0f84bd071a5192462d1a71dc512f625e941e8e830e343a087f28f2b421c9ff457f8afe1e5419084650399230637c86e511e507360d681cc917f202494893d8837b06f475d886c91730e3418188df05a922be5088a2b144522861f081ad24ca1e3c1974897aa2e3ad244ac8df1d69222e11a913291030ea4a3642c9859250fa43cc2870762501a43ac5a511a91d863ba859f25f1085e10b87610f12085c15a8c5d05c6078c54a42b58f120ad42b3887904fe085c43a81e313d921e610b87890ce2078c0018a0505c62d4243ac1df042d0ad610b81e30569216e29a8c44856b216c10b878903be0ad443a8b1304262e6243aca8710df223c33742b5842e077c15a8869884a2092430c5311645216e10b867110b3077c55b40c18eea03023bbc7770a6214bc6ad47779aee14d46ab4713945e14c4519460b98de14c462d4217842e0ae637f81dd1639094e0ee86fe842f1c4c3c482530c16085c3bb885906961bcc1d889e108620ae242cc78904a61ddc3704825962a1fb62978b06842f094c4f087ed042e0d2a3f6c2130fd91dde0ee88248c171e2438982531e5a21641a58777084a0b943058bf90a5e2f9a42cc81f0fdb0b842128c550a5e311a305c0970c161fb47248621138d212e2b485651b2520960018c0a84a72094001825314d92116212863a8eef24544ba47138e2607743bb8b1c856b0ad4418c0050f51209e29a8425160d1dde3c4871303ba209c21282e115ba0b945658207012e4e5c3bb8282905f159458a48278e2620960ee8afc872f0a5c1cb87a88fbf077455b44bb89762df23d6c0d501520f723c4cc730b7f1eb42df478585fe3bfa3b0c1e3069516ee3dd85ba8b7f1f7c3b087890b7e1e1441283b10ef6000c2d287cb0af2329a412c7850fc11fd610392208b7f1d843ef86710f122d8c64587850b7d1fb604b93968fc3148c1a545bf8696148c6538163106e1bc42df824119020e842c581770fc20c1a3f5c15f034d1f7e3ef8ae68fc30d945df47df83ba19c42d284b90fbe07a43b086f102c616fc4968c8f16b6290a3efc67123c612e40018761125a32c2027c6f1207a0c0c758940f18120ecc91084ff009e1f0ca2d85dd0d2e08ac7a7955e8f6f19c48f147618ec21eb60ef8ae68ceb166c3ba84e1056a27840d581dd0afa3ac49e6800328c2158420886748ec31d8465a852b195d1eae17f83b50356056c0fe928f06561b6405389528f27064c39cc7390c5a0d6a3c4c78509711d863b0878583ba2b9a3bbc82d27391d8600184b88eaf05dc1ba46bf8afe12ca185c6bf06151d462648cd48633220c0b183b106311d0e2918d368e83083ca8842418e4a090239acd1f0a5614a46924731945633c2389c34b097119c6338871282eb05d4691471383ae1c4a38ac5230a562c5a389c1d315f90f3e1e79383164519c60ea867082af48540ab814111791bce1728aca8dc30b8456e46d385c231a2368c57f0d0608fa360c52b15411af61778ada8d73315c2978c488d5b0b8451946718ce2074c57346a385d2293a338c1d305d227b22bcc6f11dfe55d43b6876706064c6220ac579082919860c288f68abf005c009819c801b1984006855e8cc310e422284471f4904a63b988c5228a03bc094412b8cfe1bcc0954655831e06143704353818e1a0c2bf8352860b03ac9f94151860a05449c3464190ea0a0a160c2ff2a3a1934160861d1169177e21385de847f0ed4ab9874083b715fc17f823f2a723c8c32081da847f0ed41f186f5047d0d563d9949b0f861ba4a4a837d06f647ec33b82a303ee1eac30d8764847f1b8c11f88df23a60d5411e878e847f15fc11f835510f113562cf80f109a9190633b867d10f1135635584d48c7b0e14313c38d06064dfa311c28d056d0fb638a83ec842f3cb41dc842f0862085a22cc80d2a6d09b64f0826c84171914105828288471ecc211421587720a1c157915307c61dd487782150e861a9c35084590a9a247a1e9c7b307a5184617f83b90e6a21e43c7893885170a2c8ff460b812e182a307c3df29b1182e3898e4884db0a1c136424187be474c99b82410f61179e0a7815f004904763d9811c87b31ecc3f686eb0cf20f643b3442387c625f42a293cb0f5a1a841ec426d936a09b2144c8df279508be103822e81db0a2407643d3a8960ee42aa83d3127a0e142f3920108461e4a2f3c5470cf2))))) (q (q (q (ReplayFast.packedGroup 6 0xaa662d852318c10a4661b852318710a3e633853118a9054e0a988a902d10a0eaa68c4084e70f54266426991464b9c4348b1c84b7190c3b4406f87b601ba11fc1e315f908d61f48874839f3cb43918f0f0d4e1a8446f81cf289a1da20e8c825162a148c0e5c425163907162128a7a837b22040f441118a462c52047c2ef15f901be118952080a30144037808f02c6516c37b9119066103fe2128a94811f01440378773076a044404781cb01fe1c5458f416982a6317a07fc52b0a62362a047c15b03fa18d41c2838d255605a40de40898a462b6a037c08f00de02240ef8a6f082e14ac04ac425029502264f6806f80a207140b180ff038a058c028808903a2162c03783a9012a4194a2b86c3072208d40a5823f084a1eba11fc56909265594471884d0b52132c3d48425160508d629584151652559446c866b15e507460188ab90a5614d40a58425156502260e2816300a2074403783a907aa02548329457071a07e4460823502961094a2a80dd15ae14d42658089186508d62958ade83f315a457041d180622d4c2958535029610945a541c5811e07140e6c1df088507160e281cb884a21720e2c14b031b148c2958d9082bf10940aac6b90a62216a0a9c5230a56315a0a7cc2f0a6230ca04ac3a9012a0142098cc2d187a4e44620411185fe0634a2b409585fe5162047c051011e056c07f80950e260bac2bf4095812a023c0ad805101ff419437c8eb110da00f4488409585e20bbc5db85311765023e1f4806f8062478a036cceb0a6233ca02fc177060d01462d2803100be023c3b98051031a067c037813100da466c7c88653085619342e786f50bee1cf4166953880db1694018805f011e1dcc028818d02c604c407b898880bf01bc04781310b4a069c07f81df03fa160c3e6886d047e025417f850f00da017a07fc5a500620144047806f03d203fc0d3815523363e44212865281ff0f543b982ff27424e5497282c10fe21b8c7c8886b116501be04787730b4a00c4028813100de058c0c6811101fe16940ad81e907aa057c0a78917086212f207fcd8d01fe2fdc2988c0081ff148c9738bd280df04c4018808f0b4a069c03780ff02a6077c0fe858307961f34436823f0e320e141c6822b1df5054e04781a7006201bc07f82130a122b32088cb3b0a622cfa07fc5a50062072a037c1a70ee6169402883db05fe08749ca92e503261fc431a86e31b9e07f40f482c100de118407f878f1dc612c49018877262a286a07fc23d0c5222d2047c5a500620144098808f07aa03fa07bcd8d171e148c29592e71a0d023e0a985a502621f24047919b0129023e2d2803103d2056c0d3805102a605540c8816f02621f242ed9563039a04440188385071a0e44a0f80dd01ee1e5404781c50781017e962862100bd044643694c9096204420e6ca111426287c51189331441072e02881558abe50b41c283010395054e2d2803100a2054c1ed85a5026203fa0a9c2ff07b61694018805102621fec0f487c902b6382c436942f034e1fc4a1681550df641e40c990870902533c7a587dd0222054c7df90d704d2286a0c6c2ff2742036c2f34131806216940c681cd28be0f8c0f4815b03fa160c436838d060604c20e6c18d039a1aac48b9446839b21d40c685a5006201441f181a70d56202494888bf05aa0e341c987f1285a0a442af41cb8abe0674a168b3100da46b20c6c5a500620bfc9d080510eea036c2f387f125ca20244358eea826347f435386a111be1e3ca82891e81ff1f141f940f3aa3a194206dc1b1055101461d988c280630754079805101fe036c01883e108a606240cf833104c2507c90380f985b20b4c350827305461da206dc6df01b503ce0e9805101e6075c2d280ff233903ce02880f9076a07340c680f308a6060c0c4819f039604c475a86a70d421e3c450833106062352098c453033e0ed4769944503a204c48fa888b0f1d04c60c4818307c206b415b862b051a04c20e8c3b50b460f8499081f91141072e22983b507c2232c37a86e311be225a07cc1d710ea0142079c0f301f2179c0e541cd85fe062c9d08453039603cc2f3405183a6419c14780d7039a0c8491d943b03460adc8fa820d00a2074437882830c92547a0e8c1cd06420a3c06b943b056e47d491d81a300a20834449917b01fe075c1f0878d0c46104446e82dc831b06343f581d0839b48ec0e68261284507360eb823506420b240c4923b22f61694147825b0ba2161437786df02aa073423581f7063e18fc8ea431f8c521daa164c5a50f95096e14780d703ae0c848bd923b2876068c15b825b06621f643c6425b83ae45ec91d80ff07c21e34460825b1126515212dc1d722f61e3437286f90dfe161c1908189046a16943e483e1035a001c192831f1dc6109c8cd91d504b628542b1428f846a075c1f081ad0b4a0b2407f83212476068c3e5828f240e168447986df200e0cc413091f511760b4a147c3210312060c91d80ff07c206b42e89423097a0e341bf8395051a0a3c44982610db21fc48e6943f118a150424f42c983ae0b24190917b2476068c39f85a10c460cc410788f310e61e32311d17b03ae23043c645a1864206248bd85a101fe0f843d284d111ba4754899862305b91fce13987f283a327840e844158ad22ca2164c3e1059203fc19081830312508c1bf88ca859308d40eb83e101fe) (q (ReplayFast.packedGroup 6 0xc42df80f700b5055e3988b00829f0b8469b407985c201e467541318a260adc15440f7861a03bc01882170a2612cc2a685450d7e1f0440186eb0ee61d9c3b687910a22207411586890bb2197c1ab874481df03dc1868031042e14ac07785bf03ba353417486ac81f3077407c82e105c629c207cca3505d230fa07bc0310b7e03bc02dc05b007103be1868031042e14ac056c1df1645016e1708afc80731b8456a40318062016c01c85d12442083c10680ad029e2ada028c04f032d00e605680310fbe014407780ad006203e407783e9007201be29586fe80a303bc1f480390dfe02b4018852b16a500e601880ad01de064402883e90b4a1f3c5d1806f00b613840b180310b4a00e43fb857d1d62383c07b954908221eb207cc2ef140d03be056803101d721645be40ad80b602b409885d101de06f40759221041e058c378826103c600c40e7823f033a0c040ab8eff0c760dec74b85a50f9603c407c40ef82c61bc413080ef04664e1416983851dfd08fea2d85ef070a0c049cc8626839f207c42241bd812e5002098c131015a07740de8add039b0bac56541bd815a077411f413180b602b40ee81e302c6169404b8131039a03ac0e783c52a1a2c940d3816f224e44bc0de40eb85fe08c416593a126ee0094075828d1119073e339858b039e0a242d484c30e6a069c0b7828f05ba236489781c7079233b42958cf285bb0e9c442866d1a590a3e6a1852b1aa50a26443912f19e239cc69f41cf987a14ac61c41cd83c6058c37b888328b629e419a921f04c21f341c283030602083c46f937f060a116a098c0ad012e016c0ee8163042601bc0d3816f02620f14a869127225e2c940dec505164504c605681e300b6077410985a50f9e13842c581630ce630ec6a783a70262487c28688bd084a46ea098c6c30df21b943bf88d9225e071ca2e83c919ea166c14440ad80b602b437892210ba20cd41078131029f3ac4488941082631694018805b015a17440f49221041e058c3788261066a0ea41ea8eff06060c040a740dba5ce2bd2056c051039e162c02d8163037a036c0e680ad02620e7c147897b05ba15a468c8177060e0d9c1778aa685bb0e7c2c585a90a5614a426180351b5a2a846b589c10cd90a3e88a828f0d8605bc893881111b6540c1778aa28263016c0e78051037a02b409888d905ba25ec2958c6685bb4454361950318d102b60ef80ad12f60b662958d4c839b016c0b18051037a036c443912f0262073489382ef02de0a3c83841cd80b601440de81df039e02b44bd8875039902b675881df0afa058c27080f71a5e552433a80ac8263239c897805b02c601440de80db0262449c0b7828f12f639cc062428f9d6215f40b184e101ee069c04e95488263016c0b18051037a036c0ef81cf0261036e1d980db03b7001c972413190ea04c20dec051039e016c2d281bd0f8a1f3c0ed82358922052a0dec0310b4a06f20edc1db0d161dd40b184e10b36076c8c6866900a611220edc163075215ac0ed8235243e0cbca9e820f0606237c4f542358df21b9424741db8e821b9413041318b4a1f144408130839f016c0e7804f0321073e02d80310b4a06440cbc83d03d1064602d86f702c6014419a8a79243e09841c283030602083c0a7c8f310a5016e0e881dd0062016c0a78b5102ab0bbc502414f8062016c05d81d081b70ecc17f82cb01b64e848fc80248177077c5be408d80f2148c6754079a5ce148c69e405b83a207740e8805b029e25ec03c852305de2a3203cc1d100b625ec036c52318a9016e0a781d100da02340ee805b017635e403c40bb93c2056c1d990870b0203dc05d40798b1627542d4888905de236c2008a8680b7053c1f485a503a201b4046815b039e1f2c0ee819713c2162c1d982c100b631ac1d688870b5206444ea405b861a07744f0815b240e03dc4ea858b0b4a34e42d48887225e449c0b7805b034e024404e808700f2137401290e9206e0284278895f2625053e0e881dd03a201b40ad814f03be073c3a1897a829f0744036808d02aa053c4bd81df0e850736443912f1ce6354449b88a282ab077c9c5414f829e27840e8815b076605540568191a10e160405dd42d03760e141c680bb0196264c9d381a682ab077c0e8414f80da074404681df271603dc056c0ad14d903de4f0815b0766421c2c081bb0176032c4c982d8815b162c2d283d70b52221c89788e71aa20f44a2e879f2b0a3b5c4ce408d82b6160c0fe86eb10c617bcab994210c062442036c06d01ee08d407b806d03a2056c0ee808d00a20a3c35d839f0b16053c2b28567015a1ddc67f8367013a3ffc183414f873e162c1778bc3013a069c0b7830713920dd41b3803481ef07340e8408d83ba076c3d5406d83a201b40ef81dd02aa00c402886ff126e03da036c155029e07440ad83b3006227840ee8051126e01b41cf808d0b0206ec065819105b1023616e85650ace02b40468cfe85bb228c51d808d006a24ba16cc087034d01b60aa81d103ba014449b85a500da1f14440844280db07740ad81df1a3a01b404e81a702de0f2c94589f10e1600d41ba4155829e07440ee89ff03be0bbc452414f83a2056c1d9815302aa27840ee80510e2602740ef81a70cba05bc0c98191224e053c8978817110e23bc305892b269a31442c080cb03750b062b4856518b10ade29192e7185d) (ReplayFast.packedGroup 6 0xa3c42888db02be08cc0a9416996a2240c0468c55138631a20afc031184a31a46f78c5480db0a14065807900620a245a8858b03320a8c03682910c16256c0af816880db032c0cc818500a216040d585a50f9a4ec46e5867d00d90a8e1ce8c210a62309a147c3c501f70a3c046406d806201b437f846501f50a3ea548c66833301e4065828505122d4401881990e0a0a448978817109e23bc14742918b160b04438419980f2032c1428b51006206648978817109e23bc147839d18490a3ea0b819706be02320ccc05100f20614065828516a2162c886819900da1bfa0ccc425033219dc9018c0d0a5e3042144c285019601e444388910fca2d4406580310512275c612428991ce032c0cbc2f1037e2ed4635819718610a160658185146109861e2858b006212a44438a3b225e239c51481c905be0b0c4e68a2481970bbc065416782ba06ac2d282970dfe39cc294852b02ce346474f8cba82cf167c130816709a23262141ce9f196d08ce2cd83f4819701440d58233019509860d5859f069a11941dd81fd02ce22ac4a240cb819606145508531151908fe0ae852b0a5236cc65e89411ae508ce14b80cb030a1b0437f40cb85de032a0dbc58b078a072406e912702de0ba42c081ab036e05743a786ff1ce6167c3b0834d041e320c2e284130dda1432107c6ab101242041f741b785d206dc37f93d1084a32ac2978c9a836f169473985231a123a7c65541a1a25e39cc0288db1196e273406240cb8196061402881ab00f2083c14b86ff0a5205742328a7b09a20e647299441120a06dc2ff91650a9e0682107c185041e1bfc546852f038908ae04e864108c1032e17780510bba1dcc0c2858104561bfc23285990332128433b8425081610c40659174845701442ee820f830a08362918a8c83f316042658b91170600e40e7c9050852032a0e6c2970dfd05560c2807902a906663b984650b0206ac2cc842f0ac220e42738198837b0574707849703f906b6394808e83432534241419da22a1bfa0c2c1dd00a1054687c90e108f23fca028c05115f9026e0c2815080a301e48f1809b01e201420cbd3bb0d2210ca04dc0790b4a026c0f4419183062362091cd39058654ba07cc12325a902de0c781a681372bf404d805080f701ec285409b816e04c42c580310b4a2b745768b1101f2159c2d484c5160e109458e852b1646026c593880923121ecc74f8707068e228a04dc52b16464b9c04d40db81b6367429a8d6281b714ac06d40b789aa2b7409880b703a22c9c0cb8b1d032220c20cbc52b0a524b9c5918b070137228c04d81cc8323510c216879683130c6c5da4183a25e239c0a7c40d28b904fe1af805e81f3221c448912f0fca449c4eb82eb02de03e2098c079156d03e602880f90636228a07cc1cd157903de0b681af0fa5023ea7683db0cc2009203cc1d703aa16940188079011e03e425c81d3095620248c4923b20ce0c8406b813f0312060ca1d802501ee51143e787a70822177c28640f787ca1dd40d687b301ee1c6c39083bd0a1a106477140f781ee235c75a40f983ae023ca2881d5097103de46b844c811f075c04781d50dfe03be8bd8670811f074c0eb808f03aa00c40eb8aa5149e28c4536805b05c2297c8338a3e811f023c56e40db8a5235aa03cc1d300f102360188c2481130bbc56e407980f202240eb8afa811301e40ea86bd13d101e60ea80790112075c56989e4811301e40ea83e915a6277a03cc1d503ae148c8bd86fe80b728ac89489d680a31b845734039835e13943b040318062016c01c867100a1016e0ef8031007219c455b4051897616fa01cc0310b7e014401c805b0ad2077c07c405b811201e402d803902b60144077803101ee0c3410b85bf05c21d0a044c07900b60c3401c815b076601440778031042e16fc2d2808d03ba0222046c3b30a261f2c2bc40898a46144c04490851022236c1708d3b011a242cab2407980b600e406d81dd061a00c410b85230072056c02880ef0a2616fc03c80f78de220dc91084ff0ba23ac44b8941104c2083c271838524f60a9c78582a30f61036e01c81dd061a00c410b852300b600e407785130b7e01e4604828305d228dc9738a2880f30a441748a2e80b7077c01cc051061a00c42df80ef042e00e42b4951503f22c4c0b186f11ca654ac0d0805b05c219ca02dc7bb0c12036c59640398072016c03c830d0062085c291852900a216fc1e680ef0b0e053c2e881bd02de071c408912f11b6221c17085a91a9e130c16e8d2280f300c43db805b80f200e418680310b7e085c02d85290a460b8402880ef15f62bdc37885d105923a5a044c2e114d1016e01c830d01de00c410b85bf0752016c17f8eff0a46078c17189e880b70c3401882170a460ea401c805101de16fc2f88eff05f6078c14283cd03522c943b783a706f22044739908514bd00e6028830d006216fc1e680ef042e161c289803900b617b4392816f038e14a440888db011203dc36982e52a062ed462386c3100103de1488c35080e1742044c3a90645016e01c8051061a00c4077821700b614a429185a50f96315437885d11d2e311a02dc2ff061a03bc018821707523bfc044403980b600c42df803900f316ec077405b861a00c410b8c6b25ce30c2028c0ef061a00c410b86710b7e169402d815b03be0774a0c863100a2148c03c813080b7))) (q (ReplayFast.packedGroup 6 0x8ba0c4c901051618420c2c1d5156d02fe3ba83e3017e43bc10a84770cd219fc31e8053228505fe2fe87f2809f24b40274023876e008a0b4cc190459035664a80d4817f02fc43c41558a260ad20a1c1af0a6d0146149805082630c3410b40ed82860c2a05ac0b501d901fe0218451227a13e403288350c0a01fc20f40238356008a07fc387064d03561c681ee815b17cc1014095806e136201cc0510072077c56e40518072014405681df084a2c8c2958b1c80a300e404681df00a22c9c3dd826480a300c40288039011a077c41e813101aa162c57683a3015a02542b4849316221094268814b032219b206dd58f0f52036a056c03903be2c1c056856900720144098858b03be00c407f8aec82a72f8400740ad8072077c5838039012a14d405640ff93da24a4265815302fe16a45938889291e0e6c5914095807202340ef883d1649023601c81df162a014404680ff0a46025207fc03903be03fc43040d58072077c06a40ff811a1594028803903be03fc098815502fe06140b4886f11f106162918b1c82ff19bc57341698f820ebc3d0949b108e19dc31f8984826300e40ef813081ff148c07f415584e600e206ac05113d9023601c81df0fd901e655d8219156901460f18039811a30ec0188051011a00e40c2807902aa03542b3858b02ba353429586ff222a383c10883fb14da02c426485a91112219c23d846307b901e601c808d088500e60468c3b011a01e406a8185007205a42648a6c82d32554140858b016227ea01cc039011a353a01cc03100f2023406a818500a204745be93eb0776160c2b38a6d099216a44438889107600e43348799199635440c486c307460bf40bf89dd052900e603c808d00a200e40c2811d27d603542b381970dfe05a45be8a6d099216a44448867110e239c89785a508fa118c6a8899d13764eea0cbc18500a203540468079023a2df45368d5112564b9c4438189a25e023403c8a6d19e235444e6859c82d302c45364155811a01e45be41538b1619bc12240d5811a00e4696408d833206140aa80d5011a0e740b4408d811a06140aa80d50062289c2c58567099206742d4408d81aa05540c2803102a61c1401c8c4f011a05a61e2858b032e221c448912f0fca449c0e489d7282e05bc06e8c3106d2062425c4153833205a40c281550b1603540cb88910fca275c0a941978ace16a42648a3082a7221c473818502aa035402884b902a6065c1308a368333035401c8c4e82d306140aa83c50b16035401c80510062169460f8a270ace132413f8d390b521e2406e888702a644bc4738c2b224e0b7ca9d816f0d221c1c0b48da90dfd05a60aa858b006200e406a8c1f0ace061451384c90b52221c897912700a209fc3c48153185605dc4e68c1a82ab05a406ac15505de061406a8aa10a6a07120aac155030a06dc0188051007203541778a4f05de159c2c5819910aa21344ea85a883330b8417589d7147e28742de80c481ab035402881dd0dfe0bbc36040d582aa06dc02880d5033206840c282ef0b1600e40188aa312aa1214261958f0c9208aa0dbc039030a0bbc54341a187761f0a0ccc05104a6014429182ef03ba2a320b3c5331519054e0ee813a829f148c5c840d585de061437f814f0d82054c06a8aa525ce0b840b38401147e297c4e688d882cf00e454340d580a2057401c83bb0dd248240fe850d0c020124170868901aa49bc32d8aa525ce28fc52f83db27e5054e03c8a04829f061410686fe81f7148c50040cb8a4635d2036c52914c900e602881ab00720a5c03689bd0073032c036818500a2160437f85230a5234dc01c81cf1a45032e0368c3b00da061402881ab01963534298852b039a34da065c0fb019601e403693eb030a01440d58031029e054c6658d4f1aa20e8c2b485a90986132c69181670dfe0a5c15085ab1a6d059e232806d1a9e15a40c2805100f2148c9738d3719e2057433694412422394c1cc88d90a9e1bb48b289cd0905054e0a780fb019601e403693eb0062221c444912f11b644346a88ccb131e353c12283a30ad237bc26184cb1a6e19b4691414f80da061402885dd1a6e14bc2918d23084a1bfa07dc07900da2df2065c06d030a29b2036c0cb050a053c0a981990b4a01b43e782e9011a06848c48c1680db0144065806d050a053c0a98199078a061403c877b05d203ec427912f02cd06761e288910fca03ea0ccc0cb02d1054e036814f06aa0a140a9858b05d20f14028815d019606142c08199109e214489788db224e07240db816f01ba540c3618c13041e142a0ccc0310b4a30944eb81bf1d3e30c20a9c06d029e0d5414284ed019601440d5807916aa15a40a98297169e161c0fc85a882a7032c03c806d029e0d540188b45050a169444887e505d2275c5a18e9f168d053e028806d019606140d58079029e06640ce8031184a31ac0a981a186d6319a0a9c15318d906763bd807900a206ac0c280cb00da0a140a78199078a16943e693b1037a1bfc17480fb109e239c11f956b18cd06660188b4516ae054c5a9414f80a2032c0368285051217740b481850332213c428912f11ce236c0d0950318d6053c361819c83430144065806d050a17740b482e9030a06ac0d081cc833300c46128c6913ae26a4896819682d301e45a8415f846212e20a9c5e5039901b6065805100f20a140368b5102d2) (q (ReplayFast.packedGroup 6 0x17a440b88ef27761a4c34a80e11066204446d846f00a200e41a585230e1a33644df80c71b260e9406c40c786822c52046c06f006a02340e58b26811b00d46ca87e10119020e0cb806f0a462a3401c863313d901be04180c701da3284037812312f62b92091c92b0306221a076c0351971031e03780350bd214fc0708811102e236c47780c70ef615a40a58d8519aa26bc41993bb074a0144386870f0d2603663bf878101931b3438f40c781c214fc06388331b0635f438387110e12148c29480391a0236046ba8d5907720364374857b25ba13d2063c53f006a3612041ca3f010603240378a950a562a842b4877b006a169453687cb0116048c5a6958f2a061b0c1728e971439020e51f808315462a840638a6d0193077c0cc40c7950e00e41dc806f152a159c04592e70a46048c546958f24121ba433c82e514be19fc39488011439022e01a8aa4810701bc2958a9480cf1aac1f191fc806b00d403380311e36062400f85a503d200d401880670eea0f8c87781ab133645140418031050e0f8c0c4887510121aac2e94083806a00c4033877503560f8c877851f003e000c1d883d901920b1c0414035803e00e401a8aed069600d452780670a3e00d40458ce70ad206242d28f1b10123a7c5b68cc5276a05dc754875106e9022e00f8067006a01bc01c8423039a2bb2041c8090d560512033c01f006a1e2403382e90072022c1a58083006a1e2403382e5143a081c910852302cd022e03380350d461e22041c08300ce19c44cb80830ce22812041c0350f12019c33881890072020c04586a322ee478a045c0390696022c0db85670ad2360a045c78900720d2c443912f210a1b02041c03901060d2c01a808b12f20632045c52b19c9020e01c834b0106159c2958d80810700d43c480390696162c03383c3036e221c89790851ce6071c0b78a4f0252297a033c01f00ce065c28981c5006a0624665852902ea020a033c67100ce062469781dc80cf07143388189018d00d6033808b003e00e478d803510f627b2045c189006a2bf2033c01f02aa00d600f81d30072062400186ff0b0e16940ea8633006a06840e8839d061a078c2b48067140a02fc2d4888911b61dfc17486c316c647a474f80ed0a3d019e0c480030dfe161c1db8035034207441ce85a5027e019c17480c507be1c9474f80c1031e2332033c035034207440c485a5018a3a7c0338a3f2b1e022a0f1c18900061bfc0ea803503422e942c381d1073a06242d2813f15460ba414180c483ab01bc0c486ff0b0e07441ce80350312169408e8523172204fc6828e9f02cd074600f81d303a200d40d0830d0312169401c8633037a07540eeca6d16fa322c1eb866e83ab20248c4851f1d3e1d7407691e883a301bc0c486ff03121d0a0e7c52314d100d600f8185031201bc0e7803500722a840e68494839f007c2958196839b0eec0d581f3050e0f8c06ac8090d56035416a418f8cc221f40c78236839718cc01c41c9868200e20aac18923c501be0018038806b00d40c48874806b00d40e98154806b07140378189003e00e400186ff0a4614ac0aa81c90c66127400f852b140e290401a808a839332a41748a8e82ab07140c4801f0072000c37f852b0392062401c800302aa1bfa0e4c2e915d107160c481bf803e00e400182d90dfd01be01c8dad0312007c001806e837b34bc9c586330ce506de2c3852b006a16a20ced4cb04621cba0c4c68d0311066658889ed15ce14fc55b4197869600e20c8c297162906260ef80390666007c001823482ab14ac4f7414581aa165a097c62106b5031e2d2811d03d103062be94ea817f13245c440b58e461daa04cc37d2ac1020e69b85231a7d019e2cf8098803f078c0ee8afd00ce0e740ea8ab70b160554592836b1646007c0418b11016a2b9c2cf81d1011613145838425163a04fc45180998e4a183c34f86a50dba4b7412d408b8ad21dbc1e2858b03520e7469c85a905762224448837911b61f94922830f282d020e01c80c703a203044828b1d0a522c1a00fc1d5156e019c0aa8b2506d62c8c2b4830d007216943e58b27003e2b9c0918b4d0fce37bc9228669162a1b0c8ed8b11098a1bcc74b8b06803f15a41e2858b073a00e405f85a901062c4426280f1160e109458e813f1146007c1b483ec8107130c01c8287018e03c409780970106022c0d280990346129441284e5028a026c1c292aa82ab075455b8067007205542b383531621055601c815507a60616591852b104e2c720aacb2702aa2b9c09183531622131458381cb073a048c2628b070772162c09f85230a56228c58a8b230af6482437480f50cf21bcc394880082ab162c1ce828704462c4405f85a9098a10f458388a3084a04fc58e40bf910e28ec8c588a2816b4e8c01c40678072061457680bf164a0e84033813102aa062405a859f092204c42c580390322228c0bb83070a460d9458a87f51595019e0c280bf164a15a401c80671646066c9d18b2680cf00e49d1803915da019c4518185017e2c941d085690b4a1f2c59392e711ca2c74922826d0d86109430a4189964a15a401c83b10b4a1f2c593819b02232c8c2918579162902fe57680bf02620444248412987be062499b4111807202fc09883d9164e4b9c451821d022102fe01c80bf02522c9c45192e7163a084c13441918bda09040c786550bce) (ReplayFast.packedGroup 6 0x352a028c02300a201ba03cc58f00e704fc687406f80b6017e0018ebe80b7000c6a240518006008c2e3801f0a3e0f8c14383b70a2606ac06a404f8f7e097201cc36700bd00d6001877c806337bc545402380062a6200fc01f03c2000c659401f83c2007c00182e91531007e00181e103be3512001c04f0ad201e40378039018e169401a803100a201cc3bd87cb0336007c00183b100460442027c07900de00e4018801f0006031c02880730762008c01a85a50106013c51588ef109a148c49582f10a56016c3e58b190af22ca202dc039006201440398023006a16943688b0f06322b1a027c03900620144143801f0006013c1f0805b1145020e00f808e80f300e4018805100e602fa02dc3b1123a39ec0c58637192a4cf2027c039003e00c40288073010500e60118aed003e031c29480390006024c046802300a2013c03780b901760e9402d83e907aa075c583856900a200e414384d10732241433686810cf6033405e88d9035a01e202dc0bb011e008c58383a5018e02fc02d88a30ad2008c02884d120ce19b44e08ab6817f008c57e40b9818e148c0118b14809f031c2c3808d00462c4c037808f009e075c44785a9110e060c55b404f818e01bc04780231626161c44785a9110e239c0c180b90072008c0289067009e2ac2049c0230309023604683af00a20f54a588093018e14ac04680bf018e008c57992e703ae2ae2046c01f012601bc062808d018d03160378093004627940df8023006a00e4063852302ae2bec47794bd109a24ac57c4093803e065c2948523004600e40498b15077215ec374920901ea19e439492dd04b62c1a049c52b012502fe01a8dae8177008c59240798046014401a88e7030201e205cca2b1145024e0118b22811f008c4f6408d80b6228a041c02323c501be011808c80db119489c402380da040c0e98083011e008c0e5806e8047024c0e980c7004602e45c683c7017e561438888a2817302ec04983c700a200e40e98023171a0a1c1db80b916d6132417888c729ce2cca05cc1ab017102ee04980c70072074c0118b8d00b60314027c0bf0175008e01180c901260f1c1f481d3006a169405f80cb0ace26845b5804f10bd032e01c81d3018e5614295871116ea24b45b440c98126031c02d8023114502ee1e38051118e1a4417894cb167902e60ad92e5000e1202049c1d30175023e01a85eb010701b404181df0396024c06381cb011e4b9c06280c700720144a668523016f0bc45fc40938e86031a047c0c7006a148c6ca408380da024c063808f25ce020c2b38d00812701b40498083011e00e402894cd05e2195a049c0510072077c0368083037a27c409580da811f020c2b38039018e014401a89ad133e077c0958d31011e340c739852b225e361c427892d13ae335a047c0db0071020e063808325ce0314041808f00a20f6c0638039050e02dc04984c90195024e028952f234234e2011c02300a1023e063808325ce031404180c707a2161c0288039050e040c00183db03be0f5c2d49585110e1c1c897949d28ba08ec11e816f089e10d4330808f012605640d3408b803200541fc40838116031c06480b901b203840bb83750a46132404140e1806a346a064c0c90116014401c8287076e06ac01a83db12d20384674815b03b64512070c05107b6169401a83e90f96031c01c8287073a14ac6d88d851b5e27043c084c9248a19a469c82f10d860abc06e8c0702fe1db2064c08b07d2031c01c8051006a169401180b901b224b442f80c881b300d43a88757198d03260818039000600d46c640b98b0e00d41ce813f1a35008e2c1803901b603d4011408b806a077c6a840238072113c2c18773050e00d42d283db0286036c00c85cb01fa008c13187cc80db007c06481d3140a022c06392e700da02dc062406d818e022c9738051035600e40ef806d017221fc2918a5a8173148c525406d83a6031c03680d901c202dc02d80c4816f00e41db80c1017205742be8051050e02da070c0c701f6031c02d83c7073a00e4028852314b653341f68369143101b606c803903a6031c0e7806d13f5036606c80c70b0e014401c81d3050e0edc01a8aab14120e942918a930afa077c0ae80c114e602e409f8a63016f0f6c04d8019274e02da06cc0390b0603d406c80c700720144045805b1146036e2278583050e0edc0d583db028625a40fa801911e608ec07e859681b3077c53640c9803e1b04063c01f032d023601a8b2680a319c400f805080db4b9c1db80c10172057452a809b10fa02dc049806c80df00e40a7834a80a301440378b6305d203aa037ca0500a3014401883b10b7e04c41e6806f0bd214fc40b88ef0a4614a404192e7270602340638e6516463bfc27f82ff07d5031e29182e91a6e077c58a408d80620ec46808d750f0a3602041c031006a36146ca8e65164d01be0288131006a2a949738a5f05fe00c41d8852b15423bfc106405180de01440cb8523194e072c573405180de020c2f4881711de02340288569018e00e40e5834b079e52f459240c7909607244174051810617a440b88ef011a4eec0708833102201bc33784cb018e130c34986950ee2162c0d480510072072c1a5870d0a2a1f6c23180c90ee61a0ca5e8ec301b5032626188db0192339c66787e30cd9032646d83cd08de06a459283a50efe1f9c0f880c8818f)))) (q (q (ReplayFast.packedGroup 6 0x3daa0dfcfef03323fca03cc231280601e430e861b059d06f62ca92c123e1057608188f502b906ee31282f105da30ea0dcd1630402070205bc0b71a6d06de27783430c321ac43e888c922fa496c4b28243081106ce2c991ca82ab010c20f802f0b9605520d6d2830ffd06ae021811a8343010c20e819d8ae2086a0aecbdd02ba008a0cdc841030a060c851824920f502ee21b80ba825311040944199887e04a203ac0750251065e2638128831f0ffc094418d888e04a20c5c52d025106262928128830f112c0944185888a04a2037c61300dd0006125800082d305a452240fb88764ad2065d35b0195017602e80fa800f0e0c003414b82ae54e2092c1b900050136026841f084213ec40a40cf8dfe0ac40a540b580060794001851b05b612e41e98003016a0af43dc84bf095e049401140b580060fc41c487b9019e166c39186af016a14042a3855709c20db20c1c4390251033e00187b9019d060638e889880a306bc028417f90f62bf20bbc573000505d62b8800282830504aac41678b2a000a0aec2f105ce322a06dc0db001b0034230812882b704a4329800c82b311d48c241578aea000a0aac065094e03c421a414f81b23f942388fe6828f0ff4094414583ce000a07ec46509a616543558809098203f44b941298252000a0a1c05f004504fe23287730ffa1a0c1dc922f252603348f280d482770764001413183c2000a096c5472b2104ae2c985c2823b106ca87811c825307845834123a68a559a08ec6e70c71046e20f851d083903fe89e86050daa4794233841e80df49a412c92ac80b70a1c0334035811a03fc6d686cf1b21000e08d8003020600d402d806e8007000c011411b83be01ba088c0ef03d103fe36486cb1b2501462b9846500a103d607a896c81f7185c29e40f5915a01349fe40f18ae22522000c619000102c60588adc81db08e449d88a681d752bc33340e78cfa252a072c431013d03863eb847f0839037e303848c81b71934213865281b342ec86184731fd103569c9841d227a1de205cc0b903c22c42068c3c711e1008e01181e113d9033e79682bd0e461dac3b385f9054d032ea87854a8193565462c40c78ae64a4a019c03310d60e4c1c080530cd22ec2003c391000e0caa062c80d1319030e0b5908281831d6c060407d89e601f48da80be80030cf435880d10e2e0004468923f0931000e00185d48183000c71140bf800614e205dc003099d02e60018d7e8127005c0ce93b322bd02360018ce103c22bb200bc01706920b2c1634017a996005c11882090382492c2fb809104f9005e04680c3002d02361a4808d054a08c413c808f814a046ca57408da9960d24118828701e2029433194bf24c252bc4538209249617dc13e401b803611b4072408b8fae01344b040838aea1efc2da404f8aea013a03cc17b0ca501ce13882d4802f005c4328301133501be0018b2080bf000c0f285d480b7020c00181e11a8a078400b805e806300c44c590cd0ea6443a018c6c30e96262c3ac90ce803f01bc6a6401d89164d6a00cc5510d6d005e0ef8003003e25ec00b81e1003a000c00b80190062016c0f082f51531016e00f93d112f500c600f897b086213ac00cc00303c2005c00f897b00320076391891901150066001801903a6078400f897b002e0edc4c880c1086204042368031003a0bd40018a4d147a29ac54e8a9f140626e4545401d8b3206ac3b9858301ea158421784e7097e097400e80de80630edc00f897b0032005c0e989910182166406e81e1023a00c40b78023097e1ec41df808d000633246a48b7b00e6203c0e14031803e25ec00b801903a604741db8991018210945ed859903c20b3429084b10376137c0678147004602340018cc91a9234ac69a8d2100e615bc1fe86cf09ed006600181e1002e007c4bd80190126022c001809300f200640f0801f12f6005c047803103261f54911805a812701e40f0801f12f6005c2cd8723011e016c0d1819f030e3aa443e84dd02ca008a047c01f086225ea045c72b00630bd400181d303c229345358a9f14062974045839d11ca18cc018408b8006074c0f0801f12f629345358a9d153e280c52e8a85073a23942b78031223a4912018c003149a00c454e4079803e10944bd405b8a42154416684e9011500660e9801f12f6005c2c183f7123203d42a1805b00f210c42278e13003101e62c180f512320edc1f38599085e2274290405b8faa01c43168e13036603fc9db8018803b1b6c3c18e7503ed005e0f0801700f2008a00bc0230006023c2e3800300b6157400f897b076e06ac0f9873b10120d8c19c87330e5a49e4212812d01be24ec3808017003a13742e085530c0e027c96280e7281242e486090cb08e22fc2047c00303f5016e02d8023011b000c7a3401f8006007c0f0877d01070784011407980061832039cdef1a6d007e0f0801e80df0bbc63340518b2a158200fc00319c2077c00f805b00a2074c0018b9d00060e9403c401f8006007c028877b00463a7c17a4051800601bc3cd805105ea2a72028c00303a62e74001806f00b601441ce858d00e5014602d805100be008a028c01f0b06020c028406f8006014400f806f011a36ac5cf8003073a163c74f813f1a2502360e98003003e04ec1ce8ba10b1e023409f8d14811b000c09d8a9f18ca160c041c0f501b501be0018d490276) (q (ReplayFast.packedGroup 6 0x10c401f85b1000a01b44f1841d08da009418481a5018e030a01fc003013610c4002803f004a06c423680f0807f000c2b8819309c2058401f81a6816702cc06d40c98ca60004064405180a2061c09490ec8193031c097864a818f194c0009160816706340c18fa8815f003407f80ad815a3c5c0c38dd2815b06340c28dd681030bfc0c986d725ca07940f385b924fa01040728373097101660a390f48077065c05c4001815a020402c85fd0bf617dc2fc8247000243c488d909100761a6c40d882310ae4aa405784b1203902be12384af222e01748588275080a3efa000c0810c8a016405685f70bf2191c2fd85fd048e12c4257800104ea23740578fab20fa404c879810b005a0b0c22a40af8006134c45680b9028e36443ac81108003091c13c82d70166440428980c7000241ac85a83130532040c60940018192000430b805d015e08a43d3833d2045000688f9093203e0004113912106761e9c82e40c9905220ac8d988b11aba03cc84940c7a14a404c87980f310920172057c61700ba4c0c80240ad8c8e020402c85fd0bf617dc85f90d720ee091c6ae881b238202b413a81291f4102b684f80f3095e4362040c05901a6432432285f901a6016400185fb21d2441cac984ef0eb2364202cc0030b660162034d1bf2aa5016605680030bf217dc06c80d30bfa17ec32386450b96091c00780c7019e0164034813f015e036c34d8823255202040bd88dd053222b408c80c88103438c0408fae80d3025c01140598c8a191c2fc85f70bf617f406980ad0006033c0118059024e01a202cc05f0c8e17e42fd80d301b617f402c86450bee02b400180cf01b219940ca40598526178432385f90bee17ec2fe80d3015a000c063800f0b9622b4acb850d02824404aa9813f0b3e13043d188dd2202048485090e71f46186419e80588243237488081eb007604a409087531f5e3ec47c781b71ef5050620180688243167c26091010f463eca081c6650119033e09087bd0206031c06c8141115a15c428680cf0a0e062c0b089590929050605c81e1162a051c87286650069048608180c701b2048405c81e101ae02c47fa8ff71fde13bc25a4121915a14340d288dd04f102b606985fd0bf617dc2fc86470c8a091c0018121028202340a587c707520cb417f83590b66000c00780c7218a42dc86380b9028e063c3a580ac8283000c32380d30bfa17ec2fc81410b66003c86281a500c1050600185b3027f42dc0948f9881b7036c8724121800617dc2fc8645024202340a5897e8243191c2fc85fb0bfa034c00185b3001e0c4c18890e5206a069406d411998d21b1c63341119f8604a487a41078b66000a079c659057e185c34c40e182ca008a06dc1291f6103663da9284815b1ac405640d38c8e034c05c8197028500063a6800081a717dc2fd84c3019b031c00140c38b66003205bc1b1004902be00793bf00763e8a03cc0d902b2053a03ac39f15b901c603891f300d501c62b8857d022101ae03590e9031a3eaa035c18302523ed2031c00303ca000c2b885470326151429081570b5e15cc0708063001a0c740d3872b03ce0bfc2a6806b00e20484196815b00f20ec425c406b800615c42a381930a8a14840ab85af0ae60384031800d063a069c39581e70e0e1e4c9f781d9008e0bfc2a4952124fa0dec1c380f31c0e035c5a48169106603748d784310bcd018e00181570ae2064c2a385450a421cac0f38573008e0bfc0d290790762035c4f0806300cf0244032c1bb0045018e032802500b750ec25c40478aee000a005c15d0016016c0dd400b8006078409d800b0206109437f814105e22bf2022c10f020e06fa005d19b008a011c0a281bb00c6059425f815d050e0b541c2837b07c6126c156806b001a002c03386830f8e5322035c14502ba06ec1438045008e018c0b284bf05aa126c0018653210601ac3c5816a80d705140ae81bb050e0114023806302ca12fc16a838506f60ab432980672352000a033c813268a249c99d4063828a05740dd8287008e011400181e10206018c1bd950b0559018e08181bb02ba018c14392ab229a542402181b903362b2a031c2870b724a7c03181c1055a027c1dc8043235205aa028cfb903323eaa023c14502ba12c40e24045820604ec0698003028a0784028804501ba4ef406b8663242e019c05784c300ea2b2a022c0d30206000c0f0813b00a24ef406b92610092011c09f800d1dbe011425f821e808b000c081813b01a605140f080510b2a04fc06b93bd24c2011c02480450cc6485c033800d1dbe01ac2da8575018501ae00680030b2a01ac2fb80db0106030a035c00d02760abc10f837b215e143405b824d180e4a5c59e4051828a014406681ba80a3040c069800300d6014203ac2f100ea2df408c8d508283301c5eb92e71679014609f80a5004a00140a08050827f00f48a640d38206034c01e931681a705140ae81c5028a000c0f081c3037605749d28595021e042c0818dd31baa511c0698573119e04fc8cd87c71f1e1d1c0de8251001a09546f186130d2e215c7d7889b11d106f627e82012525034ea2386a9050e165433180d3283e056c006837b0106030c327882d2911034e331804926b6034c0de80a901e1070e0a281c3022e05740e28129030e404427e9014838705140ae81c31ed207168cd84688387060c0c28f6709fa) (ReplayFast.packedGroup 6 0xbc00d84bf0042009c0cc8032804f0274237802f032e00840988001012e0244a5f94af004e01142dc90b7025a003c0b6808d062240c2022c001013a065c87190a10bc642dc3ad806f0346412a013c09d033100860988001013a11bc0178197003612fc04b8091048e054401390e1202a52fca57818f028e028401090a70b7204b40078d5d02da07ac40d9033034604f48274021813a006409890c10346413c19d8aee80370274237802f010e02440008131019e006c04e8197012e021c2378001026252bc0df8151033202c4077802100670114808402188de52bc08092170382126c039401b832e11bc010846d098202ac163808f037e02c445383ab02fd00360678397006606940cf8161257618a42128005025e02bc00680f50862006c3cb4033884a138408e839700be05d4002812f024e0484056809e8003033c029803b000200cc27094252b06036c002812f089206940564033807603f401984e7085e039a07ec0cf007605dc05d8053028a017c09887c7023217dc3008681001a00cc4b7842501fa279c00c85d6823300ec08c803309ce0a7a08cc145019e00ec0bb80bb00a61f1c343803b0276017c09880330272109407e811880ef05dc0d8914e8077017c0118077084a00ea03bc05300ee10940974077800201dc0298131084a49d4a87800d04ae2c5a019c46502ee017c0678431084a0014019856080ef05d427084252459000602980cf0bfe00040a6817509c2039421887830d1648ac34292530762058c03b838f2ab9053637e817102ae02ea000c5ff00a6033c0bb80d908ca1e0c1cb8b3723021bec27386b7084a1abc00080ac828304c455b4053827604c455b814102960e840a182ef05e219a40298145026205345658add02fe533445188e529fe15bc2b681910171053605a8131164d052e0a2813115f90506067808302622c9209fc4e10239002e0058022825f187c000412d81ae029c895412b8bf21e443b34027a1d6060c87c4003804e000a093c1ab0005048e0aa800282430674001411f8342000a08ed23d0005046e0d98002823306b400140fd81fa000a088c12d0005042e08d800281eb03d400140f181e2000a081c11d000503fe9c780028107020c001404f809e000a045c08b000503e64c0800281e722dc00140ed8536000a072c3610005038e17c800281c305e400140dba7fa000a06cc8cf00050356281800281a7234c00140cf8b26000a065c7b50005032626d8002818b134c00140c38f7e000a060c7b9000502ee2da8002816716c400140a58b5e000a04cc5ad000502061c591a280e312bc29d40679032000a032c3510005000632980010c95018e8ea80132081018605d869d01c5012e2128018807f135c001402787724e348bf893b0d6a226200cc1930006009c02080c903ce134c02f801907b600fc14391a2807f04c402b80652876169a00cc003004e16bc269805f189a064c39c81e70b3212e408f803f07724e348bf893b0d6a006201fc05f0006079c01f815d004500fe001804103ce017c25c84a30326000c0138041019200fc26980cb00be313402881a50612047c00285af010e52ec1b980250d1e11b44f187488083000c01384d300be31340c9873903ce04c439594b50ece17e432793cf007b05fc011402783260184a50804b000616640c9803d0e5614842ad809900c2121c3c581810faa1ce401f91a9004e03143b4800d069e0102025c193007a1cac04c800300c2004c00a85e7010101063b491bd0381009e0c9800300c200f424391a90e5604ac3c58747004e04c402f833700ce069c006804b0ec61a2c02080b300f2018c9ab800f04be4352033c00300c2079c02f806680c700ec01140418d16008c56c803b02a500f6030819300061ce401f81e700be01c40488043008200f48d48063014a1f1c03281c1081e1bf413740a583261cdc3c388091015018e03080710086000c01e91a9034a00fc02f8599032616d42ba80630192030204fc805013701240704071832603240308193090e0032030c431000601c4096803f0326018417f809b0faa1cac62580990102048c0d280c30ec6116204dd3ef000604b40f3819301921f1c04d83b5034a020204dc2ff000604b401f81930186146404c812280c3000c038812d007e079c02f80610f7e026c04f815b01aa0ee4032409b8326000c038806109d2009427381e700be033c05280ab01360ee415980ed05e5033e001812d0f6a1efc2ab803f0b32064c2608519279e0d6c04c80f926ca173449f409b89720b1c18d406180e2151c01f81310ab2155c2cc80f7000613a427381e700be064c03082210faa1cac0d38099013e47ac9e78769237a1c0c93f8e43029a12e2030c193019200fc0388547026215642ab859901ee13a4012800303ce017c0c9806112c202f428c81a706b6057c04f4061807e1a3c0388547026215642ab859901ee017c20e80610a3200c44f74061801a00fc347805f0326026c3c3803b0b72003c06980610119026e001897f025901c62188071013606c4063c1af004901c6001859903261484395803f03ce017c46785b5083a018c03881a5018e033a069d0fb03324392067c8cf0b3216d420e857501831a3c06781950076432481b90e9018243fa067d111030a441a063c5990326148439580c680e301c4006409b800616640c985210e56))) (q (ReplayFast.packedGroup 6 0x39405d817723e5002e06c80628007002c01980030022014400280c50032003c01391bb11ba00843f78013030e3e247e180851ef1004e888908d010a40ea008cdeb030e3ce2007c0c5003225aa001c00b00a2017c01980130a2e262406792bb0022122400e8003001e031448d400f8026145c02887490116003a009cfc5030e444a007c00f030e3f0c7c48f790ff201f2007d111211a3ff481d829d00f9002e0058013094e03148eb84b100be003c00d84872026008c02f8131002a04140758ff0803700146f5801b1f55002e012800b001f04a400f80cf025e00cc014875f1f423f1495d833f018a010400740298252007c09780051bd6129c05289e30ecd007e2588f6f00be00cc46e91d51f2a03142578fc10c2e007c28b8fc502620814331824725de3d92012c0c52081002e02f80331f5612c40979013018a12bc0a2813121e6002c46e91d50dfe4294331851703da0b147f890f700520414102802b0146091c19d817301d1002e02f80c50262051425381671e2600140788431014a1284012800b00ae016a005c0051e26278c7d5812f0526069c87b81310e8e001401980f7217e002c3b3830d06520cfc123837120fa210c01681fe806700cc82980c50066414c01f803520ae00cc8298e911d2606640c3904d02463dfa01ac0310066414c01f8f7f1d223a4c094904d23e6018c0ba94f8806700d482680d90066415c01a904d006e03642288f7f01c64c248228267007a416c7678fd50226018201ec0d9006e00d4826845100be01940238f7f098602e40118475021a3f5417b9004806f00dc0c29056806f036401a8033209900d601b803508ae060a01bc0d920ae060c02f8035006e3f54011810f200a019c0474037822a03ea01ac05f1efe045c01140338986059c05d845d0bf6034c7bf80491faa044c0a1403180024402017c03f11b9007e0a282b8801315bc17494ff248a470c2e493a88007002400181071f7d000e09480028013000c0c181291f5d001e0bb80c52525000e004801f000600c4003817702ce031423280d5019a012401785fb0c3e546c02689492aa6069a003c01f000e00c67978f050bf62482003c003003e002400380c9094e12c40198027006210bc0788035003a1f5c8f9801900d23fec81c9019221604d404c810509e61d2c3b28a8e8063002401391bb096212bc46e896b00c6093c0108030806b002401391bb0962129c078801d0fae47cc7fd9039211640648859055026607ac02a831712cd00ce003810721e1001e0018007031a438a003c003003e0024003803301e247cc017403380c600ba018d08b20324424855910b2072017489d8136800f12dc001801f000e00be0c690f8800f017c04d90408007007c0048fa71f6e37742fd80070836107c0ba8013009247547b1894909c22014253805f1eda000c7d740078c3e17ec6ee800902ce031423280d5009a01247bb8421055613b408d91e51f26017c4c495530b6e3eec0c58f7d21123e741238006803f00240c38fa71bba06147d7801f1f760314013c91b02ce129c8f2401f830a3ebc6ee862f0012007c09a84ad0f4e3df406291bb1f0e129c00c88dd12d6093c35980851eed007e0c28faf0d6203143aa81851f5e3774317800923763e1c00f84ed02ea117c12780951eee00860b384a70d65007e8dd8f870eaa06147d7805f1bba18bc004801d083a1f5c20d8f6300263ddc2e584f3062e0254123824f004602e4046936101da02c200dc0f123e500660528588801f02e40a38d048017194c09592fc80030004212801900be051400540038212008a000c0030002031400740018006031404e800302ee033c0028087106a0b440008091028a017c01080d500fe13a428c80250ed200c405e801f0045003e00080cd0007021c048809d001e006c0128003020e009c3b587270eda0064098805f005e013c09280d727ba50ec94c402f8066021c048800f0036009414681070006009c3b58081005d00ce001800f020e009c3b681a5013a0244085813f0032051402f8807097209ec10380de804f003c098814500be09d4038803c800f0c543f44003813a04bc02f800f000e02940838091010e068c0988145019e006c21780250006009a003c007001e041c0d2809d0122042c09f81310d1e02e4019803500b22c5a019c1a5013a0244085813f000e1a3c0078019006231fc017c0a5010e024400d84a7016e278a00dc0a50346069406784a704d5001e04880870262051402f89e1000e009400d8026800f021c04889e1004a06c40d28007001e029404e810b027e04c40a2805f019e11b42b084e7004e081c19885ff0df610bc49d402781ae016a007c05f0046069404e8091021604fc00780b88043033c03b80c700d9006e10383b124b20aba007c09d08de00bc04b8091048e00040988197003609dc0a4800f03d600840c78147004e0a4c36281c1036a52fca57808f014e02a4096881b10420284157816d23560ee4019900d205a068c09e90468067144c05f87470ea61d643479107220a02cc4f14027813a04c400082470122025c237802f032e006c13b8021028e003c00c851301ae054c03c81b5185e05144108c3723560d9c05f402188de42dc0108fef038202c2010d0e3001e0a640f594bf295e023c09680a1202205b481880371bfe068c40d813d2095006e04e819708de) (q (ReplayFast.packedGroup 4 0x462459285f5162a1ea4006803f0009002e09881450015003600680138e8e000609d8000801705fc0a1400985e2050a002c05f1899000e0b384c08003017c0a1814b07d2006c0a081310002029408380c5007e0014001816f0016002437f8149237d00260a180b9078a0fa42c78e6f1022205c46d88ef05de24a45938add00122c9407f80131629002e01f80b50015000600080f30031000600c8001000f050c1788aca800300740b38083164a017c00a83e902822c9c07094cd109e228c4ae92e706be1bfc0468001072e014c212916d1c922cbc003401582ce020c0a0801d164a2c9c02f81670742020c00b80b907d2228c00a92e702de1bfc2178181000200ec105848e803b02240a1401b82622c8a009c1670106030c3b9815700ca040c0a38012803321ec0a140158286517440b88ef1022236c2c88771078a06a40f880091649004e02f806500063c4c0c491bf0dfd003e0ba800e8023032c049400f8f2e01ec08e400b81821554aa980038006017c005800f028a00040178989254e01c43b5818b0945002e02f800b0006003c00081a5022204744c492a70ed606240c58d90801f00c4001400b8006002c0d2811101b2047a005c0c500060004021841f0b960d72001c00300d6002c00790ff031a3ee2007c187030a3ed2005c00b019e) (ReplayFast.packedGroup 3 0x27604c455b814502622bf400c8001028a001415c813115fa000c59392e70bca228c0468937000d000e0008145000a0ae42c7813115fa03e459283a1000600e445140038002051400282b9031600043558131028a2bf407c8b2510124624001836f1596004400e4003800200fc0a28005057204c457e83c50a4e257458a884f225e3a5406e800325aa04e42368429001d0016002804b114500160008013001604c40a28afd078a0d9c0028b270b221c2c0be84250f3a034404688ed06ee01d441f834500120894565812f226100160008131028a2bf41e2877501f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41182 : (runProg 6 (evenMask 217) (s41182,get4 s41182 0) p41182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z7035 u64 64),(R u1 Z3 1)⟩,⟨Z906,Z4777,Z906,Z906⟩,⟨Z1733,Z5405,Z1733,Z1733⟩,⟨(R u113 Z2554 113),(R Z6060 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3739,Z7541,(R Z167 u12 12)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4867,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1954,(R (R Z5528 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2779,Z6264,Z2779,Z2779⟩⟩,⟨⟨Z347,Z3994,Z7810,Z347⟩,⟨(R u93 Z1286 93),(R Z5147 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z5676 u56 56) u120 120),Z2180,Z2180⟩,⟨Z2996,Z6548,Z2996,Z2996⟩⟩,⟨⟨(R Z537 u12 12),Z4430,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),Z5267,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),(R Z6795 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7171 u64 64),(R u65 Z28 65)⟩,⟨Z933,Z4797,Z933,Z933⟩,⟨(R Z1762 u97 97),Z5436,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),Z6102,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3797,Z7589,Z194⟩,⟨Z1128,(R (R Z4898 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1974,(R (R Z5555 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2828,Z6371,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z384 80),(R Z4126 u14 14),(R Z7851 u64 64),(R u80 Z384 80)⟩,⟨Z1343,(R (R (R Z5183 u14 14) u56 56) u120 120),Z1343,Z1343⟩,⟨(R Z2238 u108 108),Z5712,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3030,Z6616,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z593 76),Z4583,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),Z5306,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5859 u56 56) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3237,(R (R Z6838 u64 64) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z7312,(R u65 Z64 65)⟩,⟨Z985,Z4823,Z985,Z985⟩,⟨(R u44 Z1833 44),Z5463,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2663,Z6152,Z2663,Z2663⟩⟩,⟨⟨Z286,Z3847,(R Z7706 u92 92),Z286⟩,⟨(R u24 Z1157 24),(R Z5075 u14 14),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u103 Z2027 103),Z5591,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,Z6412,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4239 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5207,Z1376,Z1376⟩,⟨(R u45 Z2303 45),Z5740,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3049,Z6678,Z3049,Z3049⟩⟩,⟨⟨Z742,(R (R Z4659 u56 56) u120 120),Z742,Z742⟩,⟨(R u29 Z1554 29),Z5337,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z5968,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3303,(R Z6880 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z7490 u92 92),(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),Z4846,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1870 u108 108),Z5498,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6210,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z3877,Z7742,Z308⟩,⟨(R u24 Z1203 24),(R Z5100 u14 14),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z6496 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z500 76),Z4343,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1415,Z5228,Z1415,Z1415⟩,⟨(R u109 Z2328 109),Z5772,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,Z6723,Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4754 u14 14),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1593 93),Z5373,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6016,Z2522,Z2522⟩,⟨Z3326,Z6966,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R Z7094 u64 64),(R u1 Z8 1)⟩,⟨Z921,Z4783,Z921,Z921⟩,⟨Z1737,Z5416,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6072,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3759,(R Z7545 u64 64),(R u76 Z176 76)⟩,⟨(R u93 Z1076 93),Z4874,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z5535,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6278,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z357,Z4003,Z7833,Z357⟩,⟨(R u93 Z1299 93),(R Z5154 u14 14),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u108 108),Z5691,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3005,Z6556,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4498 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1491 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z5816,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3198,(R Z6805 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7207,(R u1 Z36 1)⟩,⟨Z958,Z4801,Z958,Z958⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5441,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6116,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7611 u64 64),(R u65 Z227 65)⟩,⟨Z1140,Z4902,Z1140,Z1140⟩,⟨(R u103 Z2006 103),Z5569,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2832 103),Z6382,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z392,(R (R (R Z4173 u14 14) u56 56) u120 120),Z392,Z392⟩,⟨Z1353,(R Z5190 u14 14),Z1353,Z1353⟩,⟨(R u44 Z2247 44),Z5718,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3034,(R Z6626 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4598,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5311,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5865 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3258,Z6845,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R (R Z7352 u64 64) u92 92),(R u65 Z68 65)⟩,⟨(R u24 Z990 24),Z4828,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1837,Z5470,Z1837,Z1837⟩,⟨Z2674,Z6162,Z2674,Z2674⟩⟩,⟨⟨Z290,Z3852,(R (R Z7711 u64 64) u92 92),Z290⟩,⟨Z1187,(R Z5081 u14 14),Z1187,Z1187⟩,⟨Z2045,Z5603,Z2045,Z2045⟩,⟨Z2959,Z6428,Z2959,Z2959⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4255,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1400,Z5211,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z5745,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R Z6688 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R Z748 u16 16),Z4683,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5342,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z5980,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3313,(R Z6900 u64 64),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7496,(R u65 Z126 65)⟩,⟨(R u24 Z1006 24),Z4852,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1906 109),(R (R Z5504 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6218,Z2734,Z2734⟩⟩,⟨⟨(R Z325 u39 39),Z3881,(R Z7747 u64 64),(R Z325 u39 39)⟩,⟨(R u24 Z1209 24),(R Z5112 u14 14),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,(R Z6512 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z504,Z4359,Z504,Z504⟩,⟨Z1424,Z5235,Z1424,Z1424⟩,⟨(R u45 Z2332 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6740,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z827 80),(R Z4761 u14 14),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6024,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z6987 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7129,(R u1 Z18 1)⟩,⟨Z925,Z4787,Z925,Z925⟩,⟨Z1753,Z5424,Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6084,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3764,(R Z7560 u64 64),(R u76 Z181 76)⟩,⟨Z1091,Z4887,Z1091,Z1091⟩,⟨Z1966,Z5541,Z1966,Z1966⟩,⟨Z2787,(R Z6290 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z365 24),Z4013,(R Z7841 u64 64),(R u24 Z365 24)⟩,⟨Z1321,(R (R (R Z5161 u14 14) u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2188 u108 108),Z5699,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4538 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1495 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,Z6812,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7249,(R u1 Z40 1)⟩,⟨Z967,(R (R Z4809 u56 56) u120 120),Z967,Z967⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5450 u56 56) u120 120),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2648,(R Z6128 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z263,Z3821,(R Z7626 u64 64),Z263⟩,⟨(R Z1144 u88 88),(R Z5062 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5575,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u49 Z2895 49),Z6390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨(R Z1357 u92 92),Z5194,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2254 44),Z5724,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3041,Z6658,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4606 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5318,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),(R (R Z5871 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3263,Z6860,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7374,Z87⟩,⟨(R u24 Z994 24),Z4835,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u99 Z1848 99),Z5478,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2678,Z6180,Z2678,Z2678⟩⟩,⟨⟨Z294,Z3857,(R (R Z7722 u64 64) u92 92),Z294⟩,⟨Z1193,(R Z5087 u14 14),Z1193,Z1193⟩,⟨(R u103 Z2057 103),Z5614,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2967,Z6436,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4298 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1404,(R (R Z5218 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R (R Z5749 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,Z6696,Z3061,Z3061⟩⟩,⟨⟨Z776,(R (R Z4711 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1569 29),Z5353,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z5992,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z6924,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3710,(R Z7516 u92 92),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1018,Z4857,Z1018,Z1018⟩,⟨Z1936,Z5514,Z1936,Z1936⟩,⟨Z2754,(R Z6232 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z336 103),Z3886,(R Z7762 u64 64),(R u103 Z336 103)⟩,⟨(R u24 Z1218 24),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u44 Z2151 44),(R (R Z5659 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2988,(R Z6522 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z524,Z4382,Z524,Z524⟩,⟨(R Z1437 u12 12),Z5248,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2356 109),Z5786,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6750,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4768,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1648 80),Z5385,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2530 49),Z6034,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7000 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7158,(R u65 Z22 65)⟩,⟨Z929,Z4792,Z929,Z929⟩,⟨Z1758,Z5430,Z1758,Z1758⟩,⟨(R u49 Z2590 49),Z6094,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3774,(R Z7580 u92 92),(R u76 Z185 76)⟩,⟨(R u24 Z1108 24),(R (R Z4894 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1970,Z5548,Z1970,Z1970⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6360 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4035 u56 56) u120 120),Z7846,(R Z375 u16 16)⟩,⟨Z1328,(R Z5176 u14 14),Z1328,Z1328⟩,⟨(R u99 Z2229 99),(R (R Z5703 u56 56) u120 120),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3024,Z6608,Z3024,Z3024⟩⟩,⟨⟨Z557,(R (R Z4574 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1499 93),Z5300,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5852,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,(R Z6831 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7278,(R u1 Z44 1)⟩,⟨Z971,Z4816,Z971,Z971⟩,⟨(R u44 Z1829 44),Z5458,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2652,Z6140,Z2652,Z2652⟩⟩,⟨⟨Z281,Z3825,(R Z7691 u92 92),Z281⟩,⟨Z1148,(R Z5070 u14 14),Z1148,Z1148⟩,⟨(R u103 Z2019 103),(R (R Z5583 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),(R Z6400 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4227,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5198,Z1366,Z1366⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5735,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3045,(R Z6670 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z715,Z4618,Z715,Z715⟩,⟨(R u93 Z1535 93),Z5325,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z5958,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3296,(R Z6873 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7390,(R u1 Z91 1)⟩,⟨Z998,Z4840,Z998,Z998⟩,⟨Z1856,Z5492,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6194,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z3873,(R (R Z7729 u64 64) u92 92),Z298⟩,⟨(R Z1198 u88 88),(R Z5093 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2063 103),(R (R Z5634 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2972,Z6444,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z496 76),Z4319,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1409 u92 92),Z5222,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3068 44),(R Z6708 u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4723,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1583 93),Z5360,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z6951,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3730,Z7523,(R Z163 u12 12)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4863,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1943,Z5523,Z1943,Z1943⟩,⟨Z2769,(R Z6252 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z343,Z3986,Z7803,Z343⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5139 u14 14),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2170,(R (R Z5668 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2992,(R (R Z6532 u64 64) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4406 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1483 29),Z5261,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2360 109),Z5800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6763 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4772,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5399 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6048,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R Z7015 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7045,(R u1 Z4 1)⟩,⟨Z907,Z4779,Z907,Z907⟩,⟨Z1734,(R (R Z5408 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6062,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3741,Z7542,(R u76 Z172 76)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4869,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1956,Z5530,Z1956,Z1956⟩,⟨Z2780,Z6272,Z2780,Z2780⟩⟩,⟨⟨Z353,Z3998,(R Z7814 u64 64),Z353⟩,⟨(R u93 Z1287 93),(R Z5148 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2181,Z5679,Z2181,Z2181⟩,⟨Z2997,Z6550,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z539 76),Z4458,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1488 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3195,Z6796,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7172 u64 64),(R u65 Z29 65)⟩,⟨Z934,Z4798,Z934,Z934⟩,⟨(R Z1763 u97 97),Z5438,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2612 113),Z6106,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,Z7591,(R u1 Z195 1)⟩,⟨Z1131,(R (R Z4899 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨(R u103 Z2829 103),Z6372,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z386,(R Z4130 u14 14),(R Z7852 u64 64),Z386⟩,⟨Z1350,(R (R (R Z5187 u14 14) u56 56) u120 120),Z1350,Z1350⟩,⟨(R u44 Z2243 44),(R (R Z5713 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3031,Z6618,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4587,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z5861,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3242,Z6840,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,Z7315,(R u65 Z65 65)⟩,⟨Z986,Z4824,Z986,Z986⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨Z2668,Z6154,Z2668,Z2668⟩⟩,⟨⟨Z287,Z3848,(R Z7707 u92 92),Z287⟩,⟨(R u24 Z1158 24),(R Z5077 u14 14),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2030,Z5593,Z2030,Z2030⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z452 65),Z4243,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,Z5208,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z5741,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3050,Z6680,Z3050,Z3050⟩⟩,⟨⟨(R Z745 u16 16),Z4663,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5338,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z5974,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3306,(R Z6882 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7491,(R u65 Z117 65)⟩,⟨Z1003,Z4848,Z1003,Z1003⟩,⟨Z1871,(R (R Z5499 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6212,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z3878,Z7743,Z314⟩,⟨(R u24 Z1204 24),(R Z5104 u14 14),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),Z5644,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R Z6502 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z501 76),Z4347,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1417,(R (R Z5231 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2329,(R (R Z5775 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3089,Z6726,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4755 u14 14),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1594 93),Z5375,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6018,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,(R Z6970 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R Z7106 u64 64),(R u1 Z9 1)⟩,⟨Z922,Z4784,Z922,Z922⟩,⟨Z1749,Z5418,Z1749,Z1749⟩,⟨Z2574,Z6078,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z178 76),Z3761,Z7552,(R u76 Z178 76)⟩,⟨(R u93 Z1077 93),Z4884,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,(R (R Z5538 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z6280,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4007,Z7834,(R u24 Z359 24)⟩,⟨Z1304,(R Z5155 u14 14),Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z5692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3006,Z6558,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z544 76),Z4503,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1492 93),Z5282,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3199,(R Z6807 u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7216 u92 92),(R u1 Z37 1)⟩,⟨Z959,Z4803,Z959,Z959⟩,⟨(R u99 Z1799 99),Z5442,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z7618,(R u65 Z232 65)⟩,⟨Z1141,Z4903,Z1141,Z1141⟩,⟨(R u103 Z2007 103),Z5570,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2833 103),Z6384,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z394 80),(R (R (R Z4174 u14 14) u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1354 u92 92),(R Z5191 u14 14),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2248 44),Z5720,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3035,(R Z6628 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4599,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5313,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z5868,Z2469,Z2469⟩,⟨Z3259,(R Z6847 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7354,(R u65 Z69 65)⟩,⟨Z991,Z4831,Z991,Z991⟩,⟨(R u44 Z1838 44),Z5472,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2675 u120 120),(R Z6166 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z291,Z3854,(R Z7718 u92 92),Z291⟩,⟨Z1190,(R (R (R Z5084 u14 14) u56 56) u120 120),Z1190,Z1190⟩,⟨Z2048,(R (R Z5604 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2962,Z6430,Z2962,Z2962⟩⟩,⟨⟨(R Z483 u12 12),Z4258,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,Z5212,Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z5746,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3055 44),Z6690,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z755 80),Z4687,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5345,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z5986 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3314 u120 120),Z6909,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3691,(R Z7500 u64 64),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1007 24),Z4854,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5505 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2742,Z6222,Z2742,Z2742⟩⟩,⟨⟨Z329,Z3882,Z7754,Z329⟩,⟨(R u24 Z1212 24),(R Z5114 u14 14),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2133 u97 97),Z5656,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2985,(R Z6514 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z505,Z4362,Z505,Z505⟩,⟨Z1426,Z5238,Z1426,Z1426⟩,⟨(R u45 Z2334 45),(R (R Z5783 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6742,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4763 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1611 24),Z5380,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2527 49),(R Z6026 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z6989 u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R Z7136 u64 64),(R u65 Z19 65)⟩,⟨Z926,Z4788,Z926,Z926⟩,⟨Z1755,(R (R Z5427 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6086,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3765,(R Z7563 u64 64),(R u76 Z182 76)⟩,⟨Z1095,Z4888,Z1095,Z1095⟩,⟨Z1967,Z5542,Z1967,Z1967⟩,⟨Z2802,(R Z6292 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z366,Z4023,(R Z7842 u64 64),Z366⟩,⟨Z1322,(R Z5163 u14 14),Z1322,Z1322⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨Z3021,(R Z6566 u64 64),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4539 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),Z5295,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,Z6813,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z7266,(R u1 Z41 1)⟩,⟨Z968,Z4810,Z968,Z968⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5451,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2649 u56 56),Z6130,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z270,Z3822,(R Z7629 u64 64),Z270⟩,⟨(R Z1145 u88 88),(R Z5063 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2013 103),(R (R Z5577 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2916,Z6392,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z408 1),Z4215,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5195,Z1358,Z1358⟩,⟨(R u44 Z2256 44),Z5732,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3042,Z6660,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4607 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z5320,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2481 80),Z5872,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3291,Z6861,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7376 u64 64),Z88⟩,⟨(R u24 Z995 24),Z4836,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u99 Z1850 99),Z5488,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2679 u120 120),Z6182,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z295,Z3861,(R Z7724 u92 92),Z295⟩,⟨(R Z1195 u88 88),(R Z5088 u14 14),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2058 103),Z5618,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2969,Z6438,Z2969,Z2969⟩⟩,⟨⟨Z491,Z4310,Z491,Z491⟩,⟨Z1406,Z5219,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z5750,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3062 44),(R Z6698 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4715 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1580 93),Z5356,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z5998,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3725,(R Z7517 u92 92),Z141⟩,⟨Z1019,Z4858,Z1019,Z1019⟩,⟨Z1937,(R (R Z5517 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2756 u56 56),Z6238,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z340,(R Z3978 u14 14),(R Z7765 u64 64),Z340⟩,⟨(R u24 Z1222 24),(R Z5135 u14 14),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u44 Z2152 44),Z5660,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2989,(R Z6524 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z525,Z4383,Z525,Z525⟩,⟨(R Z1438 u12 12),(R (R Z5254 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2357 109),Z5787,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6751,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4769,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5386 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2531 49),Z6036,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7165,(R u65 Z24 65)⟩,⟨Z930,Z4793,Z930,Z930⟩,⟨(R Z1759 u97 97),Z5431,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2602 113),Z6096,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,Z3793,(R Z7582 u92 92),Z186⟩,⟨(R u24 Z1111 24),Z4895,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1971,Z5549,Z1971,Z1971⟩,⟨(R (R Z2811 u39 39) u56 56),Z6362,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z380,Z4039,(R Z7847 u64 64),Z380⟩,⟨Z1329,(R Z5177 u14 14),Z1329,Z1329⟩,⟨(R u99 Z2230 99),(R (R Z5704 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3026,Z6610,Z3026,Z3026⟩⟩,⟨⟨Z558,(R (R Z4575 u56 56) u120 120),Z558,Z558⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,(R Z6833 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7282 u64 64),(R u1 Z45 1)⟩,⟨Z979,Z4817,Z979,Z979⟩,⟨Z1830,(R (R Z5460 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2653 u56 56),Z6146,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z282,Z3830,(R Z7692 u92 92),Z282⟩,⟨(R u24 Z1151 24),(R Z5072 u14 14),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5584,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u113 Z2933 113),(R Z6406 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4229,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5201,Z1368,Z1368⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5736,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3046,(R Z6672 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z722,Z4651,Z722,Z722⟩,⟨(R u93 Z1536 93),Z5328,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z5962,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3297,Z6875,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R Z7391 u64 64),(R u1 Z99 1)⟩,⟨Z999,Z4842,Z999,Z999⟩,⟨Z1857,Z5493,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6196,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z299,Z3874,(R Z7730 u92 92),Z299⟩,⟨(R Z1199 u88 88),(R Z5095 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2065 103),Z5635,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2973,(R Z6446 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z497 76),Z4322,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1410 u92 92),Z5224,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z5758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3072 44),(R Z6710 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z813 80),Z4727,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1590 93),Z5363,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6010,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3323,Z6954,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z164,Z3732,Z7525,Z164⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4864 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1946,Z5525,Z1946,Z1946⟩,⟨Z2770,Z6254,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z344 103),Z3987,Z7805,(R u103 Z344 103)⟩,⟨Z1254,(R Z5141 u14 14),Z1254,Z1254⟩,⟨Z2171,Z5669,Z2171,Z2171⟩,⟨Z2993,Z6538,Z2993,Z2993⟩⟩,⟨⟨(R Z534 u12 12),Z4411,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),Z5263,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),Z5801,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z6771,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4773,Z883,Z883⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6050,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R Z7067 u64 64),(R u1 Z5 1)⟩,⟨Z908,(R (R Z4780 u56 56) u120 120),Z908,Z908⟩,⟨Z1735,(R (R Z5413 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6064,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z173,Z3756,Z7543,Z173⟩,⟨(R u29 Z1044 29),Z4871,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,Z5532,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6274,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z354,Z3999,Z7815,Z354⟩,⟨(R u93 Z1292 93),(R Z5150 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R (R Z5689 u56 56) u120 120),Z2182,Z2182⟩,⟨Z2998,Z6552,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z541 76),Z4474,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),Z5274,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2381,(R (R Z5813 u56 56) u120 120),Z2381,Z2381⟩,⟨Z3196,Z6798,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3496,Z7202,(R (R u65 Z34 65) u97 97)⟩,⟨Z936,Z4799,Z936,Z936⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5439 u56 56) u120 120),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6108,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7596 u64 64),(R u65 Z221 65)⟩,⟨Z1138,(R (R Z4900 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1976,Z5558,Z1976,Z1976⟩,⟨(R u103 Z2830 103),Z6378,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4134 u14 14),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1351,(R (R (R Z5188 u14 14) u56 56) u120 120),Z1351,Z1351⟩,⟨(R u44 Z2244 44),Z5714,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3032,Z6620,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4594,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R (R Z5863 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3243,Z6842,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7319 u64 64),(R u65 Z66 65)⟩,⟨Z988,Z4825,Z988,Z988⟩,⟨(R u44 Z1835 44),Z5466,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,Z6156,Z2669,Z2669⟩⟩,⟨⟨Z288,Z3849,(R Z7709 u92 92),Z288⟩,⟨Z1167,(R Z5078 u14 14),Z1167,Z1167⟩,⟨Z2041,(R (R Z5594 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2953,Z6420,Z2953,Z2953⟩⟩,⟨⟨Z455,Z4247,Z455,Z455⟩,⟨Z1382,Z5209,Z1382,Z1382⟩,⟨(R u109 Z2313 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z6682,Z3051,Z3051⟩⟩,⟨⟨(R Z746 u16 16),Z4667,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5339,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z5976,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3311 u120 120),(R Z6883 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3641,Z7493,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1004,Z4849,Z1004,Z1004⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5502,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2726 113),Z6214,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z321,Z3879,Z7745,Z321⟩,⟨(R u24 Z1206 24),(R Z5109 u14 14),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),(R (R Z5647 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z6504 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z502,Z4350,Z502,Z502⟩,⟨Z1418,Z5233,Z1418,Z1418⟩,⟨(R u45 Z2330 45),Z5776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u108 108),(R Z6730 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4757 u14 14),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1595 93),Z5376,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6020,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z6982 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R Z7120 u92 92),(R u1 Z15 1)⟩,⟨Z923,Z4785,Z923,Z923⟩,⟨Z1751,Z5421,Z1751,Z1751⟩,⟨Z2575,Z6080,Z2575,Z2575⟩⟩,⟨⟨Z179,Z3762,(R Z7556 u64 64),Z179⟩,⟨(R u93 Z1082 93),(R (R Z4885 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1964,Z5539,Z1964,Z1964⟩,⟨Z2785,Z6284,Z2785,Z2785⟩⟩,⟨⟨Z360,Z4010,Z7835,Z360⟩,⟨Z1307,(R Z5156 u14 14),Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R (R Z5694 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3011,Z6560,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z545 76),Z4527,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z5283,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z5842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3201,Z6808,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R Z7240 u92 92),(R u1 Z38 1)⟩,⟨Z960,Z4804,Z960,Z960⟩,⟨(R u99 Z1800 99),Z5443,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6120,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z244,Z3818,(R Z7622 u64 64),Z244⟩,⟨(R Z1142 u88 88),(R Z5057 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5571,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R Z2835 u120 120),Z6386,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z397 80),(R (R (R Z4175 u14 14) u56 56) u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1355 u92 92),(R Z5192 u14 14),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2250 44),(R (R Z5721 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3037,Z6654,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4603,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5314,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R (R Z5869 u56 56) u120 120),Z2475,Z2475⟩,⟨Z3260,Z6857,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7361 u64 64),(R u65 Z70 65)⟩,⟨Z992,Z4833,Z992,Z992⟩,⟨(R u99 Z1845 99),Z5474,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2676 u120 120),(R Z6168 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z292,Z3855,(R Z7720 u92 92),Z292⟩,⟨Z1191,(R Z5085 u14 14),Z1191,Z1191⟩,⟨(R (R Z2053 u39 39) u56 56),Z5610,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2964,Z6432,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z486 76),Z4266,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1402,Z5213,Z1402,Z1402⟩,⟨(R u109 Z2317 109),(R (R Z5747 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,Z6692,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4694 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z5988 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3315 u120 120),Z6912,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R Z7512 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z1008 24),(R (R Z4855 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5506,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2743,Z6224,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z330 103),Z3883,(R Z7758 u64 64),(R u103 Z330 103)⟩,⟨(R u24 Z1213 24),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2136,Z5657,Z2136,Z2136⟩,⟨Z2986,(R Z6516 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z510,Z4366,Z510,Z510⟩,⟨Z1428,(R (R Z5243 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u45 Z2335 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6743,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4764 u14 14) u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5381,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6028 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R (R Z6991 u64 64) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z7146,(R u65 Z20 65)⟩,⟨Z927,Z4789,Z927,Z927⟩,⟨Z1756,Z5428,Z1756,Z1756⟩,⟨(R u49 Z2586 49),Z6090,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z183,Z3767,(R Z7565 u64 64),Z183⟩,⟨Z1102,(R (R Z4890 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1968,Z5544,Z1968,Z1968⟩,⟨Z2805,Z6350,Z2805,Z2805⟩⟩,⟨⟨(R u24 Z369 24),Z4027,Z7844,(R u24 Z369 24)⟩,⟨Z1323,(R (R (R Z5174 u14 14) u56 56) u120 120),Z1323,Z1323⟩,⟨(R u44 Z2192 44),Z5701,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3022,(R Z6568 u64 64),Z3022,Z3022⟩⟩,⟨⟨Z551,Z4555,Z551,Z551⟩,⟨(R u93 Z1497 93),Z5297,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5849 u56 56) u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3207,(R Z6817 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z7269,(R u1 Z42 1)⟩,⟨Z969,Z4811,Z969,Z969⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5454,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2650 u56 56),Z6132,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z276,Z3823,(R Z7631 u64 64),Z276⟩,⟨Z1146,(R Z5067 u14 14),Z1146,Z1146⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5581 u56 56) u120 120),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u113 Z2921 113),Z6394,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4218,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1359 u92 92),Z5196,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2259 44),Z5733,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3043,Z6664,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z711 80),Z4611,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1533 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u108 108),Z5954,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3293,(R Z6862 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7383,(R u1 Z89 1)⟩,⟨(R u24 Z996 24),Z4838,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u99 Z1851 99),(R (R Z5490 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2680 u120 120),Z6184,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z296,Z3866,(R Z7725 u92 92),Z296⟩,⟨(R Z1196 u88 88),(R Z5091 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2060 103),(R (R Z5621 u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2970,Z6440,Z2970,Z2970⟩⟩,⟨⟨Z492,Z4314,Z492,Z492⟩,⟨(R Z1407 u92 92),Z5220,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),Z5751,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3066 44),(R Z6700 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4718 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1581 93),Z5357,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6000,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z6931 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3726,(R Z7519 u92 92),Z160⟩,⟨Z1025,Z4859,Z1025,Z1025⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨(R Z2757 u56 56),Z6242,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z341 103),Z3983,(R Z7767 u64 64),(R u103 Z341 103)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5136 u14 14),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2156,Z5662,Z2156,Z2156⟩,⟨Z2990,(R Z6528 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z529,Z4394,Z529,Z529⟩,⟨(R Z1439 u12 12),Z5255,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2358 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6753 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4770,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6038,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,Z7011,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7166 u64 64),(R u65 Z25 65)⟩,⟨Z931,(R (R Z4795 u56 56) u120 120),Z931,Z931⟩,⟨(R Z1760 u97 97),Z5433,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2603 113),(R Z6098 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3794,(R Z7583 u92 92),(R u76 Z187 76)⟩,⟨Z1114,Z4896,Z1114,Z1114⟩,⟨Z1972,Z5550,Z1972,Z1972⟩,⟨(R (R Z2812 u39 39) u56 56),Z6364,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u80 Z381 80),Z4046,(R Z7848 u64 64),(R u80 Z381 80)⟩,⟨Z1341,(R (R (R Z5179 u14 14) u56 56) u120 120),Z1341,Z1341⟩,⟨(R u99 Z2232 99),Z5710,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3028,Z6612,Z3028,Z3028⟩⟩,⟨⟨Z564,Z4578,Z564,Z564⟩,⟨(R u29 Z1501 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),(R Z6834 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7285,(R u65 Z62 65)⟩,⟨Z980,Z4821,Z980,Z980⟩,⟨Z1831,Z5461,Z1831,Z1831⟩,⟨(R Z2654 u56 56),Z6148,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z283,Z3835,(R Z7694 u92 92),Z283⟩,⟨(R u24 Z1154 24),(R Z5073 u14 14),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5585,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u113 Z2934 113),(R Z6408 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4231,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5204 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5737,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3047,Z6674,Z3047,Z3047⟩⟩,⟨⟨Z724,Z4655,Z724,Z724⟩,⟨Z1552,Z5330,Z1552,Z1552⟩,⟨(R u49 Z2493 49),Z5964,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3300,Z6876,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7394 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1000 24),Z4844,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1860,(R (R Z5495 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z6202,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3875,(R (R Z7731 u64 64) u92 92),Z300⟩,⟨Z1200,(R (R (R Z5098 u14 14) u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z2082 u120 120),Z5636,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2975,(R Z6448 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z498 76),Z4330,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1411 u92 92),Z5225,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z5770 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3079,(R Z6712 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4752 u14 14),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6012,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,(R Z6958 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3733,(R Z7530 u64 64),(R Z165 u12 12)⟩,⟨(R Z1038 u88 88),Z4865,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,Z5526,Z1948,Z1948⟩,⟨Z2777,Z6256,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z345 103),Z3990,Z7806,(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2172,Z5671,Z2172,Z2172⟩,⟨Z2994,Z6540,Z2994,Z2994⟩⟩,⟨⟨(R Z535 u12 12),Z4418,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3180 u64 64),Z6774,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,Z4774,Z894,Z894⟩,⟨Z1723,Z5402,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6052,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3386,(R Z7026 u64 64),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7087,(R u1 Z6 1)⟩,⟨Z920,Z4781,Z920,Z920⟩,⟨Z1736,(R (R Z5414 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6070,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3758,Z7544,(R u76 Z175 76)⟩,⟨(R u93 Z1070 93),(R (R Z4872 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1961,Z5533,Z1961,Z1961⟩,⟨(R Z2782 u120 120),Z6276,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4002,(R Z7816 u64 64),(R u24 Z356 24)⟩,⟨(R u93 Z1293 93),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),Z5690,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,Z6554,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z542 76),Z4478,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),Z5278,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z5815,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3197,Z6801,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z7204 u92 92),Z35⟩,⟨Z957,Z4800,Z957,Z957⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5440,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2614 113),Z6114,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,Z7606,(R u65 Z226 65)⟩,⟨Z1139,Z4901,Z1139,Z1139⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5568 u56 56) u120 120),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2831,Z6380,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z390 80),(R Z4142 u14 14),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1352,(R (R (R Z5189 u14 14) u56 56) u120 120),Z1352,Z1352⟩,⟨(R u44 Z2245 44),Z5716,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3033,Z6624,Z3033,Z3033⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4595,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 Z2446 44),(R (R Z5864 u56 56) u120 120),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3244,Z6843,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3586,(R Z7345 u92 92),(R u65 Z67 65)⟩,⟨Z989,Z4827,Z989,Z989⟩,⟨(R u44 Z1836 44),(R (R Z5469 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2670,Z6160,Z2670,Z2670⟩⟩,⟨⟨Z289,Z3850,(R Z7710 u92 92),Z289⟩,⟨Z1186,(R Z5079 u14 14),Z1186,Z1186⟩,⟨Z2043,Z5597,Z2043,Z2043⟩,⟨Z2958,Z6426,Z2958,Z2958⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨Z1383,Z5210,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z5744,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,Z6684,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4679 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5340,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),Z5978,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3312 u120 120),Z6893,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z7495,(R u65 Z125 65)⟩,⟨Z1005,Z4850,Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5503 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6216,Z2731,Z2731⟩⟩,⟨⟨(R Z323 u39 39),Z3880,Z7746,(R Z323 u39 39)⟩,⟨(R u24 Z1207 24),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2121 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R Z6510 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z503,(R (R Z4354 u56 56) u120 120),Z503,Z503⟩,⟨Z1420,Z5234,Z1420,Z1420⟩,⟨(R u45 Z2331 45),Z5778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6738,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4758 u14 14),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1604,(R (R Z5378 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6022,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z6984 u92 92),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3460,(R (R Z7127 u64 64) u92 92),(R u1 Z16 1)⟩,⟨Z924,Z4786,Z924,Z924⟩,⟨Z1752,Z5422,Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z6082,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z3763,Z7559,Z180⟩,⟨(R u93 Z1083 93),Z4886,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1965,Z5540,Z1965,Z1965⟩,⟨(R Z2786 u120 120),Z6288,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u24 Z363 24),Z4011,Z7840,(R u24 Z363 24)⟩,⟨Z1311,(R Z5158 u14 14),Z1311,Z1311⟩,⟨Z2187,(R (R Z5698 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3016,Z6562,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4537 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1494 93),Z5292,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3202,Z6810,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R (R Z7247 u64 64) u92 92),(R u1 Z39 1)⟩,⟨Z962,Z4806,Z962,Z962⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5447,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2628,(R Z6126 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z247,Z3820,Z7625,Z247⟩,⟨(R Z1143 u88 88),(R Z5061 u14 14),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5573 u56 56) u120 120),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2893,Z6388,Z2893,Z2893⟩⟩,⟨⟨(R Z402 u88 88),(R Z4186 u14 14),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1356 u92 92),Z5193,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2253 44),Z5723,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3038,Z6656,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4605 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5317,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),(R (R Z5870 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3261,Z6858,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7371,(R u65 Z71 65)⟩,⟨Z993,(R (R Z4834 u56 56) u120 120),Z993,Z993⟩,⟨(R u99 Z1847 99),(R (R Z5477 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2677 u120 120),Z6178,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z293,Z3856,(R Z7721 u92 92),Z293⟩,⟨Z1192,(R Z5086 u14 14),Z1192,Z1192⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5613 u56 56) u120 120),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4297 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1403,Z5216,Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3060 44),Z6694,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4695 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1568 29),Z5349,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z5990,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3316 u120 120),(R Z6916 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3696,(R Z7514 u92 92),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1009,Z4856,Z1009,Z1009⟩,⟨Z1924,Z5507,Z1924,Z1924⟩,⟨Z2751,Z6226,Z2751,Z2751⟩⟩,⟨⟨Z332,Z3885,Z7761,Z332⟩,⟨(R u24 Z1215 24),(R Z5131 u14 14),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u44 Z2150 44),Z5658,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2987,(R Z6520 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z512,Z4381,Z512,Z512⟩,⟨Z1431,Z5244,Z1431,Z1431⟩,⟨(R u45 Z2337 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6747 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4765 u14 14),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1642 80),Z5383,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2529 49),Z6030,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7151 u64 64),(R u65 Z21 65)⟩,⟨Z928,Z4790,Z928,Z928⟩,⟨Z1757,Z5429,Z1757,Z1757⟩,⟨(R u49 Z2588 49),Z6092,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3769,(R Z7578 u92 92),(R u76 Z184 76)⟩,⟨(R u24 Z1107 24),Z4891,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,(R (R Z5547 u56 56) u120 120),Z1969,Z1969⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6358 u92 92),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4034 u56 56) u120 120),(R Z7845 u64 64),(R u24 Z372 24)⟩,⟨Z1327,(R Z5175 u14 14),Z1327,Z1327⟩,⟨(R u44 Z2199 44),(R (R Z5702 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3023,Z6606,Z3023,Z3023⟩⟩,⟨⟨Z554,Z4567,Z554,Z554⟩,⟨(R u93 Z1498 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z5851,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,(R Z6829 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7271 u64 64),(R u1 Z43 1)⟩,⟨Z970,Z4812,Z970,Z970⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨(R Z2651 u56 56),Z6138,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z277,Z3824,(R Z7689 u92 92),Z277⟩,⟨(R Z1147 u88 88),(R (R (R Z5069 u14 14) u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5582 u56 56) u120 120),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2927 113),(R Z6398 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4219,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u44 Z2263 44),(R (R Z5734 u56 56) u120 120),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3044,Z6668,Z3044,Z3044⟩⟩,⟨⟨Z714,Z4615,Z714,Z714⟩,⟨(R u93 Z1534 93),Z5324,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z5956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3294,Z6869,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R Z7387 u64 64),(R u1 Z90 1)⟩,⟨Z997,Z4839,Z997,Z997⟩,⟨(R u99 Z1854 99),Z5491,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2681,(R Z6192 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z297,Z3868,(R (R Z7726 u64 64) u92 92),Z297⟩,⟨(R Z1197 u88 88),(R Z5092 u14 14),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2061 103),Z5624,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2971,Z6442,Z2971,Z2971⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨(R Z1408 u92 92),Z5221,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z5754,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R Z6706 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4719 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6006,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z6946,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3729,(R (R Z7521 u64 64) u92 92),(R Z162 u12 12)⟩,⟨Z1031,Z4861,Z1031,Z1031⟩,⟨Z1941,Z5522,Z1941,Z1941⟩,⟨Z2768,Z6244,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z342 103),Z3985,(R Z7768 u64 64),(R u103 Z342 103)⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z5138 u14 14),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2161,Z5666,Z2161,Z2161⟩,⟨Z2991,(R (R Z6530 u64 64) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z531,Z4399,Z531,Z531⟩,⟨(R u29 Z1469 29),Z5258,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),Z5799,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6759,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4771,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5397,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z7013,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7169 u64 64),(R u65 Z26 65)⟩,⟨Z932,Z4796,Z932,Z932⟩,⟨(R Z1761 u97 97),Z5434,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6100 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z190,Z3795,(R (R Z7587 u64 64) u92 92),Z190⟩,⟨Z1127,Z4897,Z1127,Z1127⟩,⟨Z1973,Z5552,Z1973,Z1973⟩,⟨(R u103 Z2827 103),Z6370,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z383,(R Z4122 u14 14),(R Z7850 u64 64),Z383⟩,⟨Z1342,(R Z5180 u14 14),Z1342,Z1342⟩,⟨(R u99 Z2235 99),Z5711,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3029,Z6614,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4579,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1502 29),Z5305,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5858 u56 56) u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3235 u64 64),(R Z6836 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z7291 u64 64),(R u65 Z63 65)⟩,⟨Z983,(R (R Z4822 u56 56) u120 120),Z983,Z983⟩,⟨(R u44 Z1832 44),Z5462,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2662,Z6150,Z2662,Z2662⟩⟩,⟨⟨Z285,Z3843,(R (R Z7696 u64 64) u92 92),Z285⟩,⟨(R u24 Z1155 24),(R Z5074 u14 14),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5586,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u113 Z2939 113),Z6410,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4238 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5205,Z1370,Z1370⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5739 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3048,Z6676,Z3048,Z3048⟩⟩,⟨⟨Z741,(R (R Z4657 u56 56) u120 120),Z741,Z741⟩,⟨Z1553,(R (R Z5336 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z5966,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3302,(R Z6877 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R Z7396 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z1001 24),(R (R Z4845 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1863,Z5496,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6204,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z305,Z3876,(R (R Z7732 u64 64) u92 92),Z305⟩,⟨(R u24 Z1202 24),(R Z5099 u14 14),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2083,(R (R Z5639 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2976,(R Z6494 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z499 76),Z4341,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1414,Z5226,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5771,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,Z6713,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4753 u14 14),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1592 93),Z5371,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6014,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3735,Z7540,(R Z166 u12 12)⟩,⟨(R Z1039 u92 92),Z4866,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1951,Z5527,Z1951,Z1951⟩,⟨Z2778,Z6262,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z346 103),Z3991,(R Z7807 u64 64),(R u103 Z346 103)⟩,⟨(R u93 Z1281 93),(R Z5146 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z5673,Z2179,Z2179⟩,⟨Z2995,Z6546,Z2995,Z2995⟩⟩,⟨⟨(R Z536 u12 12),Z4422,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z5265,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),(R Z6778 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z904,Z4775,Z904,Z904⟩,⟨Z1725,(R (R Z5404 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u113 Z2553 113),(R Z6058 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,Z7029,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41182 ok41182)
