import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s22849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561924128808) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 936856485035114564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295867589) (lf 2089211)) (node (node (lf 9740061028098951421958) (lf 137997836943368) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11611234443) (lf 9127657480) (lf 11611234443) (lf 11611234443)) (lf 1098997070630109380) (lf 3391789)) (node (node (lf 783713206245908618) (lf 1153059502846640142) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 135253084520516) (lf 64324987412517) (lf 64324987412517)) (lf 1892581) (lf 3359103)) (node (node (lf 10268893331) (lf 17181925504) (lf 10268893331) (lf 10268893331)) (lf 2056381) (lf 8523735143) (lf 1008900884195016720))) (node (node (node (lf 1089541) (lf 1008923975818592300) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 138001997692998) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14564335813) (lf 9408965512754617893054)) (node (node (lf 6198790635083801870468) (lf 738675560435449868) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 107761669537806) (lf 130304812884133) (lf 130304812884133)) (lf 135804653068487) (lf 3473729)) (node (node (lf 10035389090457605750792) (lf 137998642249748) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 6936804533563976614036) (lf 882795691481890852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693605) (lf 15033663555)) (node (node (lf 48929945346057) (lf 1130511269750145062) (lf 48929945346057) (lf 48929945346057)) (lf 499757) (lf 17181802704) (lf 1008898685708599320))) (node (node (node (lf 11074117765) (lf 123159530864692) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1130534362850115672) (lf 22542605918217) (lf 22542605918217)) (lf 130305886822541) (lf 3350935)) (node (node (lf 86321394720901) (lf 1130533258238197772) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 130851950936086) (lf 105015105872015) (lf 105015105872015)) (lf 1777877) (lf 3244369)) (node (node (lf 14161191059) (lf 85222218334230) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 108858631045168) (lf 1515577) (lf 1515577)) (lf 7986798663) (lf 123156845584428)) (node (node (lf 972878684850667668) (lf 1153059504457252902) (lf 972878684850667668) (lf 972878684850667668)) (lf 12953575583) (lf 1103514964915290292) (lf 123156980531246))) (node (node (node (lf 9597689991) (lf 1130481580922486792) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 1130538762373087342) (lf 57727649128457) (lf 57727649128457)) (lf 15101206733) (lf 3359007)) (node (node (lf 1171471) (lf 1130504671069667342) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 101166210285606) (lf 26941055115281) (lf 26941055115281)) (lf 15101321431) (lf 3342697)) (node (node (lf 117110136316053) (lf 13288824902) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 7449976939) (lf 123159664312355)) (node (node (lf 157234323775502) (lf 138005219033136) (lf 157234323775502) (lf 157234323775502)) (lf 106115624304824) (lf 17249001717) (lf 123158993813534)))) (node (node (node (node (lf 1106053) (lf 123159530766376) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 138001863475268) (lf 99517145063557) (lf 99517145063557)) (lf 8412670172895966150788) (lf 1056885)) (node (node (lf 92919001325703) (lf 1130534357481406472) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 747672308155727880) (lf 1417261) (lf 1417261)) (lf 1098997070629994644) (lf 3178801)) (node (node (lf 9346855575561) (lf 1130494775867523092) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 135254426697816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1925351) (lf 3539327)) (node (node (lf 14429659287) (lf 882795697320525860) (lf 14429659287) (lf 14429659287)) (lf 2056383) (lf 17114718439) (lf 1008905282241593360))) (node (node (node (lf 4630585349) (lf 9371756733043346669614) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1130534361642156102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 118761216065732) (lf 17249067233)) (node (node (lf 13624270987) (lf 137998104920076) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 7674674275065304383502) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076798002144061571222) (lf 3178821)) (node (node (lf 114908697059465) (lf 1130537656821645332) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 828752498369429540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906676933) (lf 123158389833758)) (node (node (lf 48932092846101) (lf 972868789379727398) (lf 48932092846101) (lf 48932092846101)) (lf 12685058221) (lf 16577880275) (lf 1008905282778464280))) (node (node (node (lf 13221798021) (lf 123158994092096) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 129752774836328) (lf 57727649128487) (lf 57727649128487)) (lf 1062962225558880396) (lf 3547567)) (node (node (lf 112710479126669) (lf 1130537656284774412) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 7305793441184017317910) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101272217) (lf 3539287)) (node (node (lf 29138736029715) (lf 1130534358420930582) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953443865) (lf 7969876246530466807864) (lf 35737953443865) (lf 35737953443865)) (lf 16040911047) (lf 123158389964846)) (node (node (lf 1286299) (lf 108862053597232) (lf 1286299) (lf 1286299)) (lf 2089151) (lf 16577880279) (lf 15034056860))) (node (node (node (lf 10134610055) (lf 16845438984) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 76974940848136) (lf 92919941079177) (lf 92919941079177)) (lf 15101206673) (lf 3490079)) (node (node (lf 3154255887) (lf 1130512367651176462) (lf 3154255887) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 12348489776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14967038111) (lf 3285391)) (node (node (lf 6641530511650192507012) (lf 14496784472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416622745) (lf 1941613) (lf 139653010710654)) (node (node (lf 999903581552459926) (lf 891813891691561016) (lf 999903581552459926) (lf 999903581552459926)) (lf 140750441922744) (lf 17249001657) (lf 918828893258219560)))) (node (node (node (node (lf 1597573) (lf 918829993038299180) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 1130534361507938372) (lf 125905692565637) (lf 125905692565637)) (lf 15503777927) (lf 14093889002893308969022)) (node (node (lf 9731907717) (lf 1130538755527983112) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416805) (lf 78074720927756) (lf 59926672416805) (lf 59926672416805)) (lf 65426915254295) (lf 3391797)) (node (node (lf 44531361898505) (lf 882790749048438804) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 135255903092846) (lf 101716973740197) (lf 101716973740197)) (lf 8929278100447367282850) (lf 123154966536208)) (node (node (lf 14429708439) (lf 90170356203556) (lf 14429708439) (lf 14429708439)) (lf 2056363) (lf 17248936173) (lf 123158993698832))) (node (node (node (lf 2483200005) (lf 123158993944622) (lf 2483200005) (lf 2483200005)) (node (lf 11342766215) (lf 114359612014672) (lf 11342766215) (lf 11342766215)) (lf 118761216049288) (lf 2105569)) (node (node (lf 24740152582149) (lf 1130511268005314572) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941189316623) (lf 130851816718356) (lf 26941189316623) (lf 26941189316623)) (lf 1777753) (lf 3342661)) (node (node (lf 114358941237388) (lf 85222217875478) (lf 114358941237388) (lf 114358941237388)) (node (lf 16577405095) (lf 91266444820518) (lf 16577405095) (lf 16577405095)) (lf 15369543845) (lf 878297596123529256)) (node (node (lf 84122774184073) (lf 1062940781927301158) (lf 84122774184073) (lf 84122774184073)) (lf 4362592303) (lf 7852679221) (lf 123159530635288))) (node (node (node (lf 1543577607) (lf 15034122444) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061861) (lf 138005084799080) (lf 31339370061861) (lf 31339370061861)) (lf 7449747471) (lf 3293449)) (node (node (lf 112711552835717) (lf 1130485979371716622) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 101166076067876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056415) (lf 3514795)) (node (node (lf 117108257235091) (lf 11141341222) (lf 117108257235091) (lf 117108257235091)) (lf 12416622745) (lf 15503777959) (lf 123158188548160)) (node (node (lf 103914386137229) (lf 138003205521456) (lf 103914386137229) (lf 103914386137229)) (lf 1581121) (lf 2089207) (lf 1008898686111252510))) (node (node (node (lf 13355901063) (lf 137997836484616) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513444) (lf 82472499068936) (lf 101166412513444) (lf 101166412513444)) (lf 16309215443) (lf 3227941)) (node (node (lf 87420906365063) (lf 85221681463310) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482931) (lf 14496235568) (lf 1482931) (lf 1482931)) (lf 123709958062288) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 15838961772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 516157) (lf 130307900154029) (lf 6198817656675055681552)) (node (node (lf 352291) (lf 138001058168888) (lf 352291) (lf 352291)) (lf 1614019) (lf 16443449529) (lf 918829992769863720)))) (node (node (node (node (lf 1597575) (lf 1008911881190506540) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1130538759554515012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277897) (lf 9445881521099734106334)) (node (node (lf 92919001391241) (lf 698139315498287116) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651620) (lf 135249326424076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 135804250415303) (lf 3350935)) (node (node (lf 44533509398541) (lf 936833944576983060) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025317) (lf 7305658340891777351716) (lf 134702591025317) (lf 134702591025317)) (lf 7047258181) (lf 92369916756008)) (node (node (lf 13745439023113) (lf 91269867372582) (lf 13745439023113) (lf 13745439023113)) (lf 4362575917) (lf 17181819116) (lf 123155772538904))) (node (node (node (lf 10000343173) (lf 918839889179967540) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 118757658525784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112713566560397) (lf 3219847)) (node (node (lf 95117487743115) (lf 972862741059141644) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122137102) (lf 101165136543766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15101272279) (lf 3293511)) (node (node (lf 1543675923) (lf 1130511268676403222) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 101162049536048) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 7047274567) (lf 123156577148968)) (node (node (lf 101715094446217) (lf 1098969578946330662) (lf 101715094446217) (lf 101715094446217)) (lf 8523341871) (lf 16443662517) (lf 116559508111400))) (node (node (node (lf 4764852231) (lf 139653010849918) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 1130534364192292972) (lf 57728185999397) (lf 57728185999397)) (lf 1712209) (lf 3490065)) (node (node (lf 7527046280383705464964) (lf 747682759824424974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622121) (lf 130852890460196) (lf 35737416622121) (lf 35737416622121)) (lf 1728667) (lf 3211625)) (node (node (lf 99516339658901) (lf 12349300792) (lf 99516339658901) (lf 99516339658901)) (lf 1581241) (lf 1621353597059760168) (lf 15034056771)) (node (node (lf 846763051944411276) (lf 138004547862576) (lf 846763051944411276) (lf 846763051944411276)) (lf 11806492703664705601592) (lf 140204310421719) (lf 1008901984646184990))) (node (node (node (lf 22541666230281) (lf 1130511267736879112) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 101164197019656) (lf 1400875) (lf 1400875)) (lf 134704738771141) (lf 3211559)) (node (node (lf 96217938911367) (lf 1071941932995690510) (lf 96217938911367) (lf 96217938911367)) (node (lf 1990835) (lf 17180917808) (lf 1990835) (lf 1990835)) (lf 843877) (lf 3375485)) (node (node (lf 47830836387863) (lf 16375832692) (lf 47830836387863) (lf 47830836387863)) (lf 1564861) (lf 130307497500845) (lf 1008898685171728400)) (node (node (lf 1400995) (lf 1130537659237564472) (lf 1400995) (lf 1400995)) (lf 1613893) (lf 1153056760913395896) (lf 954862088323760168))))) (node (node (node (node (node (lf 155653) (lf 123158993895464) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1130517868833275972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15369609413) (lf 2056435)) (node (node (lf 9740061028098951421956) (lf 1062934733338279944) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15772000427) (lf 130851011411976) (lf 15772000427) (lf 15772000427)) (lf 972894631594852500) (lf 3359023)) (node (node (lf 783713206245908614) (lf 1130485979774369812) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 135253218738246) (lf 31339638464533) (lf 31339638464533)) (lf 1925349) (lf 3383707)) (node (node (lf 87421443301511) (lf 747687708499165220) (lf 87421443301511) (lf 87421443301511)) (lf 1564851) (lf 8523735087) (lf 6641611572038928285712))) (node (node (node (lf 872488965) (lf 1144037462198173740) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253730) (lf 1062958374113345606) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 14027366537) (lf 2105473)) (node (node (lf 1006739467) (lf 747682759690207244) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 114358739402766) (lf 130303739076749) (lf 130303739076749)) (lf 122609976533143) (lf 3506497)) (node (node (lf 10035389090457605734408) (lf 1130533258775068692) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759972) (lf 891802890870849572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564549) (lf 15033983132)) (node (node (lf 48932092846103) (lf 891803996086911014) (lf 48932092846103) (lf 48932092846103)) (lf 12953559221) (lf 7986913395) (lf 9371702677753190219800))) (node (node (node (lf 13221601413) (lf 1008923976355463220) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 1130537661385048152) (lf 57727112241189) (lf 57727112241189)) (lf 1062963875027697860) (lf 3449251)) (node (node (lf 95117487743109) (lf 1071941932861472780) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 135249997512726) (lf 131404458746023) (lf 131404458746023)) (lf 14564368537) (lf 3359063)) (node (node (lf 14161207443) (lf 137998776467478) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 114356189265968) (lf 35737953542185) (lf 35737953542185)) (lf 7986798631) (lf 123158389948460)) (node (node (lf 7969822186296669536392) (lf 138001057775664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 17114341567) (lf 2023543) (lf 123157383184436))) (node (node (node (lf 10134560903) (lf 698139315229851656) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 1153059509289091182) (lf 57728185999369) (lf 57728185999369)) (lf 14027432081) (lf 3408159)) (node (node (lf 1140973575) (lf 882790748645785614) (lf 1140973575) (lf 1140973575)) (node (lf 35737416605713) (lf 11140923430) (lf 35737416605713) (lf 35737416605713)) (lf 17114603743) (lf 3195245)) (node (node (lf 99516339626117) (lf 16845946950) (lf 99516339626117) (lf 99516339626117)) (lf 12953526453) (lf 16040960235) (lf 123159664312387)) (node (node (lf 1288063580368977934) (lf 140754333728816) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1153027620231151800) (lf 16577896665) (lf 123159530684446)))) (node (node (node (node (lf 1138821) (lf 1008923975550156840) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 1062957274601717828) (lf 125906229469349) (lf 125906229469349)) (lf 1630279) (lf 1711438234930479164)) (node (node (lf 10268778631) (lf 1098963530357309448) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 74773770403848) (lf 24741897609229) (lf 24741897609229)) (lf 1761367) (lf 3211569)) (node (node (lf 26939175854093) (lf 85222083657748) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 140751984918616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990887) (lf 107212853870608)) (node (node (lf 10671546515) (lf 891802896575283236) (lf 10671546515) (lf 10671546515)) (lf 1466539) (lf 16040911023) (lf 9371756716550672252944))) (node (node (node (lf 1409392645) (lf 954868685796278318) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 1130537660177088582) (lf 11745435815) (lf 11745435815)) (lf 114362498449544) (lf 17249067201)) (node (node (lf 7453250302387237781643) (lf 828747552983023628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 82473304375316) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9076770979996205891734) (lf 3195205)) (node (node (lf 114908697043081) (lf 738675561106538518) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416606375) (lf 891802893152731172) (lf 12416606375) (lf 12416606375)) (lf 15906676901) (lf 774711505823563816)) (node (node (lf 48932092846089) (lf 1130522264866586662) (lf 48932092846089) (lf 48932092846089)) (lf 12685058205) (lf 16577880243) (lf 1008911879848329240))) (node (node (node (lf 7231862348606289805445) (lf 123159530963008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 138004547862632) (lf 31338833174537) (lf 31338833174537)) (lf 1062963875027648652) (lf 3178761)) (node (node (lf 112711552868493) (lf 1107970729880502284) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 7969930271034297679894) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1777817) (lf 3211609)) (node (node (lf 29138736029701) (lf 1130537656955863062) (lf 29138736029701) (lf 29138736029701)) (node (lf 1405154423310975000) (lf 7969930289725995352120) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16040911015) (lf 123157383241780)) (node (node (lf 1302683) (lf 138001997414448) (lf 1302683) (lf 1302683)) (lf 12819226783) (lf 2023667) (lf 15034122396))) (node (node (node (lf 11208351879) (lf 738675560167014408) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 78074452492296) (lf 101716168335497) (lf 101716168335497)) (lf 14430150867) (lf 3522847)) (node (node (lf 3154370575) (lf 936833944174329870) (lf 3154370575) (lf 3154370575)) (node (lf 11215908654132681310224) (lf 13153894448) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 17114587295) (lf 3482023)) (node (node (lf 7822122132367603810436) (lf 16846094424) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953526441) (lf 1639370194860933164) (lf 6198790635077291409424)) (node (node (lf 999903581552459918) (lf 1130512370469748792) (lf 999903581552459918) (lf 999903581552459918)) (lf 140750441906360) (lf 16577667257) (lf 954857690277183528)))) (node (node (node (node (lf 1138823) (lf 1008901985585709100) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 1098986071620747332) (lf 125906229436549) (lf 125906229436549)) (lf 1035945575395639430) (lf 1720445434923499582)) (node (node (lf 92919001325701) (lf 1153059502443986952) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416781) (lf 9395634188) (lf 59926672416781) (lf 59926672416781)) (lf 65426780905495) (lf 3277113)) (node (node (lf 44533509398543) (lf 1130511268542185492) (lf 44533509398543) (lf 44533509398543)) (node (lf 99517816152213) (lf 135256305746036) (lf 99517816152213) (lf 99517816152213)) (lf 1876069) (lf 123158389719056)) (node (node (lf 14429642887) (lf 1062939682415673380) (lf 14429642887) (lf 14429642887)) (lf 2056347) (lf 16040960209) (lf 123159530569744))) (node (node (node (lf 4630683653) (lf 123159530815534) (lf 4630683653) (lf 4630683653)) (node (lf 15503532199) (lf 138002668781648) (lf 15503532199) (lf 15503532199)) (lf 15772262603) (lf 2105537)) (node (node (lf 9887652990688889487364) (lf 891797947766325260) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 135249863294996) (lf 61026184060967) (lf 61026184060967)) (lf 189121973370904) (lf 3162439)) (node (node (lf 114358941237384) (lf 137998776008726) (lf 114358941237384) (lf 114358941237384)) (node (lf 16577257623) (lf 828753597881057318) (lf 16577257623) (lf 16577257623)) (lf 1892455) (lf 112163273637928)) (node (node (lf 101715094462613) (lf 1130533259983028262) (lf 101715094462613) (lf 101715094462613)) (lf 4362592287) (lf 7852564533) (lf 1008923974476415000))) (node (node (node (lf 2617319431) (lf 123159665279062) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 135250333057128) (lf 26940786647049) (lf 26940786647049)) (lf 7449665551) (lf 3326217)) (node (node (lf 112711552966797) (lf 10403037198) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 108862657576996) (lf 26941189365801) (lf 26941189365801)) (lf 1826971) (lf 3195235)) (node (node (lf 99516339626131) (lf 16845684774) (lf 99516339626131) (lf 99516339626131)) (lf 1515701) (lf 1108016365720617126) (lf 123158187761728)) (node (node (lf 86321998758028) (lf 10402725936) (lf 86321998758028) (lf 86321998758028)) (lf 70922862534705) (lf 16577781975) (lf 6641602572536254922782))) (node (node (node (lf 13356032135) (lf 828747552714588168) (lf 13356032135) (lf 13356032135)) (node (lf 92919873962120) (lf 7674521149379438624776) (lf 92919873962120) (lf 92919873962120)) (lf 14430134419) (lf 3309861)) (node (node (lf 96216999387271) (lf 137998239596558) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 852016) (lf 12148170899) (lf 12148170899)) (lf 140752589668568) (lf 3449251)) (node (node (lf 7822230220957885309060) (lf 16846258284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 499763) (lf 15906676941) (lf 6641539514444890226704)) (node (node (lf 417827) (lf 1130533261190987832) (lf 417827) (lf 417827)) (lf 1630403) (lf 17248755897) (lf 954858789788827688)))) (node (node (node (node (lf 1204363) (lf 123158993928236) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1153059506470518852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14564335815) (lf 9445881521099734106302)) (node (node (lf 10268844169) (lf 1130484879725854732) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651596) (lf 90169483231246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 119311441649815) (lf 3375425)) (node (node (lf 44533509398537) (lf 972862741596012564) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025301) (lf 747687705076613156) (lf 134702591025301) (lf 134702591025301)) (lf 7047258149) (lf 107213659275304)) (node (node (lf 31337759301653) (lf 137999849750566) (lf 31337759301653) (lf 31337759301653)) (lf 532541) (lf 15973843152) (lf 1008893188150378520))) (node (node (node (lf 11074084997) (lf 1008911881727377460) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 138003205652568) (lf 1384489) (lf 1384489)) (lf 130306155323589) (lf 3285391)) (node (node (lf 112709673787531) (lf 85221547245580) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943849737030778894) (lf 108861718052886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1777879) (lf 3342663)) (node (node (lf 1234013787166769171) (lf 891797948437413910) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 1107986675349635222) (lf 1062950674377408560) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 7047274535) (lf 123158389915688)) (node (node (lf 119309428007049) (lf 1130537658029604902) (lf 119309428007049) (lf 119309428007049)) (lf 8523341855) (lf 16443547861) (lf 123156577878056))) (node (node (node (lf 2617434119) (lf 1144037465016746070) (lf 2617434119) (lf 2617434119)) (node (lf 57727112224777) (lf 1130537662727225452) (lf 57727112224777) (lf 57727112224777)) (lf 22549241872) (lf 3391763)) (node (node (lf 7527046286980976582794) (lf 1130494775464869902) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189333009) (lf 135250937036836) (lf 26941189333009) (lf 26941189333009)) (lf 2056395) (lf 3228009)) (node (node (lf 117108525703317) (lf 16845832248) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 1621353597059760168) (lf 15034056899)) (node (node (lf 1302559) (lf 130852286480432) (lf 1302559) (lf 1302559)) (lf 11806492703664705601584) (lf 16577880279) (lf 1008905283181117470))) (node (node (node (lf 79790579942186610048679940) (lf 891797947497889800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154485291) (lf 108860778528776) (lf 3154485291) (lf 3154485291)) (lf 119311307415701) (lf 3309863)) (node (node (lf 6420178585566483398790) (lf 1130534357884059662) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 118759604551736) (lf 16308920467) (lf 16308920467)) (lf 876647) (lf 3391869)) (node (node (lf 10256777027746147745798) (lf 16846323828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1548467) (lf 1067481769849749676) (lf 9371702673355143708688)) (node (node (lf 1466531) (lf 1130538758749208632) (lf 1466531) (lf 1466531)) (lf 178127595151426) (lf 135256306548920) (lf 1008905283852206120))))) (node (node (node (node (node (lf 548871) (lf 1144026466813460520) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 1130522266879852612) (lf 99517413531813) (lf 99517413531813)) (lf 13758931077) (lf 2056427)) (node (node (lf 92918464454791) (lf 1130533257969762312) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452171) (lf 135249057988616) (lf 11745452171) (lf 11745452171)) (lf 1098997070630109332) (lf 3457327)) (node (node (lf 783713206178758790) (lf 738675560972320788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 135253889826896) (lf 64325255864341) (lf 64325255864341)) (lf 1990885) (lf 3473791)) (node (node (lf 10671562903) (lf 90170355744804) (lf 10671562903) (lf 10671562903)) (lf 1564843) (lf 17114718443) (lf 1008901983706660880))) (node (node (node (lf 1409359877) (lf 7084360467899201519662) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1130533262130511942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564237449) (lf 8658083905)) (node (node (lf 9597722763) (lf 1130494775330652172) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 135249460641806) (lf 846771849111306380) (lf 846771849111306380)) (lf 135804116066455) (lf 3522881)) (node (node (lf 79724190736521) (lf 1071941933398343700) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 90166933192740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778560549) (lf 774708756708950046)) (node (node (lf 31337759285257) (lf 1130512369261789222) (lf 31337759285257) (lf 31337759285257)) (lf 12953559213) (lf 16577896691) (lf 1008900884731887640))) (node (node (node (lf 11074183301) (lf 1144037462735044660) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 1130538760896692312) (lf 31339370061863) (lf 31339370061863)) (lf 936861435992506508) (lf 3482023)) (node (node (lf 112709673787525) (lf 1130534357749841932) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 828744798566744086) (lf 131403384938639) (lf 131403384938639)) (lf 14564368537) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 1130533258909286422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 130849266532400) (lf 35737953542169) (lf 35737953542169)) (lf 6912794663) (lf 112163273687086)) (node (node (lf 972878684850667656) (lf 107762541953072) (lf 972878684850667656) (lf 972878684850667656)) (lf 1564847) (lf 69826975162455) (lf 116561118724160))) (node (node (node (lf 11208302727) (lf 1130484879457419272) (lf 11208302727) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 1153059509691744372) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1843409) (lf 3440927)) (node (node (lf 25840603766799) (lf 1130511268139532302) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416572945) (lf 135251071254566) (lf 35737416572945) (lf 35737416572945)) (lf 15101321375) (lf 3244397)) (node (node (lf 117108525670533) (lf 13959913552) (lf 117108525670533) (lf 117108525670533)) (lf 101716973658265) (lf 16040943787) (lf 139653010448510)) (node (node (lf 855771350710796430) (lf 882806692436803640) (lf 855771350710796430) (lf 855771350710796430)) (lf 1153027620231151800) (lf 16577896633) (lf 1008923974879068190)))) (node (node (node (node (lf 1204357) (lf 1144037461929738280) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1130533261996294212) (lf 99517413499013) (lf 99517413499013)) (lf 12027736550504384708614) (lf 2089087)) (node (node (lf 11342520455) (lf 1130537656016338952) (lf 11342520455) (lf 11342520455)) (node (lf 59926403964965) (lf 7674674271766769500168) (lf 59926403964965) (lf 59926403964965)) (lf 65426915254343) (lf 3244337)) (node (node (lf 44531361898509) (lf 137998641790996) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 16509747304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1990891) (lf 774708755769425936)) (node (node (lf 14429642899) (lf 1130512369127571492) (lf 14429642899) (lf 14429642899)) (lf 2056371) (lf 17114718383) (lf 954868683783012368))) (node (node (node (lf 2483134469) (lf 1008911881324724270) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 1130538759688732742) (lf 96218610196615) (lf 96218610196615)) (lf 118760544960648) (lf 17249067233)) (node (node (lf 1155085) (lf 1130504670935449612) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 101165002326036) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9076798002144061472918) (lf 3227973)) (node (node (lf 79724123619464) (lf 747682760361295894) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819308711) (lf 1071946878650482724) (lf 12819308711) (lf 12819308711)) (lf 16443547845) (lf 878296496611885096)) (node (node (lf 10330428896601853558792) (lf 91269867831334) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12684992669) (lf 9224480056519836713138) (lf 123158993764376))) (node (node (node (lf 1105927) (lf 1008923977160769600) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 130852286480488) (lf 57728185999399) (lf 57728185999399)) (lf 7449747527) (lf 3211529)) (node (node (lf 95118293049477) (lf 698139315632504846) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 91270471270436) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827027) (lf 3277145)) (node (node (lf 86321931657363) (lf 1130538756467507222) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 936849884542795832) (lf 12953526453) (lf 12953526453)) (lf 16577781959) (lf 123157382455348)) (node (node (lf 1269907) (lf 114359611818032) (lf 1269907) (lf 1269907)) (lf 17114325167) (lf 17114783975) (lf 123159664885846))) (node (node (node (lf 13355835527) (lf 747682759421771784) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 6789041405042750504968) (lf 101716168319113) (lf 101716168319113)) (lf 16309199059) (lf 3178789)) (node (node (lf 87420906365067) (lf 972862741193359374) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187603) (lf 13288128560) (lf 3557187603) (lf 3557187603)) (lf 1144037465621446814) (lf 3195253)) (node (node (lf 7822230220957885309074) (lf 1269864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953526425) (lf 15906726093) (lf 756690508969213968)) (node (node (lf 303139) (lf 936849887965347896) (lf 303139) (lf 303139)) (lf 565315) (lf 17248985305) (lf 1008900885805629480)))) (node (node (node (node (lf 1204359) (lf 1008905284120641580) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1130537660042870852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14027382981) (lf 1720445434923434046)) (node (node (lf 10268778629) (lf 698136016963354636) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 101164465455116) (lf 59926403915789) (lf 59926403915789)) (lf 1540295949653041222) (lf 3359035)) (node (node (lf 26939175837705) (lf 891797948303196180) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447589) (lf 747687701318516772) (lf 103916265447589) (lf 103916265447589)) (lf 7315726437) (lf 123155503407128)) (node (node (lf 7895918115861830975622) (lf 1071946881670430756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150015983770) (lf 17248936145) (lf 1008923973939544080))) (node (node (node (lf 4630814725) (lf 1008923975952810030) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 1071971070926241872) (lf 11745419399) (lf 11745419399)) (lf 13758980235) (lf 17248821441)) (node (node (lf 9887652990688889487364) (lf 1130512367516958732) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 7969930269934786052116) (lf 61026184060943) (lf 61026184060943)) (lf 14564384981) (lf 3211591)) (node (node (lf 114358941221000) (lf 1130504671606538262) (lf 114358941221000) (lf 114358941221000)) (node (lf 855785096216887446) (lf 936849882931986480) (lf 855785096216887446) (lf 855785096216887446)) (lf 7449944167) (lf 123156576927779)) (node (node (lf 119307280507029) (lf 1071947981182058534) (lf 119307280507029) (lf 119307280507029)) (lf 8523358271) (lf 1675403390463279156) (lf 1144037460855996440))) (node (node (node (lf 4764803079) (lf 139653010784382) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 138005219033192) (lf 57727649128485) (lf 57727649128485)) (lf 183623811121166) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 16845488142) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 114360215797796) (lf 35737416622125) (lf 35737416622125)) (lf 1728715) (lf 3309923)) (node (node (lf 117108525670547) (lf 1269808) (lf 117108525670547) (lf 117108525670547)) (lf 12953526441) (lf 197919140266084) (lf 123158390112320)) (node (node (lf 103364630364308) (lf 16845176880) (lf 103364630364308) (lf 103364630364308)) (lf 11806208975238779568176) (lf 2023655) (lf 1008900885134540830))) (node (node (node (lf 1122313) (lf 1130504670667014152) (lf 1122313) (lf 1122313)) (node (lf 101166412513416) (lf 91268592222216) (lf 101166412513416) (lf 101166412513416)) (lf 16309182611) (lf 3326245)) (node (node (lf 96217938927759) (lf 1062934733740933134) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 15972810800) (lf 16308936883) (lf 16308936883)) (lf 140752589668560) (lf 3187075)) (node (node (lf 1237015) (lf 15973179502) (lf 1237015) (lf 1237015)) (lf 417835) (lf 15906676909) (lf 6420223621556246741008)) (node (node (lf 1351843) (lf 1071957876786708536) (lf 1351843) (lf 1351843)) (lf 1663171) (lf 140753999134936) (lf 1008901985317273640)))) (node (node (node (node (lf 1597587) (lf 1144026467081895980) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 936857584546742342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027382921) (lf 9445881521099733975230)) (node (node (lf 11342585993) (lf 698140415009931276) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125925) (lf 9529851918) (lf 130303739125925) (lf 130303739125925)) (lf 135804116164807) (lf 3408193)) (node (node (lf 10035244958226898321416) (lf 1130522263658627092) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 103915996881045) (lf 8781397866791225835556) (lf 103915996881045) (lf 103915996881045)) (lf 7852630117) (lf 94568940011564)) (node (node (lf 48929945346069) (lf 1130504672680280102) (lf 48929945346069) (lf 48929945346069)) (lf 4094074925) (lf 140753462198480) (lf 6420223625954293252120))) (node (node (node (lf 13221568645) (lf 9371810779537410097204) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 1130533263338471512) (lf 26940786663461) (lf 26940786663461)) (lf 114912724033677) (lf 3293443)) (node (node (lf 95118293049483) (lf 137998105378828) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 118757322850326) (lf 96218744414351) (lf 96218744414351)) (lf 14564384921) (lf 3359055)) (node (node (lf 10134659219) (lf 1130512368188047382) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 1071957873766367280) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 7986864231) (lf 112163273670700)) (node (node (lf 828746454143238280) (lf 1107976778201088038) (lf 828746454143238280) (lf 828746454143238280)) (lf 1581247) (lf 16443547829) (lf 112161730035756))) (node (node (node (lf 4764917767) (lf 698134917183275016) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061833) (lf 1130537662861443182) (lf 31339370061833) (lf 31339370061833)) (lf 1712333) (lf 3162391)) (node (node (lf 7527046286980775231620) (lf 85221681004558) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622097) (lf 140748495257636) (lf 35737416622097) (lf 35737416622097)) (lf 1663131) (lf 3260777)) (node (node (lf 99516071190661) (lf 13154607172) (lf 99516071190661) (lf 99516071190661)) (lf 1515689) (lf 197919140266024) (lf 15034122307)) (node (node (lf 157232243326990) (lf 138004682096688) (lf 157232243326990) (lf 157232243326990)) (lf 11806492703664705568816) (lf 140204310323415) (lf 9371756724247253647390))) (node (node (node (lf 9740061023700435124228) (lf 1130512367248523272) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020251147) (lf 114358336749576) (lf 3020251147) (lf 3020251147)) (lf 134704738771093) (lf 3326247)) (node (node (lf 711647915559436422) (lf 1107970730014720014) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 12348883000) (lf 1482805) (lf 1482805)) (lf 942183) (lf 3416479)) (node (node (lf 10256777031044682629126) (lf 16510050422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1548459) (lf 1957999) (lf 6641602564839673528336)) (node (node (lf 1351717) (lf 891820488761327684) (lf 1351717) (lf 1351717)) (lf 1459221259480481796) (lf 140753998905528) (lf 954868685393625128))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963886879764824104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 107762542248004) (lf 125905692598437) (lf 125905692598437)) (lf 14295801989) (lf 8658002029)) (node (node (lf 9731907719) (lf 1071941932593037320) (lf 9731907719) (lf 9731907719)) (node (lf 15772016811) (lf 738665108900970504) (lf 15772016811) (lf 15772016811)) (lf 1098995421161226388) (lf 3506479)) (node (node (lf 1187857) (lf 747682760227078164) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 140751448047696) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 3506559)) (node (node (lf 10268893319) (lf 828752501791981604) (lf 10268893319) (lf 10268893319)) (lf 1564827) (lf 16040943791) (lf 7084360451406527102992))) (node (node (node (lf 2483101701) (lf 1008905284254859310) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 1071965573368102982) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14564335753) (lf 2105599)) (node (node (lf 11476787339) (lf 85221546786828) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674276) (lf 140747018862606) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 8191327264458147414166) (lf 3547567)) (node (node (lf 114908697059469) (lf 1130534358286712852) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 1071946878650023972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443613413) (lf 123155906060318)) (node (node (lf 48929945329673) (lf 936839992360697894) (lf 48929945329673) (lf 48929945329673)) (lf 12953559197) (lf 16443662547) (lf 1008901984243531800))) (node (node (node (lf 13221666949) (lf 116561924325440) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1153059507812696152) (lf 26940786663433) (lf 26940786663433)) (lf 1062963875027697804) (lf 3514795)) (node (node (lf 95118293082253) (lf 1098963530625744908) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 7674674279463350894614) (lf 855780147877691534) (lf 855780147877691534)) (lf 1843417) (lf 3473751)) (node (node (lf 1220629) (lf 1071941933532561430) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 7305793459875714990136) (lf 31339638497305) (lf 31339638497305)) (lf 16577847527) (lf 123156979802158)) (node (node (lf 972878684850651272) (lf 138001863180336) (lf 972878684850651272) (lf 972878684850651272)) (lf 1564831) (lf 17114783987) (lf 123158188490816))) (node (node (node (lf 13355786375) (lf 10402988040) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 1153059509825962102) (lf 101716168335525) (lf 101716168335525)) (lf 1712273) (lf 3473695)) (node (node (lf 2080514063) (lf 891797947900542990) (lf 2080514063) (lf 2080514063)) (node (lf 11215908654132681343016) (lf 140748629475366) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 17114587351) (lf 3309933)) (node (node (lf 117110136348821) (lf 16846028880) (lf 117110136348821) (lf 117110136348821)) (lf 12416622761) (lf 9224444023324234301610) (lf 139653010145347)) (node (node (lf 999886538786652302) (lf 1130511270958104632) (lf 999886538786652302) (lf 999886538786652302)) (lf 140750441922748) (lf 17249001689) (lf 1144037461258649630)))) (node (node (node (node (lf 1335429) (lf 6641611587432091074604) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1071964473856475204) (lf 125906229502117) (lf 125906229502117)) (lf 15503909063) (lf 70927023792239)) (node (node (lf 92918464454789) (lf 1107970729612066824) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 7969930263337716285448) (lf 26941055082509) (lf 26941055082509)) (lf 48934106488855) (lf 3309873)) (node (node (lf 26939175854089) (lf 1130504671472320532) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 135255768875116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1925315) (lf 112163273441296)) (node (node (lf 10671546503) (lf 972867689868099620) (lf 10671546503) (lf 10671546503)) (lf 1400987) (lf 1144045712696983726) (lf 1008911879311458320))) (node (node (node (lf 4630618117) (lf 116561924177966) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 1153059506604736582) (lf 127005338443943) (lf 127005338443943)) (lf 118761216065672) (lf 17249067201)) (node (node (lf 24740152582155) (lf 882790748511567884) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433647) (lf 118757188632596) (lf 1433647) (lf 1433647)) (lf 9076798001593970114710) (lf 3293509)) (node (node (lf 936828446616682632) (lf 1130494776001740822) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416508055) (lf 828753594659766310) (lf 12416508055) (lf 12416508055)) (lf 16443547813) (lf 783718705078321192)) (node (node (lf 10330573028832560971784) (lf 137999850209318) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1564735) (lf 2007157) (lf 963886878691082264))) (node (node (node (lf 1006706695) (lf 1144037463540351040) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 138004682096744) (lf 57727112241161) (lf 57727112241161)) (lf 5436399631) (lf 3227913)) (node (node (lf 112710479093893) (lf 698140415144149006) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 11006246948) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827019) (lf 3318163)) (node (node (lf 99516071190675) (lf 11007123492) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 9076689904751377694788) (lf 12416622761) (lf 12416622761)) (lf 16577781927) (lf 123158390014004)) (node (node (lf 1269899) (lf 118757658394672) (lf 1269899) (lf 1269899)) (lf 17114325151) (lf 17114783959) (lf 139653010391166))) (node (node (node (lf 11208417415) (lf 1130494775062216712) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 81372987424776) (lf 828755251310133384) (lf 828755251310133384)) (lf 14295916691) (lf 3195173)) (node (node (lf 96216999387275) (lf 1130522263255973902) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717953587) (lf 13959299120) (lf 7717953587) (lf 7717953587)) (lf 141302345441489) (lf 3309941)) (node (node (lf 7822230218758660702340) (lf 2056296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416524441) (lf 15906726061) (lf 123155772473360)) (node (node (lf 319523) (lf 1130522266074546232) (lf 319523) (lf 319523)) (lf 581699) (lf 17248985273) (lf 6641611585233067819048)))) (node (node (node (node (lf 1335431) (lf 954868685662060588) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1107993270875504708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14564253893) (lf 1720444884563640382)) (node (node (lf 11342520453) (lf 1130481581190922252) (lf 11342520453) (lf 11342520453)) (node (lf 90671650296583557193433100) (lf 114358605185036) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1540279456911376406) (lf 3391803)) (node (node (lf 44531361882121) (lf 1130512368053829652) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 6789149506826970382372) (lf 101716973625493) (lf 101716973625493)) (lf 7852597349) (lf 123158389784600)) (node (node (lf 1253401) (lf 1098968479434702884) (lf 1253401) (lf 1253401)) (lf 4362575925) (lf 17248919761) (lf 1144037460319125520))) (node (node (node (lf 9463472261) (lf 1144037462332391470) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1153035864219058256) (lf 15503581351) (lf 15503581351)) (lf 130305886871749) (lf 3195139)) (node (node (lf 86321394720907) (lf 936833944040112140) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 10066722838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14564384981) (lf 3260743)) (node (node (lf 1204243) (lf 882790749182656534) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 972878680487821360) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 7986815079) (lf 123156577935400)) (node (node (lf 101715094462601) (lf 1130534359494672422) (lf 101715094462601) (lf 101715094462601)) (lf 4228243487) (lf 16443662549) (lf 123155906789406))) (node (node (node (lf 2617368583) (lf 123159665344598) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 140754333728872) (lf 31338833158153) (lf 31338833158153)) (lf 183625824387086) (lf 3457297)) (node (node (lf 7526974222789667537028) (lf 738675560569667598) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 11006705700) (lf 26941189365777) (lf 26941189365777)) (lf 2056403) (lf 3178857)) (node (node (lf 86321931657349) (lf 2056240) (lf 86321931657349) (lf 86321931657349)) (lf 12953526425) (lf 1621353597059760168) (lf 15034056739)) (node (node (lf 103364630364300) (lf 129752774836272) (lf 103364630364300) (lf 103364630364300)) (lf 96718788228421268288241712) (lf 2023639) (lf 6641611579735509680158))) (node (node (node (lf 22541129293831) (lf 882790748243132424) (lf 22541129293831) (lf 22541129293831)) (node (lf 101166412497032) (lf 9127198728) (lf 101166412497032) (lf 101166412497032)) (lf 117112149942421) (lf 3162407)) (node (node (lf 96217938911371) (lf 1130533258372415502) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466515) (lf 16509747248) (lf 1466515) (lf 1466515)) (lf 140752589619408) (lf 3219847)) (node (node (lf 47830433718291) (lf 16846274670) (lf 47830433718291) (lf 47830433718291)) (lf 1414164371881738282) (lf 15906480301) (lf 7895963147455695224848)) (node (node (lf 1368227) (lf 1130534360702631992) (lf 1368227) (lf 1368227)) (lf 1728707) (lf 140753999134904) (lf 9371729708147047514152)))) (node (node (node (node (lf 7158066364012550996100) (lf 123159530799148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 108862053875782) (lf 1368103) (lf 1368103)) (lf 14564253833) (lf 9445881521099197104318)) (node (node (lf 11342651529) (lf 10403020812) (lf 11342651529) (lf 11342651529)) (node (lf 103915460010125) (lf 101164599672846) (lf 103915460010125) (lf 103915460010125)) (lf 118211661586583) (lf 3440961)) (node (node (lf 10035389090457605750796) (lf 85222084116500) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 828752495148138532) (lf 134702322458773) (lf 134702322458773)) (lf 7315693637) (lf 13691805852)) (node (node (lf 31337759301641) (lf 882796796832153638) (lf 31337759301641) (lf 31337759301641)) (lf 499765) (lf 17181819088) (lf 7895963151853741735960))) (node (node (node (lf 10000375941) (lf 123158993993780) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 1071975468972752984) (lf 31338833174565) (lf 31338833174565)) (lf 130306155323533) (lf 3318163)) (node (node (lf 112710479093899) (lf 1062934733606715404) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 10067181590) (lf 131403384971431) (lf 131403384971431)) (lf 15101272277) (lf 3457359)) (node (node (lf 12013707411) (lf 1130522263792844822) (lf 12013707411) (lf 12013707411)) (node (lf 1107989973884518550) (lf 1153022668266995760) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 7449927719) (lf 123156846370860)) (node (node (lf 972861642219094152) (lf 1130538757541249062) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953575599) (lf 16443416757) (lf 123156846313516))) (node (node (node (lf 4765048839) (lf 1130480481410842632) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 1108016360619688046) (lf 57728186064937) (lf 57728186064937)) (lf 14027432081) (lf 3424537)) (node (node (lf 7527046286980976582788) (lf 137998239137806) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416605737) (lf 11140464678) (lf 35737416605737) (lf 35737416605737)) (lf 1126021966727823514) (lf 3309929)) (node (node (lf 117108257235077) (lf 16845930564) (lf 117108257235077) (lf 117108257235077)) (lf 1515673) (lf 197919140249640) (lf 15034122435)) (node (node (lf 157234323775510) (lf 138005084799024) (lf 157234323775510) (lf 157234323775510)) (lf 11806492703664571351088) (lf 17114783959) (lf 1008911880250982430))) (node (node (node (lf 9740061028098481635332) (lf 85221278810120) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745468587) (lf 118756383326216) (lf 11745468587) (lf 11745468587)) (lf 134704470204565) (lf 3457321)) (node (node (lf 783705509597364358) (lf 1130538755930636302) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 135252279214136) (lf 31339638579237) (lf 31339638579237)) (lf 106994141370981130044981282) (lf 3539325)) (node (node (lf 87421443301523) (lf 16846340214) (lf 87421443301523) (lf 87421443301523)) (lf 1548443) (lf 8523735147) (lf 918828891647606800)) (node (node (lf 29140078370853) (lf 1130512371275055172) (lf 29140078370853) (lf 29140078370853)) (lf 1459221259480481796) (lf 140753864687800) (lf 1008911880922071080))))))
set_option maxRecDepth 524288 in
private def p22849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145c2aa4c6d806631ae5c38c69970a2efa2a1c24d0cfa150a31bc6370d6931761f78c5c983f14ec60f4c6780e22e42632c0731721318e0f7822698c3042403e4c5f804a069c03f4c5d891e1032611c1ef1845316e2a88c58987314ec61c4c5980da2e4a62bc51918ab14d42ac4c53822a01f2600c517181d1bde5c28c0e8dc31b8432944a19802194a24ec4a109391b8e37b86e298a3148c2da4c458526147c6224c4f8cee0ba2381c285058d18b631684e309e91a56381869506ed31361e1862f07cd12ce0d384b2987307bc1238c389897175c19d4c4980720282617c05f185d311e2eb84aa8d130e2c16346778d1219da37ac6a90cbb1bd432e4c2f986a30bc2a14c458ac215aa621c0a5020e03fa620c2af01fd30fe1f78493187630be61786b8887310e426f449d893a137a369c055186918fe37b86d309fd020e31f86ae81030204000808287ff0fb401483fe97a30a1c1ca46ab97a21aaa61ec0290959150e0f78543044d30ee0f78545044d2f660f7819f17b2020261cc2b1044930de1578104986b0fbc2a0848d081930ce36b8558986313ac0f4467d8dc219f2617c6cf0cf530b635c8c27984e1552615c5150ab530a6286858e984f1b3c36f4c258d661b5a611c2b3044912b61f6852307fd12ae25584cd095905ee23584a8800701440bd800300fd1b8634c86e10aad124e2a084930819194660780550dbe01fc19ec6cf0ca10cee19d83830679308601b812517e12ef60f68bbc865307bc1944c1f83de09341138bc90ab930760048194983707bc125822517ae01fa194c53b00b6089a193c32906f60c9a60cc6251019305e01b80a10026036257dcc17155a069c57d4c17834a06ac5574bb98ba22ee255cc1f5008208520cdcab9155e2bec0cd8abc95732ae455681a315552ae60d4819d1571305609e8168982711942638c029823006c05f8b6e981f14e42ad4c0d84f60ada605c5310439302605280d4980f0f1419a4c05827a0652601c63109ed2dae5b582b698031a64370420183da00b414a820097ff04f40b74bfd8c6616825fdc36b17f318cc1f44bf782ce0c92281c5010a06163c2cd4bf5814a03fa5f9c0a501f52fc605280d897df04f4052801e97db0dac1f441d78392075a5f5c0a501ad2fa60e781c901ad11b623685ac97cf1ad4376c6f70dd92f9605280fc850307e4140801e97c70efc1f04be1802e14425efc3ef00be10325eec2f107292f6e0fb854b0a212f661138bd78d4a192a5eac26b0a96019411c4bd380fa19be3378bd18dee19325e7c6db0d1b1bc43464bcd8ab22f2e1128bc98d4a1b5a344c6f50d112f1e00a801b01f916a628886030b52137a5e2c3b107ad2f0e1cd860a87fb0fb41fe46b38dea1aca566cbc3159a2b8c11e8ad6959b09541248acc97872b3c579824315bd2f060f68200977f0fb428c83fc977b0c0c28d803104052e1e28c855a96db09fc05380fa95eb2bd408c810b15452bd65488113152d187e09e816a81bf13ac1e7861e81b7036c00580de956f0f1c5b647a3880211122efc60109ce177c30e46f3876e03ac0f046e988ba1682365c3b10dd107a60e581e882e7190c332416d82da00340b943eb83ea00ec297831904da086a1f4c3eb06f20fa231cc01b002a13a407e4637800e18e431b441380e2104a32fc6010b8e187426685ac894b1bcc32f4005800a0004365441387e612942a6841280ef015408a807715d91e7628d820082071e742c187a280ef04540288ab700ee04540838053009e013454e8adf15ea0b140814077822a045c03b8aee820715441f981030322104a03bc11500ee2bcc20a8535170e2baa5ddc35f0bf92ee61e4861a976f14d42ae4bb585f20e525d9c5bf0bf52ec61788336975f011c0b746e987360f6a366c01b032918ee31d86cd0965188630086208d271ba43494bad87e207d4024801e97572ea42ad46ef84fe0a9231fc63f0ddd23e647d88f909bd2ea65d286d8974f1b3c3574ba58dee19ba5d1c13d0ceb011418f816e8c83190433a40ab839e02aa365c4b30d960ffa5d0c6e90d992e7e2a4855105912e765c188dc973715f41664b6988aa191433346bf96d21afa5ccc3ad03a92e5e0b28155003d057e0a8815f003d2e5613f82cc97270fcc2094b9187e615442094b8f8d5a19563788654971707245c546bd8e061af2372c6f10dc92e3637b86aa8d8b0014000851f0ad60ff437286f10d591b0e38186c28c8b191435f46818dfa1a02321c6430d892e2e1d381d697131abc36786728d971aac37b86ca8c37180430d4b87800a000428c83fd0ab62e1635586f70db12e0e0e581cf01f92e0613f82c896ff01e453b4b7d874a0f82168c33f07160b425bdc0cf03ad2de60fc81fb0729196613f82aa823f1a8c08f86478c8e19625bbc20507520a92348c6fd0d212dd61788b7384fe0ea41ca4b71875605641ee4b6f83ae074c1d5816e96db072c0c281e88d4b1bd433b41018202004c08146498c921a925b5cb610c292da6375870496cf02245b2c18703892d8e15b8b618e0a1a1637586848d071c0c3414b5f827a007a0f5c1cb03d52d7623584848df71bf437d4b5b8d36198638186608da31c1c334c6d10cd11c06381870096b30dec19b4b5787460f825aac3db16a71c04381869a96a3072406983df875a075a0eac1c902b607521eec1c903a90dc61ef837107b9) (ReplayFast.packedGroup 6 0xe141654d7f82b6074a6bec22b067535ee0ad84829af331fc1644d778b060ada5a9cb530c2535d606481d296c7160c5b186169ae711cc0a2463586da18d41f2436186c20f92279c3bb0c29138e27184f29ae314ac10c4b9b81c22e6a6b7c687056d085e29582168d0f19a4343462d88c218b26b6c22b059135ae2c186169ad314bc2fd4d678c4e35962c68bb89ac702641b782769ac308d46034d5f8aea15bc2884d5d876a184a590c3bd164135062648d409ab7133c223446988d204d26acc5c31aaf05d419d4d5584620cd26a9c4d5088d35063188d409aa3032c09a4d4f87be0f7401f80bd029a007a5abc3ad16ad353623781449a9709045984d498a56086a6a3c159064935161028322877f0e941df4d43818e076269ec6331a79350623484f69a7f01ac00f4d3d86da0fa269dc0eb03c534e61de835907c134de2728ab69a6b0ef41ac83e49a5b0f2c6964d338da20782698c5830c2934be0b383dc877f0efc1f344bf897e13ca696c0f5163534ae2e186129a5314bc10b4b57818e075a1a6c3bd069a2d5a693c35907d1349602282149a4705d42e183389a4308ac1634d1f842e0854280800904710d5e1de835707c933362928ccc9a3b06c46024d1b8076086268cc2511999345e027810f00f50c0e0d283030cde0202658c13d036a00fc6584b5f80d22d7a68ac11b0101344e10e80d302d93446013811517a633ba03bc07f00ee0202687c53b1939343603e833d0dbe303a685c02518be1aac5df4d098dbe156237ec06b0df9341e29d855a9a0b14ec5c34d03874e0f82680c53b009e33fe3258cfd8d4a318a67dc02507f9322e2928c8a99f313a40f54cf7808204ba67ac531009232da679c0450a5e0c7c10d4cf1804633a2677c51b199933b62988049081133ae648808099d3324403e4ce78a72009c672c51b19b5338e014807e99230cf46484ce18a3614d45d58ccc99bf146c62a46e18dc23186011804f18c1337609e831702dd336e370807c99b30cf436f8bb6984714fc6114cd7862e086a2b3c4330acd335603e8cd397ae0892668c551047132fe18a8cbe999f018409280a518353336016828f17810c0e01983030405332e02d8c6299932ea427c4cc785e20f1419c4bcf85d22f3c27c4cc587521962661c1810501330612a8cbc997f0a7c10a4cad8a7632b265ec52519772f045c483fc99732eac0f64cb78472086c5ba82188d6f14c410d463b8a62086231bcb23091e04e631d86b6805704e4051802b0c6d06de03181b7014118de1f78637164532d601d82149967146c5d54cb188fa05ba657c3ab07b932b601a851b194b2f342ac4c9d8a36156a645c03507f92f6629d8bd898bb14ec127822498731a9461d4c1b8a8a017c3528c4104492e462bb859a8dfb0b1437e4b8f98363232596c3c706712c9e28c8ca49647017462e479f84be1e7a590c35707c12b4e5698a9a963b0a1c2884ad399162b4a56bc47f08112b4e5698ad700ca2e4258cc3c107cd2b5e54d8c8b15ad02d628f80a3005e0a4c05a8b8f07f92b5e56a8ad71632019c58e4ad795aa2c8c0338419164e2c8456b4b2788a22cb45c982490a922c9a591cc3916452cae1248c9c96472c8c64e8b2a995714546164ca986fa075a653c5150aa932963578c8c86370c6c2404ca38db21552650c3bf07c9327e2a48b9299371b5c5c34bd997b22f2a590cc9d19362c8264ec55d1795326e02b8519044d32665c68c978db213e264ac3cf192713ac0f54b1d88a22e4c2a48b1c99231b7c27c455d8d4a1572596c451172615245964c8f8a2e156a646c02f177d322e2278ad499132e141fd4c878a321b02642c2b10449320e2f385a0984b0de419f4b29984a13e258bc2f702891e763ce8b29162e092458f4c7589061354222455f86be0cea2aec6d709f3157c27c855c987f10d4055498d9316263426f42d1878a0b4261ccb2b163209245914c1b970a2e1a5eccbc9170d2f3636c8b8d07f92f2e02b82b10a7608925accb5907c52dbe05b801e963713940f5479d8f3a2c941228b1a8f3b093412f8b148dfb152c11c46f18a32303a375c05318351b561258bd88d9f07245b746c18a762f3235cc51518e91a9e29d8bca8a8714ec2a14699809e30e234bc05f187d124e1f7849283db07b43ce420383da080a1fdc3ed07f508a60f78228844307bc110440d87de1032112c1ef0449088e0f782228cd71a9c33546538d32194a003c6cf000d19fe36786b88cb71bac33f46578dd6195a1bbc6fd06ed04ee37e813a8c7b1bc436044ff8daa13fa1bbc69706ed04ee32d813a800f18f40034c3b80be30ea605c1f5181511b6301846c840314841004bbd84b22ef25bec3bf16f90f7e0e483de828b07340a245ad8c0616b230cc6010c311876300861c847307dc11c41d38392074a0ecc1c903b108760fa821c843707d410d421783ea085a10cc1f5043110261f884088acf18142b3421583ea08520f3c1cb03cd07960e581e499030f242ef40df8c02037a63fc38b070a0cda63ec17f003d089e29d81ef0cfa089a156c5190d5e31da154c2a906fa0ab263dc5d70bf531e60338b9298ef00cc5df4bd582d2006c06a4bcd84922f325bac3c516e90b0e0fb8bd5057e0b0c6134c7584be1562639c435088d309e1958394979709240f78bb705662f2a5e6c1ef05662f32357cc270d5d31c600d80fe98df)) (q (ReplayFast.packedGroup 6 0x1a3c26e803d08920a4c33b46e3823202443bf46e1811e1dfc08c89648d1f008442e803d007622bc38f88a1198222ea345c1ed0c4319cc5d38bbe8167227c310829500420dfc1c782ab022a1a3c345805501661954478866d058a26b4123854519a9195602a851504c23432059c1150526008405186e10dc6281c024899104a60804338865501651b8e08a80b48dc3145413085390dc11a2e010873d022a0a4c50f82610f7a193433c868b05d20abc3718047122a19b44738bcb1a2e268c0cc81a512761fa619789e88dc7137422486e28f7b145426e81cd09a613640e78b8d174a08044c68bad07fa27f239ec11509ba105422482930dc7119c3bf468f89ba111c08a829300ea0dfc1c782ab0d1d1b16339833d00ed1a3e09a877e8c9f073c0e582c502091886327862104c225b2310c64f052a188434783f910fe1cf2347c62110ba0a4c1bf838f055613740e484490f79188614a8091039e072c1c783870c4203f4166464f871e0e1c31082cd055e0a541bf82ab039e072c32786c500421a3c371885d007a00ec457871f1142147c1748bc1174a1a2a371c29305d21a2c3718ba5188a080439ec73d009200f4435473d90ee00ec4c4468f89ba230c4438293007a11243f4808f0efd193e1c783870c420b2415782950042193c38f868f0a422f04338868d05d20e3c1c38da70599193e1c783870c420b24166829506fe0aac0e781cb0c9e1b1608380fc8c9f011415780210d8a193c39e48bf926e0cbc4f2464f839e07345d6807d0c9e1a341748293115e147c6d488ba8e7b0abc4618293179e2932362c1cf039a2eb436280810c9a193c5c6868d05d20a4c457851f07f91b160288055039e07345d681cb032e1cf43628195117e0cbc48a81a513d122fe02886c5065e22fc24d81a50356246a362c561113a1b1449b48bf8ac222ac4f286c585261b1239ec051124a251c0d2832f13e91a3e010871f1142265408a82e90d161a3c371833d188a2624023890500ee06940cc8987065e24aa310c6210e7a253a408c4a100f91cf639e881104a621fe12a887e9023204431089750e3e0804338868d0e4a073c0e5810511a5204639e82950c4225d438f881110b920760298c2290232284290802104a62f045d286d918aa22ea39ec4dd052a00f4224837f071e0aac310871f0ced1c9615a810b05d119de0e487bc8c4325d426e81cf039a2eb42248295008a00ec1bf838f055619dc31088af10ba226428f8725114608e429988bb04c23692392c2470e4918860e781cb0526204431081050e39188640884d3070e08e42a786210b06207233bc0450076073c0e68bad004208ec39e8293117e21dc488811511ea267c159853f00a60ba433b822491eb08ec0e781cd175a099c4f28a07034a14d435c84a100ed22fe28f86e7988a36bc373473d847622ec29a8da48e4b0acc29f8053044a19e45c68cfa8e3f1c7c6d588be8e3f0a3c14989928e3b1c7415a82b113691c7626e84d309b2236415988f88cdb073c0e58104852b0dfc1c782ab09ba07340e781cb0e3a275c453871f130a0a5439e844907e2007c0fb8725133223d411d8a2304022724336854500be1a9411282af020a03ac46e48f583ee2664395824313a51cf64c282950e791c7e26e81cd0392073c0fa8bad003e112438f4883839a073c642471d91ea0dfc1c782ab110607340e7871d05220a4c45081f5175a007c1f985071166086411d8db3116e113c44a8b831b7302742154db385260fcc45981cf039a0a444508bad115e137422488a3071e0e1c6d982c7112a0ac43a24db380be1514505885d005233560e781cb020a2e0c157810719a934265eb807c8e3b0dfc1c782ab09ba1c74224873c990b08640fa8507003d26c61d983d88e7b07340e789b10e7a007a38ec37f071e0aac0e681c9039e0fc438e801e9493292412a8249130529264c8823d1359282e0948b8291eb07340e788f51416007a511c41904e5282e1bf838f055607d44c988bf051e26c60e4871c91eb0dfc1c782ab110626c445f81cf03960fc41f98a0b144600bc2a2805f1492264c1478525047a2f0447a866c9493141c10c8d09149123d63528c85044a30dc47a4d09847626c41f98a2307e2282c01785191a1236be5d383fc9a131514684488389ba07340e781f7003e0fc41f98507089236bc45f8a0b144600bc6d98993043208ec1348883149204546dbc0550a7236d628c8cda9b670a3c39e4daf89ba0fc42248daf05221cf26d8c255197136be28383f307e236bc149873c9b5f22bc45988a10a3e086411d826910ba22ec652c0290a7232926d6c05f0d8136ae14888a09b5307dc0e681cf1b5208ec130885d0076007c28382189b53073c0e68bad115e14d40fb8da5003e0fcc28388b30432114c1348559112a217436f802900aa0cf403e8da7820e2e0a6d2c1cf039a2eb4457804518da22626d1c1cf0396020468b810701fa22526d0c23104e904e624681391869367e2a8807319e936761158d9b86b609d26ccc56d0ae614426cbc4e90bae06442544d9583f207dc16344b588d612d42414d93863e177a6c8c2850599362e13d80e91b15363e1e384e9032207a26c6c3c7030a07926c5c2d71b130ee42c18b6a9b0f0f1c0c781e49b0b08ac1654d8384620cea25cc4e1097213c26c0c50d0b81177e297821c859f0f342ef42cb859e) (q (ReplayFast.packedGroup 6 0x7dc4f4889f023207340e783f3003e00ec3b68c8d0d621904431894e8edb00ec0e489870ed919de17584dd093207dc4f484450a1e1bf44aa889f071e07341bf81cf11320fcc00f803b054a26441478676913323c4371c44f143d143e24c82eb03ee27a4371823b04d2143c45088bb118622bc01a851b179a315a287c95509320bac0fb89e90dc608ec134889912d2143c5d38a3e8a1f13744aa849905d607dc4f484450dc60dfc1c78269054a08ec44c8969016622e4287496983ee07340e788ed87e6025c00f4899916e280451a8a3115aa333429a851917551b8e4b2849905d607dc0e681cf0dc600ec00f83f311d91b8e4aa849905d625a426e81f713d21114059838f06fe0a9428780390dc622644574987940e09544c448b98dc622e2447c88f13f9143e0e681cf003e141c287857a92d30a24441896914bd220e01d888292d307dc4f48969039a134c26c81cf186e28fc1f98551003e00e444c828f1322265429a8b8f04be261c19783311726107c2544899914222ec461889904aa311629a8c6c986f102c45c8ba7851e11344ca4a5f916e0a3c56a496992d222ba4f2c35f0312175c19c48ed92ca258422689748e67253c12889588e57279444f42eb92aa12644b288ed06fe0e3c15287330e560bac44f4a3f89ba134c26c88b3051e263251bc8f1056226b2511c9830562235a4fac98314922f2c4c849e9839a073c1f8803d003d1cce39989650e8b113c46947338e660dfc1c788ed054a259424c89550e8a0bae524811903920bac3b6c09701221db2175ca49023207340e7801f129e0a3c175809d0e192796147894e8e8b228c45088bb047a151402f81cf0396343c36b86a5186e0892399c74511da13741f88445093225540e781cb14921ccc07e4969851e2622399c09d0e651d161c788ed09ba0fc4222896512aa0e1c16389690e8a29244f289ad133e14e45c749e58a8a0ac447188f113af09245c74993889e238a4b4c44f112923b64b281cf039a2eb426e84450932255444f81cf039a07d401d801f02321c3c04e87330e5b2544124896c8e570fcc4b042eb839a073c395872d003d0ba62c882e905d628dc144828f07a62b544f6803b04da220a45cc8b3089a230a447c44d141d21ae03e8bd71845126624c896c90bb01146c94811809e106c476449992aa219c130885d0166073c0e5881110d6223c0118499117225a429c805511162b54226844f132a235c66a8105058a260a4b4c26109ba134c26c898d1a223384029804f00a2289c4d188e7127624de37e832f04ed246e4fe888b131122e60e681cf175a10aa24cc8670166255442e8811111e07340e784991172263c5d68430917309846888ce100a6013c51f89a90c9e23b224cc0b312aa21744338811111e21ac45c894f102202cc4aa886710ba223c48d886b11720fcc13081cd039e07d45d6801f008a12645078911176e008c36c86df171a0cf403b807b032e1ef449b449984c2126436c8b8d1919126662b8b870a6614dc24c8a5e923721ac1308c91123524de0e681cf12562eb464689369237008c03b8c6100fa065c02980510f7a24b432788ce9173008c130828f19de34443388673009e0144346833d05d201dc15781970f7a19b4467488f90d6098445c888f123622840138969067a1b7c13084f892d3368c03e819700a225a248dc261111e0fcc0e681cf03ea14ac5d6801f115e008402288991236368c03d819712d31ef444e491b8c9a0cf45c686df095a315c5c388c7118614dc29d85631196228c2d28bda911f07340e788b3111e14e402a8bad115e00a46da486b8236045445b481190ce25544358811022a227a408c0b30b26255413084dd09a61364408888f123626346708a269237008c1308055111601f466c8994911f2284459888b80aa339a408c0b30b26255413081cd039e2eb444588af118622cc0148c5700aa2042445c1cf039a2eb4130888f141e289c29c888a911f073c0e68bad04c214d44ae888b80462e1c36f833d10ef01f402a896090d7217420d8968893312645c9486384aa33ba42ec955039a073c431888b10ba21dc5d6886b04aa33bc5d286d9039e07345d6886b04aa13e2445c95504c2222c45784f9022a008c13086df067a01dc03e81ab0342014c4f28937065e267a445c95504c207340e481cf175a222c450851b004e13e436c86df174a0cf41018da305fa065c0d081a7113a22640238c149117222c08a81cf039a2eb41308c91004601dc03e81ab0342014c4c3892b065e260a445c261199233ba431c86312a921ee02a840c90c7218c1308873993221b60148bbe90c721ec28c885d10e600bc48d823b04aa0924435886d111e31dc256886319e6222a447c331111e14dc357491b971e14dc29d888f066221b243dc51904be21ec2ad86d90dbe2e3419e891b10ba251e01783fc90f7097c64b853b0a72097c0e681cf171a2e9463b84f90dbe0cf448d885d10f621b44318ccd03ee21ac02283f3003d246e01481ab00ee368a47ac56317b5221e121898490ff0fc41f9842c863707340e484d902d60c6c0b447bd839a072c24d81948eff146428d89c50092261239ec5370ab51c7e12581ab00fd0a5614a89c88d8b14242bd468f939211344e64295939a113c46e42938d8a0802059c955016625c203dc051033201ea059c37f071e0aac14a80b310ce) (ReplayFast.packedGroup 6 0x223c0e481cf0e66035c06e8127112b0a8c56a488f887e1104500488783ee00ac4b881cd0392073c0108029004e21ac36a84530e6601ac00f83f112360a8c06e843f089a280236ac4dd0392134c26c81cf131a1b544fe486b8392073c50786d513291cce0e481cf11c61b5446b470b80421c2a34bc12717050ca600b838f070e0b2419489c913b6114c34b88dc8e1700a401389c5130a1b5622082a301b91a5e0e5868f024e0402194c329002e25d4029802b12e207240e78c230d820ba433d851905120cf403e802101ba10fc220888f14010ca600b802b12e207240e789a3136a222c4c182a30082037421f844d134d005e015809704d60134399888700d601a400b83290d2e228c4d1892d136a008c29c844d00fa269c325833d0d661b7c5918883084226a234bc02b012e221c03580170e660ca4034804d04d614ec34b8023114e22cc44e88b7118636b436a8517115617944634697812e0134015853b04d633fc03e4329812e013413589d3117626b4526802310d5005e4b88563012e221c034806b0e66013413585930652005c38582af005609ac04b804d0e66221c0358069112a1a5c45d88a3116e14e462e85a50d4a231c36b8c8e8d2f025c026826b0056008c03e864b0d4a025c443806b009a25b462e8950802f025c3998017003201d44b885110a5210aa194c02b0a8e1a5c50f88b313460ca449d4697805622dc0118ce9135a250434b8a52916f2274451869711951c2e44389710b2601d40e5870a912b287c67888b2910f1ccc4438a1f11ce00ac4598c61067a1b7c01584f8910f221c4b888ed00462254229844f1186164c45b48ed812e0134135802b19d1221e478888712e1227e11a82c68a1f164c4b844f589ea143a441c9ad136a315c4cf4733812e09ac399806d00e601340158883117623c44d68a3711d9220e036807100e60134015888311b2233c44a832980460ca403e488380e600ac441864b0d4a2f2c4a8488398c2227a399c09700da01cc038802b133223744e988a712623184194c64b0d4a0ca2310c9a7056223aa015c971047600ac3108733052a025c039823b00561ccc14a80970c4201ac441826111e2287c443c453089e29342c98a30910700ac310823b0e660a5404b806b13922374229844f13b61ebe2c989cc8e671ccc4e9825b13091cce1308253132100ae0158866852b010414a467787e2263c0fb84dd039a134c26c81cf008e228400f898d00de14e449581a10c6d020e0418c508ce306c405042958a560a8c10c402b8ce22544032802b0476255404b82950e6519c60158959048a2552015c35f005513c621f8be8895f049404b431b8392073c04b8be90aee0352015c02b06360194031892d126209244a0431b805608ec04b829506360cbc495893104aa250214ac2a3110507be26384f0805700ac059c009006e025a015c1ef0ce207bc015823b014202cc092831b02ea073426984d9039e07dc198801f07e612bc569829504aa19da338c065063729244e98887133107be11d852b04320a8c0f7402b805604ac0f7c09700ca19c2015c42302ea08ec26984d90142109c20e804d00c20194253831b0906261c4f4852b04320a8c015891f143e1ebc51c402b83de14ec12488dd114e273c4e4802b121527a626c848309a605d425389e913da1ebc4c78243147127b650f8243131527a648f82431209261e26c848309a605d425389a91346241c3d7c48f033a1eba4b4c1a70ca123b66308bd7044122e6021843d17d122be1c7837f0392073c06b80db00820a9a450c1cd039e07dc039801e9133149401a8bd317811db6260842e8483090429d8ce48cdb01b4336472d8a2a093c2ac472b80d6041238dcdb514011c66379870d96b60f62385c13502011b8e0398cd08dc30cc4254467791e21b8c51846718e5a2552310c621133209844d64621848e093c4e944f584d61de42c884d309e9143e0e5877109ba0e3c269838709b20b343ba80eb11ba23ac47c871d089a01cc473449989421ae2174c2b3189e308a135c09712aa227c085811511a601844334097812e12640598955113e042c1744097893202cc211826b013a025c4aa838f039a0dfc0e7850f003e07d4152872b0e19143e0598499084609ac04e81c90e150bae02f822685d3282c469426b92aa09ac0fa81f71492072438c426b893209ac010896d12aa0ba444f895d0c42218a174c03b129d09ae4b6849912aa07340e7801f0a1e097c12a82e90142141c13542e988ce02ca135c94f12b20d4410d40b38cee28c424c82eb03ee19dc4aa80b3039a073c13582e90a5600ec10d801f0a1e097c1a989ec8a1f072438d42e98cee22dc4aa82eb0a1e09ac37e88eb0216152c11c82af093202cc56a825510c619c434682e884d7126417581f713d219dc5008519116e13742228955071e07341bf81cf047609ac13489ed054a297c56a8d19174a1b64370801f07e61bc450e467789320bac0fb89e912aa07340e7889f0cee08ec13488ed0eda281c4c8802f051e32f23b6c4dd09a613643b68c8d171e1ac429c864110c626323b6c9fd131214e4387ccb310c519de0e781cd05d607dc33b801f12aa143c37e889f0232137424c89e9088a04c438746779132255433b82eb093207dc4f4850f0dfa227c08c803b0eda3234358864110c6235c227898a9133255433b82eb0932)))) (q (q (ReplayFast.packedGroup 6 0x36c5d6841515aa28d44e689a70a360c0a06dc99f0482014c4e288e3021e01f44e2871d065101364b8888f00560024026807300da2fa426e8107082a01f44cf8d0111c5013e00780c3002e00ac4b881c9039e0fe406d804f0012013403684dd087e164c27880dd020e0a24151807d11322614511832889bb273426e89a6809f036c0078971009e080e2c989a700a6080c015853b0a1e335426ec8eb021e342434c42038f5e25c2027c0db0a320fe400780c307e6005c015804f133227340298203007e242c685841b139d080e4b8843f005607340e481cf09e2007c06e810703ea0a2444c8984809f090438e8203009e0ca4206c10f00f90ca6325833d0d4a1b7c62e888284072364101830380a61b02120c0e11706080c08381270a6a269c029871a81b7003c06183f3002e01cc450803f0482041c4aa810f01b62e0c46640db81b601cc015810f188a080a06dc3f31142010401f80730c9e0c0c06d89cd021e23aa06dc107005625c40e4843f0836036c1448329009e043c68589ce865332f446b43039216043c4664241802e030c1f988a1007e1464007802b12e22f34120891918ae164c49242418056030c00b800f048219345c68c76848314645e6807300fa020402781a70482193c62b82028483013c40888ea8407137426984d911f21a5c51a400f8186005c015832906060024021803f0082003c12082030c9e0c1c28c8bcd09f10c1e4c489110a36283c29a85590db21b7c5d2833d177a01ec45f42038012010c1208041007e0fcc01589710c82262448888e30a36013c03e864d067a2e9436f82030ab20c1c29b85351426285c2068a0e8c830024120802b177e1ac45c686530db201f45c3804f00a214dc467833311f910362b185a50a4e2f6a120c1cb020e046c0888be511b9003e1818009001e041c08d81111739003e00b8303007e002419480c30056003c03e808100a601440cb8907125a1ef40d389a8801f005c18180410086003c19480c300560cf436f840d0c82014c1204641867a1b7c3268b8d07e600ac4b8899f1106158c2a484ad170e26e429b8527137a1694288440d931234144c143038652030c1f98017005625c40e681cf11420c0c220866d081a190403e864d0c962e34352870b177e26244cf81f50d32007c03687328c8307340e7804d00a6007c0fa8982881b005c19483030cda030c1f988a100561904206466d92e207240e78107023603543788b890e1519064b884410056193419e8b8d0dbe2efc687899e8607030c1f988a10652005c01581c9039e03745f48289020e0c0c0f68673067a103603e805312a10c0e5f4810712e2073c0e480dd05460fcc450802b130a260c029853b00fa192c19e86a50dbe1a6462e8b8706050ca606183f3002e01d401589710392073c0108029004e009434788a1023603ec22080dd05120a8c4c18b2b179e0c0e39982af0cd903ee4c489110a560a54151821d062e09d2061c01700ea25c4194868b018600840148027004a1b5407d8459060611044ae43038392073c06e82a313122414294840908f610ba07dc02b12e207240e7888f113a03741518ad5131224142948409084211fc33b899713ea2f2460040c3805625c40e481cf018603ec181810701ae13c406a866f05120a8c358864115a90c0e07d80c3005625c4181805500fa19345c6840d0cdf2efc447440d8056015403e864d174a25c40e481cf01ba0a2415181ed0b262b52181c02b12e207240e78a1d087e13c409380dd11ce0a24151804f131601f433781ec81f7030c015811b01f6193443b40fb971a2e9407d8bbf12b903ee08d845900ea00ac4b884dd0392134c26c81cf0a52110420480dd085e11e414482a303da26344cb80550a72145c66d40c392e200ac0048043007e01040618303018a03ec5c68bbf13fa223c4c4811b1115030e020803f001200ac14480c301f62e940f6894e81f703ec0e681cb0c9a1ad403e807f021e065c4b08539081a122c5c18195119a066446740fb839e072c02a8053009e268c47382c501f50c0e020803f008600ac0e480db020e1dfc326807d00aa014c02889fd122a262c4d1893b0a320c0c3f4477f8056246c5c6877f18ee24523bfc02b1b6d1a2e01589710392073c4e480550d161a3c03e864d067a2e345d286df0de21c2c06e877f181d1c2e2208bbf13891bc6015897105120a8c0f689848d1f07240e7870a8d1725c40e481cf020e1a2c010802901ae11044e2468b820e00ac4b881c9039e1a2c06b80d508820a2415189c5177e261435886418c8207b2345c043138a14e40158c6a8653005c4b88329020e1bc44e489db0d1e0084345468f93b613c4347468b805625c40e48043008227144c2844d139a10fc06d82890d151bc6083897109ba134c26c810f02361bc443588f9146a13c40048b8290d714e40158971039221ac4478be901b6008402180410512262428d8cb890d700ac01488a28de300ac4b881c9144e287421f84f11172036c010804113fa0a244c58c57175207b2194c01700560ca40fb88870de2289c29a886b114731a462b486b805625c40e681cf13fa0fc4021801f0daa013467246f1805625c40e481cf00aa01f4326833d174a1b7c45188a70de2283c435844103da0a2406e48a78a7200ac0218b87141d228e015897108a6113462b888b113a010c020891a913b) (q (ReplayFast.packedGroup 6 0x1c224c1c69b0cc221da476c2fd020e26344764951876621da476c98312a20e6c4c383b505e20f1447683db05c61a8c115866d066e134c0ba85c30faa2646309898f8da2077a476c3c50d36198438088ed0f6e25963098d2303bd23b634d870112c907ee0fd88ec931b18942e3498b8b1a037a4c1c3a912a2260c172898b0392056417883c516ea1c2c19086030c0a14bc0fa82050e76144439982371701262e1d482f10f760814115866d064206c4137498989e62e6c0f0498392a2255c4c14965878a25924c3c10705fa171a4c1c95516e925960c28d2b067125465b887c112a20bf44b28625102125c630282830729083e1d4820f0b7a0c8a4b2c3b105ba0e6c1ed869b0cc21c043e7897112ca260a4b8c2f1078e06144b88338930b15f42cd46478c8e04824c1c1e10f6d25d60c18c7c92e3170c2c1861092db034c0ec49658f6e03943e04961879e0384649495d87520e54190820d050125663138bb882ff05fc6a64951820e0bf44a7c60d0b8d24ee455893a92830814138493b820e23aa498c1cd05e62dca485c0f9121524b607283b703c123ae0808a9c919f11745c845c79022171c467801c896b100425a48a780de08e232fc4eb156d029e1ca81eb014e229a026c15302c6007a00ec3c905e2189c32f8bb90ba223ac2fe8c810b0a162426c83370672132c0268bdb003a0652495cb5b07b52496200844a923f0eac5fb491b96b6078248cc563054d2456365869b0cc21bca488c5d109b1235e1c5837d071e235a485c0f7003d241e0a7801e85eb0bd42d649058f761ebc3cc4083810600ca47ec323064a011410c465f85ea16e432f48f9899617ea478c5bf0f9523b6179801e91d716f42fb48e787522dcc5bc82f50a21238e37983b71add22ee2c688ba91bb054c00f48d990d6002401e8b93085d1a8e17282e30fd9191e32386a281b30f7406c81d691af2de458e8394919f0d4c2e348cd85ba0b8c40948cb8082302206cc03f01b1231e0eb83dd007e2fc2461caf515262bbc0868a9c917f2db45f98b769177189c2cf48b9822e2a4a45bc0e503c122ce0808a9d115703a407387d8914f07a40f5806901fd228e5ad83d49143010c204489d85ca0b743fa48998a5221ae2188c790851219e200844286230c441ca474b82ce07622e3c5c71021173616e86ca8b8f219c2e3883b104e0b7444c45c78e961d3c313843f0b8e17346cc883e90cf20ec313886710d6226641386270ba2136408080e9153921ae313886a912b0a0c2b3477f89821dfa447c64907b1222e2618d7a910f0ecc0f04883875a034c155487781ce0782435c58d0b31219e16e85990b1a209a408c73d10891fa61d58d2e8e7b1cf442a87cf10b213040b3877e8f7b0a1426e47af86922ba23bfc40109111dde2888771046e0cda3b8c5cb0ee11a0e1058270856f0adc341869a8eeb0bc459647718baa14423b5c3a9041e1d1613f82a68e7b16fc42c47338b0e162c288472d807e344a38fc53b0e590a4e029871e805b00b4149473184aa3442397c03519811c760058c10860701cc181471b8a2e1cf203dc02500f502d608580b48e170eac6a34077804601da378c3a91a891b5612d888a806700cc25646b580c6347234cc041197d124e1248bca80bb0174249469783922dea347c3a703a90e1e2958386816714b4059468b87e6228231dc0490c7519de0248c0a8cdf0f740eb80a5172d184e1dd86128cdb08ac60346518b9617546cc464f87320b8c1ea4641875a353a117c22f0b162e02310c0c91afd186e2e883388a1f163427ac62701bd13c60bc81de89bb0f1469044d989d60f3c30e44d3830a0f1c19a44af85920b340528d3e887f0f342c6861a810b031c1d6820506ce2ddc13b838b010a023c190815305010fe61028276870f0104151821c865310dc26f431b8a323292183c02917990c0e2a88b9309d20f1c0f44241804e146c328422580a63172101c5190d5e30f206dc52b05420862061cb8d191502ce0238ad6802f07340e78016811b1004218404f8cfa0892015c0690209003e0078867009e00ac03084ae8057013c059802b12e2021c04b8203016607340e7809d011a007c1f98302811b0e1c0fb8d950e5e254446982b112a9013e4b880b3063602cc06d802b12e2134c26c806700ca0234045806100c6129c120826b01862fa41838441009e2b4a120c387071e0b1c0e587750ed61dc43bb8179126224b415888ce809f073c0e480d5051200ac02780fb8a4a03ea06dc241083e036a183c1c9039e0a8c06a404f809e27f207dc0351975036e0078867060e00ac4b88425084e0ca401b80fb01b6287c4e489a313fa04945ec88e6865300ac4b8809704d6021c046806109e903ee0158971071e0e1c01b80db013a049404382c701f61d1431089cc860f25c41208065084e025c01b80db095e0c0e4b2874512c109060078866840704ac27840fb839a073c3978731003d036e0e481cf01aa15dc06b40c3820e13c4135404f93262802026c01917c1005e0fa8041003d003e4b6801700ea25c40e481cf01860fcc007804d004200a401380251142223c07d80dd082a2252026c00f0186005c4b8804f009a036c101897107e6228402185931401036e00b80c3001e013c02683f30056036c4508043007e01044e28307020e043c5c188e281b7005c061800f009e013401581cd039e) (ReplayFast.packedGroup 6 0x34439f8743014e0bc41a689fd142e1a0c33688110316242c4fa470b81a21efa341c819064e1ebc3f645c78eaa1d441e0884887d3132c218438393060f521a6c353014e359c1b4834d014e0f1417880d107d208ac336833707061f543f387df05c6189450f8af90bae0eac2f082750d6a0c921c1c0a7078a0bc4115833705fa041c38581c90756273434183830b8d1a0e3b289e90d061dc2385c0a7078a08ac38583830f9d1c2e17e8107143a171a1f4c34d014e0f1417880d1064e1cf450f83e9014e0bc41e287e90e7a0344193870b0742288c1d580d1064e029c1e282f1020e0e0c1f282350d360a044e288ed14ed288e312884a943f1edc3858a1f143a0f9250fc3a10d3627143e34a1d8c4a1f1a385c8191046282c1cd83b307b60f9434d4369869a0da43a88755014e0f1417887c703920eac38589cd139d285e05383a317c5047609184510239284e40180790f59283e14280bf187d282e40c86a38c4a208a193c6a3064e2062503c57d01c20b2a500c401090527f60c78d6093eb1ef400f432785c21ffa109c16304260c9a4f6c88f0c2927a63aa86250ed11d963a886250ec907e60fc81f70591276e27983bb1a65274e265842e939f0bc42de85b90eed27363028bd0939310042404997831e062c00f40a786a6029a482c00901fd030e06186d891db1eac03c87fe91bb18943f348118756058c476469787320f6a1e0c7e9075607245b886970e3a2042053c3c10c4e029a408c8dd195d0f0617e8811014e0f044cb890483230f1c0c849a38b7e247a482c3c101a2208c1dc80a70c4618cc466890510310f061e08987875634bc419496588ba111a1f4c7e90fc50f961dd86610e022592053c3e50782041c1f481c9075618041e782f1014d24ee190852f06490fa61f480d1119a24ea482c9a30d950f9639e8905078203441f4898707ca267e3f4884a930f1fa440f4979878e261a482c0d107d223344168905106d253e2e185f6919b23344a7882c91fb0c8c29588fc835b199425281ac929f0b7416b88188783041c1e082fd129e0f043e387c101a21efc3e783e58c4a362a1e0c3a312f20e8c3e080d10f7e1f3c4cf83c1132e0f924cfc7c1077203443df827b05ae1edc45b86670d0a267a4e2c3b50c4a0f6a4dec4b716b926e603080a0936b15f44ac49a784f6267e1dc80e91aed265e3118d8a93230964598498f936a0ce24bcc3c3134d25c626b84829283267c53c8ae1049e2bf2305c60b164a352c545460b8c16093c12d8b14917f018403282c6913b061c6b0476b81ca23aa378c89d0ffe0b6c416460b950e090c54443af87820f921c1c3bb05e20cdc1f082058b8605d44c840d181a20f1406883c901a21bc419683a901a20e0c1d7820506420e145bb803f0de2182c1a687510eaa1f1c0a980bd003e019413b43af8de2087c305834d109e20b406883af0ffe0b6c1e387df12e222da378c3530c160d344a0882d0ffe0b6c5748adf049a2bca106c4710b9216e417a40d18de2182c45f87510eaa083411a82370ed60342378c60b117e08345c0898f0b1a1f7c5c087510eaa213c469876b0de21ccc00785b90c0e25e24c7c60b117e1d543a8820d1702072c37849558776263c27940d181a2180c302851091cf12f425548bf86c622fa469c3bb11cd22fe5be820c87c30bc419a420d86a60832140c0a1049600e40ec424b806e0282118c20f10ea097c440420f90e2270c13189d4841b182c10683a9049608c41f0882d0ea21d5408382810fbe22fc07288d3041d0a061d4860b07c21d443aa81cb041d083612583a907c220b43aa81070ffe0b6c4ab895505e20e5410683390a9e08e40358d87153a03943ef420d95d20bc40378af304b2098c5678a77041a330c4cb424b87520f84416894107520f843aa81070ffe0b6c4ab8ae912aa2b7c12582f1066a29dc031899703020a024dac54f00d608e24d3c62b07c925c64b88666933f267c126824b1501267e571826314e90c4e1898394932f0ea4031899701410ae61dc858305722d8430b4997841a267a4b8c6850571257617885d1066d03460838b751262073c007826b003e15a406888ae85030ea41ca895d02ba0a02473c27f058e2e04070857d132e0782275c2370591029e27580a68de31dac2c3858b0e66180c473420f85e21bc41d4820f0b7225c24cbc6d109e525c64b885110ee208cc19b4987831e3552305c3d10c1523c625881ae8ed715d43b5460b8c16269c30588f1130e0b9439b873b03920d4c4cc49878c1609fc47881c907520da44cb83411a5e26b44cc81f5130d26b638b83490e75265e30588f103922dd41a989c2930f0a9406988508573160c15c41918bae064419c460b91e20ea41cd89ad040a261c3128367128209dc0fb80650c161bfc32485cd0e920bc411986f1064216e40b181531abe0a04153460b869e0ea410282f10642059c37885af0c1615a442880d3132d26b647883a9113a261c697883313530e6c1da862507b6268e34d87011a610ae607482b891e323c417289a3134e1eea4ccc2f1041e2dd43018998934f08141a7822b04e1268e16e87c091e30d4c47849058c4a2be2478c2f106d223c43788904933f00e4190499985e22dd41e286050eed265e10282a8932b15dc15448ed84120c821b4c36911d9264e0308069037d2636115833691db2dc4476488f911e))) (q (ReplayFast.packedGroup 6 0x2e8a35dc6f7142a271c29c805504761aec369887a8d771aec33f86530dbe01fc03b86b9004a22c45068913063e0e1a369c6f7142a2f0402a823b17be24e41998a190da628145f088b109f21b7c19e807f004a244c18f8cb097c3324403b4bdf891e017450285e314311bde4af823b10da145c37b4bd7808a33725e0c953044221a45eb86a517812f2e302860117952f6628c83fd170a341a250c55909422db25ebc23b12de14ec0298c6292931acc47d88c50842105409380a5148228a460d8b2300d225225e9c9af00a627545278c230cf60cf45c188bd008219fc29f81f507e2108420a8a3b1442114c59188f312862f4c0348023004a22f45f7892097a726bc02989d507220e241648a4f1846114c33d88f3067a01a45c1807d188622f2519c5f30b410ba6144851d00a627542a48a4f082a28cc08d82e897a3008c012889a882730e436b43358a76323a136cb8d1879088e3128ade844309b411182211441088e136823b17821a941348c3b135d0886134826d13aa08ec5e086a5135e08844a18335149e14fc1598222866b104c5e942218c0a180402d8ccb184614cc1108bab149d09b6136826907120e3419a823b04d213e436c8b8d17a214ec5eb8ba697a308ec5e086a517a2318c134895297af0e341c4826904da0cdc1f9860509b60e4c26881f50a9a16a428e852b0a5e26844d983fb13752f465e8841304d22f564b1805f12a52f4e136841f07e6181430181f50a9235a42884bd1871a0e24134826d066d2f2e2a4858e979306c45ff4bc184761b5c27c896e977b151c2c7451d8c0a180c0fa83f10a6214421fdc51d07f52eae157858e9753296462b8a0c974f14e429d89a4973b1a9424989b708a6269246ac95312ae124c46a4b9b9356274424988ee9723146428b8a1485630a445e0405780ae0924158804e971330b459143638c660d8c650404f8a76013a5c1c023048e314a5b6c053048e01f25a9c54517bd1b9e01786e695bf0ed45a989c4954713542404a9380ca08e251cc00b001202545b641e38776078a4aec35312b900761a9801c8483096c1204a3784922f6238ec1c90e3924961ad8924875f0e9c1d7417f82a205fa1c7c3b91a610bee17d8a3886ff0e3c007856906fe0aaa257c1f9095d07360e68a3695230de419c4a778a5a1022535c3b309e10356009800901a922862a8851082172a4c0858a6b022a2a42086c4410219171e2e388a114d6046c551460b80a6307a188c60b062227544388231849e266a107c231041d1d2e1d5874a84bb29dc579824f15bd08c6118825d04c227c254bc04d07b927161cd89c494fb14ac2bd48b9970622e20fdc3ab03f60c9419181f5009929a61cd89b0923715a42cd40c5818a007a483c52b1a351b1628086c49143171c087811314f9044601f8906821b14a4450410b821e042c53441099236043454b810914f90436086811114d1246e5518a91022e29aa2e3ca9d0b8e2bba18ac3b312350c4618a831097072e0c54b811514f92e0e08c811b14d122e657788b914ed2df6034806b07c12dee06481d696f3191c1b8473d8e02198413f83c50e791a0e00a800902e116de2db868296ef0ed41d987e696e718ec10b8ab908952db6262815f038d2d860c3823506752d764c1864e96b3056c0ec4b31846609d2596c35d045631fc26e4b2b8a560872592c0cd163b055c0ec4a93952629dc0848a9c920b002c48240fd8016002407e426f80760282104c3650412024c1374b1983fe1ffa58ac5270b812b860ab8ae0924b06044924afd806e06f24b6c3ad12d92bd65a8883e916f0ee445b43e5874a34d214dc3c507c903466948217157219dc69280d0835b06b40ef427d83fe2b3a057c27d015e0a6a570c0cf03a52b5e1cb839910290c0617b83008b5315342d44a8984f60e741bb4a87874e2c62441c5771105297e2858c2886030d743364205878a08ac1dd866d040a0cda14cc68106ee0c0414c42a9840e0aa2529c20704e103fe00d801501fd05ee2e7817a949b0eec4c14a4985f20cda469c22b078a234a51fc22b078a2e024f6c3b513d928e623a85ac946f180c17d8394946b1984380873c811b13040464a3183ea07dc1384a27806e035a50fc2f7067105ee25b817a823f047c1b84a1d86ba0cda17fc27105fe09d250bc37b0671284e1e38cf893eb27d426e49fd877a18ac2e88b5893eb0e2c336498f8c4e24424c4c03f17a9249617b866c85ff00ec2ef429786ea0bfc14b48f180ea23c2476cd8d030a263c26948e7877621da408c52b102111b617c85b708d9204601d821a87cb198438083e507161cf23d7c5d70312312c37188e68ecb11744924751940213543d1473f8b7617fa39ec3bb13111ade02486b68e17003400a80a08d0716ec2884321808200fc19045c7822229da2aec3990531121e192804506450f0616682c900d62f921b4c3bb03bd0d361dd81e0814f0d4c05340d18892135424340a781a2171c171855d0756029c178834d13fa0f2c0e582af12ae0e541428369047608ac3368adf04e2062c579853b04462eb43528c9b15d50da61a681cb014e0f2c1d582e312ae2de4574836905e227f40838281135a29dc1e08a128b8f029c178834d0aba27f450b85c68abb03441b4868305c61e6405382af15d20d243dd822b15be2bcc29d855d04451a0e50b87c681a30da406887a50e16) (q (ReplayFast.packedGroup 6 0xa5429588c50dee00bc5ec89b6827308840fa813913b20a5429588a90dee00bc5ec899a82731b645c682210272296414a88c5005e31dc2568926837708844428c770406299209cc53507e6181426d8603072613440fa81390a9a16a46af852f14b61074101888482731b6c34686d70d4a0a241108391071218040dd82c9027226fc58782b30b2e1fdc173862514cd06ee1f982210722180c1c084d10712135c0fa86e30aa201cc37b8d5f04222e4c15584af08360634254413987220e2416481390b2e26cc20e82b3044a221209cc22112a6180415982250fee183c20e8892810717c41e9405d8c0a29f202cc5190066020c5c684fd194500162538305044204e40028295117a113c1378896800b04e41828059000a102c110805d13aa22f422788f30dfa26bc1238245110206ec4f8405d860a04e402c826f089e14e447b85c111be097c4708331065e23fc4688cab00b909be02c80050816088437e845b04de266c130825f10de06ec4ce426f80b200142058221049e09241268871138606ee0308125037609ba22dc8a90492229209cc139089e00bc18282210ab6275408c845b11e61bf44d7445b827201641238245110227c41f5852307fa1ab431e845a8b8323cc46f824911b50c1609c8221089a0c1452c8295118a293c2adc539164d0c162b480050b3504e609c8a08837706ec2144139800a280c02c8221089a113c50888e50dfa04e202cc059000a110c26083048a87088414a88bc8a83088452d82951191148e28c852314a1129e002896687ff131c289434b889a296218dc44d11890c16110880080b3001402c412b92460a5444d4059881610a2002c2210c060164258800512de14e4095852f19e625c42e082fd0632257c18d8b8718da1b5c36e890f10ca1acc349803b0a722c8c481806308ce02840cb834a825725bc29c800500b2102c5c883ff0ab61b5c35286b3164624e450a84b109ae12041108381071a10b401d812b1226129c18289e6894f0cbc0db812911a90ffe4b78b9100b212c426b84810a7200142058221085a0ffc09584a718da24a2253cc8918010ffe29c84b10816134426b84a7100e123c4a58c89191d0c1619283050ff1001602c84b10816001421643d3863225c42e042ad910a09844ec40058442001467983eb12de0f4c156890f04be24321e9c00507d60f4c4b742ad92de14e41564005800a25ba095c063007608841c081b104de187c09581d6837308845c28317037214ac4508d24800b2e4429c8059171200141ff8541133a097c4cd4541849a09244e143ff87fe24bc124893287ff00ec1108467036d04e64d08249138d001602c853900ca001401d8221027218da002c05917220ffc032803b04421504197894d1272001409cc19708ce0282002c48d000a04e22a0c05909622e442fd83ff8a720164198833307fe2c8c49a825f12650ffe29c8c2c87a72e8c4f34307834618da02cc96b084e0c1c10784c700b20c1c1e9896f0a2e0ffc2638059084e0c1c1108381071218045e088928a2730643ff43ff8a72156c36c8b8d04420e041c4860107fe2f0450d4059884e0f4c4b78517060e01642f38a190a26329444845138a2627ea1e9c05907a628ec52885e314a90f4e183805907a625ec02c85e312fd0f4e1108381071227bc5228a430bc2291c4e883e304be0f4a289c25f12ad0c1e02c897f0bd6102c51d8539140a28ec28c822109ae119c21683eb0902290c0dc8543123906e601d831703721c2c0b74059881601641838a3b11de10b2183c0590a82109c357830709de2202183c0590d5e150411086a9170a144c183896e8d53016435785f10d72294449080330d521acc02e89430be6295c3038a4b10c20cbc4d746b98a821464183c3070aa91abe2f88a09084e21e450a8467044218042f98a1b0c0e283414a85931162271c508811504c2183c3bd45438d5e00ca277c51919121552206c60714ad01664b5896f0d720164213820e80b315045c386d9171a0164213886d10e90166110860100b2117440240598a822e1c28c85430dbe0cf402c860f130215045c386df067a14642a18059084e0fbc2cb84ef081a2e1c36c85190442221439a85ed111910362a086d3170d01665e480590b2a25da02cc22114c6270421386fd13c6224c4808059005210325e4c62304420e041c4860108ca2f0660c83e30ffd1ae61108381071228244f386b914362e8c1f189c707a70f4c23287fe9747097c4e346b9941228142a083ef0442165c2ca84ef141a271c50885150d72097c36c87350bda285239ac5610b461cd431f454380be150a477c03b140a14642a084d707d6120452185550db21b5c5c686b30066017448e893f062e2f22430c05f13aa088414a88bd0d62194c5c184271101016602a805911de109c4304b85808a335a493ca5d19e6249a532c92319e6296a47dca1b187a2992450c39107022282221c22109b6111414a8442914304ac155487b889a23ea174c1f50a621bdc4d782210c76275412382e890e71bdc4cd486999fa1b5a35dc051033e338a110c6bb044208ec439896e8d77257c35d8bc103ea14c44b186f78c0a180c1f988a08443088443446bb844221a44b78bc10d7608cc28e46bb9782099c11d86bb0636279a35dc23b06361aea369cb8510d91aee37b8a150d76065c0d581a5033e2814489893908fa) (ReplayFast.packedGroup 6 0x2f544a98c1f12dd01763b68cec8067116448d402f889a293a010c5490b35000e0018459004201d4019802f0aa201cc5c984bb086100be01780330042000c02e85150106271c4d0805303721b041578bcb1421020e001802f004201744368b8d0db21c7c4a9405d941227544d780290a3e046c10c83fc80b3093c29d811b094100be019800308b2110c1108391071207d402c8a0d010614ac2be86f7138e00bc16489a105661fc202cc03307e6008400184590886180c0fa802900b2292c295805d1abe150c37b89d50a6615244d78a4f056606ea02cc021005201d4019800308b210c428c8bbf0d622e3432986d9005e016462a812a80b3146401780591a0e26ca02cc02f006600840fa86f70a5e296c38d8b0f0bd60ccc13789f2805f00bc019802103ea27544ec824f0a5621ca017c03307e6008400184590886180c0fa8261048e292c4d7805d0aa2357a010c033044207d401780590042221443c82950a5604ac42f86f710e214d44eb886e80430084041897302570fcc11086050c0607d414a852b0dee14442998549118a27744eb89b681070fcc302860303ea2834508852b0a921442010c00308b2110c11081f50042283414a852b00ba22c437b89c705122684124811905662f3a010c535044214642aa86d9171a323463b80210a8233cc09540218a6a000c28c85550db22e34646806700760fcc22c8443044207d4256800100420a5429586f71152321c452402187022304010845111ed016601783f30006116422182210c0a0e44301838909ae07d452588810a561bdc28889d5135e152452782c905661fc420f824513e2020c240882e805f00bc4b7895f083e016403381f50dee14bc2a88b9318f6134426b832f0dc1016600185150ad20fcc22c84430442181430184d703ea166c2a485110a5e01644cd89bb083e12041fd80050d5a200427d86e50b4218cc2b582df108d016629d80590492277c002c00507f5016629d85490a2a181430085590db22e345df80011756013a017c5690006116444088790a2a00bc6448ca6805f220429b8891190610c2010c125014a2fac050801f029a0f72002cb8d0db2329a001c00512ce000c01082111441008600180051442000c0178a4f141200a44b380210a3e0fcc1108391071207d44ea86e7117a010402c82030dc6154403986f7059a12bc5c9852f024e2f9409b848b031a29440ed894300a205f437a8c3c840727c44ea8a4f135e14fc15986eb083606ac51d405992ce000c02c89d5005e293c5048083055a29444d78053184609b433c405993aa01d41078247055a26ba017c00312ce00841f986050c0607d42a485110a5e16542068a508007259c0108005044218141c083890c021454001802f13fe284420e85490b2a21e42c789c71436119415782610a2606e41f182ad134100be001896700b200ba09cc0630ce100be002802f12c60884302860303ea0fcc20e88890a921444107852f08361194101402f8442020c017841d10e20ab423281390836080e26b8481101100be0108515000a21f40178b8d0db2155429b8ba7066228b202cc00312ce008400280591452080c0418a2b0c0e16545174203800a01d44f58263085a28a41108381071218042ca83e307fe28ba02cc00312ce008428a8059010608c452e8203136e14ec127805310d21c7a101c33114c214dc10141b9849e06e2118c6050c0215242c782af055a0a4c13082308527254c0dcc053009d01664b3841b00ea000c4b3820f037214ec29b8293171a13e436f833d00b227bc4d58a450d760ccc49f429380ea083c64b41b980ea083c01081b9171a1b6461541b980ea083c1f980210a2a0884302860307020e2430081f50ab21b7c19e805914821524288852f0b2a11945e088fa80b300a461e8c7703720a4c02c897a8007000c4ab4059844207d42978cf300b106e611089e713f231dc679890e81070884301852f19e6020a001c967006610744b3803307e614d4010857d0a2a08841c88389037221e413085590dae1b7436f86a50cba2e8419e82e713421b8c2a88073055a2e4c4f3841b0916281425981ab122601dc0018045116224e409e84ae85cf0acc11242ad89a2135c2a88073065e0cc45c9841b095106e629a84ee82530abc15986e310dd016637b8908806700144b1402f800a27fc26b83eb145600cc48b81b9084e1202010c005044200844ff8a250a56272c510802f10fa00ec10d82fd0252097c4f583eb062e28ac02c89168253088414a88b51442272c2c98a29005e21f448382890a5600ec10d83810712180462b86db0d1a1c9447480610252165c0508a2f08ca0d84289402f9442272c130802f18ae164c51442198d562db2017c51904420a5445a802f1799008611086050c0607d41f980211412292c14a852b117a1bdc28889d5005e26bc2998549149e0acc0dd8211883a22020ddc247022a014c6698b6c80430fcc11086050c06135c0fa80210a921444295852f083610742328481055a2022010c1f5004206ec37b852b083a0ab20ddc957027309244a94021842204e40108a5908ba0172010c53518ae1b645c68021037600a420e88848377008411081bb043214bc2568a5a84df1aec4a241bb807606ea010c2211ae200845df421183ea283450889c70a561bdc4d086a700a6107443c4139844207d409c8ba918ae))))) (q (q (q (ReplayFast.packedGroup 6 0xeba18dc3a716410c6628f86e6862318cc5434243965e090c59c41b9899206e2008cc1300210c1604c8d9a85d3228c53542e7898217d207dc29101f50ac607089da855b000c1c88381054d09be5358b5b136108861ae8d7c822f0eb408b421185ba2a72019c467013604ca017c033005d083e1d38c4c835f0f241ac85d1142e34d2094c003196d045e063865881870ec41ea401983fe0b7c58f4011841e04a438980c30e761c5c03c801900220284122875505ca045c1a1839b044209bc1ea869f094a06bc258887e8253030c1228755073609bc108820f0e2e0ab4252869f07b20f5409489e8855b08841f983f108ce10ac47884288423030c1228755041e26b2094c73b05b2359c3a440c3818604a408b40c38422030a149c627190109be1d883b507661d243b4850f0e5108461fa83f10eb61c8c2bb8210818709143aa874301860b8c094871281870bf40088507043a2b3c1f88aeb0a4a0fcc576823b15e6030c607426d85aa09ec07588e2848b0d645fc42218ebe051c2608220846303240ec422187e20fdc241421985e20f2430d412988ce04a2107c4cb041d08460698448841f06e41f883f7041e222c3af420f83721c8a101c3c912b906e6318846509ed05f629082b082c30e946264137889a2c42095c3a306c504a61f983f11b7104661d183e6822f1c4c053874e82230cb461341038a3e251a041c083157612445814083891e1234561405d889e2a92019c255005e096459a402f969a09445a140218092000c3458d9e8007008411080030d6e00bc2df805c805f0884001802f006614c45c284d7090a0172019c0030066017622e8cec806700bc001851d04421adc17e8423082a00cc43a89f113de27e44f5851700aa01744fd85470a9e27dc4ce86a7138500ce001851d0066153c2a38423041e020c5e988808107000c211820f0a3a00cc2a78547082a088435b8381071a0c940b0808309f21b5c3528103134a28a440e89ca82070e441c482c912ae000c28e85330dae015436f833d0d4a00bc1108b9d020626dc5c189488207180461189ab0356040a041c87d10e22224437805f0d4d00ce00182210d6e2ecc017c02f004300844b3402f8842000a010c00300661094001851d0baa00bc01081b9000500be0108033000614c411084d707d604aa010c221000618ec29883f10c0a180c676802117b6233a010c00319da088431d88cf000633b401984250042088431d802f0aee28f2017c00300661064212851d0a8e33b401780210a66088431d808307d6045c2fe81110c62202208bc9cb1386266c09b89e08223092412f899c8107020c2bb8a5a8107145c2aa85770dae28944d98b0f0d66017c61a405d8b4630d45f385b4805f00cc0108003044214c431d84d7084a292c01783eb170a12142bb8cec805f00cc00189d5084a28ec1188a210a3a14c41f886050c0627c402e89af17b600ba02ec245185e113452a8547149d00ce0018033022e080c08b8221000614c402e8b850d6e0c64019851d0a66020c51589170a2e009408889cb04c201642ab89a50dbe0cf403d832f1279020e0fa80030a621bdc4a9800304421adc08b81f50a621bdc04181110042014c0be8ce8822f08840018033004218ec144851d0a6207d4442887d052a1bdc2a4885f10e222044378889023209240948bce80bb00cc001853107e2181426d839309a20e241c681f5022e21f437b805c822f00cc001851d022e15444b141178066000c08b820385d2288208bc033022e27ac30589a4822f000c29883f10c0a136c1c984d107120e340fa805d8b520cda019c40b08b210bc02e811100aa000c019860507e2180c2988bdb0042088408b820f005e113452c829519e2231208bc4590c0a000c1f886030a6200cc5ed85f30b3d0176302800307e2180c29882110067000c019840b00421164110863b149615dc02e40338066080c001802104421adc02a80831922044403e802306360a541a541118042088408d811713b20a5445440338042000c11086b70066015404182191366266c14a811b022233a210cc22100061adc0418055004205f44ab811b19222db20bec0030a6208840128111052a248c60f8b8513e5044600185310442008c5e88b8502f900ce001851d0a8e088435b82fd10e221bc448824900be307c43a8319111a168c38d85170db21bb42da402188b2000c28e856900660444010887d000614740198111110214544388533043221bc12484130ab108660198111000614c41f886050c0608465ed820282230884001863b0ad20e441c082ab0a3a08c4108854b022208644748a211396269428a80568433084411080030c7615a41c883810556044428e85470a9614cc22788db11fe23cc2e0805f0a2a156436b86a50d66109461a8b9a84230884001863b0ad20e441c082ab04320844088c22100061adc02483f1071a135c0fa8110843308c410c8a288463106400142198ad20884001863b07220e0415580030832088435b804907e20e3426b81f508a223a4088c061024a02945f280a1175a25d408881448423113c43d4203889a22220dcc22117661ada09bc24d185d00ce2b48033026d05f645e88a50c1622b209bc45900061474010807508b210ba095cb850909020e03a839107260e241078261062100ce001851d0066152c20b8569098233b437485f312b6) (q (ReplayFast.packedGroup 6 0xdaa093c03f1531020e0d581a10a4a2bfa03dc07b00ff098457b407b882a2c1420b8b0900f62bfc57b83f50342149203dc415160a105c58481ab07ea2bda029c03515b5014638e861e806314c45c2402595ee2c3411e8aa500622b6c01280511606014c2458423160a01fc03d8ae50dfa04da03dc24900f501fe11d826915ca01ee5948b5280a700942128051160600940188adb161a014c676807f047613e403d86d680ff2c345818b090a722acc03f8ac301062c8c0ce867f0dbe31bc58983eb15fe07043cf407f961a01fc57f825f0cde202203fc3eb065e2b9412484ef1011014e586802500a22c0c584853900622b6c298804900a60fac58985170aaa1b5c3598b2315860cbc572824905d5014e5868aff04be13e436b805300f709a461c8ae480a72ecc10d4051883200965598a85004a014403d8b03082a2a145728053161a098403f407b950a01445728053161a0984559802500f601fe582811b19d101ee586826100f62acc0128b0d084225a4584407b961a08f4552803115b62acc012805115ca01ec58885150b262c3a03dc53b00a6012415986c10376145454c8b0f08820a8c0934051961a09846488b0d04c22acc0288b05082a10845818b0900aa317a028c261023601ec0408ac3034a0cbc57f4031847a2a945868ab30062009c28d825515ca19f4542807f161e14a40be86d9174a218c0f68a990512010c220812709f62c140288b1082fb2c3412a83f3004e2b94586825503fa15142a8806b03ee1bf4162856304ee0cb45c9858f0b22139a03fca85004e2b945868255006207f40be8673174a0cf436c8c9d00fe14d45618937162119f658682550cfa2e9436c841907e70fcc581467d84aa218c0f6817d15320a2458784411841151666f8b108a4b0cbc561423d956608f40128524847b08f4292ca8508322c0c2278423160908f65868ab3021e01640d2819915fe2b0c1978ae5092619ec19e8b6c80b3098402c805f960610541fa8b0480b3043c32a8453089e19f201acaf7004f009c542805f160600d420c8b00806b08f46568b0c804f2c342a28b010a4a009c029853b006a1b0402c867d961e2c442c98b048a8b009c02f8b03161a146c20a80591609017e586854500be08f467e851b1865126e3528ccf09262a92028c53503ee046c2268cdb0ab22c0c02886df15860cf401f80811566069c633849b161119e60d381a1156600fc56146718b960be419c466f88c2300a32ec46b1b2d194e23d810c8ca3095438746418d6e112a017c02f15a917e60ba8954844f189c262895906be17442c28589096617e202dc05b044d129e1a984a689df18c42774095800602521f8c39707e106be31581ae8b6f014c5c1452186be16da09cc03902711286006852084330d4c10c41b383662f5a1c2c385094113460fb86f6873b15c444a4299873a0a62113c24d044d129e1e284a686e70eac268429786e60a5a247c353091d18761dc8b628a3b147467a451f86b227f2250c3910941139e273851f0c3918f617c85ac8c6f0a6c34d462982b625b2008cc310022325230dc27f1105186606589948c170f341ca4363875a0d8a2ecc5d913610ad61a682b509e5181e1e2833e862b039c18a45e386be1eba2ecc69b0cc21c042ec45e186ba28c2147c28f0e5d177616a83d48bb30d3450384f28b9b117443345c195ba2b9c11e8af887470e8c5e245bf86ba17ea2dbc189189505ee273817a8b6b0ecc5ae4315862a0dc22d4c1f503ee2b322b5c4a51929120e1668483058d07e616681f90949156e2eb8b2c8a931c340ef41e785e23582009c0130012079a192c2f106a20c922a1c3b305ba24ac4964541879603d40f2453f8796142229bc1750afa2552291c2d51789138e31484c909c5079e27284ad01e2079a008c0ed0021148600d801503f5147e2ee85d90815144616e89a887470e8c34d437f8c4a0dfa285c2e3138914262728b1b002207a204ac29d05420e52045c0950116007a01fc0a5007e0042283c1eb06f2075a216c50906a60bc42858501085913f631d8907089513ee2b1857a80ff066403f44ef898e17d226dc5d11775111620280cf0889049e0938bf0802300445af44d7802228e2268c011152d07ee00881fa809b004402644b3802216da257c011132d12b60088974894f00444e744a58022242a250c01111ad123e0088998891b0044337448580221942241c01111e90216008808488b7004432044438022357a216c0110eed107e0088732883b00443b8415f8022057a20dc0111b31104e0088b96881b00445ed440b8022144200fc011003d0ffe29d805304ae318c29d851b04ae19f21fec4e70b9e18621fbc35317610fd608d8cea80ff009c028807e84730194280823887e714e464e429182361b5201ac51f006a0a446d843f1868a09ba1bfc5cd16b622da190c011078a09fc1788b751262073c1bf8321003e2df444f40c5802202ec06243e7802203045b74097802214ac47a40178022005c04b425d801a3072123c25d07ce2a041238ae287cf09841248a7487c70e3c36886f287a70d4466343c985ca0dc21d7c0f51b190e9622e859a87471c041c7438d87962e521c4c397068a0f621b5c44d16090d8e06382a486c3119c2cf434b874a34e2128c3a71a71090e1b58276847f1e7411f825104aa08f4599423f848608fc4c843338c66) (ReplayFast.packedGroup 6 0x362c22a874708b203dc07c8221088a100426084310e16007a131cc130eb1037e31380df0afa13642e183ef092a1b1c322896108ad097e1d3835684930eec12484f0849b0edc126425b89e611441a6425581da017c6ba424f85e208120d8c3ad07be02f41ee80cd0361092e073824a82e708f40b98a6a849b03ac125c3ef16d20782124c6650c8608f2120c46f017e033c033801e80ef10d403b423d87de05e424b422784fe0dec17b82a70cb2010400f4225878a08ac16485d907160d0410242078cc21c0415a42018802130c0ad888b18ea11bc05f808b086107de22e843083eb04f465480aa83df053409e41bb89ca06d607d81e880ab0494125402980aa00a2013c055004d008e02a802283670154113401180aa004201fc055007d004e02a80128117015404541b180aa14fa0bec0550a1105c602a856a82d70154216415f80aa0c8209ec05507cd031602a80c4826f015426b412780aa0dca026c0550099040e02a84b281f7015425740db80aa12b205ac055094d02ce02a84a4813f0154247408380aa1232040c055090901fe02a844280fb015420f407b80aa107203bc05502bd01be02a841a80bf0154209405d80aa116a02dc0550815007e02a801e80b3173426a8a0080ab16a402a405787722daa02ac5e118261cda029c3ab16f5014626384f6809f139423081ee806b198438083691ab2184a018c2070e8900b60d1819f14fd00a62598027882626f2012c59f0ac61682011c0f901ee007c2578300800b09d401d8270800300045428023160200a401a800509f22c32000c001161e2bdc0168ae5004e2b6c01d81f5161a14ec002802316022e3c0128a3715322c0c5528125014a0e1c151806706e63022000cb0d005a2b9429d8af7000a008c58085190ab2015c36c8aa5171a01840818a99024a02945df80011882013a016caf7000a2c340118b0112fa019401685330062014458780fb15b609a4094852f162632641fd4051961a00140118b0109f21b645c68c8d153201446458ada80a309a414a403598d22c32016c00500462c04586851919121562002c02d000a2a12016c07f161900165868035000a2c3c0168ae504762c344be897f0076241c57b80db053a097c0888afe805b00b4586400584762c340118b0115ee0984124825504be2a145728adb15fe001454c80b506322a9437e8b10800b0fac5898b0d00462c044be897f0d320b0c5888535000900d656d825515ed00c65868023160200dc01d8a99051e2b6a016c24915ed0096586853b00462c0428c8c0f0dae2e3c24d8a9880472c340168b0300622b6c011867f0dbe146c29c8554804700d40188adb00462a142118b05084a2c240168b030a720094591844f15862a9409c812500a500d60188adb00462a142118b05084a2c240168b030a72009402886d70d662c8c2278ac3154a00d457281f7007e014e57b86511531014611d803115b6146c0168c0f160500c60118a85004a00c4589847f0166217418f8cf316a2027c0b64031805a2c0c29c8023150a1094584803115862c8c33f86df18dd00c60118a8508462c140168b0312fa018c0188ae504d214742a581368063008c5428025027a06c40288b130a2e00b458182eb047609340188afe80a311fc33a402d804610645424023961a008c572807b160600b42108b0900a22b6c041824080a3009401684211612008c572807b160614e42988051037601bc57f8307158500b6016802315ca01ec03a8025160a10bc029847b19da2b6a016c02315ca01ec581802d160a014c56d805100d60172029c02315ca01ec581829115ed00b60128421087a10ec5848a99161e014c56d825b005a065c0d080591585014e21e8421080610040118ae500ea009402380510376005403781c50d9e05aa011c0250a76093c01180530c9a192c5d286b300aa100402d8421082a10f421d8b0916062a645878b2304022b0c0d98ada80b7015420080530c961a9411282af004601d4012804700b62b6c18b867715ee2d446a8849302e21a0c6388aa480b7014c19e86df049e343a02ac053067a1b7c127802501660cd4589405380aa014a02cc13d008e100421e86cf0c3d0156011824f004a14c418b8af70b6e2a6402a8401087a1cb458281971a2901560fa802500460c5c1c38b0f0a2a2bdc02b8aa5007e2b0c38f86d70d66093c29d8ced08f62c2433c8b2300bd008e57b8aff04c601d4012805b1532008c57282750a760ffc2db8adb067a33cc0934023804601ec58180550e622b6c028806b00de2a94561819f00b1016e012805b00f601da02dc07515fe2b9413a83ff15b607d46798b130a2e016c02b8ac3007e2a9203bcb0315fe098c03b805100d601bc5528ac3021e067c040817d161101de5818aff03ee01dc588826300ea09dc37e8aa5021e113c0408b0508422c22028caf704c201ec58180550a7207dc012853103762bfc0288a990046045432a807d161e0cf436f8c8f162602cc2bb885c80a32c0c29c80511586067c0be8307161105f61308539004a10843298b05161e126468a405184c20094023813d007e007c552810f01022c2423d81b500a233b2040cb030a7201d401284b1035610bc040843d067a02cc093c6df191e2c4a03bc2610a7200940be8b0903562edc36b86df0d660cf4591845300ee2b0c0938aa48377099c5c2417d8842))) (q (ReplayFast.packedGroup 6 0x2712057c33d015e215c3e681d51afe0dec0bf885315c20baa0f5c1eb099a053458b43558126367219ec33d05ea1f943b58834867b0b4405788350cbe26a442d4335875a2c92199c36d06650b460578d3d10990ade1d3836d17c50a6669e80ae80971014025428b87660e6c52683da84f3180c5da41f9810217f2059c0b30c7d001e059800680a3118402840af982602ba08ec4290a9a21aa057c2f505a209143d982b70f9a213405786230c4a262c42d40af814e210c1a2839b10ae0c8441082e306e2214c34e850f10b60ed44f6857d0afe1604057845912361bec1e58bc3053216bc13c877f02aa05940fc40af8afa214c0578569074902be05980a710860d1417183710d3a1bec340885310ae0e6c3b08bc3015e0a642d885b309fe047403a81f7880213040fb411d81660dd41a282e306e21a8432b869d0d222de408e80e301620a2c003814906110c8630d8852856f1f34122884d05a20adc31186251222216a15bc83505ea03a41cd87b30762029c421834505ba0f5434d8701071e216c19a882106420ada19ac85710a615dc0698764865b15dc3b242998df60a645e143218afa13d215bc2dd076209ec15b864e85a30bd412287b3109a1f9416883211ace20d2190c7b3014e210c1a2839b0fca0ad61d982b485a321340538843068a0e6c1d9885b0c4a0dfc4f68549071220d42be81750d361a841e286610e02196c1a6861301c2170c6c282d11016087c172807904ca07fc410827f14690c7e072831985ba23aa148c58305210c5e31884be82c70eac0eb8caf02c606ee1e381bb014a2c6a187c3cb030a0d7c338823706720c1e03f822686030ef41aa8d0285eb304c3ca42eb83d602fc06d4295876a0e641c782d516a9098e2bb85a0849f15dc374424d84fe0f342c6843f17020f042d5854f00fe1962125c2d5122909061b3824e83fb055450040df81be016a0f0c5af11f107462e4805a82cf0a1407d40df88e20bd2059cc130eba037c059845d04c5037e60981670e4e037c258865c8167304c06f80b30e4212c41318a0108021d44237886b08521044161409381262494044801e82e3061c161416798261d640598c130e42059c6ba871082cf304c390816704021c520b3cc1301661c844b68741014e1d340b38753074e05c40e881d882e3304c125824d02e21d1a0e8c0b318261c8406f84b108b210045008431048210a20b3c3450b6902ce609872101be0fb41f7815b0e2a059c0e880b30ece325439381e10e22039c550840104c50786609872101921d620e8c1d1007e020c03680611576068453d40b3982602cc393816704c6304c39083ed01921c440738401154102ce609872102ce07440b2815503c202cc6c382c30eb102ce60983ef01c202cc14a874683c3304c31186251a6a1d4a0b3cc130e42059c5c5875282e3304c1dd87670c5635920b3cc130e4205940aa8167076a0ecc1d887670e4e05c43a341679826037c25881e10e4e059c32e876282cf304c3ac81e10e4e1c840ad871502ce1d341a280df09620fb41f7840105d62a8c21984350206017c0fe8411168e2b242f28491169d0bae22e87a283fb304c390816501f50786609872102b61c543ac81670e9a0d141cf814703c218943b386091ace1d1c37986630cc21a4434d830f07aa07f416e82d50e2218643a041e198261c840ad87150eb2059c3a68345073e037c258838907e21a6c3b186610de61d1c43b854903c21c440ba80e108c6311c507812f00ce017a161c0bf019e007a008c3cf00210ace31384da8403117410041839aea0324570814d03050a4613d805683bb0eb46a140df85660a4406f825118261d8c3a981dd1b1e1c9a0eecc130ec6077416180e1069a198434d82630eba0bac388850b06fe1d0430d874685871894609876303ba0b0c2be84f30e0e19a4131875d05d6239c38842c398261d8c0ee82c30d360e6c1da862507b6304c1f187470eb2304c30d874105be361439c42eb9826188406487150e960baa161c6250682304c33086f305361d1a0eecc131b1e1c9c161875303ba1894534839b0d3627b43ac8661069a03842be8c1301ce1bcc388874708c6032450782cb025e019402f84b48587304c3ae875907da12dc1ac840116910ace06f82c305650bae1a2874c8587304c1498762856b0b741c142b398261d9a151c58907f90a562c1838f0d7e115a06fc0df0523304c39040df81be098a147c181030e04f20eecc130eb9037e06f8c1303ba18843ae418383ae0de411e81e50a0e060c14880da84bf363411ec0f101da007a0eec1dd01bd07d60ad81d515c207d20eecc130e2208f4393875d1826077434786290ea61d04124c2e30766260c34b423d98262b843ae815b03aa07d66bf837b017e05fc06d801f06f213144c981e483d70f2c05981e483bb304c311825f0ea618943b381b30eb9037e60980df0e2905ce07883c703ca07ac0c584cf027a07d412a40f181e2361a06fcc130e421d74124876701be1c9c0b98179047a1d4c364866b051e1c4407381dc851f0e9c6098b7b0eb1095602f81d28493304c12a82490e4d09566098263078e0a3c3888d7502ca055412a81e503d6361c07d8291899e07d212ac0f104a90a3e60987e90e9a09443a98625078e0d141da826316a21d041f7810705c6193c56f869b0b861af4361849702ea07940f480e1099e) (q (ReplayFast.packedGroup 6 0x9fc1e28279170208dc205807f054d070e0ad8b59098a02f41e2815106e622fc0e14367830a157a044c089038507f6037896483970d740e5406788ba07dc20084c103fa10a403382c30f460d9c3a8448780c60652237c39706860b941ea40c3872e0d0c0614455957234940e9443586f62a42210c463019207dc20084c10f46121c033836718e9100e31184cb09b50586317816087d7189c13142e98192118c09880610269032e2bb861905d2032c66243e9878a35e21d7c3b307a90d962b986e885d30ba423743098a0a0c22192c3af0841053e1d7814e855b19641f54111878a0442045c08b16ca007a142c09b07d105761af815c8303100c03d828482a306040a8422589e615f411241c386be061c0e14205840a0e2c26e41678686059a12dc6610e02096a142c35f16c20f1422a801e80ef130c03b41eb830a0d7c0f5815715fa074a0f5cab7030a07aa104c36505e208ac492889d0412007c07787bc82b305641d581c905e20f142468324839f1634313859c8313175c0c440bb839e0ab2025c0ab010e117c09780f30096007a055c28501de10d405d80aa892f0bc410d80030645125603e859e892713044e444878802117c21441fb890e07ea248cc651281045e17d8116891f01bc2cd448d939a02d2245c38b06fa121a08bc45d022e01bc3744485807633da050c06501410cb6065832c89070b5c606401188c6004223fc271000a2caa035c06b1b0d11ee1be8566802303246ba8011007204d2236c4670136274a0a7c3c705e236341a8818511da03c40a74453920a2fc2227c5cb08d9098e231826285d3118c06585770c82186212fc3b305d104b65708d7516f605341bd889d089d0376099812d08c60372098c463019204c20dec1bd029a055c12f42bb876e03ac1c785830e0a1c1c34286690576114c1db8d3a8827189c2e889590bee16142c48102804f26f42098a0f004d0fa623383e888e3119c4e9446f88c62dca230c57f0b0202ca22dc2170b31115e58f8cb51a3e250222ac181143d114e10f8d56889f007c0778a0e836b0f1c0da444586f63092015c0690d9a00aa221caaf15560684537444191b229da1bac7d506ea1f6a043c091010e007a21fc5271b0215ea21ec54700b510ee598805a885b0f8c427401986860062212c0ef1b21054617b81511a990f26086812e87330b5457440c588c603121cac2df05aa1fd2062c3c701e20794098818b01890e0e184805a86eb07fc3e843598d0e3032147c689067d080e31b83d8829f03b404c814f037907ce10186f282bb13146bf815b051e07020a7c14f02ba007a0f8c1f103e61a5218ec27b05aa362202bc27b05aa160c02b4309878a08ac1ae807b14910b9e2ba85a085171894172828a84ab304c3d64167828e059a06cc37d050a03620a9c3ab195e054c09e81d6849b223c6ae4219868a0e5c1ea420396b60e641d885dc835f2ee4101831d0431013602681d882e7040c173416182c206ba041c0f102e603b4041825500be0dec060813d01f635320e5c07b0bed005e1e383ad0396005a121c24d070506be1ac851f0ba225640d7854b087e097445385f70bbe027412142ad850a086a14bc3490791059e1cb82df03fe15741ba830880470d741158005004613740b389f4844f0a5c54440f997fe287c0b7401784fe005c13c857500fe01f4275401784fe0f1c1d681c90cb20a9c15680bd002e0e5416380f9044d108e26085be883f0f1c20f81e4884303d42a0841f81e205cc0c5813d0d9e04b41e7c03903a5084e2eb83c503920eac1a9816b05e2083416883cf139a016c0c680b51276084c00f8323050a0c4a1ffc28506fa07641ff80f300bd107634d841b8cc225421b1c46702cb027409a415582ca05541ff421b878a2f7208bc58b0b3d027e1e281c9075a09fc0638117013e0d8c152827903b201fc022822f0435104e0b2815582aa104607780f3003d103e1ae822b081b027413a42eb81de03cc175440b8006005a204c3c503920eb413f80c7022e09e4152848287ff0f141658d91046a017a02bc0eb00ad0ff6169827c863b152c4534313863a0c4a190c3c5064101560308054875309fc26e416b878a05aa135c10704d50e961d9854882bf0ea40af42a38c4e0ff4151858507490fee1cc852287eb08342de805a822b045453c43f38bd217cc255401784fe005a1f7c03d08110c1e20785d30aa50a0e1418918802f08d41838017072909ae007826b0ad222ba183c2f9046e0c1a0cfc19f15950fb6238832887d70aac2cd82831779043e5548b35021e2a321f3c4710bb618f20d4cafb14de29e40d48a7e87a7167c012858e854b0aac29582a486d707341b543cf846a064c625436f86de294a1d2c10307490f362068c7e8797153421743a5896e173c31385f4873b11c41b543838c0209fc3054373875a007c0668b1c86db064c0c6801e86d715e42b8805a86cf10d402f435788661122189c00306250cf623885ac831306241e940cd817a0332088c11104f201f4164432184560d6c52440d5846e181a003c0070cf501de3b285cd00b2035403b42f5873a016a066c0cd003d0bae17b801e83fb11bc0fe42d186a6331a14cc3c51ad908b611680891b3502be60982990f9a02bc17a82d1109a0b8c41042d1864202bc17a884d05ba20d2057cc1305ea0cf416880af0fca359c42d817f949a) (ReplayFast.packedGroup 6 0x5209dc17705da052409d40dd906220cc06e87a704021f0206ec7d9073e0d143e089b110661a6c33089510f0a108441840b98c461e143ec80a7104e189c41b83bb069a198434d83890c6620b203ac7d9071e1f9a023c135026602e4395401b80361f0c3e38349008e075416f8ae8808f1f1c1a4895b15d20b640af87c080371edc0cb801b053e0bf43e3834904760ecc0238aad02da01d425b80dd182a05ec3e78c4b188e1b8c038820281bb00e40228a7915a2094c574407580ea1eda023c7b7008e01d603a87cc808f1f2c0a3801b053e1f1c1a484b7033605d415180710749006e02387cb00ea1f3425b829f0f8e0d24149807100362c2c0ce83a480eb0a7c3e3834904be0fc416c87c11ace01c2023c29f0f8e0d241d980470f9a05e412f81ad00ea0984123832f157d011e14f87c7056a0adc00dc34907660f6434d86610be617bc17e819705261f3c1b4834d02ea03843e583f308d626f4240804701d625440b487c10ede006c39e841901b90ade1a483b307b21a6c3308c810f9e096c4a88b0708ce1dba15ac623190201c2154c39b07422062153c7c3053f0e5c3e3428f92a21f42145c2e7092909ce2be859e81bf0fd406f83228077085455c803b026909b619e82fb032909361e2828e845f09cc1988276845b08b441683b9109d08b61da83b1106d089e41382dd1075087e42482dd106107f6378878f0f0a0b643bc416588be05920fcc7a906861e820facac7151a06845a541999582066455841a7888607d40cc81a7157907d653f819d14e107be1da824c82af03ec50f801e8027004c27281ef02ae08f428341eb89ca0c5a0eacc130f7d07361db80e506b224b20e2c34b16a21f1a0e1c09b092211c202ec05d0b960c820e0c7a701d61e6a0dfc18513ea03dc1aa41b9875608c206fc20b01bd035e29485a080e31f1c31287ce80c701c4031842a806300c451f83c5045e161c1c180418aea0aa2018c3a9014a01040e483ad037200c42054041875208ac020829f04e602940928a2680830ea40528a3f04fe0f140dc82a70062010403e80d7039a10420dcc5690aea003c205418780fa0e14166417f8c06181402d415b87360b641a483ae822b2ba408a8a9482b3041c00a4151936a09b209bcd4101171f2c262835f02a2026c09b8467006604d4052808a82270b7c577406d80da327a087c819163220ea05ec8cd017903360878113023629b205ec78f0f020b543c24065905a10b43ef401580ca056400a406583720192049c5cb0c7902261e282350d122272032c01500ca1e240f58d6706361f6c422883b0c4a022431288d305161fea044c2491029019600a82b7012600540f580650c4a02f46b38b770fce033430d80891832107423740cd802a024c03286251ace215205ecd670f2d019600a81eb012602f403280cd00ce1f8a066c61b0112092430d87ed05ca0d0c18a4065802a02f430d808903d6024c6b38b77073e1e5c3c0877906860b7c1eb87930d36131438080651ab902f600a81eb01261e4405e87e10492206a05ec1eb1ace2ddc1e281c9075a09fc13c805d019a02f43f040cd84fe0eb40e140bd883a11bc40440939092019c425408986be08b4492822b1b3a0b0c138847f012619dc50780a90891017651f822b06de01f200ac0cd002a0e9c1de8634802b03345b88089002a1e0c41284e31052017469b87d680bb2dc4264835f00ba05fc407405d96e201745b3828b0fdd005669e80cd1a6e005405e815b019a2dc404481870c4a0dfc6c587d2830f2dc4264866f107102f60ad8b7101121e1c3b9862501d60c743be801586be0334264805d07be0cd405e80150115056e06684e316e2022441e8d37019a138c0448b710f160c7c3ee40cd8112033441380a70f0903361288089030e197c0ad85c316e220ec1d880cc830f02240c387e9014e1e4a0c3c7890fb620ec16e892d0cc21a6c1bf86cb08062112066c789108a03a42c186170e0a1a142418af5102902260448d37019a022441881f51065033604483c7030a363455b835f0ce2133c066815b0baa061c5fa81fc830f0d7c6c681850389056e1af8d8d030a0f1c0c340cd8112056c0e080cd06be36340c283c7037e0b74463845306f635fc2698339043e170c15c8858819b363407f835f030a0f7c06681c580c2132c0e241c18cbe02220dfc15b0112197c3cb86251b1a038418e878117321e4a0adc08906661e3c32f884f078e06146c6835f01c2056c40c82d704f618742e1818786ce0ce4035837b17ea075a0b8c84f02b6362c40c415b96a22122044cc13030e13140ad80890fc20d7c0a881711afd061e3f18089982607040df81870f0a06cc41b8089102605fe20e850a81130f4404486f102fd07060df8187182613140ad83b3073e0704072854305ba0dfc15a892d0c460d041a186630cce1a140d98c190112208c2ff85fd181a089c2dd88550afa02b403d81f908f607620e0c4c502b635fc3c8835f038106fe6098833030e0c7c609879280cb170c0324187982610a2032cd7f03aa056c0a882c3030e06fc0328444885334f42148d7f109510a61af88491096056c26281c182a205c60b881c081130eb45ac84c502b6054404480cc844f1a04113437384f61872152c5d7131904a61bc81e8801728fc5c08373078208d411b800b0dde0a94094440b84fe0f1413c807d06e7)))) (q (q (ReplayFast.packedGroup 6 0x1e0ce825502ee066c32b865b100601e4090812301c2028c50980af103602c43ab883f10aa07fc07189c50446099434e85c5045204ec00340b984aa066c07387e081671174018846708ca066c0ce815904aa0004005884908b2200c41880b300f203a432340b3907e030c41840a196fe200a018c46508ba1f22005c46508ba1f242328467033a119422e8bfb10921174232846703360564005803103360954073898f0fc100c631288548017119c232819b08ba056412a800b000220fc1a2835d167d002e2338465033a119c232819b0c4611745fd88490c4e21541da85970b2a08ec0008159073609541ed869b0d3a1a4441f834506ba2ce459e8b3b09f207c429a85610a2a1b645d280b30b620bbc186830b06ee052c14681ec8003119c232819b08ba09ac01880b90c4600042cc800b147e15bc2ba835d00f617f421383f904ee10ec1c3829d054209e41e381010215002e00080b90c461174233846503362fb40e3400188ce11940cd8001048a0c9a000c0b90c4600c422e846708ca00041f281fc8003066c1358001002e002a000c19d04fe188c1e28b951702066c02e8255077e05340bb83c101fa2f1c0508169022a0cc419789590002066430781a48173119422e87c904a2119c232845d0062066c13581ad0172002c19380d90531002e1e283ad04fe002a05cc19b00ba095408088ab154e02e416e895900c906b6233846508ba066c0a68023043d00c601885951a4d00c622e846708ca06b40d8858d006221220e8c023029900c60cd82e305ca144c01886a2839b039c3ec41b188ce11940cd845d043d06b60cd81ad0b1a087a0d6c19b043e066c02e8255033a06b40bb88490046039c1a287da835b15f40d2884903530e6c4f641a5834a00c40d441ab8fce23744f641a9909e0b8c411414d829a06a417281ab064e005c3e341ab83520b940a681ab036207ac3e241ab89ca06a417082e5062e205a0d4c14d03520c9c00b87ba8353139418b814d0ffa0b8c3f581b10f71053637884e5062e05320d1c3cb18b210ba02ecd3d0346132c02e8107033a06a416e802d0c4a0acc41b405d83520b940ac87bb03520b8c0ac805d03a906a60ac87c6829b041c0a682dd05ca1fca0d1cd371a7a068c0ac82dd0f8d068e0d181590f81068e69b81a2834b213c172880c834734f40d681590f8e0b943dd41a1818a20c20b6c9890eca05b20abc5ff0bfa055c2cf419f98261f8a0c9c38f106506463ff81910f41006e3cc801b0f750646405825f0fa105ee3ec825f10690596511885882af169421e414d90561e3416d87fc827f1edc09f83b30cc205ea09fc9510f6d04ce5cf8246824f0f1c0ab411b85ae0732082c3c50549036613f80d88027053400940c385b2030a06ecd8d083d034e2868308819b0eec10140a9861e0d9a052c23b08ad01de1008076812b262c12140738f521e9400c87a08093064c0798235049900fe2088702805b03744134021872a204c16c87ec8007000c0168415083200fc099819a8007105401082c50006166a01fc073082a154425c8b928007154462c803f19da008415e82c1005a000c024868b0a62154404a80a5099a02a4066821d05420daa066c2f3062635ca052c0030431008601f8ced0042099c00180490d16154429880cd014a10dc62d849d01a613a43ba84df073a0872069c03f014a0404086802102ca33b2052c531007e33b40668415082e154462c8551014a354c6ad8447095210cc0e840a580e602941818104819b1544066818d18b10336024868b007e33b400184150aa201cc00f80a518e6316404ac49f09460ca201fc03f08ee000c024868b005a105429880d3058a0b0415e8313043a0254054c68b00e6007c20880a90336033426f4095827e02542cd40d38aa201cc00180490d1600fc23b8b93005a105401082670832034c00f810505ee0642069c0a50152137c0668135033500fe01082670832105c20081a2805b105420c88b9005a041c024868b0aa201cc2988003007e029400f811b01a6232c09384390c722e4a093c47308ea01b417a40d3809200b401f811b00e6029406981270ced046e083825502b22faa066c55100e613845c9403f883210542e3402d882a105c01082670832094c016811b007e0334574411b805a105420b802104ce10640fa826102362cdc0d08ac4807f00fc0d4402d84a6105420b8419052e067c2e3802d007e06ac0d28ab4852f105420c85c7082e00b408d81ab15e100b60168253882a106445c402d882e00841338419035200b412942618042099c20c8a7884a700fc53841c790920b8c40d41a3838e06a412a419983322a0a0cfc1a30356067a0d1ca8f034629ca127c1890bc5091e6328c59058d089e64f842e844b327c2cd421987da01ba0fcc5bd0b72061a0dfc17703f21eaa07ac7c713da1f3a062cd2d01ea0c9406287c8835b0d6c0df419d814e066e3b7879300ce1e42026c3ab009905ee34d846e82ef05dc1a48347107505de3ff83450ff5057e220886a829315941e640e782be039c1d98d6702920b8c172841b0d360e2431186a31832093c018414982be0ecc0a4415f814e0e6c4a886690e0e198434d80e71ace21143128297044a1fea073c1db07a2041c053810101ce057c1138a9c82bf0ecc0a480e703b60f440838101068a2a7c1ae86f08293260c10c414796ae) (q (ReplayFast.packedGroup 6 0x564278583105900464228625107500364c78245001a01840108045002a008c008801a808b0034033801a8043006c4248011004620b4116884f0042188c02240218022008c416800d010601542e180210d0a1c146b5405580220d7422785f70bfa16ec23c847d00d60dec17b81d9019e0b0c05f818f00a901ae00883c712f20cdc19c82330316016c03782c306ad01860cd808300350176112842a80ab360c093401590aa1444418400b802a002a022c00d0106066c1888170802b0d14422400d80360c4400b80f102a600441ae8311002e03c4008800d031604f41b1400d8622005c07883c703d2133400681d3162e04f2006c311002e004404e8011002a0c4400b8b571b1e0f1c0228275001a319407c822f0cee000421540458622005c07880dd002204f411e81d7008a08bc21a4015830a0154008801501320d6c0de4055848a04dc00b404f85aa0a441b98623129d00de0c9885880430044011882d033607140104017802e212a010c819017a269a00bc0210336005c42c801b0022144401188328067056400d402180360054425819f0336039c3d84017848a00744c780210002066c306801711760404455884b153a0b740e64021800200740cd898f00ba22ec459401d803a0a4c010862700650086010801b041e263c30680171ace212c0cf881f108220cc1a281f280432d5c00d4013904e0b5440a40118026013c008805303390046027801300aa00dc5a880a70022008201bc001006e004c5a88311009e066c0a680a8806f004c027805500e60f1c01b808d0e3a01840e983dd019e0dec07d81b5034e13342f58145067e01ac16140618026013c02a8073078e00dc046819b00c2079408480cf17fd0186009804f00aa01cc1e38037011a1c746c78061080a2ebc07d82f701fe01e421781a306060cfa03cc5f30bd617c408b40618026013c02a8073078e00dc6c784310be601da01bc04f033600dc0e980b900c23122039c01316a21154188804f0336053402a8ae9159e05dc039810e80ab060c0ac819a809f013c009c05500f2139400a801303a60f7406080b701b604a203cc055028e01540ac819b018a029c5b88803103620fc418834306be025202ac05500f202940ce407982c601566098078806f015401b81b703c901e618882550166053408380af01860eb403c80a08187095418880b3029a041c0578c17014102ce05780c3018e02cc06081ba8187304c0cd40af982602ba05cc1e503a604e408440af815e066c00088c311720f3c4dc40af815e2d5c059c0a7131e0082057c4e503ae074c283837901da05f401c8468804303140108311010602bc5678001007502be01080ad015e2024058c1ff103d02be3d4882702ee01c2056c823101a07fc42240a9833605643d287a108aa09f43d440a78622031404580a581e2054a045c7ff103220b4169810f08aa2b3a03cc28100aa361a03bc59f00da10aa038c39b0c4a0e8a02cc5d707ed00d6010882d10320b4c3ff401b806a006c0ea87cb065a1f2201ac0350f9e09143e3819b0a221f0403880a70f86006c0ea80590f6e04fc46987ba80b300d43e782450f8e066c28887c1078a006c0ea827f00e2029c15387c3004607443dd89c51b1e0d0c350813303de03d432b85c30afa2e045ca823501c203dc054879900f22bb42268120806b263c3db819b1ace1f04072824506321f1a00dc0590f86067402c87c3003600d410487bb06a206240e1403580b21f0c00d814f0f6e091404580710f9e01dc3e3401b848a1f1c04587cf00e2006c06282950f81006e12280590f86022c03887cf0f8e1edc00d82d505be1f0412087ba803709143db879900b21f0c04580710f9e1f1c4e2869b0cc21c041a98a6b09e600d400d87cd0afa1f24119820d08c6123a045c08b1ace1f0202cc0a50f820164045c2450f8e054404540a59ace0162045c98f0f6d01de02b87c080b3091402c80710f8e1f3c1da80770f320e2434d8701011603141c787c0811701643e782450f8e01dc3cc87c908c601c41da83890d361c0433087b7069a13cc1f180e10afa1f046c2825b02261eea03bc08b00b309143e3819b00e2029412280710f9e09143e3819b05c60bf414489c504461a743e485c30df61f2c03b80ad0b5e2f0c2b484c102da0162056c3c7015a07dc3bf8423027102b60f484cd092501de12287c703360b8c11185c306be078412287c703360b8c4e2869d0df61f2c3e48289178615a403b40a584921eda001c42f000610c2019c361006601b423640a381a22b3a04ac1ff05a6029202fc19b05c61f5407387a480a31834018c00b002e18b412a4017802e002c3cd80310f4a359c3d38051033626d408d40518526014431583c302320582028c7ab0f4e05443cd40318016005c6b3825507d61e9c080834b0f36066c07282110f55005e4c7800b801618c43da400b8f6a014412a4007815635d4174805e80030914233846508ba00040058031109207240cd819d02b209540bb80b3000e0eb40518095002e066c57c80e711b9028e22c86230b2a165c1b886590d361a8405686610cae047c09180e100f20e34147400788ca1174233819b0002002c0188849033a056412a8177016602bc05186a108b202e4157800681472b5c05140af833a0954313858d15ae05dc22d82cf13162b3c057825f06e9028e1ea83b510a9) (ReplayFast.packedGroup 6 0x1a6c3128661069a038403240138056001400d8345002601140bc8037000a0f4400a80170336000c01c8032806f0eac178800507a2005400b819b000600cc312835d00160004040856d01be013c2c18834805700141e88015002e066c00180330c4a0d74005856900560d14020801305e201141b486630cd21bec3838bc30b5e006c48f8036808b00343ea82d50fb10106312800d138a1a6c330870106d201d2015c00507a2005400b819b000600cc1ae800d00561f541cc87d8805718941cd83a4802b0d7400b819b08260072002c01b06020014178835d1346212a002c0170336000c180835d0016001442584130082188c01580150456027c23f404186ba005c0cd83010016212c209844f000200940208501046601cc0e582ff08fa0772020c3d300fe017a002c01703360c041ae800b00020a4c2eb80050082188c2cf85f70bfa12dc52f8b1480830a4c2eb882d109e00343ef801703360aec13d8b571031002e00b819b000200342d0859b0c4618cc313835d0016175c0028045105a1f7c427801b1096113c020881904f60aea022c0170336002c002800d008a011c3db40058bae0d74082822b165a0bdc0028410808f005c0cd80010b42189c00186330066188c2cd8045001a0d743ec8a5f0082011a022c017033600042d08627000618cc2cd857d0c46013a005c017033600042d08627000618cc311859b0afa00ac0058045009a013e01982b100510136319862706ba0bc40ba866d002e066c00180330c4600343ec801b010a011e14a87d4808b005c0cd80030002168431186330c4e166c2be802b0066002c4aa801b001a0bc41ae89a3033d00ae00687df109e1eac426817912a9002e00b819b000216843198003001a002c0ba802b0fbe1eac0bc884c8057005c0cd80010b420d742cd802b0bda0152015c06b002e066c00085a10c4e000c31980330c46166c2be86150e121924383866906ba003401585e70442297c022402b80d6005c0cd80010b42189c00186330066188c2cd857d0c2a1c2432487070cd20d74006804d0bf6023c2e5802b008b00b402280410de61eda022c04f0de60262015c66d05d627d2005c017033600042d086330c4e0d742cd857d0c46000c006804704ba00ac1e285870b1608ac1c1827104ea14c452985df090e1ad417b8a1d0b86179c244884b00d6002c3088707005219a4070812503c6112c3f0402b808e005c0cd80010b4218cc313835d0b36188c001800d14be00ac00d804102620112032c00d00ca00a601480328083000406383ad00820ab40414047802e066c00085a10c66189c1ae859b0afa188c001800d012617b42f38221086a0cec2a5858f013a0a0c1348046813b00340278065045a0034019802d0c2a1c2432489550133003404683fb0fa9013e00687ab00621e9c0e0804e8127005c0cd800106ba166c02ac09d009b368411340338f6a013441b80550c460004019822b06ba034c2d082710b3e14ac03e4033802e066c02a80010c461ed40268837001a1f9c1cd80a1101a0d24049882305be097c1d7885b0d36175c330888703be03840ba82d10042121401940938f6a005c0cd804d106e018604f801a80ab1ed40268837001a1f9c1cd80a1002e066c02a880d06920f6434d8661110e03840308409003501863da800d0fce0e6c02a880d069209bc42d804d106e208c42a82df0036084c05680a310b101563da804d106e0f140068017033608ac00582f1069e0f84082827510aa006c35a81b880170e6c00687e70f6a028400583d904de1a6c42d8661110e03842ad404d801a1f9c1cd801703361bcc330869b02b62034026882300aa018442280850035015600b819b0c46098c42a404d8de6199c342800101d6028416a824b181a188c139402980360e6c006801703361894014804d0f361f642c1829503561f540468349010a1f42026c0290c4a006c02687e907c620ca026c625001a0f8c01640398c4a0f8c41840298036013402a83c50c4a02841cd83d90d3628d41cd8625002e066c06683530bb208dc4f6857d005200e42f7836080530e6c312801703360a1c1e289ed0afa10942ec8235046e095413788530052214201cc37d019208c4247812f07fe00e40b781410125015600b819b08120f1431281c9068208140df83ab05e205ac03c821b017607e425088fd0916007c2cd853703cd013600d83c5073600343cd804d0afa162c2c381ab068202341a481f907560bc43e8832304160e0a026c0170336102400687d5078a361416584250fa208d41a482df00aa032409784fd009a0dd456740719a36241c28140678fda1fd402b880c8007000404c83051ac6132c001405f845611fa028c591162a17d2027c04f0f49010e16c8070807b00f402140339a92168200bc245003600cc083801700ce2122019c033001a014402f8107002e039c03387e080d702841d983b11ace01aa050c00d16ed017e02880e70f6d0146028800d0f350146028805f0c461ed43128d270f55017e12287b50f560dfc3d3839b020e076c0ce83bb08361a6c1ec83db037e234c02f408d868a00343ed408382920aaa03cc60507220e4c1c08353016a125a021c043026901ce012815680d700343ec406187620d1438c405585be21543f080710341011642a88311036212402b87e080470b7c424402194160b7c56781ff0021))) (q (ReplayFast.packedGroup 6 0x2c0038245000a0d4c001803500022b3c007825904ae00343718a8b005e2d04549854b089a2d12006c00b000e0d4c11f400b848a00140048003001a1ffc00587d0801f001c122800506a6000c01a8ae88013001c00180050c4e06ba003c003048a001401a8017033600040068009001e18343138293002606fc0188011073605ec0038677042a32d403b8484800f0e6c0068acf06ea097c0034013801e005c0cd81b30039003e0048003048a001401a801703360004006800f026e0574045803b00422b3c0168375015a02c402b8814801f091400181bf001e00460048245000a000c000882d103220ec1fe80950cee085c65a8a330861003e1228003037e0014004800d00660044021802c8013000c1228005001a1ffc3e880090017144c03340098006091400b82a9000a00d40cd801d052606cc1228003001a06fc0c8400790420ff44214005848a005c0cd800700060034005857d0012032c154800500621e6c3d583b50c4a13cc384801b0c92014c0df83d8800b001400b819b0016161c2c5800901560004265828511b20602004c00b000a005c0cd8001000e09541af84cb013611b4113806d0111001600080050b3615f400b819b000200140038003001a16843118009001e00c43cd87ab037e0ed4279839b111d003e2c585d7078a14841af84bd13ca1bf42fd82f9050a14b40c340098bae001c001800d049e0d4c66380310bf21e6a003c001000a073c0018197000e002409583c50426016400586fd00521f1a005c001000a166a004c003001205dc00b819b000200140e78007032e00342d0859b0c4615f42c3858b0036027c154800b009e06aa005c0170336175c024884b1092040c0134009800a00045fe4007802e066c002800b032e00040e78245000e0d4c1788009005203bc079801b075607ea004c007003609144cf4007802e066c0028245032e000c0bb800f0036027c0048006801f005c0cd8001000a073c122800d00d600cc1cd801107b2003c34d809f0e7a1eda007c001000a073c00882a9006626144f64009800219dc10a8cb500120172003c0170336091404f80031096043c40c87ff002e066c56780070045002e002800b0b0e162c081857d032e00040e7800d048a212c0b2804f033d002e000859a800b002c00280170336006c0ae812d10a100160058005046e09146b38003001a003c009803307360054227806f04aa1f844018349019900561228d6700260e6c019806b001e002c0028235046e0f142b48003001a00545e185af10a2020403782f904da19c200ac00d0df21bfc32483d905361f441a4879a802709144258245000a08dc227806f1091003e1228d670002188c2cf800f00231894019400f848a001400880790ad2003c15f821b07561f1a008cd67048a002c31180131416000c28980010022085c00c884b089e167c03e84c10e7d004e00b819b00020a2c04f844f0f95002e1a98341002e066c12285690002002c31185f300260054218801f024a018400182a9109601ac1ec869d0d021a4440f87cb03a621040b38808803f0d4c0018001001617cc00a8431102216441af8245078a2e546b38003000200a40878ad515b2114454d4015800a08dc294817f0026005c0cd83c50016164421285f3065e359c2b4800f0002003400a83f3085e13b41f7808700de11d41944015802e066c009810d0002106409a4013802e066c1e2800b0b2210942f785f3000a0cbc1958235002612246a68407003d004e00b819b02aa006a005c35306be001411b8d67048a000c000859f004a1bf40058c650026113c03f805b012e035c2158ad30052043a009c0050002167c00186fd06be09146b380291095002e0028017033600042cf82bf00061bf4012832f06a60cc411b8569001e12ec2fa8c470a4e040c268811100360eb4098843e800b005400b819b000a002c2c885630026162c1a983c5000212ec0b985f500a20be419f818d005610c4048803f010d00ae1a9835f002e066c0018001175e043435b804b007a29da00ac2451ace001400585910ac6004c2c5835306be0f142b4800f000200342768173002a016c0bf82f9067e00ac2d385f102be0ca4435402b801a005c0cd82fb04da121c03483c900c50056001800105ce0d942958803109600842e040138002175c2f5807b01ae0472005c0050002002c2f4859e8017002c00b819b078a0b241c58425000a0d7c000833f00260db42cf85f30bde0f9c1c28529012210c2009c01703360b2c07982c9001a06540a1838b0002167c2f985ef0b5a22641c2400b802e066c16580f3078a0b241be838b170200141af800d0baa1b1406a8307180a08c400d4005800a17542c583e8800b0f1400580050026175c1f44013878a002c00080050b3e0b241f483850bce2262005c5cb14910016001806f00fa14ac11f88028007005c0cd840f002e066c1ae800304661032001c00b000615dc03f844f10a1000e00b819b0006002c002825500de113c3d84005802600141e880150736005c0cd800300661894035800d07b2006c34d802b008a081c4c3802c805700141e88015002e066c00180330c4a002c2b4806b07360f6434e86fb178607bc2d181a90a7a1a6c0f8835d04762ce428b855708c21b62009c005001a006c009802b011a1fa40cf402b800a0f4400a80170336000c0198001138a) (q (ReplayFast.packedGroup 1 0x13dc0014007898e000a002c6310007006c001801716ae066a001c00b000e0014004835300060004006800f00e22502007c63b0dc610ac11c8d1a801b) (ReplayFast.packedGroup 0 0x28001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22849 : (runProg 6 (evenMask 217) (s22849,get4 s22849 0) p22849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s22849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5383 u38 38) u42 42),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z6538,Z906,Z906⟩,(R u100 Z1749 100),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z166 u36 36),(R Z6008 u116 116),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u93 Z1076 93),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2183 u110 110),Z3528⟩,⟨⟨(R Z350 u103 103),Z6168,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1316,(R (R Z7451 u16 16) u80 80),Z1316,Z1316⟩,(R u113 Z2506 113),Z3880⟩,⟨⟨(R u91 Z541 91),(R (R Z6348 u16 16) u80 80),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u93 Z1488 93),(R u39 Z2804 39),(R Z4808 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5494 u48 48),Z35,Z35⟩,⟨(R Z957 u27 27),(R Z6580 u116 116),(R Z957 u27 27),(R Z957 u27 27)⟩,(R u100 Z1855 100),Z3263⟩,⟨⟨Z188,Z6046,Z188,Z188⟩,⟨Z1139,(R (R Z7072 u16 16) u80 80),Z1139,Z1139⟩,Z2232,Z3617⟩,⟨⟨(R Z378 u16 16),(R Z6212 u116 116),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1354,(R Z7502 u88 88),Z1354,Z1354⟩,(R u49 Z2529 49),(R (R Z4171 u14 14) u48 48)⟩,⟨⟨Z574,Z6412,Z574,Z574⟩,(R u62 (R u29 Z1509 29) 62),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z4947 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5633 u42 42) u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z6640,Z992,Z992⟩,Z1969,Z3328⟩,⟨⟨Z284,Z6084,Z284,Z284⟩,⟨Z1191,(R (R Z7303 u16 16) u80 80),Z1191,Z1191⟩,(R u124 (R u100 Z2282 100) 124),Z3691⟩,⟨⟨(R u65 Z441 65),(R Z6270 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z7654 u88 88) u116 116),Z1413,Z1413⟩,(R u49 Z2589 49),(R Z4351 u48 48)⟩,⟨⟨(R Z614 u80 80),Z6448,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u93 Z1582 93),(R Z2997 u126 126),(R (R Z5110 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5960,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z6696,Z1008,Z1008⟩,(R u120 Z2070 120),Z3460⟩,⟨⟨Z300,Z6128,Z300,Z300⟩,⟨Z1213,(R (R Z7412 u16 16) u80 80),Z1213,Z1213⟩,(R u109 Z2409 109),Z3800⟩,⟨⟨Z501,(R (R Z6314 u16 16) u80 80),Z501,Z501⟩,Z1451,(R u49 Z2682 49),(R Z4673 u48 48)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6488 u88 88),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,(R (R Z1653 u80 80) u88 88),(R u124 Z3079 124),(R (R Z5280 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5398 u42 42) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R Z6548 u116 116),Z923,Z923⟩,Z1763,(R u62 (R u46 Z3170 46) 62)⟩,⟨⟨Z175,Z6016,Z175,Z175⟩,⟨Z1095,(R Z6806 u88 88),Z1095,Z1095⟩,(R Z2188 u110 110),Z3545⟩,⟨⟨Z354,Z6184,Z354,Z354⟩,⟨Z1328,(R (R Z7472 u16 16) u80 80),Z1328,Z1328⟩,(R u113 Z2511 113),Z3886⟩,⟨⟨(R u91 Z548 91),Z6362,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u93 Z1492 93),(R u120 Z2818 120),(R Z4833 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5520,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z962 u27 27),Z6588,(R Z962 u27 27),(R Z962 u27 27)⟩,(R (R u100 Z1865 100) u116 116),(R u124 Z3296 124)⟩,⟨⟨(R u65 Z233 65),(R Z6056 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),Z7120,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2238,Z3632⟩,⟨⟨Z386,Z6224,Z386,Z386⟩,⟨Z1359,(R Z7516 u116 116),Z1359,Z1359⟩,(R u113 Z2554 113),(R Z4236 u48 48)⟩,⟨⟨Z581,Z6422,Z581,Z581⟩,(R u93 Z1531 93),(R u113 Z2933 113),(R Z4986 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5720 u38 38) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z996,(R Z6654 u116 116),Z996,Z996⟩,(R Z1975 u110 110),Z3339⟩,⟨⟨Z288,Z6092,Z288,Z288⟩,⟨(R Z1196 u88 88),Z7353,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u124 Z2287 124),Z3724⟩,⟨⟨Z462,Z6280,Z462,Z462⟩,⟨Z1430,Z7690,Z1430,Z1430⟩,(R u113 Z2613 113),(R Z4404 u48 48)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 (R u91 Z1592 91) 93),(R u124 Z3028 124),(R (R (R Z5160 u14 14) u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5972 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R (R Z6716 u16 16) u80 80),Z1018,Z1018⟩,(R u120 Z2076 120),Z3465⟩,⟨⟨(R u39 Z310 39),Z6136,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1224 u56 56),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R u109 Z2421 109),Z3823⟩,⟨⟨Z506,(R (R Z6322 u16 16) u80 80),Z506,Z506⟩,(R u124 Z1455 124),Z2734,(R Z4708 u48 48)⟩,⟨⟨(R Z773 u80 80),Z6498,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1657 u80 80) u88 88),(R u124 Z3085 124),(R Z5318 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5422 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z6556,Z928,Z928⟩,(R u100 Z1801 100),(R Z3233 u61 61)⟩,⟨⟨(R u100 Z180 100),Z6024,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1108,(R (R Z6886 u16 16) u80 80),Z1108,Z1108⟩,Z2199,Z3564⟩,⟨⟨Z360,Z6194,Z360,Z360⟩,⟨Z1335,(R (R Z7484 u16 16) u80 80),Z1335,Z1335⟩,(R u113 Z2521 113),(R Z4031 u48 48)⟩,⟨⟨(R u91 Z557 91),(R Z6378 u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u93 Z1497 93),(R u120 Z2868 120),(R (R Z4871 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5554 u38 38) u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z970 91),(R Z6606 u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R u100 Z1870 100) u116 116),(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z259,Z6064,Z259,Z259⟩,⟨Z1154,(R (R Z7198 u16 16) u80 80),Z1154,Z1154⟩,Z2242,Z3641⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z6246 u88 88),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1395 91),(R (R Z7572 u88 88) u116 116),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u113 Z2558 113),Z4260⟩,⟨⟨Z593,Z6430,Z593,Z593⟩,(R u29 Z1555 29),(R u62 Z2953 62),(R (R Z5037 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1000,(R Z6664 u116 116),Z1000,Z1000⟩,(R u39 Z1987 39),Z3357⟩,⟨⟨Z292,Z6108,Z292,Z292⟩,⟨Z1200,(R (R Z7400 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2320 109),Z3763⟩,⟨⟨Z489,(R (R Z6298 u16 16) u80 80),Z489,Z489⟩,(R u91 Z1442 91),(R u113 Z2617 113),(R Z4534 u48 48)⟩,⟨⟨Z714,(R Z6468 u88 88),Z714,Z714⟩,Z1606,(R u124 (R u91 Z3032 91) 124),(R Z5203 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5984 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z6764 u16 16) u80 80),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R u109 Z2121 109),Z3491⟩,⟨⟨Z331,(R Z6146 u116 116),Z331,Z331⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R (R Z2483 u80 80) u110 110),Z3854⟩,⟨⟨Z510,(R (R Z6330 u16 16) u80 80),Z510,Z510⟩,(R u29 Z1468 29),Z2770,Z4768⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6512 u116 116),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z3094 124),(R Z5331 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5459 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z6564,Z932,Z932⟩,(R u100 Z1848 100),Z3258⟩,⟨⟨Z184,Z6034,Z184,Z184⟩,⟨Z1117,(R (R Z6944 u16 16) u80 80),Z1117,Z1117⟩,Z2223,Z3613⟩,⟨⟨Z369,Z6202,Z369,Z369⟩,⟨Z1348,Z7492,Z1348,Z1348⟩,(R u49 Z2525 49),(R Z4126 u14 14)⟩,⟨⟨Z567,(R Z6402 u88 88),Z567,Z567⟩,(R u29 Z1502 29),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z4916 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5599 u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,(R Z6630 u116 116),Z985,Z985⟩,Z1957,Z3320⟩,⟨⟨Z276,Z6074,Z276,Z276⟩,⟨Z1173,(R (R Z7296 u16 16) u80 80),Z1173,Z1173⟩,(R u124 Z2274 124),Z3649⟩,⟨⟨(R u1 Z408 1),Z6256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1409 91),(R (R Z7637 u88 88) u116 116),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u49 Z2578 49),(R Z4295 u48 48)⟩,⟨⟨Z605,Z6438,Z605,Z605⟩,(R u29 Z1568 29),(R u124 Z2976 124),(R (R Z5081 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5846 u42 42) u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1004,Z6676,Z1004,Z1004⟩,Z2030,Z3397⟩,⟨⟨Z296,Z6118,Z296,Z296⟩,⟨Z1206,(R (R Z7407 u16 16) u80 80),Z1206,Z1206⟩,(R u109 Z2324 109),Z3794⟩,⟨⟨Z497,(R (R Z6306 u16 16) u80 80),Z497,Z497⟩,(R u124 (R u91 Z1446 91) 124),(R (R Z2651 u36 36) u56 56),(R (R Z4603 u38 38) u48 48)⟩,⟨⟨(R Z722 u110 110),(R Z6476 u88 88),(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z1629 u16 16),Z3037,(R Z5230 u48 48)⟩⟩,⟨⟨⟨Z158,Z5992,Z158,Z158⟩,⟨Z1042,(R (R Z6782 u16 16) u80 80),Z1042,Z1042⟩,Z2176,Z3500⟩,⟨⟨Z343,Z6154,Z343,Z343⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u49 Z2490 49),Z3873⟩,⟨⟨Z519,(R (R Z6338 u16 16) u80 80),Z519,Z519⟩,(R u93 Z1484 93),Z2779,(R Z4794 u48 48)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6524,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1712,(R u124 Z3101 124),(R Z5345 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5385 u38 38) u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z6540,Z907,Z907⟩,(R u100 Z1750 100),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z167 u36 36),Z6010,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u93 Z1077 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2184 u110 110),Z3536⟩,⟨⟨(R Z351 u103 103),Z6172,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,(R (R Z7459 u16 16) u80 80),Z1321,Z1321⟩,(R u113 Z2507 113),Z3881⟩,⟨⟨Z543,Z6350,Z543,Z543⟩,(R u93 Z1489 93),(R u39 Z2807 39),Z4813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5502 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z958 u27 27),Z6582,(R Z958 u27 27),(R Z958 u27 27)⟩,(R u100 Z1857 100),Z3264⟩,⟨⟨(R u1 Z195 1),Z6050,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R (R Z7074 u16 16) u80 80),Z1140,Z1140⟩,Z2233,Z3618⟩,⟨⟨(R Z379 u16 16),Z6216,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1355,(R Z7503 u88 88),Z1355,Z1355⟩,(R u49 Z2530 49),(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z575,Z6414,Z575,Z575⟩,(R u93 Z1527 93),(R u49 Z2895 49),Z4951⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5638 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z6644,Z993,Z993⟩,(R Z1971 u110 110),Z3333⟩,⟨⟨Z285,Z6086,Z285,Z285⟩,⟨Z1192,(R (R Z7305 u16 16) u80 80),Z1192,Z1192⟩,(R u100 Z2283 100),Z3716⟩,⟨⟨(R u65 Z447 65),(R Z6272 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z7661 u88 88) u116 116),Z1424,Z1424⟩,(R u49 Z2590 49),(R Z4352 u48 48)⟩,⟨⟨Z615,(R Z6452 u88 88),Z615,Z615⟩,(R u93 Z1583 93),Z2999,(R (R Z5122 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5962,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z6700,Z1009,Z1009⟩,(R u120 Z2072 120),Z3462⟩,⟨⟨(R u39 Z307 39),Z6130,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1215,(R (R (R Z7417 u16 16) u80 80) u116 116),Z1215,Z1215⟩,(R u109 Z2411 109),Z3811⟩,⟨⟨Z502,(R (R Z6316 u16 16) u80 80),Z502,Z502⟩,(R u124 Z1452 124),(R u113 Z2708 113),(R Z4675 u48 48)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z6492 u88 88),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,(R Z1654 u88 88),(R u124 Z3081 124),(R (R Z5293 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5403 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z6550,Z924,Z924⟩,Z1765,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u100 Z176 100),Z6018,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1101,(R (R Z6823 u88 88) u116 116),Z1101,Z1101⟩,Z2189,Z3546⟩,⟨⟨Z356,(R Z6186 u88 88),Z356,Z356⟩,⟨Z1329,(R (R Z7473 u16 16) u80 80),Z1329,Z1329⟩,(R u113 Z2512 113),(R Z3980 u14 14)⟩,⟨⟨(R u91 Z550 91),Z6366,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u93 Z1493 93),(R u120 Z2820 120),Z4837⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5535 u42 42),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z6592,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R u100 Z1867 100) u116 116),(R u124 Z3297 124)⟩,⟨⟨Z244,Z6058,Z244,Z244⟩,⟨(R Z1145 u88 88),(R (R Z7173 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2239,Z3633⟩,⟨⟨Z392,Z6238,Z392,Z392⟩,⟨(R u91 Z1388 91),(R Z7533 u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u113 Z2555 113),Z4254⟩,⟨⟨Z585,Z6424,Z585,Z585⟩,(R u93 Z1532 93),(R u113 Z2934 113),(R Z5007 u48 48)⟩⟩,⟨⟨⟨Z87,(R (R Z5733 u42 42) u48 48),Z87,Z87⟩,⟨Z997,(R Z6656 u116 116),Z997,Z997⟩,(R Z1976 u110 110),Z3351⟩,⟨⟨Z289,Z6094,Z289,Z289⟩,⟨(R Z1197 u88 88),Z7370,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u124 (R u100 Z2288 100) 124),Z3726⟩,⟨⟨Z473,Z6284,Z473,Z473⟩,⟨(R (R Z1437 u27 27) u60 60),Z7705,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,(R u113 Z2614 113),(R Z4450 u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1593 93),(R u124 (R u91 Z3029 91) 124),(R (R (R Z5173 u14 14) u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5974,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z6733 u16 16) u80 80),Z1023,Z1023⟩,(R u109 Z2110 109),Z3467⟩,⟨⟨(R u39 Z320 39),Z6138,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1226 u56 56),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R u109 Z2424 109),Z3830⟩,⟨⟨Z507,(R (R Z6324 u16 16) u80 80),Z507,Z507⟩,(R u124 Z1457 124),(R (R Z2757 u38 38) u56 56),Z4735⟩,⟨⟨(R Z774 u80 80),Z6500,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1658 u80 80) u88 88),(R u124 Z3088 124),(R Z5320 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5426 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,Z6558,Z929,Z929⟩,(R Z1817 u103 103),(R (R Z3234 u47 47) u61 61)⟩,⟨⟨Z181,Z6028,Z181,Z181⟩,⟨Z1111,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1111,Z1111⟩,Z2209,Z3585⟩,⟨⟨Z363,Z6196,Z363,Z363⟩,⟨Z1341,(R (R Z7486 u16 16) u80 80),Z1341,Z1341⟩,Z2522,(R Z4032 u48 48)⟩,⟨⟨(R u91 Z558 91),Z6382,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u93 Z1498 93),(R u120 Z2869 120),(R (R Z4884 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5567 u42 42) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z971 91),(R Z6608 u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u109 Z1905 109),(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R Z268 u14 14),Z6066,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1155,(R (R Z7200 u16 16) u80 80),Z1155,Z1155⟩,(R (R (R Z2266 u36 36) u42 42) u60 60),Z3642⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z6248 u88 88),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1406 91),(R Z7582 u116 116),(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2575,(R Z4280 u38 38)⟩,⟨⟨Z594,Z6432,Z594,Z594⟩,(R u29 Z1556 29),(R u62 Z2964 62),(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5802 u38 38) u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R Z6666 u116 116),Z1001,Z1001⟩,(R u39 Z1996 39),Z3359⟩,⟨⟨Z293,(R (R Z6110 u16 16) u80 80),Z293,Z293⟩,⟨Z1202,(R (R Z7402 u16 16) u80 80),Z1202,Z1202⟩,(R u109 Z2321 109),Z3767⟩,⟨⟨Z491,(R (R Z6300 u16 16) u80 80),Z491,Z491⟩,(R u124 (R u91 Z1443 91) 124),(R Z2626 u116 116),(R Z4535 u48 48)⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z6470 u88 88) u116 116),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z1624,(R u124 Z3033 124),Z5209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z6771,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u109 Z2122 109),Z3495⟩,⟨⟨Z332,(R Z6148 u116 116),Z332,Z332⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2484 u80 80) u110 110),Z3861⟩,⟨⟨Z511,(R (R Z6332 u16 16) u80 80),Z511,Z511⟩,(R u29 Z1469 29),(R u120 Z2772 120),Z4771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3097 124),(R Z5333 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5476 u38 38) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,Z6568,Z933,Z933⟩,(R u100 Z1849 100),Z3259⟩,⟨⟨(R u100 Z185 100),Z6036,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1119,(R (R Z7068 u16 16) u80 80),Z1119,Z1119⟩,Z2224,Z3614⟩,⟨⟨Z372,Z6206,Z372,Z372⟩,⟨Z1349,(R Z7495 u116 116),Z1349,Z1349⟩,(R u49 Z2526 49),(R Z4128 u14 14)⟩,⟨⟨Z568,(R Z6404 u88 88),Z568,Z568⟩,(R u62 (R u29 Z1504 29) 62),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z4932 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5603 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z6632 u116 116),Z989,Z989⟩,Z1962,Z3324⟩,⟨⟨Z277,(R Z6078 u116 116),Z277,Z277⟩,⟨Z1174,(R (R Z7298 u16 16) u80 80),Z1174,Z1174⟩,(R u124 (R u100 Z2276 100) 124),Z3651⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z6258,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u91 Z1410 91),(R Z7638 u88 88),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u49 Z2579 49),(R Z4296 u48 48)⟩,⟨⟨Z611,Z6440,Z611,Z611⟩,(R u29 Z1569 29),(R u124 Z2986 124),(R (R Z5083 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5856 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,Z6680,Z1005,Z1005⟩,(R (R (R (R Z2056 u36 36) u38 38) u48 48) u56 56),Z3403⟩,⟨⟨Z297,Z6120,Z297,Z297⟩,⟨Z1207,(R (R Z7409 u16 16) u80 80),Z1207,Z1207⟩,(R u109 Z2325 109),Z3795⟩,⟨⟨Z498,(R (R Z6308 u16 16) u80 80),Z498,Z498⟩,(R u91 Z1447 91),(R (R Z2652 u36 36) u60 60),(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z724,(R Z6478 u88 88),Z724,Z724⟩,(R Z1630 u16 16),(R u91 Z3041 91),(R Z5242 u48 48)⟩⟩,⟨⟨⟨Z162,Z5994,Z162,Z162⟩,⟨(R u29 Z1044 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2177,Z3505⟩,⟨⟨Z347,Z6156,Z347,Z347⟩,⟨(R u93 Z1299 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2495 49),Z3874⟩,⟨⟨(R Z536 u27 27),(R (R Z6340 u16 16) u80 80),(R Z536 u27 27),(R Z536 u27 27)⟩,(R u93 Z1485 93),(R Z2785 u126 126),Z4798⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),(R u124 (R Z3102 u116 116) 124),(R Z5347 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5389 u38 38),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z920,Z6544,Z920,Z920⟩,(R u100 Z1751 100),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z173,Z6012,Z173,Z173⟩,⟨(R u93 Z1082 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2185 u110 110),Z3540⟩,⟨⟨(R Z352 u103 103),Z6178,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,(R (R Z7466 u16 16) u80 80),Z1323,Z1323⟩,(R u113 Z2508 113),Z3884⟩,⟨⟨(R u91 Z544 91),(R Z6354 u88 88),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u93 Z1490 93),(R u120 Z2815 120),(R Z4821 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,Z6584,Z959,Z959⟩,(R u100 Z1859 100),(R u62 Z3268 62)⟩,⟨⟨(R u65 Z221 65),Z6052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R Z7080 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2235,Z3619⟩,⟨⟨Z380,Z6218,Z380,Z380⟩,⟨Z1356,(R (R Z7506 u88 88) u116 116),Z1356,Z1356⟩,(R u49 Z2532 49),Z4194⟩,⟨⟨Z579,Z6416,Z579,Z579⟩,(R u93 Z1528 93),(R u113 Z2921 113),(R Z4961 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5646 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,Z6648,Z994,Z994⟩,(R Z1972 u110 110),Z3335⟩,⟨⟨Z286,Z6088,Z286,Z286⟩,⟨Z1193,(R Z7332 u88 88),Z1193,Z1193⟩,(R u124 Z2284 124),Z3719⟩,⟨⟨Z455,Z6276,Z455,Z455⟩,⟨Z1425,(R (R Z7674 u88 88) u116 116),Z1425,Z1425⟩,(R u49 Z2591 49),(R Z4388 u38 38)⟩,⟨⟨(R Z616 u80 80),(R Z6454 u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 (R u91 Z1590 91) 93),Z3016,(R (R Z5141 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5964,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1010,Z6708,Z1010,Z1010⟩,(R u120 (R u100 Z2073 100) 120),Z3463⟩,⟨⟨Z308,Z6132,Z308,Z308⟩,⟨Z1218,(R (R Z7421 u16 16) u80 80),Z1218,Z1218⟩,(R u109 Z2412 109),Z3813⟩,⟨⟨Z503,(R (R Z6318 u16 16) u80 80),Z503,Z503⟩,Z1453,(R u113 Z2720 113),(R Z4706 u48 48)⟩,⟨⟨(R Z771 u80 80),Z6494,(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1655 u80 80),(R u124 Z3082 124),(R Z5298 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5411 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z6552,Z926,Z926⟩,(R Z1789 u36 36),Z3211⟩,⟨⟨(R u100 Z177 100),Z6020,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1102,Z6831,Z1102,Z1102⟩,Z2197,Z3547⟩,⟨⟨Z357,(R Z6188 u88 88),Z357,Z357⟩,⟨Z1330,(R (R (R Z7477 u16 16) u80 80) u116 116),Z1330,Z1330⟩,(R u113 Z2515 113),Z3990⟩,⟨⟨(R u91 Z554 91),Z6368,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u93 Z1495 93),(R u120 Z2822 120),(R Z4852 u42 42)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5537 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,Z6596,Z968,Z968⟩,(R (R u100 Z1868 100) u116 116),(R u120 Z3298 120)⟩,⟨⟨Z247,Z6060,Z247,Z247⟩,⟨(R Z1147 u88 88),(R (R Z7191 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2240,Z3635⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6242,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1391 91),(R Z7553 u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u113 Z2556 113),Z4256⟩,⟨⟨(R Z586 u16 16),(R Z6426 u116 116),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u93 Z1534 93),Z2942,(R (R Z5024 u38 38) u48 48)⟩⟩,⟨⟨⟨Z88,(R Z5738 u48 48),Z88,Z88⟩,⟨Z998,(R Z6658 u116 116),Z998,Z998⟩,(R u39 Z1983 39),Z3352⟩,⟨⟨Z290,Z6102,Z290,Z290⟩,⟨(R Z1198 u88 88),(R (R Z7398 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2318 109),Z3729⟩,⟨⟨Z486,Z6288,Z486,Z486⟩,⟨(R u91 Z1440 91),(R Z7706 u116 116),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u113 Z2615 113),(R Z4451 u48 48)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6462 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1594 93),(R u124 Z3030 124),(R (R Z5178 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z6737,Z1029,Z1029⟩,(R u109 Z2115 109),Z3488⟩,⟨⟨Z328,Z6142,Z328,Z328⟩,⟨(R u29 Z1260 29),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2433 u103 103),Z3843⟩,⟨⟨Z508,(R (R (R Z6326 u16 16) u80 80) u116 116),Z508,Z508⟩,(R u124 Z1458 124),(R u120 Z2763 120),(R Z4752 u14 14)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6502,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z3090 124),(R Z5322 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5438 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z6560,Z930,Z930⟩,(R u100 Z1845 100),(R (R Z3235 u47 47) u61 61)⟩,⟨⟨(R u100 Z182 100),Z6030,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1114,(R (R Z6935 u16 16) u80 80),Z1114,Z1114⟩,(R (R Z2210 u41 41) u47 47),Z3589⟩,⟨⟨Z365,Z6198,Z365,Z365⟩,⟨Z1344,(R Z7489 u88 88),Z1344,Z1344⟩,(R u49 Z2523 49),(R Z4103 u48 48)⟩,⟨⟨Z560,Z6386,Z560,Z560⟩,(R u93 Z1499 93),(R u120 Z2874 120),(R Z4889 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5572 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z6614,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u109 Z1906 109),(R u124 Z3309 124)⟩,⟨⟨(R Z270 u38 38),Z6068,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1158,Z7265,Z1158,Z1158⟩,(R u100 Z2270 100),Z3644⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6252,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1407 91),(R Z7635 u88 88),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u49 Z2576 49),(R Z4293 u48 48)⟩,⟨⟨Z595,Z6434,Z595,Z595⟩,(R u29 Z1557 29),(R (R Z2970 u42 42) u60 60),(R Z5050 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5810 u38 38) u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R Z6668 u116 116),Z1002,Z1002⟩,(R (R u39 (R Z1999 u37 37) 39) u47 47),Z3375⟩,⟨⟨Z294,(R (R Z6112 u16 16) u80 80),Z294,Z294⟩,⟨Z1203,(R (R Z7403 u16 16) u80 80),Z1203,Z1203⟩,(R u109 Z2322 109),Z3773⟩,⟨⟨Z492,(R (R (R Z6302 u16 16) u80 80) u88 88),Z492,Z492⟩,(R u91 Z1444 91),(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z4536 u48 48)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6472 u88 88) u116 116),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R Z1627 u16 16),(R u124 (R u91 Z3034 91) 124),(R Z5217 u48 48)⟩⟩,⟨⟨⟨Z141,Z5988,Z141,Z141⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z6780 u16 16) u80 80),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R u109 Z2128 109),Z3496⟩,⟨⟨Z334,Z6150,Z334,Z334⟩,⟨(R u93 Z1287 93),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2485 u80 80) u110 110),Z3866⟩,⟨⟨Z512,(R (R Z6334 u16 16) u80 80),Z512,Z512⟩,(R u29 Z1477 29),(R u120 Z2773 120),Z4785⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6518,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 (R Z3099 u116 116) 124),(R Z5335 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5480 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z6570,Z934,Z934⟩,(R u100 Z1851 100),Z3260⟩,⟨⟨(R u100 Z186 100),Z6038,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1128,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1128,Z1128⟩,Z2229,Z3615⟩,⟨⟨(R Z374 u16 16),Z6208,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1350,Z7497,Z1350,Z1350⟩,(R u49 Z2527 49),(R Z4130 u14 14)⟩,⟨⟨Z569,Z6408,Z569,Z569⟩,(R u29 Z1505 29),(R u120 (R Z2890 u88 88) 120),Z4938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5607,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,Z6636,Z990,Z990⟩,Z1963,Z3325⟩,⟨⟨Z281,(R Z6080 u116 116),Z281,Z281⟩,⟨Z1186,(R (R Z7300 u16 16) u80 80),Z1186,Z1186⟩,(R u124 Z2278 124),Z3680⟩,⟨⟨(R u65 Z434 65),Z6260,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1411 91),(R Z7639 u88 88),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u49 Z2586 49),(R Z4336 u38 38)⟩,⟨⟨(R Z612 u80 80),Z6442,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 (R u91 Z1580 91) 93),(R u124 Z2987 124),(R (R Z5093 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5954,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1006,Z6692,Z1006,Z1006⟩,(R u120 (R u100 Z2068 100) 120),Z3422⟩,⟨⟨Z298,(R Z6122 u88 88),Z298,Z298⟩,⟨Z1209,(R (R Z7410 u16 16) u80 80),Z1209,Z1209⟩,(R u109 Z2326 109),Z3797⟩,⟨⟨Z499,(R (R Z6310 u16 16) u80 80),Z499,Z499⟩,(R u124 (R u91 Z1448 91) 124),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z4655 u42 42) u48 48)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z6480 u88 88),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,(R Z1631 u16 16),Z3042,Z5246⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5996,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u29 Z1050 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2178,Z3506⟩,⟨⟨(R Z348 u103 103),Z6162,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,(R (R (R Z7438 u16 16) u80 80) u116 116),Z1307,Z1307⟩,(R u49 Z2496 49),Z3875⟩,⟨⟨(R Z538 u27 27),(R (R Z6342 u16 16) u80 80),(R Z538 u27 27),(R Z538 u27 27)⟩,(R u93 Z1486 93),Z2787,Z4800⟩,⟨⟨Z883,Z6534,Z883,Z883⟩,(R (R Z1735 u36 36) u38 38),(R u124 (R Z3103 u116 116) 124),(R Z5366 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5397 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z6546 u116 116),Z922,Z922⟩,(R u100 Z1753 100),(R u62 Z3169 62)⟩,⟨⟨(R u100 Z174 100),Z6014,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u93 Z1083 93),(R Z6794 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2187 u110 110),Z3542⟩,⟨⟨Z353,Z6182,Z353,Z353⟩,⟨Z1327,(R (R Z7467 u16 16) u80 80),Z1327,Z1327⟩,(R u113 Z2509 113),Z3885⟩,⟨⟨(R u91 Z546 91),Z6358,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u93 Z1491 93),(R u120 Z2817 120),Z4827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5516 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u27 27),Z6586,(R Z960 u27 27),(R Z960 u27 27)⟩,(R u100 Z1862 100),(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u65 Z232 65),(R Z6054 u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R (R Z7081 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2237,Z3620⟩,⟨⟨Z383,Z6220,Z383,Z383⟩,⟨Z1357,(R Z7508 u88 88),Z1357,Z1357⟩,(R u113 Z2553 113),(R Z4235 u48 48)⟩,⟨⟨Z580,Z6418,Z580,Z580⟩,(R u93 Z1529 93),(R u113 Z2927 113),(R Z4974 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5718 u38 38) u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,Z6652,Z995,Z995⟩,(R Z1974 u110 110),Z3337⟩,⟨⟨Z287,Z6090,Z287,Z287⟩,⟨(R Z1195 u88 88),Z7345,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u124 (R u100 Z2285 100) 124),Z3721⟩,⟨⟨Z459,Z6278,Z459,Z459⟩,⟨Z1427,Z7688,Z1427,Z1427⟩,(R u113 Z2612 113),(R Z4403 u48 48)⟩,⟨⟨(R Z617 u80 80),(R Z6456 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 (R u91 Z1591 91) 93),(R u124 Z3026 124),(R (R Z5143 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5970 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,Z6712,Z1017,Z1017⟩,(R u120 (R u100 Z2075 100) 120),Z3464⟩,⟨⟨(R u39 Z309 39),Z6134,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1223 u56 56),(R (R Z7422 u16 16) u80 80),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u109 Z2420 109),Z3816⟩,⟨⟨Z504,(R (R Z6320 u16 16) u80 80),Z504,Z504⟩,(R u124 Z1454 124),Z2731,(R Z4707 u48 48)⟩,⟨⟨(R Z772 u80 80),Z6496,(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1656 u80 80) u88 88),(R u124 Z3084 124),(R Z5306 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,Z6554,Z927,Z927⟩,(R u100 Z1799 100),Z3216⟩,⟨⟨Z179,Z6022,Z179,Z179⟩,⟨Z1107,Z6856,Z1107,Z1107⟩,Z2198,Z3550⟩,⟨⟨Z359,Z6192,Z359,Z359⟩,⟨Z1333,(R (R Z7481 u16 16) u80 80),Z1333,Z1333⟩,(R u113 Z2516 113),(R Z4016 u38 38)⟩,⟨⟨(R u91 Z555 91),Z6374,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u93 Z1496 93),(R Z2839 u103 103),(R Z4854 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5552 u38 38) u42 42),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z6600,Z969,Z969⟩,(R (R u100 Z1869 100) u116 116),(R u120 Z3299 120)⟩,⟨⟨Z250,Z6062,Z250,Z250⟩,⟨Z1148,(R (R Z7195 u16 16) u80 80),Z1148,Z1148⟩,Z2241,Z3639⟩,⟨⟨(R Z402 u88 88),Z6244,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1394 91),(R Z7567 u88 88),(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u113 Z2557 113),Z4258⟩,⟨⟨(R Z591 u16 16),(R Z6428 u116 116),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1553,Z2946,(R Z5036 u42 42)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5746 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R Z6660 u116 116),Z999,Z999⟩,(R u39 Z1984 39),Z3353⟩,⟨⟨Z291,Z6106,Z291,Z291⟩,⟨(R Z1199 u88 88),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2319 109),Z3756⟩,⟨⟨Z488,(R (R Z6294 u16 16) u80 80),Z488,Z488⟩,⟨(R u91 Z1441 91),Z7739,(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u113 Z2616 113),(R Z4452 u48 48)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6466 u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1595 93),(R u124 Z3031 124),(R (R Z5186 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),(R (R Z6749 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2116 109),Z3489⟩,⟨⟨Z329,Z6144,Z329,Z329⟩,⟨(R u29 Z1261 29),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2478,Z3848⟩,⟨⟨Z509,(R (R (R Z6328 u16 16) u80 80) u116 116),Z509,Z509⟩,(R u124 Z1459 124),(R u120 Z2764 120),(R (R Z4763 u14 14) u48 48)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6508,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z3091 124),Z5327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5457 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z6562,Z931,Z931⟩,(R u100 Z1846 100),(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u100 Z183 100),Z6032,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1116,(R (R Z6938 u16 16) u80 80),Z1116,Z1116⟩,(R (R Z2211 u41 41) u47 47),Z3591⟩,⟨⟨Z366,Z6200,Z366,Z366⟩,⟨Z1347,Z7490,Z1347,Z1347⟩,(R u49 Z2524 49),(R Z4104 u48 48)⟩,⟨⟨Z565,Z6390,Z565,Z565⟩,(R u29 Z1501 29),(R u120 Z2880 120),(R Z4897 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5580 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z6626,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1956,Z3319⟩,⟨⟨Z275,Z6070,Z275,Z275⟩,⟨Z1172,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1172,Z1172⟩,(R u124 Z2271 124),Z3647⟩,⟨⟨Z406,Z6254,Z406,Z406⟩,⟨(R u91 Z1408 91),(R Z7636 u88 88),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u49 Z2577 49),(R Z4294 u48 48)⟩,⟨⟨Z599,Z6436,Z599,Z599⟩,(R u29 Z1567 29),(R u124 Z2975 124),(R (R Z5068 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5838 u42 42) u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R Z6672 u116 116),Z1003,Z1003⟩,(R (R u39 (R Z2003 u37 37) 39) u47 47),Z3395⟩,⟨⟨Z295,Z6114,Z295,Z295⟩,⟨Z1204,(R (R (R Z7405 u16 16) u80 80) u116 116),Z1204,Z1204⟩,(R u109 Z2323 109),Z3793⟩,⟨⟨Z496,(R (R (R Z6304 u16 16) u80 80) u88 88),Z496,Z496⟩,(R u91 Z1445 91),(R (R Z2650 u56 56) u60 60),(R (R Z4601 u38 38) u48 48)⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6474 u88 88),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1628,(R u124 (R u91 Z3035 91) 124),Z5222⟩⟩,⟨⟨⟨Z147,Z5990,Z147,Z147⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z2171,Z3498⟩,⟨⟨Z340,Z6152,Z340,Z340⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R (R Z2487 u80 80) u110 110),Z3868⟩,⟨⟨Z516,(R (R Z6336 u16 16) u80 80),Z516,Z516⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u120 Z2776 120),Z4793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6520,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 (R Z3100 u116 116) 124),Z5339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5489 u42 42) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z6578 u116 116),Z936,Z936⟩,(R u100 Z1853 100),Z3261⟩,⟨⟨(R u100 Z187 100),(R (R Z6042 u16 16) u80 80),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1138,(R (R Z7071 u16 16) u80 80),Z1138,Z1138⟩,Z2230,Z3616⟩,⟨⟨(R Z377 u16 16),(R Z6210 u116 116),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,(R Z7501 u88 88),Z1353,Z1353⟩,(R u49 Z2528 49),(R (R Z4156 u14 14) u38 38)⟩,⟨⟨Z573,Z6410,Z573,Z573⟩,(R u62 (R u29 Z1507 29) 62),(R u120 (R (R Z2891 u88 88) u116 116) 120),Z4946⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5620 u38 38) u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z6638,Z991,Z991⟩,Z1966,Z3326⟩,⟨⟨Z282,Z6082,Z282,Z282⟩,⟨Z1187,(R (R (R Z7301 u16 16) u80 80) u116 116),Z1187,Z1187⟩,(R u124 Z2280 124),Z3684⟩,⟨⟨(R u65 Z440 65),Z6268,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1412 91),(R Z7642 u88 88),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u49 Z2588 49),(R Z4350 u48 48)⟩,⟨⟨(R Z613 u80 80),Z6444,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u93 Z1581 93),(R u124 Z2988 124),(R (R Z5097 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5956,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1007,Z6694,Z1007,Z1007⟩,(R u100 Z2069 100),Z3434⟩,⟨⟨Z299,(R Z6124 u88 88),Z299,Z299⟩,⟨Z1212,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1212,Z1212⟩,(R (R u109 Z2328 109) u110 110),Z3799⟩,⟨⟨Z500,(R (R Z6312 u16 16) u80 80),Z500,Z500⟩,(R u124 (R u91 Z1449 91) 124),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z4656 u42 42) u48 48)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6484 u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R Z1632 u16 16),(R u91 Z3044 91),(R Z5263 u48 48)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6006 u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u93 Z1070 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2182,Z3512⟩,⟨⟨(R Z349 u103 103),Z6164,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1309,(R (R Z7442 u16 16) u80 80),Z1309,Z1309⟩,(R u49 Z2505 49),Z3879⟩,⟨⟨Z539,(R (R Z6344 u16 16) u80 80),Z539,Z539⟩,(R u93 Z1487 93),(R u39 Z2801 39),(R Z4804 u38 38)⟩,⟨⟨Z894,Z6536,Z894,Z894⟩,(R (R Z1736 u36 36) u42 42),(R u124 (R Z3104 u116 116) 124),(R Z5368 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22849 ok22849)
