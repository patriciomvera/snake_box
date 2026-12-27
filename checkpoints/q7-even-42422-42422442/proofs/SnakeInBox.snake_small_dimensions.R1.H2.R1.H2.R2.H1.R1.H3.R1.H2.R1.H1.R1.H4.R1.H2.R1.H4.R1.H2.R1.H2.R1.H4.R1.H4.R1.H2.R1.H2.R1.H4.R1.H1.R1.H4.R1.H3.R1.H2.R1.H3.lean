import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s35530 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522875) (lf 1062950677196406806) (lf 286725)) (node (lf 12148170899) (lf 109964250038344) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 9150666019036560490540) (lf 1728659) (lf 1728659)) (node (lf 139104127590573) (lf 747682760227078164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997189164187654) (lf 3285391) (lf 1153051258119880742) (lf 1215997189164187654)) (node (lf 1116994424628740264) (lf 7379454321087469649950) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 761939) (lf 8265006135112823734324) (lf 761939) (lf 761939)) (node (lf 16980549875) (lf 138005085356148) (lf 16980549875) (lf 16980549875))) (node (node (lf 1843359) (lf 1134993975838007326) (lf 9003083083436616695896) (lf 1843359)) (node (lf 175926223028284) (lf 7896125284738862252062) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 7527172407557188288576) (lf 843843) (lf 843843)) (node (lf 136905641238713) (lf 140754334695542) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154485291) (lf 963869282075574307) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 9298167911833444024360) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 8855446079352376918102) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 972858889278226444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3211591) (lf 9002758795676143108132) (lf 1089541)) (node (lf 103916265447573) (lf 1135019264605519939) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254355) (lf 7379517380278345973806) (lf 65426915254355) (lf 65426915254355)) (node (lf 16175194347) (lf 1062934734277804054) (lf 16175194347) (lf 16175194347))) (node (node (lf 3556941829) (lf 3424633) (lf 1071975470918910040) (lf 3556941829)) (node (lf 2056381) (lf 8855211861385427648542) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9298077846437966217268) (lf 1728667) (lf 1728667)) (node (lf 66528440377431) (lf 1130537660042870852) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274378863047984037892) (lf 1008898686447255592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2105537) (lf 9298239963929923944478) (lf 2105537) (lf 2105537)) (node (lf 1925283) (lf 9298122889031309770816) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 101166075904008) (lf 2072701) (lf 2072701))) (node (node (lf 11068532865973856059404) (lf 918834384642531382) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 783720901618548780) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803301) (lf 9298276037806919712880) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 1062968266563715084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 140748494864420) (lf 1006706695)) (node (lf 65424633159703) (lf 117656200593443) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 7896107279136445759534) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 1130537657895387172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488007) (lf 3441023) (lf 1044942872669454404) (lf 100615985488007)) (node (lf 4094074925) (lf 7379508364282998194206) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 7379562420672666271798) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 138003205521488) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 56628540203047) (lf 963864889196724268) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 9297969753449839362088) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 9298077857433082495048) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902398014) (lf 12348686344) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745452199) (lf 918839888039215168) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 9297978762848117375020) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 108862053597192) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309861) (lf 118753162035214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899282953) (lf 3514795) (lf 1098979475289178150) (lf 4899282953)) (node (lf 135801968320663) (lf 1135039058432458864) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 963865986225324078) (lf 6510288969) (lf 6510288969)) (node (lf 16309182643) (lf 1130538757541249062) (lf 16309182643) (lf 16309182643))) (node (node (lf 153937533632520) (lf 900806791724818462) (lf 1153049061244076102) (lf 153937533632520)) (node (lf 4362592287) (lf 819742002056183838) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 8855355989767643299894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 140754334449752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 57727112241161) (lf 878307492130979886) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1135017065716875336) (lf 7449927751) (lf 7449927751)) (node (lf 1157563658807279808) (lf 118753162035208) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12953428137) (lf 918844288233209928) (lf 12953428137) (lf 12953428137)) (node (lf 14899822790) (lf 900814491930394668) (lf 14899822790) (lf 14899822790)) (node (lf 62129722466349) (lf 17181925384) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 1062950677062189076) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 972859988790345750) (lf 1106053)) (node (lf 8929043885775664726162) (lf 963882483530252364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443449541) (lf 1116987274044571692) (lf 16443449541) (lf 16443449541)) (node (lf 8855504637150434525356) (lf 137998642053140) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422724115) (lf 3457393) (lf 891820490707484740) (lf 3422724115)) (node (lf 499763) (lf 8855193846986918133790) (lf 499763) (lf 499763)) (node (lf 12765696389844770111562) (lf 864790092957876276) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16980582645) (lf 17181925560) (lf 16980582645) (lf 16980582645))) (node (node (lf 303139) (lf 86869874860062) (lf 1153051262549065832) (lf 303139)) (node (lf 21475369022) (lf 9298077834343338311710) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 9150485886046581620800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956054201) (lf 17179967496) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11611234443) (lf 1008913530995081268) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 1080956278002286632) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 9150666042126304673878) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293449) (lf 90165322481676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 1062950678135930916) (lf 4630585349)) (node (lf 134702591025301) (lf 112163273293900) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 8855256906177794457646) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040911023) (lf 1107970730551590934) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 3187075) (lf 140753059119208) (lf 1237015)) (node (lf 1466539) (lf 6641611579735509680158) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 9150548929844295155764) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 140754334285892) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125906229469349) (lf 1134999476013858856) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 1134993975972691998) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 9298167925027583557696) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 1098968476816801800) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130303739125925) (lf 1008906378532118582) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839325892) (lf 7896017206044386557996) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803241) (lf 16844423176) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490077) (lf 140753326931980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3277145) (lf 1153040262869221412) (lf 1543626759)) (node (lf 11437512780695877238806) (lf 1080987063388209187) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571222) (lf 9298059828740921819182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194345) (lf 101166211096614) (lf 16175194345) (lf 16175194345))) (node (node (lf 963857191810515078) (lf 136350381572163) (lf 8781623064364780814404) (lf 963857191810515078)) (node (lf 8389107757) (lf 8855247890182446678046) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 8855301946572114755638) (lf 6510338079) (lf 6510338079)) (node (lf 1117028513516142806) (lf 129752774836304) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 88859811120685952352403462) (lf 1008913530458210348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369609413) (lf 8264961092519480180776) (lf 15369609413) (lf 15369609413)) (node (lf 15906676933) (lf 9150548940839411433544) (lf 15906676933) (lf 15906676933)) (node (lf 141304224751841) (lf 130854232637448) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 16040583343) (lf 963875879145463872) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947140) (lf 7896071249239915102252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 138003205521416) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 1071975465952673806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033271307) (lf 3260771) (lf 972868784883367974) (lf 5033271307)) (node (lf 9076626847213796245654) (lf 131954482593904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1008901982499110958) (lf 15101272279) (lf 15101272279)) (node (lf 66528306159669) (lf 138001998348358) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 156134677839884) (lf 918821190502998046) (lf 1071975465952673872) (lf 156134677839884)) (node (lf 8523341879) (lf 8265006123018195828766) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 8855401025763917086774) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554793) (lf 140754334580840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1333122667058085896) (lf 963865988708352046) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8486466154191170060422) (lf 900812292907139112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 9298122895628379537484) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 1044953867785797640) (lf 3187075) (lf 3187075))) (node (node (lf 16174817453) (lf 1008916274136809507) (lf 16174817453) (lf 16174817453)) (node (lf 130856783528134) (lf 9150503889449974857772) (lf 130856783528134) (lf 130856783528134)) (node (lf 110016382146554406048989228) (lf 10402529292) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277107) (lf 8560262109091584475156) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1153049058022850582) (lf 1138823)) (node (lf 64324987297813) (lf 1008918479804039244) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443285653) (lf 7527082325669036064814) (lf 16443285653) (lf 16443285653)) (node (lf 1957999) (lf 1130533258775068692) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3277173) (lf 140750777417798) (lf 12013723795)) (node (lf 516139) (lf 6420241643651337650206) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 8855337974269622157364) (lf 2056413) (lf 2056413)) (node (lf 16712114357) (lf 107760394567748) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351843) (lf 810740302842593320) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 9150548917749667250206) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 8265060184905422045248) (lf 1876163) (lf 1876163)) (node (lf 9187586568371679461560) (lf 127550328258568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8633859947400709554314) (lf 1135006073083625524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 6641611587432091074604) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 1117010363788755030) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326221) (lf 127555697704972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 891802891542118436) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 1008923977362178134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 7527136368864564609070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946257) (lf 101166076878884) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691241495) (lf 3416479) (lf 140753461772398) (lf 3691241495)) (node (lf 2056363) (lf 7527055295275178770462) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9150593965840568942644) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260727) (lf 972886381565771846) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6641602578041397330052) (lf 864785690750451747) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9150359772062875484200) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1080969472141819968) (lf 7047258149) (lf 7047258149)) (node (lf 141304224522429) (lf 972868784883023880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1062952877763674276) (lf 1135007172595253302) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12175328511995280900106) (lf 9297969755648862617644) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8855486620552901755048) (lf 90170355646472) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440927) (lf 101166075904014) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 9076861023945032040484) (lf 4764917767)) (node (lf 135802102669491) (lf 1117015860944044099) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 8855355985369596788782) (lf 1777753) (lf 1777753)) (node (lf 17248952557) (lf 972868789379727398) (lf 17248952557) (lf 17248952557))) (node (node (lf 7896026205551422750854) (lf 783715955963707422) (lf 1153051260133146692) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 7084369466302363254814) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 7896107283534492270646) (lf 15101321431) (lf 15101321431)) (node (lf 1117028512710705334) (lf 138005219033168) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6715398561535624495238) (lf 1116987273641484332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7896071247040891846696) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9150593976835685220424) (lf 15369543845) (lf 15369543845)) (node (lf 141304224555201) (lf 972885277557686280) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1433773) (lf 1080969471201927232) (lf 1433773) (lf 1433773)) (node (lf 130306960629957) (lf 9298023798844391161900) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 138004547862536) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457321) (lf 828744804740546580) (lf 3457321) (lf 3457321)))) (node (node (node (lf 3020005381) (lf 3211625) (lf 8560262118987189125158) (lf 3020005381)) (node (lf 101717107974313) (lf 136347898544195) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930391) (lf 1116988373556199470) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306044981) (lf 138003206307928) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1302559) (lf 1008895937332641822) (lf 140753326932048) (lf 1302559)) (node (lf 12953575607) (lf 864777998329970718) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 8855446061760190873654) (lf 15101305049) (lf 15101305049)) (node (lf 141303956299961) (lf 1108015261108060268) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15637749927) (lf 95668451393582) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 9150503887250951602216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9298167931624653324364) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 1062977062656868360) (lf 3293443) (lf 3293443))) (node (node (lf 1974465) (lf 1080973874818842696) (lf 1974465) (lf 1974465)) (node (lf 62128917192777) (lf 8855401020266358947884) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 138005084798988) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424565) (lf 1153051256911921172) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 828753601907441700) (lf 1335435)) (node (lf 101716973740197) (lf 1117004868713644108) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070428668052) (lf 9150395804158429397038) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 69826572574767) (lf 138001058545686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 172051) (lf 3277175) (lf 130854232637520) (lf 172051)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7896125296833490157620) (lf 2056415) (lf 2056415)) (node (lf 16443547829) (lf 1130531062973005892) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 900812295390167080) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 9150593953745941037086) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 918839885556187200) (lf 1892547) (lf 1892547)) (node (lf 1007723) (lf 101165136265224) (lf 1007723) (lf 1007723))) (node (node (lf 59926403915789) (lf 98964502765620) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754491495030974873608) (lf 7895990184446622285868) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 108807751456828358694338600) (lf 1080987064327864416) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326223) (lf 118753162035212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 1062939679261327396) (lf 13221666949)) (node (lf 9002857885867424645268) (lf 1117010363385823299) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 9150449847353957941294) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792662171752) (lf 1044925283906158628) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 30238650327059) (lf 3539325) (lf 7969885260326791331908) (lf 30238650327059)) (node (lf 4362575925) (lf 9150368773764572102686) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 9298239976024551850036) (lf 15101305037) (lf 15101305037)) (node (lf 113038991888536552793096246) (lf 1130533262130511942) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8264925063722461151272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 7896125307828606435400) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513899808129212) (lf 1098969576328445960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 61026049810447) (lf 900825489529700416) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925323) (lf 7527091331768779194412) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 12349300744) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1044926379994693646) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 1153056755543883812) (lf 13356032135)) (node (lf 101717107859607) (lf 123156242088032) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 8265105211006091182126) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896979) (lf 1062940781927301158) (lf 7986896979) (lf 7986896979))) (node (node (lf 5972860937) (lf 819744752982736926) (lf 8560262136579375169606) (lf 5972860937)) (node (lf 1135012671898681516) (lf 8264961087021922041886) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14967038111) (lf 9298059833138968330294) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393817) (lf 1130531064315183192) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8486322024707295297670) (lf 94566456254508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9298023796645367906344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 9298239987019668127816) (lf 7986815079) (lf 7986815079)) (node (lf 141303419248833) (lf 972886377069330440) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 16174669993) (lf 105564056043584) (lf 16174669993) (lf 16174669993)) (node (lf 1062970472097464516) (lf 8265042159511796252716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 138005084798984) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440941) (lf 738671708118220820) (lf 3440941) (lf 3440941)))) (node (node (node (lf 25840603750411) (lf 3457387) (lf 8707908129171172032550) (lf 25840603750411)) (node (lf 136902151184565) (lf 6346436652957855711262) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885001) (lf 819754096684089396) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250566708) (lf 138004548485228) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12819095703) (lf 1080950779504255006) (lf 1153049062452035672) (lf 12819095703)) (node (lf 12819292319) (lf 8855337962174994251806) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 9150666024534118629430) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 1099009161364930670) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 128105521160357) (lf 864790095440904244) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 9298122875837170237480) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1080976069211586636) (lf 16577781959) (lf 16577781959)) (node (lf 3416479) (lf 1108015258624950280) (lf 3416479) (lf 3416479))) (node (node (lf 3557187603) (lf 1135017068199903304) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 8855446056262632734764) (lf 1728595) (lf 1728595)) (node (lf 139104396091597) (lf 138004279394318) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391803) (lf 8707610882799672016918) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 140749837615126) (lf 90119)) (node (lf 16308936883) (lf 963882476215304227) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9298239971626505338924) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 101165472841748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997190170861578) (lf 3342703) (lf 1153052357631524902) (lf 1215997190170861578)) (node (lf 1116998273120780456) (lf 7527028273677414498334) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761931) (lf 8855301945472603127860) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 135252279517302) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1843393) (lf 1135014319085289502) (lf 9076870059731589120088) (lf 1843393)) (node (lf 175926223028284) (lf 8265060166213724373022) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 7896107289032050409536) (lf 942187) (lf 942187)) (node (lf 136905641107641) (lf 5368807432) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7181033515) (lf 963869287243235380) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 1008898683964227624) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 9150593984532266614870) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 972859988789870604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3227975) (lf 1153012775078117412) (lf 872488965)) (node (lf 134702859493557) (lf 1135019269370642508) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 7527091332868290822190) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194343) (lf 1130533258909286422) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 3449251) (lf 140751985377368) (lf 12147925139)) (node (lf 1564851) (lf 9150359766565317345310) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 918833288486420532) (lf 2056395) (lf 2056395)) (node (lf 66528440377399) (lf 1130538759554515012) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88255274414891845003001860) (lf 1008913530189774888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 1080950780444147742) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 963875881829974080) (lf 1990851) (lf 1990851)) (node (lf 68727329366109) (lf 90165322481672) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11068532865973856010252) (lf 963870386754863158) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906181) (lf 7084360466799689891884) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 1117024657439916144) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391773) (lf 1071975465952673804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 8560262117887677497380) (lf 1543577607)) (node (lf 11437260579116744491030) (lf 117658683949142) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116066455) (lf 8265042160611307880494) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419363565) (lf 1130538757407031332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532423) (lf 3473791) (lf 140750642348100) (lf 118208171532423)) (node (lf 499765) (lf 7527082316872943042590) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 7527136373262611120182) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 127553751547984) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88858040197222780681601030) (lf 1008900880973791267) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 810740300359565352) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 918844283602698312) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544365527102) (lf 118759604551688) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 16040452267) (lf 918839882200670272) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 819749698637578284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 138001997414408) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 17180524558) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 140749837746214) (lf 9740205152082650513412)) (node (lf 7010591510958326464662) (lf 1135039055815114819) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 8855446057362144362542) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 140748629696550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 900806791725080606) (lf 9076861042636729712710) (lf 1302683)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 9150503894947532996662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264484952) (lf 1062977065811017832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727112224777) (lf 900827139535339566) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 8855337967672552390696) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 8265105227498765598796) (lf 7449927719) (lf 7449927719)) (node (lf 1157561459784024256) (lf 127550328799240) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1417385) (lf 963880277192015907) (lf 1417385) (lf 1417385)) (node (lf 15973564614) (lf 7896125292435443646508) (lf 15973564614) (lf 15973564614)) (node (lf 68726792429645) (lf 16845832204) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408175) (lf 1071957876316946452) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 140747555340310) (lf 1204357)) (node (lf 1482805) (lf 1008918473160097827) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 1135001672554086444) (lf 14564237461) (lf 14564237461)) (node (lf 9298240007368015970476) (lf 972862741596012564) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5570224147) (lf 3482023) (lf 1044942878038360132) (lf 5570224147)) (node (lf 499755) (lf 9150341752166807830558) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 7527172400960118521908) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 891820488761327684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 319523) (lf 107212987940894) (lf 9076870070726705397868) (lf 319523)) (node (lf 21475369020) (lf 918821193858514974) (lf 21475369020) (lf 21475369020)) (node (lf 1892581) (lf 9298059838636526469184) (lf 1892581) (lf 1892581)) (node (lf 136904835801273) (lf 90162369511432) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15772000427) (lf 1080962877555081268) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 9298275998224501112872) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 9298239994716249522262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326217) (lf 140748494503948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 140749837729828) (lf 1409392645)) (node (lf 103915996881045) (lf 1008923970718318627) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 9150404811357684154414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 140754333909014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080563219) (lf 3219847) (lf 1071986466035187820) (lf 2080563219)) (node (lf 1466523) (lf 6715398556030482104350) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 9298122882434240004148) (lf 6510321741) (lf 6510321741)) (node (lf 66528440279127) (lf 108862053679174) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 99517413499013) (lf 92369916510248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 6420241649148895789096) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1008911878103760960) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 140748494503944) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684992677) (lf 1008913531129298998) (lf 12684992677) (lf 12684992677)) (node (lf 127557845983430) (lf 8264952087519248678956) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835670185) (lf 16844439560) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522845) (lf 101165002031118) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8707908128071660404772) (lf 2617368583)) (node (lf 11437512784544503480342) (lf 1080987066810892384) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076770979996205891734) (lf 900815591442022446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952559) (lf 138001058676774) (lf 17248952559) (lf 17248952559))) (node (node (lf 963870386419851410) (lf 756694358199435294) (lf 1153040265016705092) (lf 963870386419851410)) (node (lf 1024061) (lf 9150395795362336374814) (lf 1024061) (lf 1024061)) (node (lf 8523604055) (lf 9150449851752004452406) (lf 8523604055) (lf 8523604055)) (node (lf 1117028513516142774) (lf 138004547862608) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 100617059377319) (lf 1080958476085461027) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758931077) (lf 9150404808059149271080) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 9298122893429356281928) (lf 15906676901) (lf 15906676901)) (node (lf 141304224751809) (lf 17181376520) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 131403384971431) (lf 1008911880586788928) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 8265006130714777223212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 127553751547912) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 140751984590862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 111062084173963) (lf 3309923) (lf 1044926379995037734) (lf 111062084173963)) (node (lf 9076653869361651826838) (lf 1135043456478969976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 9298239972726016966702) (lf 14564384969) (lf 14564384969)) (node (lf 68727329415221) (lf 16845832272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 156136825323532) (lf 918841536971112478) (lf 140751984590928) (lf 156136825323532)) (node (lf 4228243487) (lf 8855301933377975222302) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 9150548930943806783542) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554777) (lf 1071986464089030764) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1333122667058069512) (lf 1008901984982138926) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1646665) (lf 7896125290236420390952) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 963882478899740748) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 1062968266563715080) (lf 3195139) (lf 3195139))) (node (node (lf 1974445) (lf 1008916280780783688) (lf 1974445) (lf 1974445)) (node (lf 53331750395977) (lf 9298077842039919706156) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824868412175078228012) (lf 16844980236) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3326259) (lf 8707836061681529323540) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9003074039953478221846) (lf 1204359)) (node (lf 11363464594523139899412) (lf 1080976071694614604) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1098999269854691524) (lf 7896017207143898185774) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69826572574827) (lf 140747421474836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 3309941) (lf 118759604551760) (lf 14161207443)) (node (lf 1007679) (lf 6641602572536254922782) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 9150485879449511854132) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 138001863278660) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 819747502097350696) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 9298122870339612098590) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 8855355995265201438784) (lf 1876131) (lf 1876131)) (node (lf 9445854496202495295672) (lf 17179983880) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1417261) (lf 1135006070465912884) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 6715398563727063498796) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 1135024762298269782) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162383) (lf 17181376524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 1153030367264423972) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 1080981569252753494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 7896071250339426730030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856913489) (lf 138001058660388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838725143) (lf 3441021) (lf 140753864425588) (lf 5838725143)) (node (lf 2056347) (lf 7895990176750040891422) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 9298167918430513791028) (lf 761933) (lf 761933)) (node (lf 69826975162455) (lf 1130522267014070342) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412526040113757855906) (lf 864785697394393132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 774711503340535848) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 9298276011418640646208) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131228) (lf 1044926379994693640) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1433647) (lf 1135007169977540662) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 810742499382820908) (lf 1679563) (lf 1679563)) (node (lf 9150634525732254580904) (lf 137999715434504) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473695) (lf 90165322481678) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 1153051257985663012) (lf 4765048839)) (node (lf 105015777091751) (lf 1117015865977405536) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 9150503890549486485550) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952553) (lf 1130522264866586662) (lf 17248952553) (lf 17248952553))) (node (node (lf 1543675913) (lf 878297595452440606) (lf 972886377069412422) (lf 1543675913)) (node (lf 12685058221) (lf 7379517371482252951582) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 8265042165009354391606) (lf 1843423) (lf 1843423)) (node (lf 1112522164304265398) (lf 17181139024) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8486322024707362447522) (lf 1135001675037114412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504451858498) (lf 8265006128515753967656) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 9298167929425630068808) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303956250849) (lf 1044942872669356040) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 16174669997) (lf 1116998268757762112) (lf 16174669997) (lf 16174669997)) (node (lf 1062970472097464516) (lf 864785694911365164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722712141) (lf 130852286480392) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260715) (lf 7969669061156398088212) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5167489029) (lf 3260777) (lf 8707836071577133973542) (lf 5167489029)) (node (lf 136901614297269) (lf 138549404876924) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 1135002772065714222) (lf 136903762043081) (lf 136903762043081)) (node (lf 13724936103172250681444) (lf 127555698122856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1288063580368977934) (lf 1008893184392585246) (lf 140753998102608) (lf 1288063580368977934)) (node (lf 12953575599) (lf 7527172388865490616350) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 9150593966940080570422) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456473) (lf 1130538762238869612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160359) (lf 95665967882286) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 918826691416653864) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1008918475173527628) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 1071984262045827080) (lf 3318163) (lf 3318163))) (node (node (lf 1080969475363537064) (lf 1117002666804314147) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1513262256791060552) (lf 9150548925446248644652) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104127639725) (lf 17181925388) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 738672807629848598) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 747687703466000420) (lf 1335443)) (node (lf 101716973740181) (lf 1117004865827602499) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269451923604) (lf 9297969756748374245422) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 69826438324271) (lf 882790749182656534) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3556941843) (lf 3309943) (lf 17181376592) (lf 3556941843)) (node (lf 1548467) (lf 7527046288075924013086) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 8265060178308352278580) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 1062957274601717828) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29140078370853) (lf 918826693899681832) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581241) (lf 9298167906335885885470) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 8265105220901695832128) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 972859988789870600) (lf 2072827) (lf 2072827))) (node (node (lf 11068316684945203691532) (lf 864791194952532022) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527527676485877768) (lf 8264925065921484406828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 9298276029010826690656) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375385) (lf 127550328799244) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3293523) (lf 1071946878650286116) (lf 13221798021)) (node (lf 1499191) (lf 1117010368419266646) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 9298023799943902789678) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662171728) (lf 1130531060825522212) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47832447049751) (lf 3359103) (lf 8560181070686570725444) (lf 47832447049751)) (node (lf 4362575917) (lf 9297942726354516951070) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1080962875072053300) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 140750777180230) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368103) (lf 918828887084392492) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 7084360464600666636328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 8265060189303468556360) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 140748628738056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 61026049777679) (lf 900825483422752832) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 7896026213243641315372) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 16845832200) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 118759604551694) (lf 3195173) (lf 3195173)))) (node (node (node (lf 108862792450183) (lf 3440993) (lf 972878685722574886) (lf 108862792450183)) (node (lf 135802102669479) (lf 123153758814275) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 8855401021365870575662) (lf 5973401673) (lf 5973401673)) (node (lf 7986896947) (lf 1130533259983028262) (lf 7986896947) (lf 7986896947))) (node (node (lf 153933104447496) (lf 864780749256523806) (lf 8707836089169320017990) (lf 153933104447496)) (node (lf 1564735) (lf 8855256897381701435422) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 900819989488533558) (lf 1826975) (lf 1826975)) (node (lf 66528440295513) (lf 1062968269717995608) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1384489) (lf 810743601377476654) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 864783495888109608) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 1080973870188331080) (lf 7047274567) (lf 7047274567)) (node (lf 1157563659344281824) (lf 1044943972181000200) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1581231) (lf 105561572532288) (lf 1581231) (lf 1581231)) (node (lf 129757137707204) (lf 8855337969871575646252) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129722662957) (lf 135250333057032) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 25840603750407) (lf 3178861) (lf 9003056034351061729318) (lf 25840603750407)) (node (lf 136901614280873) (lf 6420223629252828135454) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 7379562419573154644020) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028083) (lf 130854233006190) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14966579351) (lf 1116979577060089886) (lf 8781713147352444665944) (lf 14966579351)) (node (lf 12819226783) (lf 9150485867354883948574) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 1080963974583681078) (lf 942181) (lf 942181)) (node (lf 141303956283609) (lf 1108016360619688046) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15637881001) (lf 918833290969448500) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745223) (lf 963862687690440744) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 9298276018015710412876) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 140753326931976) (lf 3449251) (lf 3449251))) (node (node (lf 7717969971) (lf 1135017065582231619) (lf 7717969971) (lf 7717969971)) (node (lf 12470512451469747699730) (lf 9150593961442522431532) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104396091565) (lf 129752774836238) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440955) (lf 8781397859094644441110) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 7969876227838769135638) (lf 155659)) (node (lf 16308953267) (lf 963882481382768716) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1080958477025542188) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 101165002874900) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1215997190170861574) (lf 3375473) (lf 1153055656166457382) (lf 1215997190170861574)) (node (lf 1116998273120764072) (lf 7895963155152276619294) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1007709) (lf 9150449850652492824628) (lf 1007709) (lf 1007709)) (node (lf 16443662517) (lf 138005219573878) (lf 16443662517) (lf 16443662517))) (node (node (lf 15033958558) (lf 86869874597918) (lf 1153052360986968152) (lf 15033958558)) (node (lf 175926223028284) (lf 8855355976573503766558) (lf 175926223028284) (lf 175926223028284)) (node (lf 876611) (lf 8265042170506912530496) (lf 876611) (lf 876611)) (node (lf 141303956185305) (lf 118753161478152) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 90068884478223274941366282) (lf 963869282075697204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9150666016837537234984) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 9298167937122211463254) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178761) (lf 1107967979624251404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 101166076264484) (lf 1409359877)) (node (lf 101716973625493) (lf 112161125810252) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7896026214343152943150) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 1071941933532561430) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 3473785) (lf 1062977067757174888) (lf 12147925125)) (node (lf 1564827) (lf 9297933719155262193694) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 8265105214304626065460) (lf 1663131) (lf 1663131)) (node (lf 69827109511271) (lf 140750642962500) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88255274414894044026257412) (lf 1080956280485314600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 9298275992726942973982) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 8855446067257749012544) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 972867685371379720) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11611234469) (lf 963877534855512118) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296258756) (lf 7379508371979579588652) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899561) (lf 1135039055949430896) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440925) (lf 140751984590860) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 8707836070477622345764) (lf 2617319431)) (node (lf 11437512784544503578662) (lf 117656200593475) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 8855337970971087274030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194349) (lf 140748495478820) (lf 16175194349) (lf 16175194349))) (node (node (lf 118209782210711) (lf 3506559) (lf 8560262135479863541828) (lf 118209782210711)) (node (lf 8389107765) (lf 7896017198347805163550) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 7896071254737473241142) (lf 6510338135) (lf 6510338135)) (node (lf 135805995245751) (lf 127551604064336) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811084653856798556166) (lf 1008900885470511148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 7084369471799921393704) (lf 15369576645) (lf 15369576645)) (node (lf 15638241445) (lf 8265105225299742343240) (lf 15638241445) (lf 15638241445)) (node (lf 115457101795695841518534718) (lf 127555697704968) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819226791) (lf 963875879145439267) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 7379562415175108132908) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 16844980232) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1044953867785797646) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 1153029267886997542) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 131952335110256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 9150593962542034059310) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 140754334040102) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1044953867785797712) (lf 1269907)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 918834387998048310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988130267224) (lf 1130533264412213352) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1333088032240467976) (lf 918829992434565166) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14430036103) (lf 9150485872852442087464) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 8855401037858544992332) (lf 7986798663) (lf 7986798663)) (node (lf 9482761497348356702400) (lf 129749620490248) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 16174653609) (lf 963880277192015939) (lf 16174653609) (lf 16174653609)) (node (lf 15973728458) (lf 8265060173910305767468) (lf 15973728458) (lf 15973728458)) (node (lf 68726792429613) (lf 107762541953036) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457327) (lf 140749837598740) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8560262110191096102934) (lf 1335429)) (node (lf 64324987412517) (lf 1008918477656555596) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449493) (lf 7084360467899201519662) (lf 16443449493) (lf 16443449493)) (node (lf 9298226494919463764140) (lf 1044920335634071572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 3178869) (lf 140750643200068) (lf 10134659219)) (node (lf 1007677) (lf 9297915704756752678942) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 7896107282434980642868) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 1130512371275055172) (lf 16712114405) (lf 16712114405))) (node (node (lf 352291) (lf 774711505823563816) (lf 9076897092324469669996) (lf 352291)) (node (lf 12953575609) (lf 8265105202209998159902) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 900825487046672448) (lf 1925349) (lf 1925349)) (node (lf 9445854497302812360920) (lf 91262015356936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11745452171) (lf 1080962874132160564) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 1116985075021316136) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642281) (lf 1080981566769725526) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178765) (lf 101166210138124) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3539273) (lf 882795692287361060) (lf 2483134469)) (node (lf 134702322458773) (lf 1008923975214694486) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 9297978763947629002798) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974385) (lf 747687708499165220) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 3375485) (lf 1108015263054217324) (lf 5838659603)) (node (lf 2056371) (lf 7084333437505344225310) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 963869284760207412) (lf 8389402717) (lf 8389402717)) (node (lf 66528440148023) (lf 108859906195526) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125906229502117) (lf 783720904101576748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7084324435803647606824) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 9150666030031676768320) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719037) (lf 101166210138120) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15906218149) (lf 1116992774085738550) (lf 15906218149) (lf 15906218149)) (node (lf 127557845983428) (lf 8855247897879028072492) (lf 127557845983428) (lf 127557845983428)) (node (lf 9150666052579048063176) (lf 85222083428360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359007) (lf 101165136265230) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 9003056033251550101540) (lf 4764852231)) (node (lf 93696104730988573316399126) (lf 1080987063388209219) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 7896125293534955274286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419347177) (lf 1130511269750145062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870385950048390) (lf 774708756708950046) (lf 1153049061109858372) (lf 963870385950048390)) (node (lf 12953559221) (lf 9297969747952281223198) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 9298023804341949300790) (lf 6376054815) (lf 6376054815)) (node (lf 1117028513516011702) (lf 138004682096720) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 127005875314855) (lf 1080958479508570156) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369543813) (lf 7379562412976084877352) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 963880279876485192) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686305) (lf 891820483057057800) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1071961176664260774) (lf 1008911876090257472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939107644646129676) (lf 8855301941074556616748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 138004279394312) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326247) (lf 1108015258624950286) (lf 3326247) (lf 3326247)))) (node (node (node (lf 3020005387) (lf 3342691) (lf 1071947978161913894) (lf 3020005387)) (node (lf 9076653868811560468630) (lf 1135043453861691459) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 1080959576537169966) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867109) (lf 118759605100632) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 156136825651220) (lf 963859941058854942) (lf 140753058463824) (lf 156136825651220)) (node (lf 8523341871) (lf 9150449838557864919070) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 9298122883533751631926) (lf 15101321433) (lf 15101321433)) (node (lf 136905775554745) (lf 1130534364192292972) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11342766245) (lf 1008913530592428078) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 8265060171711282511912) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 8855446073854818779212) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 1071975465952673800) (lf 3219847) (lf 3219847))) (node (node (lf 1581225) (lf 1080973872671359048) (lf 1581225) (lf 1581225)) (node (lf 62127843418185) (lf 918828890439909420) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 129752774836236) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375413) (lf 1153049057888632852) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 9076861016248450646038) (lf 1335431)) (node (lf 11363716799950764785684) (lf 1080976068271767619) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 990910679371776148) (lf 8264952088618760306734) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129856929839) (lf 140754333892628) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7748434236364146507923) (lf 3162487) (lf 127555697705040) (lf 7748434236364146507923)) (node (lf 417835) (lf 6715389548831227346974) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 9298059832039456702516) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 972885282054144068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1400995) (lf 864783498371137576) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 963857190132301854) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 9150503900445091135552) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 101165002031112) (lf 1024123) (lf 1024123))) (node (node (lf 24741897609229) (lf 98964502642723) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 7084333445201925619756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 9150666047623862812768) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211535) (lf 972885277557686284) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 972867685371740196) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 1080981565829988419) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 8265006131814288850990) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722695761) (lf 90170356006948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659591) (lf 3473789) (lf 140753998643318) (lf 5838659591)) (node (lf 9224227824150015983770) (lf 8264925058224903012382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1024093) (lf 1008905281033994292) (lf 1024093) (lf 1024093)) (node (lf 69826975162423) (lf 1130531063107223622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8412490009117514285188) (lf 864785690951942188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512800755778) (lf 7084333443002902364200) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693637) (lf 1116998269160849472) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131196) (lf 1062940778772611080) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 25841409253391) (lf 100066497904694) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 7084369473998944649260) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 91269867290632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490079) (lf 1044925280483049486) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1153052357497307172) (lf 11208417415)) (node (lf 105015777091735) (lf 1135030259721961539) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 9298077843139431333934) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986913395) (lf 1044926383417786406) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877333) (lf 810737553727979550) (lf 1044943972181082182) (lf 5972877333)) (node (lf 16980091061) (lf 7527091324072197799966) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 8855337975369133785142) (lf 15101321375) (lf 15101321375)) (node (lf 2039929) (lf 17181925456) (lf 2039929) (lf 2039929))) (node (node (lf 8486285992611741450374) (lf 1135001672419401772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 8855301938875533361192) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1008916276150272072) (lf 1892455) (lf 1892455)) (node (lf 141303956250817) (lf 140750642249736) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 12953444521) (lf 1135012670153392192) (lf 12953444521) (lf 12953444521)) (node (lf 120960038027460) (lf 7527172396562072010796) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129722712109) (lf 138004682096648) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375405) (lf 8707538824106122330132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5167751181) (lf 3309929) (lf 8781623047872106397734) (lf 5167751181)) (node (lf 136902151184567) (lf 138546921832515) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 7084369478396991160372) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250681396) (lf 138004280049768) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1288081174635470870) (lf 1008913529518686238) (lf 8707908156658962727000) (lf 1288081174635470870)) (node (lf 12953575583) (lf 7896107270340352737310) (lf 12953575583) (lf 12953575583)) (node (lf 17248821465) (lf 9298167919530025418806) (lf 17248821465) (lf 17248821465)) (node (lf 136905775456441) (lf 140753327317100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416524453) (lf 107214061682734) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852103) (lf 8265105207707556298792) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 9150666036628746534988) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 1099005860212703240) (lf 3326211) (lf 3326211))) (node (node (lf 1466419) (lf 1117002666804314179) (lf 1466419) (lf 1466419)) (node (lf 1513271052884082760) (lf 9298122878036193493036) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104396091621) (lf 137999849668622) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 8707601875600417259542) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 7969741127546529169444) (lf 1597587)) (node (lf 99517816152213) (lf 1117004870861127756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854576788) (lf 810743598894448686) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 69826438291503) (lf 972862741730230294) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 172037) (lf 3342711) (lf 1044953873154637912) (lf 172037)) (node (lf 1548459) (lf 7895981169550786134046) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8855355988668131672116) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 29139809902597) (lf 918841537642201128) (lf 29139809902597) (lf 29139809902597)) (node (lf 17248559289) (lf 1008893186406088734) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 8855401031261475225664) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 1062931982679457800) (lf 2056435) (lf 2056435))) (node (node (lf 11068532865973856059428) (lf 864791188510081078) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 9150368781461153497132) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 1117015861346893920) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408153) (lf 17180524556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 107763146588293) (lf 3342675) (lf 1098968476817162276) (lf 107763146588293)) (node (lf 30239992635415) (lf 1135024764781297750) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 864786794422992942) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662138960) (lf 1062939682415673380) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615985488019) (lf 3383707) (lf 1153030369411907652) (lf 100615985488019)) (node (lf 532541) (lf 783713205037154334) (lf 532541) (lf 532541)) (node (lf 1810637) (lf 1116991672091082804) (lf 1810637) (lf 1810637)) (node (lf 136905775538359) (lf 140754334302278) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30239724216359) (lf 918841537910636588) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512599404548) (lf 7379508369780556333096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 8855355999663247949896) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902529118) (lf 107764488110088) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11142328850567594852390) (lf 900827140743299136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 8264961094718503436332) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 107762541953032) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 130854232637454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537159) (lf 3473761) (lf 1044936279760633894) (lf 2751537159)) (node (lf 135802102669463) (lf 123158389571680) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 9150548926545760272430) (lf 8120901719) (lf 8120901719)) (node (lf 16577896691) (lf 1071947981182058534) (lf 16577896691) (lf 16577896691))) (node (node (lf 153937533648916) (lf 864777994370547742) (lf 8781623065464292442182) (lf 153937533648916)) (node (lf 4362592311) (lf 9150404802561591132190) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7896125297933001785398) (lf 1843297) (lf 1843297)) (node (lf 66528306077785) (lf 1071975468972752984) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 22542605918217) (lf 819750793317302307) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 7527172394363048755240) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 9298276015816687157320) (lf 7047274535) (lf 7047274535)) (node (lf 1157563659344281792) (lf 1062958370958917640) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 16174817455) (lf 107215269642304) (lf 16174817455) (lf 16174817455)) (node (lf 16040681671) (lf 9150485875051465343020) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930637) (lf 138005219033096) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506477) (lf 972878684514615316) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9961448981879698046982) (lf 3195245) (lf 1153049059096592422) (lf 9961448981879698046982)) (node (lf 864792845495992488) (lf 6641584558137745408030) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1117015867454570696) (lf 7527136372163099492404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114419) (lf 138004682702958) (lf 16712114419) (lf 16712114419))) (node (node (lf 999903581552459926) (lf 1116999920575774750) (lf 9076861052532334362712) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 9298059819944828796958) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 827459) (lf 1116992771602710582) (lf 827459) (lf 827459)) (node (lf 141303956283577) (lf 140754334629998) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1044936279962468516) (lf 918833285130903604) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 8855446054063609479208) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1117004866230616140) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 140753461166088) (lf 3482023) (lf 3482023))) (node (node (lf 92487031301390908245950482) (lf 109962102554696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761491) (lf 9298167914032467279916) (lf 1761491) (lf 1761491)) (node (lf 132507057627309) (lf 17181925390) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473723) (lf 101165136740374) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 16308920467) (lf 963882476215304259) (lf 16308920467) (lf 16308920467)) (node (lf 14161584277) (lf 9298276000423524368428) (lf 14161584277) (lf 14161584277)) (node (lf 9298240007368016167084) (lf 138001058529300) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 3408241) (lf 1153056755678101542) (lf 1543675923)) (node (lf 516157) (lf 8264898036627138740254) (lf 516157) (lf 516157)) (node (lf 778315) (lf 9298023803242437673012) (lf 778315) (lf 778315)) (node (lf 139104933028069) (lf 17181376667) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1335331) (lf 89620801896478) (lf 9076861061328427384936) (lf 1335331)) (node (lf 175926223028284) (lf 9150503881753393463326) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 8855337980866691924032) (lf 942147) (lf 942147)) (node (lf 141303956185273) (lf 127550328242184) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745468587) (lf 1008905279020490804) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 9298239969427482083368) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 1008923972731666518) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211529) (lf 101166075904012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 1044936279626416164) (lf 2483101701)) (node (lf 134702591025317) (lf 112158642372675) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 8264961095818015064110) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040943791) (lf 1098963531296833558) (lf 16040943791) (lf 16040943791))) (node (node (lf 98966046916740) (lf 3539321) (lf 1071984267011932264) (lf 98966046916740)) (node (lf 2056383) (lf 774706005782396958) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 8855401024664405458996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511255) (lf 140750642700356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517413531813) (lf 1116985077504344104) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1116979577463177246) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 9150593972437638709312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 1062939679260966920) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15906218155) (lf 1008906383028650038) (lf 15906218155) (lf 15906218155)) (node (lf 118760746303684) (lf 7527082324569524437036) (lf 118760746303684) (lf 118760746303684)) (node (lf 136905372803273) (lf 1135043453995942008) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473693) (lf 1108015258624950284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 8781623046772594769956) (lf 4764803079)) (node (lf 11437512784544503578646) (lf 117660831432790) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191327264458147414166) (lf 9150485876150976970798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363561) (lf 140754334023716) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 819742003734659206) (lf 3539327) (lf 8707836088069808390212) (lf 819742003734659206)) (node (lf 499757) (lf 8264952079822667284510) (lf 499757) (lf 499757)) (node (lf 8523620447) (lf 8265006136212335362102) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 138004279394384) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120682653817520134) (lf 1008900880973979692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495621) (lf 7379517376979811090472) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 8855401035659521736776) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751857) (lf 129754720993288) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 16040452263) (lf 963875884313002048) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 7527136367765052981292) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 118757658394632) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 1062968266563715086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3195235) (lf 1153030367398641702) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 131949851967555) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 9298167915131978907694) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867123) (lf 138001864130628) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269899) (lf 918823944785068062) (lf 1062968266563715152) (lf 1269899)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 8265105215404137693238) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300021) (lf 1130538761970434152) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1333122667058085924) (lf 918829986596020270) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15503777927) (lf 9298059825442386935848) (lf 15503777927) (lf 15503777927)) (node (lf 7986798631) (lf 9150548943038434689100) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 17180524552) (lf 3162371) (lf 3162371))) (node (node (lf 1581229) (lf 963880284506996808) (lf 1581229) (lf 1581229)) (node (lf 15973728454) (lf 8855355984270085161004) (lf 15973728454) (lf 15973728454)) (node (lf 68726792233005) (lf 138001863180300) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195187) (lf 972858889278717972) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8707836062781040951318) (lf 1597573)) (node (lf 64324987412501) (lf 1008918473160097859) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832672917) (lf 7379508373079091216430) (lf 14832672917) (lf 14832672917)) (node (lf 9298240007367613317292) (lf 1062934734143586324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 3228021) (lf 1044943977549987910) (lf 12013707411)) (node (lf 516147) (lf 756691607272882206) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 8265042163909842763828) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 107762542051396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 417827) (lf 783718705078321192) (lf 1153056760375722092) (lf 417827)) (node (lf 1581247) (lf 8855401012569777553438) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 7896125303430559924288) (lf 1990885) (lf 1990885)) (node (lf 9445854497302812229816) (lf 118753161494536) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15772016811) (lf 1116991671687995444) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 1134999473530830888) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 9298276023513268551766) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244301) (lf 140748628738060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 1153029267752779812) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 1008923970718318659) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 819750798149206062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946281) (lf 1130494776941264932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563207) (lf 3391869) (lf 140753327554668) (lf 2080563207)) (node (lf 1400987) (lf 7379481342685233922078) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 8855446060660679245876) (lf 794717) (lf 794717)) (node (lf 69826975260759) (lf 138001997496390) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229436549) (lf 810742501865848876) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 8264916056523206393896) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 9298239982621621616704) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653501) (lf 91264834125832) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 130304812884133) (lf 1116992771199623222) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 9150395803058917769260) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 85222217662472) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408159) (lf 747687700647411726) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 1153049058962374692) (lf 2617434119)) (node (lf 101717107957927) (lf 1080987068958376032) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8265060175009817395246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175177961) (lf 137999850012710) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870386419851398) (lf 774706001822973982) (lf 9076861041537218084932) (lf 963870386419851398)) (node (lf 12953559213) (lf 810734802801426462) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 864791192469504054) (lf 8523603999) (lf 8523603999)) (node (lf 9150697582724241866934) (lf 138005084799056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875364007) (lf 1116987276527599660) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 7527136365566029725736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8855446071655795523656) (lf 16443547813) (lf 16443547813)) (node (lf 141304224686273) (lf 107757508788232) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12953444525) (lf 1080969474624847936) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 9150449846254446313516) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 129752774836232) (lf 1941613) (lf 1941613)) (node (lf 3424553) (lf 140753326931982) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5167489035) (lf 3178857) (lf 140748629082150) (lf 5167489035)) (node (lf 106115288719541) (lf 136350381621368) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 9298276001523035996206) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867061) (lf 118759604838488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 156136825651212) (lf 963857187447791646) (lf 1108015258624950352) (lf 156136825651212)) (node (lf 8523341855) (lf 9298023791147809767454) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 963870384271835190) (lf 17248821471) (lf 17248821471)) (node (lf 141303956300009) (lf 1130537662727225452) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416524455) (lf 1135002771931029550) (lf 12416524455) (lf 12416524455)) (node (lf 48933166964805) (lf 8855355982071061905448) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9150593979034708475980) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 140751984590856) (lf 3227907) (lf 3227907))) (node (node (lf 1974441) (lf 1080973869248479299) (lf 1974441) (lf 1974441)) (node (lf 62128917192781) (lf 8265105209906579554348) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 138004547862540) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391797) (lf 9076861015148939018260) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1153051257046138902) (lf 1597575)) (node (lf 11363716799950764670996) (lf 1080976073842098252) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098999269854691476) (lf 8855247898978539700270) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69826572574823) (lf 101165472858134) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 3252619) (lf 129754720993360) (lf 1220629)) (node (lf 11585104751533025017898) (lf 7084324430306089467934) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 900818889976905780) (lf 1827019) (lf 1827019)) (node (lf 16980549813) (lf 1130522266879852612) (lf 16980549813) (lf 16980549813))) (node (node (lf 1466531) (lf 864783491928686632) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 8855446048566051340318) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 9298077853035035983936) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 972858889278226440) (lf 1040507) (lf 1040507))) (node (node (lf 59926403964941) (lf 98966986276916) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 7379481350381815316524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 9298240000213807661152) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244303) (lf 140750642249740) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 1044925280483409956) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 1117010366271782998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 8855301942174068244526) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510992464) (lf 137999715794980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838921751) (lf 3506557) (lf 891820483728162884) (lf 5838921751)) (node (lf 1548349) (lf 8855220868584682405918) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 9150666023434607001652) (lf 1843421) (lf 1843421)) (node (lf 69826975031351) (lf 1062958374113345606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526037914533249156) (lf 900827139401121836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 7379481348182792060968) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693605) (lf 1135012667670364224) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345000124) (lf 1071947978161569800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 61026049810471) (lf 100064014393398) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 7379517379178834346028) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 137999849668616) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522847) (lf 140748494503950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1153055656032239652) (lf 13355901063)) (node (lf 135802505339063) (lf 1135030264486920288) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 918829989951537198) (lf 6510288983) (lf 6510288983)) (node (lf 7852679219) (lf 1130531060959739942) (lf 7852679219) (lf 7852679219))) (node (node (lf 5972877321) (lf 810734798842003486) (lf 140750776565830) (lf 5972877321)) (node (lf 16980091053) (lf 7896026205547059920926) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 9150485880549023481910) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 1044953871208480856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322021408760414342) (lf 94568939765804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 9150449844055423057960) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 9150666034429723279432) (lf 7449944167) (lf 7449944167)) (node (lf 141303956119745) (lf 108857020432392) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1433769) (lf 1135012667535679552) (lf 1433769) (lf 1433769)) (node (lf 129757137707210) (lf 7896107278036934131756) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792478797) (lf 134150821412872) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391789) (lf 828752501322055700) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9887797121270128132100) (lf 3342697) (lf 1153040263003439142) (lf 9887797121270128132100)) (node (lf 136901614297257) (lf 138551552360572) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711950553) (lf 8264961099116549947444) (lf 16711950553) (lf 16711950553)) (node (lf 13724918087124272316468) (lf 129754721378412) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1288081174635470862) (lf 1080953531370700830) (lf 8781695132953935151192) (lf 1288081174635470862)) (node (lf 12819292335) (lf 8265042151815214858270) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1008906380545622070) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 136905775325369) (lf 140754334613612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637749925) (lf 819754099167117364) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 9150548923247225389096) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9298239989218691383372) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 140753058463752) (lf 3350935) (lf 3350935))) (node (node (lf 3691421747) (lf 1117002671837872200) (lf 3691421747) (lf 3691421747)) (node (lf 1513271053890756684) (lf 963864886713696300) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057823917) (lf 16845832206) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 1135019267223158860) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 7084369475098456277038) (lf 1761367) (lf 1761367)) (node (lf 13503521126143666995246) (lf 1044920335768289302) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 434197) (lf 3375481) (lf 1062968271664152664) (lf 434197)) (node (lf 1548443) (lf 8264916051025648255006) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9150503893848021368884) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 1071964473856475204) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 55528894341157) (lf 963862690173468712) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559289) (lf 9150666011339979096094) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 9150548936441364922432) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 140747554865160) (lf 2056427) (lf 2056427))) (node (node (lf 11068532857727317475340) (lf 900819985864613942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 9297942734051098345516) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1135030259856408672) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 1044953867785797644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1107975676206120996) (lf 1105927)) (node (lf 65424633258023) (lf 1135024762163740739) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 7527172397661583638574) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792527921232) (lf 1071946881670430756) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118208171532435) (lf 3408255) (lf 972885277557784644) (lf 118208171532435)) (node (lf 8389140541) (lf 7084360459103108497438) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 1135006070600597556) (lf 2072797) (lf 2072797)) (node (lf 136905775440087) (lf 118757658394704) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 30239724199943) (lf 963864884028997667) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758963909) (lf 8264952085320225423400) (lf 13758963909) (lf 13758963909)) (node (lf 15906709733) (lf 9150503904843137646664) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529086) (lf 108863999754248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11142328850567594852366) (lf 918839882200645667) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710733) (lf 8855256905078282829868) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 138001863180296) (lf 7449960491) (lf 7449960491)) (node (lf 3260709) (lf 17181376526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751537157) (lf 3490145) (lf 1062950678270148646) (lf 2751537157)) (node (lf 135801968418967) (lf 1117024657037197379) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769417) (lf 9298122879135705120814) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880275) (lf 1130537658029604902) (lf 16577880275) (lf 16577880275))) (node (node (lf 153937533648904) (lf 878307491057238046) (lf 1153040265150922822) (lf 153937533648904)) (node (lf 4362592303) (lf 9297978755151535980574) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 8265060179407863906358) (lf 53332690018385) (lf 53332690018385)) (node (lf 1693419988264583272) (lf 1130538760896692312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 57727112241189) (lf 864786796906020910) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 7896107275837910876200) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 1117002667207360584) (lf 7986864231) (lf 7986864231)) (node (lf 1157563659344150720) (lf 140750776483848) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1974447) (lf 918844280247222339) (lf 1974447) (lf 1974447)) (node (lf 130856783528134) (lf 9298059827641410191404) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930605) (lf 17181138952) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522861) (lf 1044936278552674324) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1215988393071165446) (lf 3244397) (lf 9076861025044543668262) (lf 1215988393071165446)) (node (lf 1116998273120780468) (lf 7084306415907579953182) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 7896071253637961613364) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 134152767889524) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1581215) (lf 1134996726899245086) (lf 1153051261475323992) (lf 1581215)) (node (lf 1581121) (lf 900806795349000222) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1135007170112225334) (lf 827427) (lf 827427)) (node (lf 136905641238745) (lf 140754334679156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1400875) (lf 918841538447507508) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 9150593959243499175976) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1135019264740130892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 140753998102536) (lf 3514795) (lf 3514795))) (node (node (lf 12282405043) (lf 109959619084355) (lf 12282405043) (lf 12282405043)) (node (lf 1990867) (lf 1008900882987483180) (lf 1990867) (lf 1990867)) (node (lf 139104127590605) (lf 698140415546802196) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506491) (lf 972878684648833046) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f421d8ff3207e010c92f878b0f12200c42a88830f96498480d810b0ace09040a352618ade0cb41d08369087640fc93090250e1605cc5b2526182261b54812817302aa16d40d9862d0c4a40ec2dd855f0c3d207e81b9031103e498481b526b821615a40a352698ae2467a930d25d24c240fc2b291d2a4cf102c931c33b20594986930901b24c6096c8125265a4ba474a931c571022605c40ab5261808e497492ad25500c54976014802524b9497e03180d3005249767ec840b2059496e01291d2a4a70c940858569028e0d6411d841f0d9d207e81a9025249a40d4929901b080e1bd412e922f0506036407f917b1fb1101e8188569021640d4023903f2496209440f885511521f2c3c2814700c608ec12080d900523fcc7ec902d011a45ec06680fb080e111292cc25d2499495e412923b028949563c58803104e4792929d0350ae24946812924fa33e493606b8ff2a4970c942b2842306b149263779040a48f071c8cc524589ea11f2921c409207948de91b847ca48303647ec523f881a3f6291ec31b050548ee42a87caa473125c1e9523789ea410228ec57322a210e628e862a886b10e421a84a6a46b48c42cc523386ae48c68e0886ea45f05ec812444d864614e419d4355864a0d52225c44b092a1132916c3fd089148ae32e854d0a4d48a6120804ea44f0dac1ce85990a5e40b27c4c02700463e22912c56508520d62135c8550f1109a613482a304d5488e2a087010b65013e085804ea4431f2490fc8970f2d487621e8368a4370024064404f8aba013c0a342398cba1bb4367423584720a6c11a52198e2e131c1778741242f448407a521589ae0d6c222516580b24592909c0cf190e0b245d140cf857e0ae415d8bb08197033c00980caa4230b8426491b4a41f0ecc1f0460f811a029a305c60f0a1a182a906c1a1241722d43edc88b0fb51f7e40887dea413156c2cc52079152207c8f252058aa204e2901c407094d48062e1862a84af19742a6869a84a3095c12882b4a3ff0bdc13151fd811a03228fdc50b23f314343155099a12a42643179096a3ef200c43b51f58a92455a090c109005a066409046d18e361d7a366c6cd0a2e1b420acc57b02b147ce4638801852e204440051f1848e47be46087f591461fd28f6c6cb0d92098422351eb87fe198a8f4c1150312007a8f3cdd70db2371a8e9c04723a547962b48357864a0d5a8f1c1c90c554786192805306b11efe3df8891910222428efc1ff0569477608985770a4d476e3e28784a3b3134c1f051d791561e1a8eac7c510dd474e192835723a3018c40f88a90f09473e1c883771b85197e293871d0cbe129a8e6c3a30b59472e2b585aea3930a5c40288bd0fed471e08487c10249471623a8764915f0b7c1814779915e1de442c84e491430af4182477b8ef62282392c2bf0e49470e19183388f731ee48e0c8a9103d46fe24984a507a946f608481208e4b1c5439251bb864614bc1c183388f7b1e3c3de51b98a5e0e1c2cc51b78d2e1cda8dad1a909c946ce25e833f07a946c617380b101e946be16f918e8d031a4c34085268e7b1c5c353873ca35b0b242f38728a357139c8d4c307234f217c430880ca34b1c6c25f86890e7544ae25885dd22551db68af87b08e73130439c476b800e1db43b551a389ce1d0c8d0d11f10ad1e7e451879ea33f044c12c817302ad46762988120a337044c0b7825902ad4666089857102e205528cbc6b909f616628cac4bd07ad464e3488710a32307fc132518f857e0c1a8c6c08d0199462e19581110076007a8c4c3fd094d461e25e84a68ee71dcc44947c38eee21c23ddc55100760d3a3bbc8ab0f75023e04782b4838b1ddc3e1406b81ce01aa0e0c1c503820ad28c2d15b067521264408848a30712e48bcc3b307a91eb68bc87aca303152c304517f8af6055a8bec11302b1024604880c6a2f702340635179917a215a8bbc51d0d3545d625e8414a2e745842735171822615f40ac516f8b9e06728b6c3fd08351e3e44b878e90ff225c43f516b89720f528b4c71b0e71459e4558814a2cb15f40ab483f917a20fa8b1c7a310b11f5e45887d6a2c3449c42c484590c221128afc77b10851f0640d88550f8145763f888a30f494476284911d1025456e40a88ab10e1456633782c50e4d455e2e18606a2ab1fc445188b28b6f142c36545b58b6a142c2db5153861622da8a8c5730d9522ee45d88bd11092226052834b08391df63be8888a2770b1c89d514fa23e22b28a2c2c32289453613682a90399452e08a81170569452638d82d70c061cea8a3c58d0c7944c638a9130a28b1c5425a866f0e4d450e40387a391621e8a8a0d13706051fbe45887eea27f0cbc19884a6a25344a431f513d812e199420b513b896a177c394418783fe061c16982b4a27312d40765137a24e201a3c1c783107e10ba89ac2df05ba3082899c1f7048d44c625a872690cb1ee43e2c8a90f89203e3bf83088f031e0440747698ed2219428447e591161f923f0c8bd0fc144be046801ea25b0ff420b512b8c761ca4894c887224f22c44575125900a448e45e87aca24323143dac8610f69447e45e88baa23b22a4432511b860e1dfe45d88bd10090c2e3bf87a886130c2c1438308a23312bc15e80eca22f132417080f489d70ed41e944e989d611fc274511585ba0c22889c5cd055e129a888c3b907bd) (ReplayFast.packedGroup 6 0x4a0481e881b0dae215443a9226a4b31cac30251f78f1647dc2cb5037a3ee1e2a0a4d037204a49bc0a4521d80ae4872921c32d00ae110c1b4523d897a105a8d1c039069e103c1f3519f898e468a43ec8ab10f90f9e1d984a687c70f8c24b83e6910714e433b4149829240923c9c8a90f25052681b814906d648f23fbcfd901a63fca30fc61f0f9a200c4414407917a1fdc14b43db897a0f6a0a4d037080e052402b8ff31e4640948cf870b2491467e8128f2300ae3fcc92483a12479072e2b7919e829340dc812926f206e101c81881cb203615a47919025007e4a340bd8149206a490c06c88251fb2215418d889b050a0a0c92c8229047640fc81e84230caa1b6435c525d8a2a16ba0a4d0371e46497420390250396406c8188569251a05ec7d9810b064a00fc71b8e3506360a1414181ff047609549318221056a4a440a492850f8d4a4681b81b3037640ec2b586490b9618aa931c56902160c9494881490f8e1f344558803102a209c27f903b0ad619242d785290a86498a948c1b3037640ec2b586490b5e07cc2a0928f85a608da921d0352062492c27f903f207615b43249242a51b072c02d528b89a613da944c65d0d91072e79180551fe6072c924527ba4f613fa0e5c0551fe640940b98571206200fc00a925d0e16034c7ec81cb064a096c179d03f251248920e5c3251c6e38d4140828302a6086c11082f3056a072c81d84ff25132084942c8ab102a4a0627e9266880f101c791441d8226459220cc419091a107293fc7730ced49f61ab927b8102487c41152798ada16ba939c49d092e1112932c8151156014c93e44fd8816103427e902ca4bf0884142525984ba0a0a929c22104360ad2928c3b307c9493e2dd85e8a23b16ec88e52438b5e16d42a183a6a47b05ec921521d8ade0cb41d0921ca477146428d801ea40f0c94120922524d6471691d8824a33f150c93c481f89ae129a367c3230675159681d84ff8ac20d5a203d0370aca481c203815b0a5213fc2b79283103e16ba27fd19f207e101c367901b204a01140ad84f9206213fc940856b20764a2c0ad902509fe193c2da83a3205a14e481e9041063a471227fd03f008a14a427f84f9207214cc29a903d205a49642b5903b081240d4925882510aa1f2c944823b247948be1148280a33f101c812815b0a5213e42b692510b6640e42998535207a40b432e83a3073e40d4818927f0d951b3e203815b0a5215c42d785b3204a467c7f986cf103f40b429a925f20711b3e1d19248880f481c20344fd8a7240f2203c4fd24f613e481886cf0ae215b480d9265080d1b3e27e8529245e493a27ed0390a6a40b427e922f250513f681c8535205a14cc81e903109fa15c42b6901b0812101a27ec047207214d48168533207a102481a8f890f16200c413924b207e197427e84f90f161e244018855104e1f2c1ac9253083e1094367901a8acb40dc2b2881e91270e7c2d84565a40e224c29f815b0aca15bc93945659126494481f815b2062011c2b292810ae215ac80d903b204a4a14945d0352496209442a87cb247a042c11d9289829206ec7d95285a04a193c9429040a50f22ac4338508a50b0c7427a8762a38b1cac8e252818a7e056c93952518a7e056c2b6924f8c9e16ba449d20711254806014844d0ce61dce3b9881a912b22a444a4893a40215bc81c815b250240d4941902d00524a1481f9251203601148129287249e16bc2a0903d0db21954226881b10aa224c33b820b05014a1e81f856702160c8c11d924f0b5e14342a0903d0caa113440d885510d61f2c28481490b7606cc315903aa4a348049409250a50b056c81a902501ae3fcc12e923ca50715bc1cf85430b654a06900815b0742490e92785b4a4034804903d26f204948068188047064a40e40ad90252402406c0858569240e15ac2b6903b207e16ec02f9243206a492c06c88211fb222ac18d8867050a142411486552079490e81c856b207616ec2b6903f0ad2042c19291e5104222ac43388150a12498c32a9242a40f056c900901b0ad2481c81a923d24ff011c11d80d701b23fcc7ec825d063640fc142924b084608a4412903d10aa1b6432a889b0d71481e92e92012036011c92c8543205a481c192833aa4fb20848f25207a40e204a92cc5af249f194c8205201808e0c940898571233e055c7f9825b207e489441088ab102a4804924c0d720694806192925d01a6499c7ec481fa06e207c924856f24b240d493d90250dea40fc927901b021601142b38f890f1221543e5814503663ecc0dd903b0c9e4802927c56f249d49ee812864f0ade14fc0bd85aea4f30e7c2d6527584b6055a92cc56f074249e429f927aa49340dc93a901b24b249e49248406a4f31c2c8125259a062409493c802524ba3f6481a840724b2035c7f9922f22f603fc1415275a06e15c493a90250e16467c9269034a4eb40dc2b8881f0a7e49d4812527ba4be16b293cc56923a549d60b992738b5e497e32690408d9f1b3c1308ff2903f40dc40f925f203601148128f8924de49d43c388ab102a49cc0bd8b64a4ef110c92652758f0e22ac40a927524e70e7c939902ca4eb15bc36a9273205a150c0bd85b2a4e70c8c9384f899f12018a938c0290675497e81c925f24a340d42b79250a4df1c1c820526d8f461eba8ebd1d710294986014844ca4bf15bc19683a106d2)) (q (ReplayFast.packedGroup 6 0x20e644b883883fb22ac0fe476791521d9a2e0c8790b8114264368508907721ac284482f90d21422244c85309111ffe42584888ffb214424447fb909a12221fdc83d07f51fe641d83fa876320bc1d842978ffe0a5a3f5c7fb052d1fa63fe82968fcf1fe414b41fd8fce07f23e9c7eb03f91dbe3f481fc830b1f4c0c240078ede001a3b3c767000d1dc63b880068eeb1dd400344ff809a13fa7d9c05324d53e2608892048a6f1c748f541218a6e0482791c05323c91ce638d8738812b039404a46638e3a198a0c8c11503210556089815482a7044c0a94139822204e209bc111026d04ce0888132826b044409a4151822605422e6c71f0b991cde38d87368e6b1c6c39a47338e361cca1b4c32d06d1082608b82088263044409840fd81c603f239dc71b0e7538de1659130869f0cac1a7426180aa098271ac5792485227602a9268913701648b847bb86561eea43bc4c122910d4e2ad8325246a0d4a433c7630d121d82427c72f0ec1051e2ae810b05e6051a40dc48f07c9205631785928f9b0194040418785ee061a3d4c7a9052e21843ff479790061f322b2c3b307ad0c568ea859685e747542cc4261822609848bf4239a466165a0a4d2310b2d017e24e844e807f3c8c01f815b204a017c023884f2061017e01f815b1e46052481281612036017c11c924d206908e67918149007e409471a8e3702b6058480d805f00b215f40ab8315251a3fcc19680d31fb20884142846d2521017e0a48f23007e058480d8113204a056c81883250ab60dfc02f841f06b2208c44b879704723f64179903501ae3fcc12c805522f605440788fb303660212179cf23029200fc81282391fb240c42ad832506fe017c20f8359104a215444d81612036056c18d8815207e0bcc206903d0caa1ae411d90410e120a0a179c03f204a056c36a929284733c8c0a4803f02c2406c812823923363fca02fc1491e4640c41bf803f02c2406c089902502b6017c12c805502a2159441188970f2e0524791803f02c2406c0ad80550226409412c81511f6606cc06580f10109017e7918ff324920524791803f02c2406c7f982391fb240c41bf8325204a056c02f831b05e6205612d86f705051fde089825b0af6054a3c4c0ab00fd13f61d983de82af044c0ab8155049e070211cc0d31e45010e0899274807f3c8c0a4803f071640b41c99035081640947918149007e0e4c81a837f20620dac021843d20821c2492240438fee3c8a01fcf2309fa406c022814909fa406c2ae92a5007e010c81a8f23103620547ec8867205a08e443a88550f123e22433c149064614bc01491852371206e0a486db24ee40fa27ed2a5204a010c81a8f2302de493219dc3230a5e0cea11cc1492536166201fc043206a3c8c0a49025047213f401f903f0ab2219c44e80571036463480d823b021601140a387cd100621dc94e489d90ce052401f903f0ab208e402190351e4640c4023924b104a215443a91b9253e4a6481648679e46010c9209034903705bc946403f89fa4094791825d102a3f648c6803f00ae4a848184815808640d406c8f2289fb13f47f945d3a2860c0227ec043206a035c7914239a04a010c81a8f2302921b5436d86dd207e40f432e84fd2036157402280d71fe6097411c91510af240ec81892571f6516e6192929489fb15ec12d82388673103c90140439e4605249528339083e10ec21e903f1fe6010c81285b90ba64a8c27e45d38476090480d816f083916e60a48f2306724a9421d903f087a489c7f944fd8ab2227219cd2a51e46409419c8045109e05bc80d4339a04a4a94791814910363fcc19c85d30b7240fc2ac84fd24dd1f2e08581bb028913f602b8149231a08ec12c901b0216051c3e6880310ee13f42cc45d386723c8c0a485b9207e1b5c81e840d24dd16e619c92a510363fcc02b90251e4609748c6926e86734a9440d8ff300ae409479181490f0e1e2c3c492711156200c42a901b10ce205443b87cb021615740a3823b231a3f640129165207e48fc0a486a30dae410481e92a702920c8c29783390a12165c1de85b90c5a174c81c854724b145960a48579248608e41ce903d205a14b4367481b8292459480d855d103640fc91487cd100621dc91b923fa552166291bc81b207e3c8c0a492278dae40f4069923e9037459480d8f23204a4a940698fd90dee052491b839d205a0c8c29780290dee0524933881b10aa1f2c027823b0d9945967919025254a0cb408980590afa05bc1b49165073a034c12d902d1fb2489c81f52718f0e22ac40a92a5065a3c8c0a480590afa0da41ce902d064614bc93852278052489a956c10b028d4aa629692a8a4df49bc7ec519b80aa466c2bb83e2a55705bc12c8282a4af042c27f81bb24ad4a969529030a55340f429792a7881240b2952cf23008e4a8695092a390061e2c7c4415980aa044c13081588acb071c2b252a1904e05248cbc55b06ad227643b889d232d4936946924ca53f14b436e9208a53b46e42cc902d253714b494cc41120794a36089928ca52f12dc27b5295884a0d62948c47906d1213e02292910226406a421c42b0912210c451884ea527052436b903d208208a418f8284a5230114021901b1fe64a3612c9164a50b156c91952758af649d2940c5c5094d49be0128062a4c721d442a878900c5489e0a48559073a40b4191836b081a) (q (ReplayFast.packedGroup 6 0x14c42ab92c8a5773de443a826b25754b56011804100c50cee19d90cea58f4b641358875259a442c0ab91070aae0cdc96b90cf0aa200ec96385970a5a4b52963d10b02ae4b1c88352d99ef24aee95d92cd1ef23e9c011833700c54b5e3c39167259a3de47d3802302ae0cec88352d5a15a4434969c175044e04da968c02300c54b3e01185570c6647de8fb8062a59b055c88392cb9ef243be1c890eea593165c963c63321dd4b160dd92688293155c0a452c38a864aba3c4c7891ef14b060bc8545257b089409b52b58a821be42d6415782ae05ec856529d8a7a470a3b5c56300464ad20abcfa7066e442c7bc90ef0ed643f41c792c1215a0cdc0ab929d25524a0a3b5c1570ed54a768778fa71ef2433c1ed838525394ace95490ac82af055c82890ef06d63de47d38023257a0cdc88580630f0e459c88792c9219d443e29e904082af3de47d3833725664b0c87792c5219e4acc0ab85451ef23e9c01192bd066e0f0c031878703d6459c2d791c30a72443c37c910ca58b4acc0ab85451f4e0cdc8858f79258a4b1c964c39f2583438c2b0c56125814b1e0f585b0a58b4acc7d383371ef24b0e2aa856f21c64b0601191d2a4cb15bc2d841578a8a04d4004926502ae41fa95fc1ff04cd49962a28135006e3fbc01d90cf02663de47d38023215a208c113925f221a438c29c9264a57b3de495dc0411f9947168e28784a57315bc1cf9222a56f150c86752b58376018c93dd1db02891dae895910e866f442c3b5927b220e4ad419b8fa6a56b056c959c82321594ac687e870b21590cde93d9107004200240ad8f7902ae41fc0ae9051007600dc8678fef24be438c19b90eea53f036487e52938ade1c2c1d085b2a4bf3de406980d9202a487487e41578ae23de47798ef12526405406980d7215a3fbc87e815706361c2c92f527b8012056c7bc816102c641fc8569051007600dc8678fef1f4e0e2c94f90e3008e4ac480a825902a206cc7e6806524f54ac60698f78a53f3de4856816120fe056c94680d320291dae8858fa725621daa411cf79256643f43858823253e438a959cf79071e43ba958c0611ef1208e7bc9283219e1e261c290ee8ed73de4011815b1de63bc402e92b1220e0c34828810902ba41fc8568571113a3f3480a806501a6035c7f790fd08160c6c38590cf050a0c8c110815700b2438c27f882110461dac90f8788861b056c2a28137026a0b4c85681a5256640547bc8ef31de2089410c8fef056a0364186825521fa1c2c14152b39ef2034c85682251fdd4ac67bc815b1de63bc40b0816320fe42b482892b10026015480a80d31fde089405352b1843e055c2858137026a08640d281c1056a094c0a8421f8356087c09852af873e0d3a954c707221d4a9e2be8154a54b04dc09a821f2547069415a52a19ef24a7e1bc90ee8f1b1d9c3c68076a53b0f0c5ae529ba386456c2cb52998a8a04d240fc3fd103d4a5625e8564a527227485651598ad64562948c53d237a1f0436752778aa204da3c7c78f000d49d62a88134a4e3048c828526f89ae4942932d2650d9d49ae01a86cea4d315740b08144a4cf0be413345b980a216e292cc0f1020920f632a844d0d7220f440c525790ae1392926c4e50ff62162924c1ff045d49162088230a487081429b4085831e149a041c495093a0f92001c0850006020a920c49b094a0f8291fc5150c0948de26d80fca44f118c9135233814e48ae3488412a44f115c6c4522589ba0412910c56b0a7e19042d75207878246ea89dd13b07e90cde1e19265066d481632491caa40715042b686e90b5d48061d983d2a31b09748c651ed9092119a8f5c6fd050947963d19118a3c714ac31a8592a39b08a420943578ffe1e820a4c3570c6605228e2d1c11e4546de29586350b2d46b61d991b2a347028c04a5031805e40c28ced15b0669466e05b8358a30b136c8bfc2f901f9453614c826c8103453404051718a860d3a8b2c62507c544ae382912a806700cc22651598c8e16b28a6d21f000d452620a849d07a944ee41c8816a26315242b2512b8ca616d21dbc3b700d5444e17b914ca0830f0c8e1503f8dfe106a81ed1670d9d40ee2978596a07315d41b45035a38a3eca818c3c3237540b62a4834ea04b125424e83e0a037077c2d84ff3a24e212a7ecc0812442051245ec495082d22c60e3857702a9228e24588a29157134c90748a98afa0da2451c48f07c1226619591a2912f15ec8f6415782de055a445c3892401222638a912a91031c7c889487986f64a7a436c32b245521ae029920690d30c9491248618c96478a42fc1092339215638a91ac90a71c6c8db473d89961cf2428c5432399213625e8888824b042409241238212048a19ac32306690cde1918336867b0c8c19e41438216050a1acc32506b1051608581448e7f1c5c39f47458e2e1d123a0c7170e81212e38a913a90231c548ac47278e2a1c9a394c7150e511d0e38b87428f6f20443db47ab90221eaa3fec8610ff920d6430885e9007218441a47d390061f4a3bac8030ee91e6640187988f23200c3c8478b90061e2a3fcc8550ff10ec642a83b08ee321543b8482590aa20922e0c88b0b8120ce44588329057222c41547d191161f423f8c8a30fe11f3e45187ce8ff722c43fd47e791621f9a418c8b110611ffe45e87fe8fe722f43f9476f91021dba41ec8811131) (ReplayFast.packedGroup 6 0x4da600a80170ad64d5a9b3c0d51b594d762e18577054a0aac29f935d2442477435e8266a6cb14fc2d853638a22144c00f53618c9a16ba9afce9f1cf6113499e8ef89c4b2274712535d822605cc9ab535b81c604129acc3a108294d5e29f82ab0942170c91085270e021bd43315177a2ee181a3dec7bd00ed496e01b925aa6ab1bbc6ef5353894a126c1ef527d809a49f2307c0390c1d097612e80c6a6a3011c1ac51cd81ca124c25091cd014d4d3e2ac86db0b314d3627a831f02094d2e3448736a4770394073923a911714e444551c7a38e470a9a4c0d91db54d1e24984a108294d161e3838b23854d0e04f8e02a683470c8eb8062a67f36f401d8db0851713241454de985c20c126f2cde9078a0f046f24de99bd20f1c7474853897e0b54429533d844e04ca99dc07501dd4ce62a4854708254cde25692d8a66b136436180c5089145961ad91648b931c7c2e484a6a66712bc8835331814a1a4420c459d817e030c00f44eb8bf213041fe846b067e167420984eb0d014cbe2638717095e1fea996c3fd08d6105292dc22d24b54cae2fa85ed0a4d4ca634186950a4d4c9e263901523421392992c4c5098e348a80ac2e920294c8e8b184e68b3b16741b083a4a643127424b8448851703dc0d1c7ad09c9067e0d1828b033d4c7e88f93050c220fa202fc4d700be0fa290cc3fd09ae0d6c2359215088e1a740549218a63b0bd43b1531ba1823d8c1b990d4a6330e141c18f76a19b430c7aa83912199412e1b283e2a03f0aec97a4f279e4e412c0b0901ea4b7153c09c48558956496c42a53178f02122298ac77f0e814c4e2bd8152a62312b44084095880a0252987c2d122d14c360c085e1261701d40d053099c6a22a413253078c324c1617784cf0e854c0e160811b042d4c062a58134a5ff12d42ef92f70e514a7e04b929e8873145c21c52fd89621ca297dc54b02654be630c873ea5ef060445688b50fc21f6c3be81bd033a057c31c5015898e405297ac18103414bce25888548fb31fc43ec52f18e924bbe3458736a5db18443a152eb877601aa2fbc771107517be2fb85ef0a4d4ac626592b0a5d30b8c3a052e7908a10ba959c2d725654b9630c8742a5c707fc11952c98d124b22970c49707ad4b7e8a08726a5bb1a740548268a5b7133c81b52d986064b5e89b8728a59b105c965c49d07ad4b2616b874909761cda401c803079147be8f78740a1fb0b1487e8726a58f1fd43d852b389764aca960c57702a54aee88f8742a56f1e0445352b38e9a497a958c6a70e814aa60938230a54b0ff422352a186c6149a94fc665046549c609e8244a4d7025c11a525f8bf645a292dc8b7106a1382905c5df109647de905819c8fd307dc09e87e90fca06f28aac2ed05de2aba886d12101ed441e04f80eca1fb455410a50e387fa104a867c48707951b8637090ad8ef6230283fc7fd1189414635b8740a06f0ba480ac6a90e813fbe0fb8406908b21144624fcd8d3a1d02401c803116d3e9e2a781329ef30ccc1e44ef3882e224e2098823807240b23c4c0370261103e23280611ed10d56054869d04cd0cee2a28132861b04cc098850b00120552140c5431125087e2a0856b0c8e1be42d741579ef2087c83f81570502057419d803720a10a0685683551ef23f34020830d219e00a4031826b10ea1e143e2821f20fe1e24956823b0502441c29785990daa103c18d827e881f42b41aa8f791f9a010418690cf0052018c3c3877702ae082c11292708503087c83f8f791f9a01041aa830d219e00a403187850f8a1e24956823b215a1e1c3bb916702ae442c207817b20a20a0429e820b02451e261aa8f791f9a010418690cf0052018c3c3916709f21b3a207cf7900521c04226910c86ab0c343c490ce8677055c10f907f1ef205740b09051215a4b04883430d9f4e055c10f907f1f9a3de4186910702c21574208910d0a5a0cec87e83930dba4b5481b85988677102c0ab430d9ef2008c0ab8039043e41fc20590fd0676438c2b4837d23a6057418690508677150c0ab8039255e0ecc0ab85430072103c1eb92ae82af055c8564025804a0e243674179900a0c1a0abcfef1ef24a7c7bc80d31f9a05e48838f79004a010410f907f02c24b2c031855d24b6438c0ab878722ce405402b843d20720e7419d41799ef2497c871821f20fe05e4828815d004a3f34020817b2542018c41181570c921e148e0878722ce087c83f83551e46438a1aacf79004a3bcc294854306a93bce0ab856b239616c4380839f221a1134867417982ae15140bc86491de5442e01b92c0a1df14f49354ef3a552472a212c009026d0d5636790ce866f00dc2a7822d026d094e4038304849f14c48fb421f82ae15dc7bc8ef31de2071c19b815b02aa054c008800906aa19248838163215a4144129824f043e0ad40d285cb03210d560ab81c70aee47e40ab81c70aee056c0aa800902a63de47798ef106aa441c0b190ad20a2094c12792a486ab056c0ab92b323950cde0ab81c70aee3f3419b9107248e05c4324805900aa438c80a90ef22161e148e092b72396438c7bc8fcd00820d5421292b0a56f055c32491f8a1df3de41b58373256e16c219bcfcd1ef20cdc877910b9ef24b547d343379ef23f3402090ad1ef21e148e08157038e15dc0b7815500b2438c1bf919682af442c19b8157220e4b3496390512576)))) (q (q (ReplayFast.packedGroup 6 0x9cc06540258a7e1c1c9b04017809e005c012407d8e56010e18e875c802f097424d80170ade034430884a507bd005e021801700fa38fc327853f02b616bc38384f880fb005c327853f02b60a7c2498ded035a00dc12786b900fa1b642d787070e6e103236cc64f0a7e1b6235cc53f035a093c32786b90db314548df86088d7314fc0d68133049e193c2d7868b081b46fc305425d802e193c29f815b0ada39dc2d78e3f0dd237b401b807c81a3005c327853f02b6129414f849b092603442e1856b24424d9412e8e3f0e021c1c39b860507c20e7c8bc425d8ad6170c327853f053e0aac0888ded035a00dc00781330c0e4d5c994823281a3005c021853f081a056c7078edd1df637b40d6824f1cf600840998e9f267a082c1c48ef926be195436c8e72802f03440ad8017081a3b7402180d71c4a39ea00bc5711162071c00b805526ba054a068c49b0c223b0a021c64f0a7e056c02185710b5e1bfc02180d11b5e015492392da81a3056c0218571094a126c068841d02a6071c1f440d182b602a429f864f008615c42d782a505564d541334043881a371c0688daf26ce03446d78db5081a371c327853f02b60abc24d82a50556128441e8e3f1cee11241368ddb0ace09042138ce9008626949b48dd319de18640e68c248087056c327853f1cee376c2068021007236f402186b919d648bc8f340d19b6a056c068825d1c7e20f601b8dec84bb1034327853f02b6039424d84a101c639dc8858ddb1b62159c441823b04ba36f48e68043006a0024064841f088a15bc2d786b98daa1c0441e8dd684bb08ec0ad853f1cee376c2b3910b1b62371c072803904ba029c6eb91e7041614ec32a8677111a225413986b90396108c6e0488389361284071917b0196015c22240d1881a056c24984a101a2093c71f825d082d1bfe3838dde84bb056c252849b0e024ae491083de849f00ec6f640d1881a4d1a03ec15b053e0aac71f8233035a0cea021c40d1b8e056c1b5836f1c7a3702012c04f081a056c07280e30dfe01f408c854b1bda06b401b933d00120084099820b004a010c99f8dcb1b8e36b46eb852f070e1b3c36e8819112203544418daf0caa09746ed40438086034406c8e0c81a3058406c8e0080873b5c0b08e50804b013c03e854b02b606b4099820b0dfe4cf42068ded007600dc00480d10086093c6dc8e1f1c3637fc70e8e291c4e1b6c29780250caa49fa6dcc0d701a6382a127cdc71b5a03546d7407d82b6129424d8e2d00fa093a068c0e509361284071805504c20964946844501a11bfe37f8e391b711bfe206815b1bda00dc6dc8e0301b239b2206c15b094a0a7c24982ab081a39142a58ded035a00dc01d813307aa08cc37f8e551cb91bfe3278e590dfe497272ecec91b7139562528e4502b637b4004849b049d39162068db902b6103471f84a5093638e475b83a107c138fe72a8db8881b056c2068e3f0a7e4a4c9b493529c7f056c20680091bda01f6252849b00fa38b2707ce5d02ba38fa27cce4502ba398a206c15b01ca0a7c24980e71c1e10340d6918b267a46fc9b5860b09f21cda206ce0f02b60a7c2498edb0c9e1c2c2da85af0746145491d91bf0c0a00f427c840d0e6d3b6e716815b11624b6a761c4a507c9383e0ad850b0a1a152429f854b237e38b40aa81df09f207447074e2d9c5a3b0c6e54e738ee6220a72ace4902ba38c271cce7302c638c2716ce2d1caa057471c4e2d82c2058c7164ec99ce605847244ec39b6a057c6d84eb78c9e15c49b249a581ca039c4d189a5003d3a6e1c083871d8539de37a92789cb3193c29f86089c7b193c29f92649c43039407393629c1f0a7c249860b0c12151c39b4dfb81ca039c28f8521003d37b60d693009b9f153c969404f809e3b22280c0e501ce044c02c801e89f3038c9a6424f91620f92027cded009e37ea05cc15d00c5013e0278dce80fb01641f0404f9cee013c252849b07ca05bc252849b038e4a9c1f0404f8046010403284a509260f5c72c810b09f23884027937702ba39dc71e910b0a8a383c05c808701020c941918eb71de23a6a027ce59008201943b38eeb00fa4b548ed804e80fb129424983d706d60de41c88385071e3adc7718e9b1db6150c95780092072192423681ca809f01940208e590ece3bac27c8e2100464b543c3878504d6459c8e0807d10ea3c8c75b824f255a013c2b38ee302ae140473b424f8366008c252849307ae08ec0a082411cee055c2808ee320623a6c7788e3d049e14c431685990daa1472778c493094205d43dd803b0aa20e7409bd2d3026e089420b45018aea19240bd86f5050216bc74d8529208113e672c8023008214047ec92d50f0e1e148b391c11e463adc27c87c5255a08ec77a44f989f215742b38ee31de238d41cf90411d353f661bc8391071e3adc771921d1db53bd63c291c101ca038c7918eb700ae031a3b3c1bb0ac63f62280ce59094a126c0ad937702ba39dc71e910b0a8a383c1f2864923961c2c9a440b982b606ec775864923961c1c77a407d82161e4c3e28145028601f428080b90ecd093e0ae83910aba093a9bcc4cf01ed4dde72c81611dc54dd629581610b2d4dce95383dea6e3164c8ad9030a6df12d41658728a6db449418252a780b24a9a967c3910a62058c967536b8c8a4b6e252849b07c9448626792db224246c22b0c3790ac1) (ReplayFast.packedGroup 6 0x500e3be8638a8030ee440f52c7a58e090a886d30505de133c88653e7845e4f9c09a53ff977a2ffc8908bfaa7fb152c30353fb8d6e1d129ddd3bb0e854fe631386290a4d4fde1fe846b097a0cfc20945158a7e16bc28a8606a7eb030405e801ea3cf1c748f35189897a46224d2c9a510e14fce422842aa7e3101425353ef85760c1a9f6c7b127d71e7c06e52a187ca0f8c1dc92a0a6fb0be49be53e9941a284400f4355899e0bbc891911f06a94f9e117854f04654f9634e844ea7c70be413253e180ae0332828c1ff20a14f7e08c817f03394f76118854b149d4f6e3d8879f01b54f6695888c50f6a37029ebc71b11294f5688f8e1aa7a71d3c42953d1a53e0682962c2ed0fc24b122fbc5cf252905061718306827f050409f85f6848b0b9488f87f3048a101a9e7c18103354abe17292aea79b11b489653cb912a2fba9e4c4d901f94f1e89b8e36a78b0f0472a41bf85da18640df53c389b649429e0cd851ba633d29dfc0a902764e929dec2e505da33da9ddc30b11894ee694f819aa76f0bac1768b1c8f5306043d453b5893e124420a53b38f4e1f6c0cf539582324e5297cc2e525f14ec62bb862aa75f15c42d7532d8d3a02a499653ad8c224c1291dd23b0f614eae1659138a4cb0d741f1467f88061aec33f92688bdf17bc9328526a42f0bbc267921726094ea667986a719cd4e9e1b88f56a74b07fc131536385964d8a1e8c2cb096a0f429d1d11f1c154e8632383e2a73f1a44118539d86b64e6e26b83dea6d34da479d53998c220f8a9cbc13d20c54e5604b822ea72713341778e0b0176485a9c8c2ed2561087610e82b4a71f1fcc3d0538d8642418a9c5c5dd1a214e263fa8248a70f1a743a253858b1a42a4858856b0c554e0e0fa8097046d4e06627813d19bd4dfe2658eaaa6fb1b0c0628266848f02c4123537ba5824daa9bbc4cf23614dd625883c50e51017e02a805e88974c4c44d815100aa112a9b5c89b07c54da6795815f1eed4d560ff92db030e1c749aa536785ba0c129b1d1391c6e491e04b9246a6c302dc35b8248a59b12f4966533ba67633d29afc2bf0e4d4d7634e8e1aa6af184492852f98d524be2122c2450e7d4d560ff818705ee1c7c77a535385a63bc4117534d8d1e04a411a501fa03e0aec3eb8252a6930d6c1d353478342173c2f087391ae54cfe2e7872b033a0464118533d8bf21ce299dcb81027a319a99bc35b07c54cb690b8e1a86ab386c1aa80f4a603136c3129250a4c3045c93052fd89164b82972c71f03160ad296dc2d3025a1a3c11852d38c2249ba962c23f03794ae62ef818103394abe0fa8406848b0a540db8244a55312d416580ed22a638da951d01f253f1f6c3d3529d867e4cb22a9c12d0aa54a661709291a6da3702946c2351c7a106293fc2df05c22ad293cc5ab253149d667380b315b149a61018662949f08c41198037026925164a289490a4d292e5258a4f0a4d499e2ef8be4a4cb0ee42e652618402007a92ec4bd067e3f667ec8412a48f199411b523b8f3e037a1e9c4bd07a548be24e83de810b452c04282b4a4170b7c9055221a2860c22905c2dd184d479e10182b4a3b70cac19683a48aa70d1434c8552a39b0ad48a5818b0a4d467e9b691b0a3170b4c10c92a290cb21940915173852a06f2898c677112220ba887c21903613bee33284791df5442e16e9140a20f0d142a950ef85c203da828c2f90569410605d903d899a03d27ecc49d07a53e262ee92fc9df70cfc20c4ef988f21c4a77ac5270d82053c1324ef1855206c2360c6bd0d82149a310c6210c46149a775c1ff24cd3b8e26b83e49dbb0b2c9054edb8e2e467a155c37705551d9e025876680fb194403e4ec98aba4dd275bc2bf266d05261bb81488ed7012c3b54eab85da4b926edc3b31bb520562ab8814907b14b441e47c18a761f0274fc2c3220d3a2e16992a89cf701149624e77805a443a3fcc03525211c6619487f887f70ca41fd45c18e3217023e9c10f0fa51dbe087876e83fb043c0fe43b1864e0ec20c2c10d030939ce1638e1e9c37133c70d4e0b85d2382a736c4d324a1398e2698dc69b630b546d84daf859636ba72ec4b90ac91bfe2a786fe9cab00d494e4e5182e23ada722c54f26790a062b7828090d30e24930405180a221a26ffc4db1bfd140619685009c7b00ec93a48a980b222a271cc03b1f1138a61779123223e133c70d80f51c4f1a7405484489c4b12ac1f784e69c3f12cc99d4e1d895e0b0c23184e522c64cca70dc2ef0e81383e16584b50f46449c076929f1c6d38360a591fe9c17132c8284e0189960b8c3539315061137fe17d80fc9bdb131c2724ddf8d22105a6edd13107a9375e26284af09c9374e06291849b8f12e427b423fa23e1cfc11f84069b83133405980f49b7b13946dcd1a10e8136d68d384e69b631a2c39a4daf896a03ba1e8c0ef0f5622e439443cf8c061ce2125c3cf07a2129a124c24b051e09226d6c04524d126968b390ee902b14ac40a43e7897a0ff41f34895897a220e1d9881e907b156436b85988f83084409142ab80a60522099c04f035a152c14f82ab107a08cc09946ff82ea4cf236cc33f07590c5601a903c828b0c540a242f385e6051235cc6b91d623aac1c08e8a8d731ae474a83751d1d1ae61b7836d1d7d103629e8035081913e601a853d237910368e187c1237909768b9872881a3)) (q (ReplayFast.packedGroup 6 0x1e04d80ff195e32d40f68b3f000e31dc5639473042d19860c081bc842f03fc56381e703b62eac60a8619027a1ce40c08cb3037a0b4433087e30f461f6204dc00701fe07b40f381db1f0e4ef404d8b8317fe31a467b811b030207dc3f5409b8e8a026c10b8fb11569085e16187170c32292410b878f1779085e330871b0586046c0c087e9042e173c0ce87d50fba448c1858dc1294613044414a49953e522456c409b9492026c7d8c78f184d026e7d88bfd1286251c04d4fb18c320b0c38b873903021fa467a4745950e2cbc59c874516913e1e6cc8b7d162e1e3c678400783da001c6578cb5167e03fc56384cf05de079c0ed8bab182a1ce465982d10cc21f6430c93ba8fb31c6c1638e1f19364d2c44a8cb11c1a329239cc619058e4bfa330c49328aa005a10bc2d1013e0b0c39a930f0cca12a43308216800f076c0f381ed000e36646348b8317fe0604161811b013e3e1c6cf82d1268e01d46b984c10e721cdc2e78665033a1f649814f87a5724a7c89c4edda8961f52003c31b000e3b740f680ff03ce076c7c38fb105a252349d48b9b0c324d2c5fd858d21624e14854850d23953ec626781db03da2ce430c831b03b62ce40f38b2f0302027c16882c305e2527c74f8e1f09522db439b917908223f927c3c2d1291a2a1c54f8ab502361864a438b190b1a41548fc904e9dbb07b407f81e703b6001c52484cf05de0bc418d82c3013e3e1c6338bfd0302186476e811b293e1fac74f8e1f288a12a46b887d722de15927c3d1390f421eac88f88b91d56212c5cd4edd965e2ce45c085df287929265438a9f156a2c6c08d83f783023b72003c1db03ce03fc0f68a49149a2c5ca488c6317f20bbc0c087eb03ea07e496382d1291a0c6c7c3803f1f6201d4036807100f60fdc41c8006a58f0bc4a308d9704ea50c23c7c1f7013e1e3c050815d27b51e3e0fb82c3013e4ddc9ea821281430bbc05892c6813718641619305117e23143d191270f6a36bc89c8f8926f20194050809b00ee01ec3c751f9a39615ac8fc53ed88ba02cc9f68dc0a94b3aac8a78f88a947337c9ecc4b31d3d4b1e96393768e8b186426781f705d21c5c9ec8181117e1ebc3a254a187fa38a2a40d14f0e5151866cc8b17195e51841aa87a09b0712d46c1884a8e8b1f8c3a294810379527e17687170f421e8ca228406a4eb07dc9ec4b0d961a49d28abc53f22ad52762a7869aa71734949c58d28a69b09ec9a6549b822e006c00a80c904d91a1e30086870e694bee7d392fb0e6552662c69026a4e304f48b99270a92f446c7055443a26e22ba856d0ad0dc502ee05d9442a87b50f4a3890ae86cf0d9c02d549582be3d8aa49c4d9245952465be811b17f1523e7d392fb1c721e24a0b548d9f4e4bec39a53db85d2133c05893db01e9522e36180c8a91306043f4548785a24d2aa42c2b90429520e26b8e28a903090407a547f818a37faa3ec5630ace1cfa122c717048951ee15c8306a8f30afc3945477878234f2a3ac6bb0806111232fc5790cbd511645f87e30e8a1a74a224247a6ee1aa43d887f5048d51ce17382ef19ed4f660c082c10fcd091e0fb8246a65b0ee43044e0d85de4f620a5c2f702960bbc2678e0d265a0992106c7d70fce08340ce5471a2ae170ca325413a4ce35c45fe85e11b2d499ea0985dd24cd504ea098bf8879f0b5c1e7542da4423a7aa13c2d705695056a169138a2bb11fc07647eb813e0b0c2028213090a1faa330d15d1d3d1016161809f284e3a7a104c661080a0822a03c2ef2829206e245881aa7f70b8ca0351f185d24fec35b80b723e1081e38e820705690b3e16785fb0e9e12fc8b45461858651846cb546f8b5611e436c546d857205029fdc4cb27f5220e4418ce6a8d70d6c1d55469a27238dc04b9446a8cf174c74f534b897e4d2aa22c29503ea5112a32c50b0c55518e05b9442a8c3027c89c420f915a1e841619139041e38daa2fc2dd05c633daa2cd11f28b24c12a2ec24b082519c62608670a8b713346c354598c220732a2bc5cf0c7151562e7930ea8a70b4439b46718bfe1a1c39946698cd219c428454518ade149aa27c4c10bf21592a26c6890e65512e88f8eaa8fe34bd494f8e1e8fd71fc43f553bda77a309c1748c68a68f0b1c6cc809f01d21e9c3ed9346a893052c88954478cca4f329f5d3eb0f495116132813b037950dea1b942ea797382c9e5544385d21adc8f88e0aa2ef151c8bb5441840a50fe33e8536a86312d4a188d94a87b1864858543b8c621ca2a1cc5cf07b5502ea05849d236550de3d588b9228950d60609308a867199438754319b064512a17c4b51d3d50b61088e36a8570ff4a154e2788da0ff4713542b8d3a1122820c2e7208150a63d180eca4ef00ec93b54278f4a1fc410953d58fe21ec29d4c11b205506e60dc84069b0722dc1858e9e8d1b1a3429346798cf24ea467b46798cf236743568d868cf31aa435b8d828ceb4f5440244fb8cf213ec33a542585760672a11d11f25d1508616a93dd0e75507e11980370461507616a81ff0d2e4f74a0c541b899e0bbc07a541985aa1a5c25f873aa6f30bbc9bc5175869602948ba5417897a0f6424e841aa82b0c148929376a827179c6b643b7831a0eda935c66524d550461ad940f89ae4a92586c0b701622c32a06c46b07fa502e19f9174a813151c3035407a2361d0aa02c18d25d5) (q (ReplayFast.packedGroup 6 0x106404b848f21465404846950d07a70f4c1c09476aa1b12b427388592a131e8c9d55501898e11846ad448f893a123c20954fb896e104c933c49509ed40a67a3902902ba417a91cc6ef0dea14fc85786ef0de6499c37485a30a7e150c91c95009b73131c6dc52398bbe079c91c950917b2115ca7d8bd6aa1712f4209550988c2116ca7d8beea4cf54042d085a32a0e040c2ef85dd24ce079c2308bd4a4cf079c93355078a7e1bd4a82c6ef215d540e45486c30839540637a86f30dde428aa7fcf4b07124232a7ec6ef0de61ba437a85a30b4214fc2a185a529fe53f47ecc4bd1fb153f6081950116c653f45be5501aa021774857550196ba53f45b654ff8dd214fc37785a50b461bd4379810329fd438e25b90e2a9ff53e45b38b8129fb11848515239897248e427b54fb897a438aa7cc2d10e6953de23184e8a87302c417381a2a25b12dc234912ca21f0b4c154910ea6732164893943926dd4a0699c86050e3e4a02936d3ab24da03d2a7ace9f24da3702a79c1f728c553c68d48deca5af0afc2ef92d727dd53b634594c0a9cb1df442e54bf8bf24ef2a53d4a7060952ae168874f2679529e7c3880ca90f1d2ca4353bd8e8e1f729b5c2ef256147ce38b818123e63aaa999c4c508aa1392984c2c301d9423e84783e2884b0bb46de415382a605442858424a6071e04184407d8dfa01f23e0c2bd29551a1e16b8686806300c43e052ff85864cca11fc2e9047d0976256825c9c3f015c984442183d653b470f86510842137413994a690ab0d1c8d1801e8843192c0f781df1c3e53b414187090de21bf43a386530ca2020c93483e3065a533c40d828309ba159408284af01c6136c1f283af07720eec0c88855298a025c92982db01f24c8421083ad06be4bfc15e8fb106114bfe981913988ae271a210d4bf08413ec6a148806884312bc9de94e5264a1c547d891390f421e8c88f87ff10b21d0421084e71a060fac687485589ba041426d83e507720f8c196808310364dac9a38f25296e215493283ad068a149a42ac4af10aa0af4a1a8309236a2034263883525fe2dcc1f584e8a9df0ba460f54db857a536aa76c31f1c3d081e07282069c3f07ac70f54e385ba3ada70fc64b1c3d512e3618444a577131c95d84e4968b2d6c5a2939314fd387e0ef81ef0ca619440f8941909ba1d7c40d8565020a387ca25881b01060f8c19684db07ca0eec1af83ad254e38f479094b726071a441a39303082d52de48d890d122a52a4495544b89ba11e43af543585c60b7c16e8c2e9c3f137408284db07ca1d7c1f192a70106206ca768e1ea77b1184685485596b62d645968b4d169e131c42a4e1fa77a025c0518e1f0e2208b4a5b4e1f895e1144236943527c248dc151829905b6387c15e91b5098e1314a258cee9c3f12bc99284e510ae216488f87a31c1e538c70f8e0b1a4153b626e86910ebd53ae7a883831ed153a6231845717e5539e16380eea9cb34342298d22a9c734dca559138a9c3136c1f24e1f9c3e330aa55c2c729552b465688e0b15e1537e8d78abca9bb39cc5da54db8ba603baa6cc4c70992131458a54d789320f82a6ac4090465534e8a992f2a9a30b846e048a185c22282a67c49909460f92223c4d7088d48be24a922e86d3015c1b454cd8f5a139aa65c57d0a4d532623184611abd423e7718368a0d709842224f3f82c605748354f3d9e7a0dc479f508ba1160dcc84745ef8a4e062c2f754c78e52449c1718252a86b07fc17c943527494ef624e848f277a106aa62c49d091e105aa5bd4b71c6a48daa61c2c701d9530616a873aa58f4b1c4624db99b72139aa5fc2bd297b0c1c8f28806a5774aec42b54bb898e4ba297fcd0d17c2336c97f8d42a30b09848c29312a9730eec1f054b785460a6411854b5898e0b8c8d554b3a34e0c22a58c479075552be1718edaa95b126425183dea9570b2c5e854a985c6220a9f3c00b0402028c9f3403d814a04ac01e54a7a8321d7a8d1c40123454ece10193b2a9470e2c85f505181c64142a4fc5fb283152367078858a913131c2735473857a03baa30c2bf028151562a5860ca89b15042a28230a3df1aa435b8d1e849b47bc126544b86120b74406883509ca1314a22cd6b11062fdaa1ec2d526521cea6dec4c71b7905660ac8444a8630bac0d153d58222044c0be4fb1858e0b2c7d853bd8f7608d29ddc34f001a149a8d1c201234508b63dd822ca4230af490853b38d0a14da9c2c46308ae11846a453479c7a08b620a822d08254c0e051801ea39b0b4c119505d85a6473270fcbb5199a0b2470f50439a2a39cc5e750278f4639ca80ed0d321ca0dfc7b04de59bca013a796c3c717a91eb63d680f4834713240d180f49e434074790815f02c63cb2790cf2102c2406280ed02720ba05747a24f25a0863c940af81631e613c9679281612039410e8218f6902ba41c214ec2a9053a08da97fc2dd110521561f58854a5bf12b42558d16a58f20d4273529fa26e0c228b9c2bf25bd45be2f38eb69f6311845ef4f87906a13a276ec4630dc51a3622b84631a3d19f633e868c94930f9425383ff27f1220e739914327dd1fc617187e9a2364ac23f1cedd25e91f7625f944c8fb301d42f093b31ce51f5626782b90f1f446c755474585c60b8458e473980ea17843f8421785d63702050d4031185026e9bb87b30fca186409e91730141) (ReplayFast.packedGroup 6 0x51422b4c37f008e4a12094cdbb1c9604a47338b630b4a39a42b785751cea39f48a18b630aea39f42b78e750ad221bc3e28e7b1bed21a636b8869170d15a65b1856f1cea15a41c88e6a8b4b16940bb8e748b4b36ec725804506fe169494285699d9208e673c90df0ca23a22094ce4b025239a40bb8e750a5e36ec1b98569008a056c11c85a58c5a437c73c86351cd504a638f871d02220cb40948e750a8a5142094ce4b022221ac6dd80450b4a3a142b3832d02b60e2c09485751cfa38e481d91438c5a18bc86f8e789c730e2c014804524c504a62b38dbb0052056c38f871d0222149c2a581291cf2450c4389167240e39aa2d2c32d02b61c7c251871d056612642488e35088615e432f836b0da61b2429485a504761b540a38e7490d7056c38e82a7055a098c0bb8dbb1c9639d470c855d10d63a1471c91c51cce471c8cd8e690af2035c369843b1ce1471e297871d2076166431686d521be45448e38e78a3371574022886f0f8a47048cd8fb2a38b2d8c2b98e7d0932044419584910e3e128c15985510cbe39a46dd81771cea056c8f091c51d01478629682ab1cd5471606b91b7881239c271cc38b06fe399c734857916c521ae6dd8e4b1c3205dc73a815b05420ab491487c510de21ac8db8393071639c4733840b29aa38e28dbc83d1d02496c0698e0690d705dc73a8e4b02b6386491487c510de15746dd81ad10d639e41c891b6a2871c7438d852f0716166441e86d5293a3a02435c1771cea392c0ad8e1924521f1443787c722ce15746dd81ad1cf2378c8e28e6710d60e4c1bf8e711cd210248a18e811cfa1b5c2ca486b8a56392c70c92290f8a21bc34e855d10d6165c8a191c78c5e39f28e2c0230a564d128c3c3c72385437e38f871b21bd450e2ba8b631d25437e0d693fca16710ec36945958a5618bc2ca50a39d520dcc6f0486b9c963864734886b1d09424635b8e849fb33f646e48eb306e63a5a7eccfd91b7e0df47464fd986de0e246e1476780ca1d9a7dfc38d1cd53c8e36d8e849cab39a40298e4a970f1b6c7384b638e3e1c74088832b0aa2149a19ac53307820cd2434c4091d0109761f785dd04b9209e2ae8598828b15740a247919bda1e2e8d393668ee7186476d46f38592177c12e46e985aa12ec97845eb850a099a281c3b3230d119e3d080ec84c3098423390df06f243aa233c37d071e435a130cf6f1ece0dd47af4135826a435c85e838121bd04d609a8503219504d61a883750bd501de03b86f50dde1bcc851836b1e960df48488e3508cd01de37a86ef1e961bcc37786f52146119c09a86f50dde01dc848839f1c6901de37786f504c201dc831426182e2098203bc1350dea1bbc8e28077104e3c8a03bc7911f7e426c03b8f928173009c05c407780464b54032815b02ba40ac71e824f032642bc1e28076826b1bbc37a86f321463d2c09a846781ae400a09ac6ef0dea423437990a30dd242cc7a58869103a1e2c40991c10052119c08e8773074e16ac196805704c2418c022806302ba03648158fe5022200dc0468135003e069497547bf806e10623b9ce3521221efc0b88772903315a48f047bf84c21dce791906288cf1bd437784668bd7430c1b790d68ba30fc41f68b6c8a070db4875411da9fa0472092c7bf02490f4e08d87d8823b0f4c2d2853f0b461bbc08e87dd16cd047637786f50a8a40ac37786e90dea15142a183d30ba2047408d83d30a8614fc29486f50dd21bbc36a90b3211a42bc3678817103221fc44886730a0617ac1e0909a8ba314a436a90b3211a40ac01a84fb0ee61b3a1e9c6ef0dea151429f854307a6174484690af205617742ef840c8ba317441e986ef0dea151429f85430b4a4234857902b0bba395440991c116c619ac8314b63883a4c4c7df9091038e13fc858466b82ba3d2a2e8c3d30dde1bcc37486f50b4614fc2a185d1215e17747ec8d428ba31a7437786e90dea14a42d185450a7e150c1e986f324722d8c5c386c322860afc17191c713c62794181908d216642bc81588050cd617742e8911f1caa1cfc40986170ed1471e37786f30dd21bd42d1853f0a8648e41e98b870d3a1c8a8a1cc970e4632325c3d0af0bba3f646804b63841614a484690af205617742ef8035238d212666d86c31a991c8e17184cb262a51821e9d4fd0b46168491c83d31a0d119e379949087a71bcc2a183d30dd21bd42a286ef0a7e168c2d087dd170e428c84682bf046a025c9ed846726ce450c9d5446788ce33543618d4688cf119c22d8d5a88cf1a74a7f43d38de6150c2d085a307a6324437786f529210f4e37786f30dd21bd42d185450b4214fc2a185a524721f745c394fd16c6341c859848f21460b1434e908d215e1c8c1e9902b023a113440c884908ce356ca7fc2e30996446e88d92e888cf1a7436a8d5b08ce4b1e26392c725d153f637786f30dea150ca48d4ff21454f6e1c0909aa1c752446574b878b4a150c2d085a30dea1ba43798d59170e01847a1846108b6365c8718d8aa473150c29f85a10b461bd437486f30dde53f491c93daa9f3025c20c54778992139c8d08e1aa7b753e40f393db1ab22f7c0ed8c4907b60b1c39c8d40a7b751dca7c810301fe0184230845b1b0a2c6c361841919ea367c04b93daa8ef01847a15239aa0e48e42a1853f0b42168c37a86e90de61bbc0f394f91fb251dc0819412a8ef))))) (q (q (q (ReplayFast.packedGroup 6 0x169475942b382ae00045b1858105660d741d542b38b12000209bc0010aa200ec0948491093e04da0abc00116c604a438d815707460e741598577066a1614a5884750eb614ac1f9887d1dd114ae31a8ee887e72dbc1e28df2866b000409481eb1c790ace0008157073a52b20abc5cf0002128c24883d70f7500060948eb50002016436e400182ae3ad42d2852b000214141598e99005214d41e091c3102e20e473a871b07e60fd426e862d1dd20c743b042b382ae14ac00085050c6a0acc726855d02c20114764886f0f8a4ab46f3823b1d6a16942ca850502522d745b983ad08a242cc2c38ea316e21adc2398b6a856700040ab86351d6a14ac282920722ce21c47648e4b0566397c29791e3066a1b5c72992391cc114be2ac8e612472141a0abc00102ae40fc74e83c31bdd055e2ca81570a963a720abceb50b4a16540ab854b1dc9055e29580291d6a16940008703075a1654094852f2376204c8b387c510e2164c5b9903f0a5e164c75a852b0a0a205472d855d008a209c956823b0d5242cc0ab48158a5e164c75a85050222496c2a78eef107a055c91c8e788b273ad429580010b2a141409481610a9639e472d82b3247201644588eef02ae3bb42ac86d70c66164a381ceb50b4a14ac2ca85050252128c5ae854b1dca058472d857d00b222c4847452b8a5638e42d28dc28a5738e46e185950a56152c6e846dd9162533a19ac3350dba459c43891e28a571c0c19680010a0a04a438f871d022237346ea8dbf0a5615d41e085270a9e376440a8da9233a478a6d4cdcd0aba36dc02c88b0902b1b5c36e8ddd1b9248e46dd4703800214146e68dbf1b5240c440b88390c623712367c7070b5d197e36e8e80856704a419b8702806711348ad919a80031654000854b1d9500067358e391d5e16947638e451d9e450c7498505025200cc727841d00b2096c768800111623b32000c5590caa14bc19185bb102a21c48b3928700021b3a019ce391d5e16947638e451d9e450c6f58e930a5e0c8c2828491093e042c2ae80330a160acc76685bb102a21c494386551da248e420942b38b4a3b1c2978505056621c48b38e8c8567157438f85930c5a074431540338b4a3b1c2ae810b0a5e0c8c196850502521c7c251871d0566126424881110cbe00dc2938ed11c1215d432a8033223a3b32722c129066e3a82381c703276937ae71c8eaf0b4a3b1c2ca85051bd6465c76591871c8a3b3a8c3d1871cd5465e38f871b28a9461e8a18e930e360f1c8c38d7b232e1c2476a51978cca141a8c3ce930a5e00bc8b38871102a3b341e386650922127c76a91870e12104a8c3cbe90bbe192c6ba51438dae1b747688e6b24723b02722c1291c8a39aa86fc7090eb9428e2ad852f26e140fe2ca854a9d6b128ca6b4dc5878a0fd22a5c71f0e36152c6e2404d809a465a759c56b2959379e1e28de69d434ed43818e6a9d1b00bc6f54e398932128c1a883e087bf47741ef4dc5835a1832447c3210eb900be0179186911b169c8ed46d18e121b42365c71d0af6096c365487f8e3e071c9d8487d82c2399201bc037257921a619087608bd33ba436b8efe8a0f127c24884128a0b0dac28387bb0a0a17a41bc83731d2517a66e2836d1b7d14161b585070f7614146e18e8d070a3aba2cac4a309220f52283c5050bd23f64283812906d616542da87051c7117a62f48505081617f62fe8dc31d5e0e3c75945e98a0e0dac09485e90b2a16d22fec5fd1b8a0dd46e445fd86f20df476045958252128c24885951c7a0f522f4c5070a0a04a4248849f0bd249dc81f8fd88bd30a8424882ad093e1a4420b870b0465165625184910bfa0f5a283c5070a0a3ad46e645078a0a473c6e2837f1d5d141628290a30b4a0dac2838e990b131eec2c2c1290946124412783d68a0f428c1b583910726141c2c4858502c23a4c088855124b6393a2c4c6d50b0e162436b886921be3b3a2c4c499065a0444248871f09460acc2a8865f1da1161e36a871d1d2e161c8e28ea28b0f1b5436b8e6721be3a822c2ce9316c615d47668b630aaa04a42c385950b09161e3dd83bd025238f40c9887110fa161c2dd862f0bd1161e0948585849e3b2a283d0a31d2604a493b9143044e46da282d0a30b4a0dac0948dcd1b7e38f493b87bb0a0a1624295852d0b0a161c6e88dd90bfa1a445c24505a14636fc5b185751baa1264196811109221c7c25182b30aa2197c6ee836b0f760ef40949277041638f40c985a51b9a223428285071b8a0e343198dc90812376436b8677111e21fc2f491c6911b04448518dbf0aa2496c6db8b630aea375424c832d09221c7c25182b30cbe37742d28dcd1b8a042c5b18555025249dc105838d1b9210246ec86d70caa19dc44687690b76471e1278dd0a147471c85152638eb63782851d0a30b4b04442a285a4a1671c742bc90b2a147428c6e651c78716471a046c08d003e0ac4251806aa40f00a4903525b8e3e1c7419694ca82db102ca6a412982da04a20bac71d0af61b22094c175025148e638e86f72389437e38e871b21bd47866e2838d1b91471e1c18dc4a38b15e421d86c8a3371b748dc51438a5a3b3a381c71d0e36089c381949ca1bf089ca4e46d1863e1b4275aceb506f23b1a851c3851d8d40d638e86c90d96107c11d886a9cf71a9c7804e39a1463af2435d0351031169638f871d065a) (ReplayFast.packedGroup 6 0x2cc0d14989a04e21624b6c4ad0956288a4a4c4e31247458c97f491d85d653d2481c127120521f604f80dc8e6b032413446d18c560f8a29cc2d70bf61cd221bc2d724bd10d6070879f10120c120e2c91d21163d1209cc1390b4a041209cc31b086e25b428f85190a22148c0e28a5703e2292c29c874b14ba18ac52986190272078449185af0b1a429a09cc51103e2071452b85390e9610d44c4800f129204e40f68a530a46144428c851f1496248c2d7811b293114e60f88435000d10de21b843503ba001a21bc4350a72147c28c8511003a003c29181d512460c7c43e812714a6295c3a78a4b0b5e16340538fde886b10d40f68922886b0cac198812714ae1c6ca4384bf28321a5c52984130b9e005c52e86d1065e0cc425391211c1a26ac51881ff04de0bc421a843704cd14e604b853892ff4adc372496385724a623f4c2e30fd114e604f8539131123d615f92988a7323d429c478b859a1a443c5493d859a1e2a119c2d50465247679e837f0716422247ac32b06621a5c25f841a8fd30ae43f4487d8e9614e241cc4bf0829207686183c71f391e2e0ff826f04651d6e15f93668d730af445745b3a2c613a22cbc2ed257516561718dbc89c346842704593865a0cbc8ec4539824e295a295c4bb09db134427b436f86de0cb419584ed1ea23d641b68f6089db0cb419584ed06f20e1485c44ed865a0cac85f837321a50e8e26482e7299904d63c584e8824f14ac09383a3065a0cbc19881350eb613d427684f106da3aec75e84a6826b0cb419585390d7204d229cc32d06563f6209ac32d0656165409a43a3865a0cbc1958331074604d427984ef1fb21ae425343a3865613d427684f11d523a9489f41278a56049c1b7c3a3065a0cac1b741278a560dac28c8511065a21f4093838506da0e0c29c8f5f11ea3d6a29cc87d0a56049c1b68385065a3d62093c87d0b66049c0e2433d87164e9a0e2c5b30596147c28c85110a46165c0e287ab11724bcc7c4894503ca292a0e2c5970b66147c28c85110a4639cc0f18944824f056c19584e910b21e8c8938593275636bc71b936f005614e42e783db067a20740e28121007e50bc4bf8127127a07bc41c487d865621f4861832d216e42fc295836b0a3214447a7837f11ea430243ec52b065a0cac43e891d217624de1c88f4c923b21f4195832d0a5642e448e90bc90fb14ac19583791eaa14ac1bb837906563d4c295887d123b0dac28c851111eb1c1432985ac90fb0de41958f508b6714ac196832b11ea16cc1b7c36f1e9a0dd47a7436f87020dbc7ab45b386d61464288832d065616cc7b08f4f1ece3d5c1b8887c8b670dac28c8511065a24741b683831eb23d7c2d98f5a923b0dac28c8511065a0cac7aa8f511e9a0ddc2d98f5291eb14ac1b585190a220cb4195893711ea21641d184e9070a0de41c890bd217216cc85d43a387120e8a47ac52b0656449c47a936f0b9e0f6c030891c926f14ac030892291eb14ac1b585190a220cb419585870b260e8c86190b706fe42fc43ed31b0b671c142d945798af24eaa436d4d31ce520e671b86652756025c390851f0a220cac0c986071ce6093ca0b8a16902f043408787e6902b12d4401936e8eb713d427684f11da63b5489f4703859a1b760ff826f1c1d174633292a88b271e8c8938daf078e4dba2b0c5a5121514d604b93aa8a5714ac2c984790b2614d42b0846b08ea1742368c0ff11e917462d28a3111ea383452e45a5865a0cbc26d83e08ac311d452945358b2612d42b088590a69158619688a30ac114d622885348b2f141450845358a6a13922cac4ef09e644fa2c9c32b065a0e9a2c4c46308ae28ea2c3c2cb0b0b1e8c8938551a6ea36ba295c52b06560cc42c285510825161619688a28af3454c9b74551882a152e3328097255114ae2a884510a562784165854b13e23e2445688b7061639cc49b8a01223e4dfc0e889628a97152c2a884b70ac21ebc0818101137a5344472456186560cc43d19127275638dc04b86650835152e228852b13c214d425a89eb09ca152c42c455188a214ac4f08535059612d44f3846913d6139412e885913e2152e3d18e7303d624da29ac4c30a5f0cb419783e08a5714ac261832d241d14ae25a832b0a5612e44f5933909c914ae197832b07a91416197832b097a0f521f9c45713cd0e8e196832b071e0df485b439d8ae2150c80d9198808301041c88062866b14c42cb424f8592177c2568728805f14d401742398ba22df41f58b6e82db170ca32860482af055c5bf8d950b1e35420abc15716fa162c5b041578b1a16446a74137a2d212ec08240238af221b2000c0231cd6000409b41298d7e1112000c1570252000493b82a1055a05b20abc2b300463b520a4cb871e463b7a01dc2cb22824dba01bc2732325008e09480010046055c01b824f1d7100de01b80010b120e7409b403782ae08e2011c157000204a41278dd11cf2055c0008129049e37bc011858916c61554282813707463b9401b8eed0aee396c0b091d2806f04a4000824f02ae162409b83a31dca11e42a880371c2200ec6e7814902c2034c72d8e2306364aaa0a4c0470ac205242968df0856713d4368415780022d8c1f980010b12055c15983350a5e14ac1d5452f88ea0eaa295c71b08f2498a159c0010b12055c1ce81371b75055e0ab8001026e0acc5b18e7507e7)) (q (ReplayFast.packedGroup 6 0x4261bd855b0002391c29886d50b3221bc8e084ff1bf9014e0188ebd008e3b841bd855b1d120004723871d0932127c0298e650aee042444b825b0dda1b4c6f08eff083e058c9a8923110f10426007871f00623af40238ee100a639942bb811306f6160424c849f1e02111421186db1a9219f4386405386f60004723853102be014c0848f01269e48c4925410980a60004723815f06f6156c2988573206a1b54413814710de08ec8e08358808f378474480470dee1b2c73283c300623af40008e470a620dfc81a85731dfa01461558ed4808f0f0c0188ebd0002391c7808de1004e011c1bf81091c564744028410980623af46f0837f0002391c0138f010786156c2988581064a042438d816f1cca15a490483350bd2048c316823b08123ecc4358ef70f8e1e5c35386a10eee14246b085d910bd048e0188ebd06fe000472380270ab614c420686a30d5a048c9a887b923791a8e43586a719b5048e0c985810bd21b541bf80011c8e009c2ad8531064a042438d86ad0d464d4441088250eee4a1c43a81230bb20cd41058ef70c5a45da206c71b1ac21aa466c44098002391c38f871b2812064c20487f91d5105be0008e470a6200c475e8e8904b205bc1bf855b16d22d1c35b86a9246a4d421e1c0011c8e0ac60b18de080630f644d28ee1056200c4774921d081638ac70a80d31bc100c60188ed507223782018c9a51dc20ac45008f010002391c204840b1dfe385441e87c300610ac64fb8df31daa3aa40008e470e3e128c248871b07860ac41ea840d16ba064c0f789750c1927de7548de1070a3b524d2c9f71d5226941c08ed4934b003c5008f0113ee2694774856f0e3e1c745048a290a4d28262288491093e150420949a58002391c75485590db60e1c4d291b893ef28ec2b78ee91412280451d857d0ade294c7808ee90db639942288499054e0ab424f8e2b089209b4213824119d603544fb870c947711445008f010002391c24c849f14763ba42988a47269e21bc3e28a571c56112491488a91cc9295e5008a3b148e294e6f080011c8e3c047748531269e21c43bb80270246082c06c860f1c29291e51d8a091dd128ee007871f0e3a150c2938a291daa0e3c6f04a299d1205ec48c4a1da506488c2094a09871a3b52500cde11c6a38ac744923901ae3b824fbc4111c290d662b9871d22a21b4c20f835906f601dc77443d9801e0004723871f0e3a37840b1815d1dd2399408985711ca2149c2a18ea91daa0e14158cea91dee000472382b109460a842488df303620f640cc8f2c93c30ff4234841293bb16d42b6811d0b6125d6305854907a925b638d87050eb9258638d90de926f002c90d43c7926e0f1c7cc83c11f290f1e1e283c7217d24de8738fa10786431a485c097223123f60ff835491d720146f448e5a246534246fc4af11a737b4446d1a70e9d1de68f288588ee71e046f4474f857a0502126c1f704991696231842487e70bc41f9459384de46422c4c4c71d55158623185b28a5f0bb43b944e189c2405228fc09701d914163a58db087e709bc95f437385de37021b8d36902ba058c83e436f85da47ca196cf6702ba41ba007c00f065a0f8a197c7790e510cae1bb89368273453c979412785c6536a007c00f0b2604e2007c32f001e12bc19581270c223b6c17782ed01fe14ba197c4af0656049c263851f09cd0cae2d281270a0a1844195832f13c223ac1b782ef08a212bc95d432f801e0cac3128127098e184419684ab07d623948aa93052576231422887b501ea02a4a0783f28657049c282800f0c22189419588eb11a612ac17692bb08a2223423188fc8657049c282800f0c220cb4197930505de23143da83e109ae0cac95d84ab14750cae228888d0b11049e00781270ac20dcc4ee412786e2003c2b089dd0a0a28a425586250b4a25d448582eb0656190419688a3261e049a195c5a512160cb4197832b074a11440d180b307c2135c52343719402141451483eb06e10dce3a7812686e3003c196832b06e2191c86190d706e63d9a2b0c00f0a0a28a4255856111be0fac5008649065a0cac1d28451120752cc27248df8ac2141451484ab2966139a2b0c4c90ac1147e007861110ae447c28f473385d23b6a2d9c5b325fd14be31288d28a475204982451f8e860b8c176862512c110a617093ee801f1414196832f23b210a409c896d0b4a003c22886111206049c28cc2ef2575144698c90cc8853147c28c852f09a604e426b84c3091618ac2d2800f0c2210a419081048853114428f851111be148c9a582d70c1212bc39986eb0851237e28f8511261e073c30445238a32148c3648429095628a44758a1d1c1a2822214c32d09ca215c891911f11be29a4514842907de435a46fd2bb260a237a214ca6913ba28a44858a47222e0fbc21490f293e30b5497748df85c6237a39cd3231ce50cc61638738824f049c53b400f8b4a0cb419583a70c22003c2c9813906de23944fb84c90662215c88f930514010cc61b789f10b2604e4197832b1c4a278419884a907a90cc623184e4801f0cb419583311146003c20a4a3b9b82282200ec4c10c0d003e00e800f06560cc49194a318d2253e2511c2b926cd25262578948942f44946f449eb88ae46d21b8c32d065627ac98d837114230dfc7a749eb865a0cac85b833d21a9279e17f8104937b20cc42e49ab88ae) (q (ReplayFast.packedGroup 6 0x3e8c1e28065008d00be71e90c91f460e1401791d725a9011e0cc87bd024101060f781df03d6010487b8653220901068748031208e38f48648f6d07060584903907510264a9c8e0804d21b900c60b18f6c8047008c01884a309321c6c019864b07c900d625684c7065d00ce27a88688047018c020871f008e044c0198035029204740118050806b00d40ad8033008e018c2c0804100b2023438895031d69023600781130e3e128c38e84990a9a496c1ef405980660104000871d05421c6c15680590a9a1044117869a80b3003c019804104ae000415682a10462324c0918039008e044c02c808d00aa44ba046c257055a01046af8499054e127c046844904ce35248488cd6811b095c24c804100020ab415082311926048c04b871b1aba357c01a815b008e1c7424f889702ea4a9c6ff8afb1c521e849d54059806a011c008815b09461264458940526e500d600780330082011c089814524b6153412b8063023a000415682a10462160401a87111926048c01c8059093e22a424c808d089100d60208145006a38d470c80d71b7505160208147001e018c2988041008e014412b871d0e3e044c01981450a9a149c2bd80351d0a39a42118352828b003c03185310082011c02880350066095c089813b0b02000438f871d05421264156849f046205142a485270aaa15ec2cc84450e2221bc6a48b651abe324c8e084cb029a39a42dc8cd708460ba41264145808239e402080630a62011c02882571cd2482443887770242378a01ac0411ce100ce0208e7104ae011c03180410066051c73380511cd200d40b18dba80a31c7424c849f0daa225c0a440358a62014490440338082000471980470226496c12b8063008200c42948e671b7600d40b18145006619443258e791cd639f41e08557253500ce01a81450a521c6c6ac887f1cfa155c019903b25363a0443885470eee39e42f384f8828b18b443f8e7d0aae18bc0198e790a8e3a02023c06300820514023416f857e442c9af411d8cbe39c2023c0630082000408e803102de18b43258e331c96011c6fb416f80621c6c43480310642018c2c08041000205f408e871b00620a84156875d169a05bc9cf8b3c82df018c2c08041000205f408e8b6905c61c6c5b382bf0daa13740b7809702e20ac45a381f721fa39c472583030a5a15744028599223e21cc70591ec8563018c2c08041000205f408e8b690e362d9c15382ad04ca1b0c34e872316bd05c638d804100c604742c0800102fa12d45b3416f80c61604020800102fa04745b4871b16ce00c415082a709220ab424f822f167a048c332817102de09945a382e905621d5c5a682b3896a45ca158c0310082018c08e8581000205f438d8b67055a0a841178b3d024619940b882a7093e12440b78265168e2da417488690ea61d545b08b4d055712b48b940478a62011c73e411d80020474719425b918e1e049b342578082051403141718e3a124438d849f0d36153420a416f8dce095c20a41459f7e39c208ec15f1c9502e605c811d174e17745d6411d8bce177c64e40b999422ec42f08cb880c701046dd80b90062194c031832112d9018e02080011c6602e40188041028a05c40ad816f04b60aac2b780270ca63a047258045023a1e1c031411d801e14ec38f871d0e36459c3bb844d237a399c0c98543023a149c73c89ed0bbe27e2155c0271cd2392c72a925484b702e401886530e361be4447416f808239c41c78e6a828b194c89585b513ba1be40a2814702de17f41c7838505023a5a0b7c491093e39c40b781738502104a0b7c49f093211142488e851cd2108c5af80d702ba104c70c8e4b00aa0e720a3c0011c650516000803f0ca6277489581450a860a042d885710bfa051c0ae8e4a828f0ab4153857104ca127c24c844516d22d7c8488b46828b194c2da86f92256141a091c0011c663a041088e06823b14fc32686068173010473a40539cee475c9684043808a02e2020c03100a6010c02094ce8213472418140478376012c0a240418e360c74325875d12c21b5437e86f1094612641f080010e3e15d431581b30212011c0208ddd1b6636ac6db85590a62012c0af82f280830474298802702c6048c43780410f8a36b47274123904e16642ac8e60808321bc43a87c504d636b40208df4823b00047178e411c8605846d691d51079011e0008e3b1cae3b9c6fc8567009637340ae8046821304247638ed9071e3732084d1e107220e4c76040538062533c325887e80a30c5443840438062010c2b787070922127c159817b1439011e93d80b8808700c4383871b295a191c021403187b2011c0188ebd1bc20de476a4047808e3ba40188ebd1d12014420f810900a639940b9817516d239ec5b240539d12011c774817b00a5042637a870b1e02108c7704053801e011c77480531dfa15ac028841f00623af40008e470e3e1c7448c8b690a4e14a42a18ea9062a1f1c7d9823b0d6e1b4c780405380621844a564051806252b40078051008e3ba40188ebd1d120004723871f0e3a126424f856b02f6246429385290a863aa418a88211032399444e844f023a1b2a028c0471dd23a240bd8b5e808f00c475e80011c8e14c40238ee106f6014478084230db60f0c1a940518002391c15880531dfa00c475e80471dc23a2408486cb1cca00c475e80531dfa0004723853100a1) (ReplayFast.packedGroup 6 0x9a633982688ab32044171866f0ab228f2337c81105c6149428d86c9057a044c08b8111096a380441385270cca19bc04b8983046e0a64080949a902329cc53784b5022a04442dc895710de449c9b788110b9e21a44cb486f857a21ba2dcc2bd0b7221be4038de910dd16e625a81110f46449c9d58daf1ce64dbc71b8811012e06645128665132e08d418485b904e2202c4fe892b0fa21644030816a90d721ac52189b5222a2014891904110df0404483486b857a045c08882e30e9e2014403911f0f46449c43592b1147a00ec41393ab1b5e45142e78665012e260c11b8e5d05a6281403a894090d728dc70589ac90d30b4c0d8485f8ca63d2a42ac4c9236120f6a508804904f4f1c182482588c64c9a410c46311bd206647393051449204e6e089c68ff30cbc402444d88d211323fbc4c908c612b427247eda7561f1604b912c8f8726c451e91b1225a11fc28f47b98d3a3b723d6c00d002a006c00c945f11064fa23cbd2ff12f51dce38b81810c324b123aac33f0dff123c8d946fb88fe508a21fc43f08f91bd625793268ddb0c1495b86e28ceb19d43a746e781f6483a36dc47525151b5e23194388d831b044a9894d0bba24e2365c7430c62139a360c6c114c2178450f46c18bce177c50946738226005400d811701924f8c06642f589a60bd21a9d12706a518be23b928a8b7f0b84171890685eb1d4c27b42418226045c17c80c50d8609b2108c2410202040c108809f12f2235423b844d1306534489188050e9e265a108c2410202040c1088753013e25e446a8991132e262c15e82e1096a4b5c49782f5260a1dcc46342f58c3207444ad42418206040400d800d014e084412082f513aa236c25a84b72552276433282ef279a53d44e342f582020bd447f84e3120d0bd616182e105ea13bc27a8de90d464a6440284b50c5e528451e42f585c2040400a801b05ea11dc2268a3d019202cca7a8fd30966116c50f85b913f1113625b84ec85eb0b8427184b529ea0bd45214313896e11dc27b42f589a211c494b4241842225e446a8991096e4eac3d0912329a2260c2e893cc842311dc108423d8e921132108c01b001a029c3a484bb0d1206de9338416836b1d2473141858a42144c9a587dd05ae1822084c4bb1b8e17e497040c78d124f32033c211022a04443508067030a25e416e80c722961c6c7198991096a00eca6d85cf033206c449740c7818e019c350818512f2006c00680a7132e0bec4ad82bd01f21c5c16e8113036a02dc4c1846d036e03547ed81091f5506de16e905b1f76042611e8108836b1c5c16e81131fee3eb40da81bb060208fc40240c78d42019c0c2801b001a029c00a80c711aa02c47e8810508ee3ffc06c8f18830b1a84033801b0422045400a8117030a0ad417a80c711aa02c41899002830b03fc00a801b018e23540588e1882473a248a54109836a0422033c09f0036003435080a71fca07dc00d800d0d42029c10886d50226045408b811102460ad416d809f058638147eb8fdb0d82090435184e30e9e11fc4028807223e101c3d187ef0e821d0c07494850d6206dc2df819500ce14ec33988910309090636094f30226027c7ed8e05058607dc18989c704821e843f68e9f042a12a4a23424186260b6c891840726ee236c17d824112bd1b0616d862f0d460c4c4ec46a38586519a317c4af096a29643a48a728247381c09186fb1ce203646dd42418a42146c0da81b710c23ef2108c00d002a006c07186a1014e18bc06386a3042223540588e168423006c00a80e30c5e031c08981111c9238c470b8e03048208447418e7f0dce3a1a351c01b0c5e003435080a7268625da317c2a501c6044c00a801b022e18ba350c11702224e7a340c76322d119f604f892e8cbf281450c89c11c022892317c26329160992310c2f7039917f602b88a28bdf135c1ad920e8bd34db407a45b9896e0cfc8b58475093a10522cec2df110516661718cfa8283050471488048aef503c1f180a90c22485a2b4c45709c9157640383088ab7115c6eb4559a5621dfc3a74557895e37b22aac2bf25b114c61ad84468a5b173ca0c4527857a3ec43a745078f46449ca3444ff812e542227cc4170c1e104a275c3fd24290f264de83c889c70b8c251c2b9096a519a226c4bb251510363d19127275644f439341af85aa1cda029c38500a506a60d481af0569102625b94fb09ee1254307841687bf247c4a0811b130500a60148385008a4d021ecc09f244203a21e1c5c30aea00c21cec2bf1bd10cbe267832e86ff22b41a94359866a00ea1a9d36f066b173c72e432f85de447c3a183158c2239b2179c4c90f5a138a007c00f27750ac60078854855b003c82e426b801e17ba12bc00f28790936007926082fb003c5244175801e19f20b8c00f27e9053600793f88293003c9504147801e1882042c00f010905160079354823b003c77a408d801e1b02031c00f0b390166007932a80a3003c275404d801e4ca2023c00f23d1010600786808063003c293401f801e007a017c1ef03be07ac31690e9005e43ec32790f7008200c48238e3d21923db47d1838302c241d485092a70fee1bfc86e910322021b5c85140419eda43dc8748fc91f460e4496a87870f0a09ac8b391c110ea40c402690c921ba38f4953904720ea157419a402fa1d207bc0f58fc900823db40179047004e)))) (q (q (ReplayFast.packedGroup 6 0x6ec79d902320de3e3c0cc92cf2102193c83e498ba60a24aa4c1d08120de3e3c0cc83c5127125ee0898111210641540ae8f7c92f30b2497985e723ed25de089811111da23c40ae908103323e3a478cf0903323dea476c03f1f160f1482948d982260444328864f06e30dc49b4902302c2413a033c3b31cda019c77188f111b223b435b94ba82470c8418d8e87024525d688f858892e3044c08893691e763c4c32481bb1ef9217e891837e8927044c088885f1e411246248849322951efe25b847509ed189688f9123099e189407a412386420c3c18b81228e2302a49f24663a246447ca0d8625a5ba386a20ec3fd08d211221f4c4d128550ce671e87be83b30ce41a68e20831f0ff423684d706c604a2061c4b705e902fe0ec8dff017e030c8b2947f05f618941fe846d09ae10740e681dd055204540c6818f003e198c71a86bb0d7e0fa40188175069a123a331c3fd08da135c222836302ea198c01885a1069a1c44998827c883b107483544ed8ea613b24b6c6a725621174856496982560932040c04900ca02024b0c3c1278a18c489d495b8d221c3a4a9c2f92295140e25f86890e8e4ef42fa85ed0e6e1c3414d859b0a6e00c2066c3ff0a05002e1fe93348013002c00480cc925f131c9fd424184824bfa483c1711bfd23fe15e91b491ef0d141d648d5857a201440391230f46445c06a80ec8d373f740698f42892f125c34d41a9800206a2084c74d02110cf61c1833c804b0b5c01248d1896e1b6a320c64122ad031e25f80c68b270bc42c948c9896e2782458c0011c8d0836160820c913b0b2ca34413f821604fa04dc2e50135225e1729270911f1c5c962411d85ee047243fc2c32829052626b814890f30b7c80f423f8e2e08fa135c14704d5091e173824690eb00048c5487385924ae20a2c273028921c644a924101ce03941b2801f069646fa102c2050cc514c61fe846b0a6121ae38d942690d3539471248138d5209123dec02d0f7a46f205dc1f70175203e29e80288e6b12cca6d46cf8a36144c36746d38c22020a012c11502220092350c4c726451a6e24e83dd08890e6e1a8839a8cdf0a0c790465f850a0a0c16a90508c430b8c16f89708ab30bdc13643d9857a0f62153c9cf12be18644ec42518dd20842033c113022a1882012c6030361006614c8115022206c4290851b10c2020c1f180190b9e07440f1831105b60a9c15282990a26044c08a811105fa019c2ac80250b5e1d8c3ae8f2109a639b427a872b04aa0944142844906121bdc32f8807012e1e8c2dcc2bd096603b22acc925121e152e465892b04d3133c03ec80f1d55009616d831103c607442e780190a42146c43083e305fa019c041881b0a26044c00a801b00fa00942d886ef06b61cd203ec31105b6148428d8513022614940888f2100fa1c2413983091e4a084440287612246447c3018413001e0d6c2a5826911a237044b4454b91ee3704519426984d24dfc22b8a5884d3290c2c48a2c80cf257c48a89cf11b6276426786191d56230c462877d0f6a18e42c789b906b6204a00cc1d103c6148428d886106220b6c14c82f909b6040407c83e510364c743b083b30e5600644af806712d500660898019122a273c4cd89d9139627041f7813d0c3241b200cc5210a36144c089800d002a006c292801900ce24844d393e91496296409e84b30c323fec79b80d30a4d019e15e94bd012e1bdc13e8067018e09a227fc0a126090f9e26282cb095a0c1ca5e9173236a46ac40380970cca114422987a3224e106448c8daf067e4dd448d42a190d2152c166893284d3268c8d4855a84831e8c42c855a8447114c6eb4107820e11a4111824104d20a841f381110ab213fc53785b912ad13fe0888559136a0af416e936709fe209a1f3c24110d50a8612081070a26003400d85250d3609a4111886884d3041c1fe887309a20af41828805020221c2120c223020e0844350829f05420b4c120895310e6134444183e7143d0906083822304221a84169866f042204443a9855904d20b742df8241136919be10884d1022215646e3866e8447088c08388750da5088e0838513001a006c292869b0202041c15e85bf060a201c3d1822314e6209c3e193aa8447041c15e8305100a040426883fd1c52088c47f4875842209cc10884b5057a12dc34893cd0a0e025c403852726ce26d23f6c8070cca1e8c3f6487385c629ca438c8ff1c5229ca3e1c6650f891b4e15e821104e626c416e83050422041c20f82bd100a201c89187a30d221f0c369486f896e4a2a337ca2510da255a29ac535046d088e3378221044644b2435c1070a26003400d85250d371a6c053912c84d304442ac826890d30b4c2a54811a53e212a37bc11702224a3a375c6f70dd608d2369c10111fd13fe332880709fe08d2134c4b514ca4b5c134854b822e0444118854b045d09a61698956820f041c108851b0226005400d8525022e09a436982730d420a6413181010191156617182bd096a1562337c2e3102109a6083821104d20af433781010b7e21a4948890690d30c14402911f1c164a6446c4811857a045c08884b5104e491c293466f820e084413482bd1346290ca03810111d91566413926b0a4d09a6089827304d1041e15e810710d620441718559119229ac51b84cb09c61d3c01d8827100a14cc88f874325d216ec35986af2261) (ReplayFast.packedGroup 6 0x243415d8307100a447c290851b10c20bec17b806724de244c9c9891e8543003c0c282a1054e07440f18915121e0b7c94a85cf125200ec48a42a7801e144c290832d0c0e4a52150c00f065a148428981e706320c44083c60709221592007c321001e06141968107001e061419681d103c6243c4928915123624a4128c2df0423177401d41078422041c3b04211922a249c0eb88f0803311ac275400f865a0614108800f0032040400dc60d003609444e7895f13820cc44994251857a1884183401b900a447c128801b142628942c4896484a325344ab85891259006e8138806803306140eb94b6801f0cb40c28211001e075c48a891b121a16fc441400f865a061400c8211020a12ec12882db0e92148428d862b0a26003400d8525054e0a8427a83e3010650640538415001e0d6c3d689cf12660cc44af42a7854e0af41ef42a191ce270449c88190efe10a2128c5210a360cb4315871b04a2452c16a872d05410f7e15385bf060e25044028807223e1e8c1ef8e731426239c9838a2487bf2534466930712ad0a8626985210a360cb4315800d003613d41f280a7298909462698ec28423006408a811105ae06c200cc5210a26045408b86050c12079c00c81d103c621ac4878925122a038c2a541cd8a42146c1f1920f10c21264269884f22950616196818502b6148428d8321042207cc0e682fb10c20bdc0828e6d04a21d24360810713aa249c1e8425182b6146c2898113022216bc33741cd82b60cb40c28321042207cc1f38113022a04440e6861104a237fc08087610ec61c6c150914b0d9e1c2416a87310e5e3c9413e85651ba60f7c18488070f46193c2dc8e730cf9193e3cb8a0c84a3056c28d851302260444082864f020e1c6c128914b0b5e0b541428f208c9f044c08a89cf1266236c4ec921728b202cc3d088ad138e39cc42589c127ae2752108c185065a006408a811707ce21ac190876103a20cb40c280190642148428d84d3042218ac92843e782b6044c0888e3f0d9e38b21efd13913950a860ad851b0a26044c0888f210b621c1437784eb0ce508460c9815b0a36144c0898115022e04441ef8e3f1e4221ac2d7810704220a844ea43df82b614842898113022a045c08886cf1c5a21ac30281b105a608441424185830a044408983710a360cb40ad8513076646cc2d84185865a148428983df0c0a056c196851b0a260f9c0c285ae8847418c335902a87cf044c088837087bf0f9c1ef81d102b60cb4290851b022604441b882810da10f9e19683df022204540d882d30a36056c289811306e216c40e88521001a006c1f380a70c56020c9ac83e287cf146c290862b10350f7e0ad832d0a42146c289811302220dc42d785b10daa0dac1f387210cbe3964260888f07be408c81580770e021c2c82c90570e6e193c32a8567062e222c0f9902f1f163edc0d9828100ca49f481943df911e0f9c28d832d02b6144c088811306e216bc290865f1cb213044f887210daa16c40ae906300ee1c043859087210a193c32a888b20ca17bc14083df0846419a447c3e70a360cb40ad85130222044c1b885af0a42197c72c84c113e216c47958f4b00ee1c2c7bf864f22f217bc14083df08463d7a32fc3e70a260cb40ad851b0222044c1b887dd0b5d0f9e289832d02b6044408983710a42181c1f386c107b6159414088a287cf044c088908120a605747bd432d911e0cb41f381eb03be236432f892d12ee25924a2c1131305223e19683e70226044446c83710aca192440d465f865a0f9c0f781df0a26044c006811111b20dc44b8864907c625ec961888f0cbe0574327929320c52506496888312c9249e4998075138123c64af893313aa27040c082c90bce4834979432d8c96206c32881f103d61594196874d020e24cc4ea886d13811eb61848805223e1eb4441892d12ae25049c8894e8f5b239c5028a2526d62862306c5210a36144c29289cb128a28342ce896a865b0cb4249c1f102090cb61f381f103d607bc089811101c6136c3068101065a192c32994cf24a23c843af849305b2254c13e44938a42146c2898525084209cc4e587ad12890cb61f388d909b607bc0ef85130226003408883710c920f8c928897b2586223c196865f0c9e4a4c814908d09260e144b0488f822604447db902311da06ec4b2465f8222044c1b8864912f623640f581df065a197c4b888f11259197e0ae838f21022584832464f8226044483b904902ba3dba306c3e70226003400d811111b2513c30683710c92206c04183e322d24b0c14c82d5246e029c90e84148c1b1c6c0f881ef0226045408886530e8e197c79043e783e207ac0f781df121e243448a82df057605e41f381ef03e224540f5890d03be243c2ce944f12350f9e32781ef03e224540ef890f05be24a430689131ba6041c48f83e7124118360f789290c9e447c493892b09b6077c48781eb121a06040f8891505761484289888f1c16184448f83e324a20d6c48d860d020224642f3892107d643c2493c64f09b607bc0f8891503be243c16f81eb121a192c928891b124e24a44c8c5e7131712c42aa49278e8e1d34495892712424e4480a891f1ba6244a327c1ef03be243c0f5890d03e22454327864b103619442b2859d1235193e0f788cb03e224540ef890f05be07ac486811302224fbc4029123223e262c495937900f6)) (q (ReplayFast.packedGroup 6 0x8f64b381d112750426191832711c623a41f683de80c7042431685e905fe018c080890905c608f447d8e010e9e23bc40387a3089a1d7433588e9096616e435180970866235a11ec063020211d41e7823d12010f3e2f480630202242425a86cb079d0426031810111f224242f4806302122404360847f0d97132c30688ee8d8317a433ec71706520c9c25a87fb0ce7201c3a741098bd2018c95988cf05c611d4441810911d1188615f84b10c4119be1dd80528cd70cfc9fb872b07b5197e171864e86330c8c192835b07760c6485c834700a5193e194832509961a9c9f992b08c7707fc9be46218bba200c7c442a5867e0a9433286fe8c1b0b8c15f85270f86209a2f4c1030bd1181e41983cc8bd3018c2dfc10111b913b633287290b9e4972219c6972259018e031843309da12ec23a89db0ea24a2a276c43300c611d426982e109da370415e8a45060a0d6c40387a3254a02a407a847f1d3e03b41f089990a43025c34b94c489db0af450b443380c614843a487510866274c38b8475078213b44e444338a42018c3a4843308ea0f0429e8a1b1c02281a2a5c603252914f61978525900a1d3a290c06309761b6a28dcdc1140d10ce23a806309764a2c031875108ea0f0418fc31f099e1c5c194832713921d3c2599316863f133c1778717016612cc133c329064e12243db80f480c723440788329064a0c7c53a8717099e146c51f80b309da29b43ab875313ae298ca6889632726485c3d89123132626cc30c915f100a07fc139896f086610a417b869d12aa4644133808d25b6015449b943f1bf6018a28dc31f14ea144e23a83c08a2349cc9ce4503907a1d3a215c4cd29a211743d8915f06590c7e081831f099e133452284fd08ea276c170842a89fb0b2c3ac89db05c2209c3f6839c89db0c9422e82b1082912661fe8e29093113ae194832709371ffc24cc8050739124617085e887d3289c50383e925d10c7e38a847506520c9c25a82cb0ffe1fec3d08805115a1ebc9d58e9f0e4e46c404b8665063e12440598de9225a2722248d41b01ea0b844ed431f812e0c7ca0d8999127a26da18fc0d501a60c7c7a1442d8ffe23aa215c2cb104e0c1401d8665100e173c3d1925d2756025c8968a350bba281a20ac329064e133422e87fb10820cb21f3c5dd26dd0f7e2ee8814879f1c54194832709120f0e3c0946087830d6c2bb42b1856221149b5438b899a0cb442387b706e50cb61948325016610b218cc4d925490c5e2b783e2862311c4276423383fe08ca187ce9f271e44ca16dc32706521fea158c48108fe1a9c21542a78572027c2e980e8854b12f4954809722910a862f8803084d718f445d930484af12ec39d41cd9ab2353c75b8d06837f07fc8e64185901a20d4402911f05c6131c25686cb1d6d05f60808afe82eb134c27e41718ada1bbc2d6400d801a140a0a6c00d120d05260068870828f00341e14145801a0ac2091c00d04d504860068256823b00340be4117801a05d208ac00d02e1044e006814c822300340a44107801a051a046c00d0289018e006811c80b300340464053801a018a028c00d00b101360068050808700340264041801a0102018c00d0061007e006801e80530bb44b640259e4e009483c815d1ee100960b1815f1e6900768d891252229006e25a942c802b06040df400f80ea4a8c739400d8a42144c1968185001e00940f681e303ae003400a801d0c110056089811107b6010c00d8a13138224e44b282bb05be0c1c40287e10052420400a9052805306042ed8631037a014c0cc8f2b005240ba029cf8b1e12203c7cb401b87b604444768945002a0f141e08f96802b3f3c7bd8fa921a2012c029400d801a144c00a834f001e2344196802503c6075c0f6801a810b3e4c84d83c5215d00568d680250a420cb41d981d70a360054315908e803b00748bc40439f3a00fc7e190c321e2019429e8199103a1ef2012c00f030a0cb428d8513001a0094021834f0b622464033d0cd0a2243b41c58f6680870614007832d124a0094033891b02260dac042892107de41bc7ce8fc31ece010c02580650ed61e1c3c287770f26048403f863b099221a2042c00f11a1019e48d8111007e0fb41f7891911a22482012c185065a003c28d851302220ecc012803f1e56019c1b583910b62413a033d1b3123100960c28025121e003c19685210a26019c0428929235e2454187831703ce041a042c025065a003c0424067924a201c0338929010b0f3c09181f280cf449c3d1884b275621fc71b890d012e244433286f6804b06140e881db121a245449582bb05c60c1c4028067004a2482033c101065e232a012c185065a24940ed891503a2243415d892b05c60c1c403880d106a1e8c25794b5223237b41f8809708a2502c48c400f8642003c15084c1076606141968565004a24540eb8067004a061448a82a1001e13042b29179065a146c2908861054a075c1d980150229009600782a1098245e42b283b3065a148428d8015004a075c04282a510c204561f281cd1cda423c26d839f0ec60bf413b93d4810b00940eb82a1001e13042b283b3065a019e38d872f2296126c290851b0c560f92012c2a1001e13042b2872f004a1c6c0c2832d0a36144c08981150a4a045c0f9890d057624ac1718307100a019c042945901c6232a033c18512560b8c00782a1004a) (q (ReplayFast.packedGroup 6 0x31a2f4c06314b6099c4e682e3042110ae031842b14aa21b4310442b8966018c13389cd14b610ac3d188070bd2251c03a81268bd3018c13389cd14b60b8ca4f947b130d10ae25980631d3e39cc215451b80c6099c082438b87fa520a133c06314b61c5c07f88f3099e0bbc28d8a2f01660e2c133845d096a2944a438a548a37018c28d84b509662954507871b0291146e03180ff11e6296c17784cf0e2e0ca4193851b0ffa099c3d088c5015202c474f89a9130e4d741f9410986520c9c084451b80c6296c28d85e88d970d24900466b896601d417094da8cbf100c934464f8bee1552310c1eb128d17a607f88f28b7f0d6c1d9939a8ad7447c28145518c224cda28dc329064e1c5c2f4441d89b21072288d3211dc5140e1ad87430e82184434e851087930c8c19384ab07de0f2471244eb891e0f5224dc457147112668d3875a88830ca4193907f05de11021a0d475074a0d04083442b930e527c4a3442988d6125a20ec05301f90c662358318882b0fbc28d43dfa8864bca1ccc329064e1324926439789b21c6c1fe8689234a11b4a2e43598e96276a158c329064e13941248857051a1ffa124c329064e46d4149924c846709cc11941b5827a0922073c329064e1c5c26587fe80c7039c08189db0206018c07389d30b7e0d6407389c909960c9c1948717036a270c25987fb0f5e0dca0dac0e708ee0ac40da89d685630d6407389c909961c5c194832707bd018e073839902060e5c2df832501ce018c4dd845905610fa604b893c87330d64073810313910e5e1ac80e700c626ec4e484590e2e0ca4192832709961a9c42143598206039c4ed80e700c6040c4dd8329064e1c5c32789c306b2040c073864f13861c5c03189bb06460ca419283270202237425984cf0ff61ffc41487a11ce624d40f1891700c20e5c1cc84650b1e274c4e884b706210d661f689d10202237425984cf0ffe1e844568e73126a4acc4eb82cb0aa10d5e1da803082134eac25a835681cf13ac03180e70212040447182e108560af418289e5100a13441fe8e2913fd050689387a327561f0c71b410989d6039c031846913ca10ac1f440e78202039c228810909d61b54234835881cf04240a080e7020223a2073c0630046042427586d502021194073835989362422073c0e711290cb6268841c82130b84275814109a604241968a1506b212dc27b874d144e288420a8499140d039e07280e706460c947588e9506ca0d2c00f437f865e0dfa11ec7f908510426078823d02120cb615e806309d6008c17086d5060a201419781490cbe0cb4522423d86b213ac36a862d0b1613d4228823d01e215ac2348621065a214c4c2809f0a0515ae191832502ea438485e856b10a1140e8c181cb08163fb21acc451028211a4335423d896a08f4170835889d7140c53882e30282140c50d810111f613ac536832f100a51ec214898f12a21b0634b88768a0705042818a270972140c080806313fe1b0422d860d14891b0648482e1057a0cb4522844d0e9229d428382528cd70cb4503450382820404281866b11d20cb42758a07144219f63a4844c8cd719ac28180630c1a11dc19684eb036a28fa335c503020211dc32788ef0996398c3a4867d0c41193e031860c8a0704040a080630a0623a4471845b11de183601181488a07114430684d10a051836228814100c6183427581b5147e116c4fd44eb899e12d4275460d93be116c503444184ce109c70d43df86fe12d43ff4395876612e407184d31bfe39b4907862906d2110401184a6863f0d3c4644141863e0e5425b83df0282193c533414187be0c7c1ca83bd00c60b8c080866b13de23e4306874914be105451a83fd0d8250644c684d105720502360c72b1192208c896460d8c1a19ae1ef84b7063e193e3a6928a8c1b0e541ef8853131a0b8c27ec4b30d45105622c864e87bf040425b831f072a134c33582f509ee0f7c4848a7514e21c54258841509fa29121efc0630e2e183447183df13f5183618f84d30c1a240453684650a061882306c4b10c1a133c365460d896213ac47d84650c1a126a275c71709d519ae53388f914c61c5c1efc4cf07bd197e22d846514710c7e234831f148a114419681011211188651f832d120117a626787fe863f114418f847708d2040424dc8fb0cbe23ba18fc469063d0f7e19483270962126a18fc2ff063d0e5603183df0bd2114423b846906460c9419689e514720fb42c58395260620b22f4c3df01e20ef4084451b86460c9c310432d899a0cb43b694d0885b1d249a543df80c610b4259806306460c941ef81011202242447182e30d46235c37488fb0b16119428d874e88670b8c351442d87da0fa608088e287bf0c8c19383de879f4884739410982120f3c3168063057a10b421987490bd20fa438b89ff14e20fb42c58323064a3ab474881cb1d8917a63a482e100c60c8c19284cf13fe29c41f6858b060a119428dc80b10560e52219c2e1096612dc429843307d2130c27b44338e2e1a8c4cc442d885a0fa438b8a74885b133c53a43e989660af4194832708590f3e15e83cf099e289a1e7c2e1060e2014891911f05c203d405483e9083e146a084c063021212d411ec23d05c20f3c2ee82bf0e2a0ca41938433235d08f617092d7079e177411e4433a2e6201440386650ffe1e8c26680ed0f8a281a1e7c2e10aa9) (ReplayFast.packedGroup 6 0x121c34b94190832173c7bc424985aa173c395824886730b8c3c74329900e1d6a193c2cb29690c960ff826f29190c8e024807906331e8c893800b059612d49d580ef1f12021c015878c856317dc9b742ab859a0a4e0ff8e0f021104c60988fa70671052e0ff82710295096e15f825b206d0a362fc9418849308dc08c9424830b0614a3042239312389209ac29906a904263d788bf1c36506c073c69d01520fca061c6190b1a18e205fc2f104de23f2031c4770185002e05f800b14e2039c231800b026a29141fe835909b2042403180bf051a29c209ac1090526002c4ed80bf14e2039c2578455056104260058109144e018c38d835901c62254368410980c612fc38d835901c6002c07381090da2207c09a84df07d60c644ff41358526002c4ed82bd017e29c41ac80e71ba6118c09a89b68213018c05f800b14e2039c19194191c3a2662031c00b14ea018c513800b0526276c073841514ce21b44ac82bd017e29c425781d312e60b7c231830529b63adc40683c51f0d018e1498063017e1d7c0058a7506b2038c1928109112a008c1ad8ebc817f002c05f8a450da2088c53380e7095e0ca41938457249a1c5453a87470c0d02fe005822314ce0a4c4ed82bd06b2039c05f846d12e60b7ca5e8097018e29d41fe82930016276c07382ab0cca48f4513886d03d62562111c2930016276c15e80e708a625cc16f8307297a201c4068097106a117c3688a451c4a09241118a2708a2502c4ff445f8526002c4ed82bd01ce031c53a84150a0e12f4513445380160d640718dff08a629d438d84bf0d12117c51387010da20ff423680c7103e13e4052866e88bf1c6c149800b13b60d6407180e7112a1b44522845704930af407384af0491114e149800b13b60d6407180e7082a289c08488950bde008a1e4c40127c10e663d08857115a36bc9ba84e686b30a4c33941098016291436880e7095e0ca41938715021249343fe809708aa114c45b8a7113fe3bec71b42db88d60a92149c00b052603fc484428d897e002c149890901c61c6c07384af06520c9c272924d1c3a216414689990f4603b4a0c8697012e0c8c20d824b144d0a4e14980e70992002c2578329064e29d438a82cb021212243fe82db0732025c3d588b710b211440778e370e52139c9ba86650b9e4b34513429381ce132400584af05260e64272828d10ae216489187a301da025c74f91b1133226dc1588697127a276a149c359097e126c07384c900161b3c538845f13fe0a4c04b929d144e0c8c987916913b60b5c33589588647002c07385cf0bd20f2453342938016214c4cc82c3097e039c257832306520c9c07687a10f461ffc40382931d4e384c182841128a6276a367c00b10a62664161849b01ce521c06389db012e0b84a5e43598d9e0d62339c06302090d6600583590ce629c2367c0f100c6279a24dc6db0d9e039c24d80e70992002c2578329064e521c37f84890f6e276ca688a448dff039c257829313561bfa380c00b01ce0f242f085cf12b20b5c8d246ff8016291236dc00b148a039c2578399052626aa367c00b01ce12bc33983990526068c0598a448ce7118c073444188a21442005c0e7098e12bc1948327265e216438b924d08a222fc2ad846308c2002c51c89f50a06110407384af06520c9c38b84c7249a118c36787ab1d3e263c99788590ab628e414382ef05d203b447d89af01b20354062826f1e31002e07384af06520c9c38b84c7249a118436787ab1d3e4cbc42c855b08a219cc17782e90016039c25786cf0f560a1c07780ed012e11042638329064e4cbc42c84e70e2e493422887fd116e521ca0586db0f16264c9ba897c8db7039c25786cf0f560a1c07782e9098e0ca4193932f10b2139c38b87fd116e26cc9ba89a080172794471800b133d19ce07384af06520c9c38b84c7249a1184220932f10b2139c3fe88b7117e1d0c36d867313de521c318936f13f519ce36d867306520c9c073932f117e131c3a184af0e2e1b3c3d58e9f10b2156c22084e70ffa22dc37f863126de1c04a438a3e8e03039c2578329064e4cbc38b84c7249a114445f85028dff28d44c68a150def1a449fb46738ce61b6e0f884408ce7039c26384af06520c9c99788591c4a1c5c92684610ab6114445f8a350a0627ba220c0e7098e12bc1948327265e216438b924d08a222fc22086730ab6118c23089c913a626ec1fe9335133a0ba4281467381ce0ca4193932f0ce51106194832701ce4cbc403874f01ce131c2578329064e4cbc38b924d08a21ebc45f88dd260a1104a0d8e1b0c222724054869d0a211b4607384c5098e29122f4c0e7095e0c8c19385cf0bf617a2367c0e7095e0ca41938717098e12222f4c95900ea17a4739460781ce12bc191832714ea299c25f93bd10a652fc21b85cf1332289c4ac92ff00ea17a630387a6885700342fa85ed04cf1afc35d803081cf018c13389cd14b60b8c2158a0f097a039c52a803b0a37173c2b240e780c6099c4e68a5b0e9e039c23f806304ce273452d82e3100a447c3a1861100c610ac50793c30a35039e38d80630856283c28d80e304ce273452d82e30d46261ca0c8603128e4fbc402889501ce28ba215c06304ce273415e8a5b05c60c14031842b04ce296c4e682e30966293435189870bd229544298763057a201440380e70f4628bc0768621812e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a65e1875b0ffa20344348be090e330244368d7c893312b424c889d098e14bc27391a710e1232e35c81e5024612bc15e94b5181616746bf487190a21d6c5df46b983ca21c40f584af1ba6126444e84c709ce218c3c086b8913b227467d875b101a20d427484611177224c6ad489d85be46bc75b880d0bba20d427484611126350a24cc2df057e21dc44e84c70a5e139c24c8cf8913b35f46d185dd1d6d21c60f58123095e07946e98871113a223c6d2489d8a5e33fc88a880d106a13a42308d611127063c15a487185be0af443b8da70a5e3682434c4611f0d097611b85cf1de1079609192df03ca30ec6e98c1f187a131c39987ad09ce18446dc88590d521e8c8938c39103622720f2c1e50246097496f83330e72131c1768edb09ce219e3088859108f206c40ac7a3224e227239ccbd310da3462199d2df1a2e34dc5e884c70e7109760f58dd303ca048c96f84d91196211c44982e507fa11b412e8d31098e36e4273869d03c6216c90a922d16aa1e7c68380a900c2118406f425d859614bc2ee83e704ba22dc243830b102a3a7c9d5833314623222423cd370a5e34ba3b5ce9f18f5079609192df09ba374c3af81e505da3b6c3088fc307c6226c0dd906e83cb13743af8d371a321afc6678d3509d2166c42c87a3224e36bc9d58e3726de0f9c039806f013219b433385d71a62079409f876a8247048c4238dd3286a219a423c8470246374ca1a8869098e12bc438486998e20af443b4847824621a4423488f898e21c644684e690d30b7c433c2bd060a201c430c7a310e1211e091884705be12bc15e8877296a35f42ce8c08908f048c16f84af057a1a8c43b8847296a527c65e484785be0af443b84af0d4613743b18853196e14bc65e4421999e2f4c64482e503020b1c7f74123824630c461e84ab098e139c42c87a3111e30c42558c3d098e139c42c87a310ae447c26c8dd31d3e307c6069015025230e2091c123084221842158dd304fe166c84d845108c2118c3fc8d088843048c21088610e8e211a430c4af10d2232c73983310f4634c442c948888431084451459b895e13a442b8859223e1e8c82185611a324c9c66145619ce6537480a8bd28247374c45d85610b361d1c091459b895e137443085b308a2166a430c867191115860f584af112621842318561264e322245dc4d9025222ea465cd190a5e344a45dd49f1147137444bc76310a5224e664852f199d223e7398b94911739cc74f8ba290ff0aec9b345a988da16a243bc463294d21c6310911890d32f342978bd290cf14bc64147a9858607dc3d448619a5a14bc69a442b88da10ac9de44218842214a428c2bb115d0f7e15f83de909f0d6c3cb48479b6219fc4f885f5020e206a3fcc35b0ff24e842df44e1898e1382422cc050bba302a421c6191861210633f868f0061112644d917d0c460f8a0a3d1fb028d111e37887090891082637887090411056626b889b02b2111a41ed277105120ee165825c8b2f18642cb41599136056241cc71f28010ad61ad924106b6135c99b880f204a0ad2417c46108c6311a416c71b097e207a414c3fd10710e9e1d583a70a86472a2dbc35b248216da40ccb0b287233922dbc81d1031143e28785b6904f06240354411a05a104439d48038806200a40ec4d7101e0f8c812844f0d8e0ad240cc4d707c6409428e844e901f0d6c451479789ae0f8c1f0927307721e5a401c6c504091e5e2b9862a8a8b42a47a5816120c50546285923e81cb15142d8408f81ca023a02fc89b25820544989805e856b172431542098412135c90a879700460ad2104c49f04120ad23f6c4ad095631523cbc209088a11241b28090870f0e4c1c38f4e8d7f118c69a45a984f616a2343c6990f2d19ee1fe844500ae48b21b0c4631af904a6236867f07fa506429c877506c204a2300c2e305ba2b822fdc4c10241166e16b83fd06824d2c3f686008a7311b41fe84bf05ae1a2406391a510ee224a1a0c5fb2779074e23983408247074c26b84370d0e14e4246867b0246041c35f859b06c615fc227805503ca03140a847fd88da0d6c2d387f90b7f0d1c1d2434189ae0d6c2d383410b7d1fe61ad84d7282252e402947ed8ec2219c25f84f88f8703949f8463b84e618ea3dec1ff04d90876000821c8f6f4c6c19e8a11216d1eb617694ee8b47035c849459f8b3e168c0184601a92618048d247978692542a300c6010be6099a0c5c18b03611e3e23585028f1b1aa444b4787827a090a3c2c463162115660a785588eef527c63f47758c0217cc01847719a4647bc662476da71223020bac61102e91dae9bd906e87630ec438046cf8d9e1c020d2c1a503560ad23b4c5dd0bbe2f8a3accd8d065e2c3a398c35f003d1cbe5dd940715391cb617182dd19dd1c96299870b8cee224436d40cd8e3a0332040c2e305c22c52005c00b010119a60058668827f002c09f470580161dd2380c00b10751bfe00592868a13002c28446db801620ba368c00b0ed11b3e00587708d93062408a467385c20b7c559466f88ca162c3714607865e2fda2fbd1270e2a083439245e98c224fea2d4c5a92325141e5f9886d1acd13b619f847d2989137e8f386c889374bfc653448989da1c9a0b4c7d102d1117e0ff8e0e855709bc15544558b4e34e2229c0a90d3a0fcc6094153a0c6054c8154415909644dc9f7435988fe) (ReplayFast.packedGroup 6 0x2adc0ac85b32836386c0738c1684930924a438018849300640f882488f1f39cc5534437a23e448c26b931f283610dc70d4711898e139c42b912309ae4c7ca3b941b086f127438842498032092421b83270f1d10de26380ff0956139c42b84370f23079c1f0478f87de131c07f84ab09ca215c88f8437156e0bb43c745b7864200621f0c4ab098e139c42c87a3074a14bc1118a90874b39cc550432788a2213a124c01901fe079c1ad8267049211443cb426798da2af45d084c9044509262558249154e0cc4591424985d60e920accab7287230a2091c2bb057e2faa010cb0507e22bca00cc4dd020a00841248019057a12bc2108305100e1e8c07680970d46048c19382671ba6056426388df08c207346a04159849200646bf8d4319460ff4236881508c219fc34881590832206c08387bb0b424d347928b72864f0c9c12480210032048c2db8dd307c116de41088df08c234fa1f0c4dd0ebe07bc6728c5726f60a0c9cb8b72864f0f8409141cd860a4fec2db88068247489425780210032048c6e981cd108e212426387910f590926193842b0491104601c8410845712bc46a4019877a00620a3c439028d0876115821c8c030b843004327849200640108123064e2124423882d101d21266a183f11af1211e61f83f118a1203e26387ad07e211844078b04905b1c6c26b80e307fa11b40638689097e20b420983bb11320d3420e829908211e461f8846119c20af43c847ad80fa34f2193c89304930c9c00c8021049234fc6be846111bd092601080190f5a108425782bd10421a8c1828c571946201ca4f885328321e8c3eb8bed0c8617d488c81810222025c1018248901f12bc90847ad8246006419387a908c600843d683f111be35e23d6c8211a851ea669f83f11ae91886583882116150c9e19392248b7f0b7c1708ab0864f0f840e6c46b109d006609183eb004200643d681cd0c42211c4078849064e2abc2df8c48864f11b429283eb15fa0c9c3d4484988da12ac1f58ded10ae21641c5858715f9203e31184ab07d6135c20f8aff1ac2132415f919f109211b4407922c908f00840e6801902461eb4215862189560fbc1f58af90c4235642e48d5a901f02a42df81a28c43356c4308440839b1eb400c81230042073421583eb1ba607ac310859d10da3122310c3eb17be0ca45db41cd8f5a0064255812307de0fac01084dd188a0b7c6ad8621039a1fe61e287348c43188429347ad803211cc133884e8a4b0e2c29247a983d62a6237ac5030b0e22fa324c2df05c22ae2311c2df05c60b8455e40198032489228ec2df05c22ada00cc12307d6008400c851d07c2374c89a86231aba0ca466b462387d60af425585a7060a131c40385871ac1147600c812307d6008428e84ab1ba644d43118c470d461674649949f17b9188e41084ab0d46220c64b949f17c114761f0801982460fbc1f580210032355c4108d5a8033374c99b851d0031166616e85988653161c19445bf89560afc46a8de88b4f118c8da442185be0b8c62b42b5895e23fa010c42125be0ad42df85a718622b9468082eb08c2008468c8511884a4aec0d1869d0c2202a428840219a0211842648d170e2a0bac4df84d725be107c68a828b09ca068c03d807910b202a405591272622346463e88cd084a184434f904b07ca0ebc1dd924d23460fec00f80210e0917262c38441899222fc3d788591c364c14a0d84e50d3a184405484408b7f0ad421085a7186234042308dd319860b9468c92df1a2e374c66193271a2a131c2728867257516de30888468b4f048c15a842107d6342c1f583ef1a0e21b40f58bc48b4b2ab457685a515e10ad626e81050b4e048c15a826788e6099a2d3c35b09ae108496f85a71862345423183fd08d6111434e84251a31169e26e85a7020910de17784368b4f108409185a707c311ac26b835b07c20eec99b941100a619242df45a787de34bc696858710b21fdc15a8aea8b0b027c93645518fee113e165858510b110862109224886f0d6c26b9123223e03d40549337204a18449c3844e8853154495d4421885210ac2108d191a2a118c6e986f519851086214842b02460fac2558dd30b6e374c2d3842909561364071835b101e4cdc81284370b92184431187f908421c5c3d688cd0f5230e2466c46325751ea66658c85179e1ea4821442184fe30f435f8bd31ce61e84210846b1cdd1fe616a80430e6d169e091842907d612ac3a38dd30b4e16de6848d0d104a33022d3c46b0ff1125e1f892191a0110a60919225056b136424b8d1307e234041ad82b5266e0f842b98428892f13641f583ef0956341c698835b1ba60ad499b83e1199215cc24b845108e64c9c69643a5834602a42db426787fa135c1ad85a7242a51d41d2834504ce041c88848cb8bba51e244ece370caa36bc9b7807300de175c2f186ce8a2311b4288486984e60b4c22f481d83d61ff67398bd28fdb1a54341810702211ae61ad924110391266043800a864f0b7c8b741e5999a4bcc5da4123a44a07940918dd309321fb435c87fd064e21b45d0886917251ff662b886918450c9e0f28dd30932048c3f686b9064e07ac44e43278ffa0c9c62b489d98da30a4434c4c71b6a1d6a3fed43504211ae64478c728933079435c88cb1ba60afc2568499296a0b7c43b887110d221442ce880d106a1ff427484611a85)) (q (ReplayFast.packedGroup 6 0x16dc00c82fb279210a4290802103a20fac26382bd111a155c23081cd030a35042f49336839b131c15e82e3039a35da233c7010e324cba115c2bd095e1324170822b23690f862148521003200841f0848b08ce2b9417d93c903a20faa233c4d703a234642578bc7058e0ff423680c71c52025c233448b87c2008421485210032122c6e98d191986345c68984c705d211b40e88bc710961bcc45683f1223e140c680448b87c2008468b84291a261484572848b1a31125e74f8c7c89171324257848b092e139a245c46d07fa215c42c8e2909162052290c01900420f8421485b70d7e14841f0802109ba34643b184af285a214c65145219ba6136407181d10a411afe00c842900420f8435f81d11a3235e46bf881117d91afe25785b70032374c214802107c21afc0e8874f1042201c6ba8be91af6449c12746bf9a2a20946614521895e1c6c26386bf09ca11442318d1507fa12fc17186a30a4e129c2908c9e8d7f218c3c086bf08c64c9c3a78cc28d7f218c3c088590f461d3c82146218c422b92350c74b13e118263fb9161049d152654d82c70a91154605580710015152607684e1812e1a5c49e44739d3e2b0a221c443087a1c321cdc5e11a5d0ca61fc87fe804316dc00c82fb1ba64f242148551004207441cd83ef0b320fac1f7888318060ca45df439b803216dc214802103a2154417d93c91ba61a841cd83eb8e36136407183fd08da12fc34484a709f2104ca76854926590e6e1cd8e7310da1e8c67f880710fd0e6e4228bc329c6302a010c551085216dc00c80ff1ba607441cd83eb07de33246988bcd1a0e0ba42638e7308e600821cdc0190b6e10a40e880ff09560e6c6988bd30ffa1784111807509c21e9a1cdc0190b6e10a40e884ab098e139c42c87a31ce60e6a2cdc68b283d0e6e25580ff1ba6131c27388590f465374399861110ba20ac5e69337178a11840eb8b2d07c6163c030839a8aa310a42db801901fe374c2cd85510c120fbc2cc86bf1106301235fc883104230022cdc4ab03a2166c1f78cc91a5a209469846a1857a1afa304c4ab0d420aec37a860919fa01d43ccc2dd29b51bd615d86bf895652d2350c88f18122f0c15e86f48b37166c23186bf0d42410a2d3c4c705c6169a304c46310ee13a416e88590f461822388c8711b4d1bd616e88768cc30aec44182910491063e0c781168cb32a842f38b208c4b0b8c9f745c985ee477a2dbc3e1244908ae15e822b1bd115ae2639487039e15aa2d9ce9f1ce62eba2b5cb2104462a922a8c1d10031151e13a835487330b2c25583988a233a7c63c442983be00621f0c1db00310d86172813d0cc10c9e16594a485e7179c6d242499ce601d49e8408b85da1c5c93a40218ad61e8200cc4af0116008462b808b003203fc0108ab107c20bbc90c8c3f108e11846dc84e905e650e434e88590152308c3d183f325fe3042010c4af0042006407f808b161600841f0808b04921144230884f1a85092600c82490992008407f83e1011650c440c80a905e209d436186b9257e21244a48ca28493022c010836101160f840108d79099250e4a1880210116339400c808b004235f405483e10d72350c2c584e510b61dec0548e1d19461ee41f94021895e0bb400c80ff07c2022c1248b050c3214bc95d8327004109261f0808b003210a428885470a5e0fc412445478a22521c6bb451185da151c17684c71aea118c9938dbd2862338434e80a907e6387464e442980320f8404584290a22162430c8519117e485c3d180d5275514462888461243234f2288c2ed0a2110a617684290a8f186429788cd24321ea2214c2ed1aea118c99387f71b7a50c467088590d3a02a489383f3262232721c5c61911990926a4392191a81022e12483ef07d6006404583e1188a03fc55b921918d9022e12483ef07d60f841c588bb07160f8412483ef07d6022c00c80ff0852356490c8b20885303fc17684c707de0fac2a38af908e61bd21c5c3e104920fbc04580190716369407f83ef1b461544591438b87c209241f783eb011612ac00c82ed01fe0e2c6d084291ab10e2e26384ab0716113e22784e48853118c214438b88a20bb426385470dea0e2a2a3c4ab0b91138641990ce886f11846b043fb98e64bcc5d043e183e200621d7c461155d0e2e231846115f5092600c85b70636426a0acc3e10f1d04ce2ee85e11549022e00c81f10032521c12484ab0032022c0ac80ff026505661f583ef08c6355a099d4c908a2131c2738857071620bc297846115f1022e12484ab003203fc2a384c709ca215c891808b07d60fbc8aa8d5715f236f4a1c941b0d3a335405483f31c3a3242045c4ab0a8e131c27288590f46215c891801901fe022c0ac82ed026610dc1b1836503ce07b40aa831b0c4a4ddc7398bbe826712ac26384e510b21e8c1688b1f074a13842d98adb02662b22045c4ab01fe0b44297808b05a212ac55c83e109c216cc5558aa902670bc4a0c869704de07fc74582310b9e04cc0d4408b895614bc26384e510ae448c38b841f0a3251dc388941b26f20d8c0248659075e0fec045924c8cb3184477143fb897e12ac272885910620ebc1dc924d0082196439d83fb0b9e1e643e683ca8c1339cc5e145478492203c25f801905a216dc76991690e6e20e42a381e70c11203e1f583ef1ab51eb68fd915882b313a442b911f2246) (q (ReplayFast.packedGroup 6 0x14141f7852f0a0d151e6f6885710c6447c3c085050b12141e0e891151849141688a8ce888a7119c12980470032527c17f84dd0612201c22987a30ec6242c1194467808e00640f584ab08ce131c255874f100e203441a84e71c4a161c6c545038d923baa229c4c709562014406911f106a52ec6f68e250d3a1144913827312b5094e023801904a6114c24dc4ab08cf115c469445388a60b8c26384ab08ce329c1f7852f1c4a304c431878127de07445d4446785c612ac233834111062ea2233cca908c6234a229c2e309561a8a129c0470032094c22b88de87470ae408d9425052a084a129c4ab05c61a8c15e83a305c632ac2c38252874b0b8ca7843a3857a131c25592c709ce52bc42c88630abe1e8c893878128da260465585b901de4dbc71b8099077e175c2f1865508cd08ce345823287331adc97343338a0a1a2c9ee42679ce62e620dcd3a310ad06360eb8a7e817b155c62f407b984a46c4559404780f6006426e8047017a4c946918d31020a156c22b83ef0446215c42c885b12922f4c3f991270f3e32241f38d37031a333c05b88a303a21a2c66782d3187a0b940f18b5b027a469412180dd035a4e0a0c6c71b05a6038c17c81ff20a24b940c488a302b309cc34592db283e016408a92be817b006407f81db0956536405e845709ca21643d1818d07de079c133842902b10636591842918d902f6a6c8d8d0446079c5fb404780f612ac00c84dd098e06e4082839908ae139442b8859223e1e8c705804729ba33241f7852f03a2307a023c4ab098e115c2728859224e1e8c26e8e73008e0e8c1f783e703a20ccc445871b05aa07fc828818d017a05321d1c1d11799011e25584c708ae139442c87a31d3e39cc17c912701c6137402383ef0a5e0f9c6068c3b172a0b4c0ff886b246e062408a80bd912e09cc2cd40478956131c27288590f4639cc17c8857223e038c61b8c83179a4e4416981ff1a5a48dc13980bd0182383c697886b0d16507c0234399898e12ac68e83ef0a5e088c61981d1179106e607f81b903b612ac263845709ca21640df839907de1e421ccc7a303ce0e920dcc0ff098e12ac0dc850308c60e641f78e250a5e088c42b88592246449c1d183e70ad6073c8d88bba87472acc2ab83a287332c3c28383a2837303fc0ed84c7095606e41f78e250a5e215c42c8ab322461e8ca3b941b1d3e114a0dcc2f1098e1c5c2558b0f18b60bbc24d92270a0e362c1cc82cb2246447c2a39379260a07d40dc449b898e1394a18842510b202a434e87a307e6126a1d1c4ab0ac202c48d883a322460fbc1cc8d8a8a0712ac28187210b4a2c3c56b83ef0a5e4c9c559856b8ad62c422d2c4ab287233a41f7852f044630940e78bba8a0712ac2728859224e1584a1c85028ac333b441d8ce88aaf521c62e4507a90e489a281cb0f07ce2c4a227d1ef0d4e332a167c4631b1d01ee0ef807a83cb4ddc66241bf85de26aa03dc07b0032113c0df80ff03ca348c2ad88590f460d043fe41e5889e03fc3a384ab03ca156c42c87a30682214c44541e5889e03fc99284ab18660bb41a08bc90a0639cc27287a108a2447c7e6800c837f006422781bf0aae156c42c87a301fe20720dfc01900f6113c0df82cf0ab6215c42c911f224e382c07f81eb03c90b3e00c82cf089d029e1a380a68a0721643d18e730a0506fe25580ff0a0e348c69b855b05961ce442c87a3224e3a7c9d587271912025c3328273037d141e07f86d509560b3c2ad845710b21e8c8938e9f1ce607ac5e887c112622e5401a8727084a175c2f186af0d661c2a167c0ff1a4221b4167448ba77a00342fa85ed00b1113e26e8492859f07ac5e4407b80f612ac00c82cf01fe4c9434684e510ae216488f87a31d3e113c24587fd293e3222245ce7309563a7c07f848b27222e54a4f8c0c891739cc2558e9f01fe1ddc5e4444f8956006403d82cf01fe4c9434684e510b21e8c74f9043293e32121fdce0b15b90b3ea6c84ab07f6118c27288590f4639cc22782cf03e230f42148af0859f348c1678bf6889f53641fd8e1d089e383435381f10b49113e2278ba927a62f22227c4dd059e04121fdc48b07f6156c42b912306e607c457643fb83e2347a03dc01907f612ac0f5807b089e118c28385212666215c42c911f0f4603fc2b0444f80f6113c388455781fe348a283c4c7264e139442b911f0a0e4e4407f8c1e8a0f03fc662444f8956131c22784e710ae447c2838e0b01fe332a283c0ff1a3d122e2458b2687f700640f584ab00f60fec2838521266621643d180ff0ff914866c9886d17ed141e23184ab098e3874272885710b2447c3d18e730a064e445cf8b910e062e52281c0ff17910fee25585030ab621643d18e730b66410c3818c0680f712aca6c807b0e22118c272885710b2448c3d191270f1e39cc1fd821717ed01ee255850708c6139442b8859223e1e8c8938e7300f638349c88a9080f739cc23184ab153a2fd45cc893f05de0a2c0d18e1b00f602ac352889c8a0f140c2ad885710b2448c3d183731ce62a8a281c5071b1d113e25580ff0d1a113c699448b98e23644214c2eb13550f8640293ee839b0b8c1708b0a80430b848cf4019803216dc17d93c91ba613641f084290a42008425781cd0916339416e86a3194604a41f5448b9ba607446bc848b05ba3392245c4af1afe4b5c5f641cd87c2) (ReplayFast.packedGroup 6 0x8da02dc35f00b510ce2599472874b18e41e29146871311bc9a442878966149a119d0c121ca0e247b141dd899e0ce20dcc2ed0aad0616054832c82df151c74f40e789021e0a006c00d01ce00646b5816f08ce34620b7c019001a039c6b5816f08ae12bc07f881882df039c006801902de06140ee8b0b01c60b4438d82f11ad612bc2ad88590f463a7c0dc8ca283bb35ac257855b1356216414387a31d3e03b42708ca2830b006400680e71ad635fc25684ab10b21e8c8938e3727563a7c3328097127a328a073c18501ce077400680190466115c1cc88df19850e6622b84c705d21adc1cc84811b7908ce6878cdd05c6131c257882511be0af429386a31ace11449fd80971932184434584bf0a0d07761d281dd01ce061438d816f001a08cc07182f9039e003425784ab10b2218c3d187810e9e125a119c4330466025c25781bf09561de45724433895e06fc572843315850776073818502de003400c84dd0ec6214c25784ab03ba458c24b43a581ce061438d816f001a006468784af05c608ac41086a31602359c64c80e305f2073e16a81ff20a209cc0d441b984de07fc82881a9a8321a5c2e38231035246020c3c4bf0d2e5082073c0ff030a003400c80e7030e003422b84c7037212040e7839915a9073ea4383a4837306fc25581b915a9061e5808cdd2242061a073c18502de00340738455095e06fc255885710b2447c3d1858908e62ac40e7854888ab2c14133c4af037d039e00684c7003212bc58080e7030f521c6b34185895e0064006816f08aa15742558857223e382c431878110b2115c2b48267030e330c0c28ce084cf0c2468b4187a24e1e8c071856b0b12093c0c2849718622f1c0ff818705a60004133456b91a6344a2b4c0ff08a915766b28d6901fe061468745578c324bda22ac4af02de003422a81bf09562c14584885710b2447c3d191271c161624239884b15aa2ac454d81cf05a6117c3104455895e131c00680191ad22c046b282cb0456343c0738d6708aa126c74f93ab1932025c06a878b04f2032c282c3212005126e26387a10f461eac88f885911724c14a1d84e688ab0b2c28c80350c321da40e78c4c874b4e4c7068ce28733382c05b839883bb077422b84ab0b2a218c353878128da327a0eecc991ace0ae42d3416f895e006400681dd02de1c6c15e822b074a115c255885910c61e8c3eb878122323a7c9b3809711be2c2c6518ce505aa5064a4f869703fe41442e78bed27be08da1d2cd6b05c620843518d670a0a32620b7c2bd0936280c6b58d69098e0b8c41084e3074a33743ad816f27f600ec40285330b76447ca5d86b10d6a1c2a1d2c8211ace138c64c869105c608ac580821d17c60f8488f94bb0d3a0e94228846108aa00da0eec4af0ad6155c00684ab10b21e8c0ee874710a6521c24b41dd8aae12ac42c91270f46215c88f88630ad6115c0ee800d0aba082c07f89bf1a32345c70582cb275636bc9b78e37198602642998665043a2f1c0cb85d90ad2094e38b82ed084a200435786b304a515762ab84ab10b21e8c0ee800d0ab915ae00681dd0ad6155a2cec8530b371944a0c456b8956215c88f80ff1a3234549c8856983be30c22aec0ff092d07762ab800d0aba12bc0ee87470956215c42c91230f463a7c429856883bb12bc255885710b2448c88f87a31d3e15a40ee8ae516162c24166845f1c162b5222fc27308bd0776255885722460dcc2148d1903ba315a2b4c47306e6328a2aec4af0aae00340f88d19037e18822abc019001a07c468740e785de118c9938e1d1b7a068c66e80e71931151e04f93ea8a4311e438645039ce62f4210ec2d301c60be413981ff25c6507c11892e525b6087402c85028a231a4477c44ab898a15a2233d4b30ab5114e70e8b1087df0b7ca3d435985ca1e1a133d1270f464d8a111c92309c9011e311947a801b0064023800d0956099c24d84ab17ee148403a859d1ce631843d3883306b2088c24383ef0a5a0f2a1f7c3ef03be3632111ce730f462164255822309ca363423188530e8e36421acc4ab285a32b2133c4ab08a6099c2628457057a46d40e8943484cf12ac1338cef057a4d9c403880d0f4620c441a9119012e0d642338d9286b3527c6c683ef1c4a13a4228835888cf0af49b38807224e12ac465854684cf099c262845709ca21643d188ff05ba1442133c72d04cd114e22984670956126e26284571205119e233822b162a0af416f849b1b2605646c8887707de527c6c6415983fe0be4071886b03120b4c97281588937126c1f7854783d6363224dc2df057a07fc16988771b2209cc707855c88a7114c2558467098a115c27288590f46074497f8c1c88cf0744630445389560b7c13384c508ae23fa133c6a319590036023849b0019094e3b786da801b114c023801904a6131c2a38807101a1e8c41a8e250aae151c40387a3001a077c133400d8956151c40688351bda118c2288805223e52ec34e84670b3a00345f945478c4a44545dd425384a6011c00c85468ac309cca1045579ce62fc22a3c2e30956119c3a78807101a1e8c41a8ded11064464a748097046514163a3885288cf131c255874f100e20343d1883509ce39cc2c38bf488a7094c023801908ce114c24d949f05c6131c255854708a214144028807223e1e8c3a186110d2e12fc88c80970a0f020c20b45058956)))) (q (q (ReplayFast.packedGroup 6 0x35cca4785f925fa0f6c7eb860f01f9100e23393048427320404f82ed1a364fb457482f91902346c26586a708ba039c054923681cf027c06e80e702dd061e02e82e3030e2fec441944f1add061e17182bd020a01741828805223e4ac40c38dd317dd061e08282e3060a201488f92b11ba6220ca278d62821307bc02ec1871b320174692810919e203fc58b948722423652084c403030e366402e8d2517f21c6c1098d9501fe2c5c0848e0d0f4615846c04403830e017469284030c2e3652201c05d030e349420190e3195e2fe41608d990e3603fc58b809f05de4fb46c0854903b6318a2a4c18108e615222b0ce730a9305246b6440380ba061c0f68d2487d7135c20142d184de07fca2685af275e15b42c94195858e4c320c3c05d030e065407f8bca832b061c07f8194854f31a467b813d170506560c3871b032a0fac15384c10bb50a9e02e8d2b07d6331c0c3819505a2344473987a1223e37fc70582a71a350fae0c3819500ba0b441f5871b05aa41440bf82c70bc20922168c18701fe0b42283c58d12d90fae68884c101810f2623c875485a30174640818701c61c6c1688b53023607cc3ec82fb1a2212fc060889507910cce22e85e885a3075c0ca40e781ce1e6a0cac05d030e30d40ca805d066234420eac4b317c9061e02e818717962a7ca4381d4842709e40ff833283ab084c5ff805d17964ffc0ff826f03aa0bc45fd81ff04de0d5444f8e0d17de2e6c30c921701520fcc34e86b90cde2f62109c05d1796076c02e8bcb0c2e2ffc5cd861905de01745e582d10e362fec70693ff260e485c5f788c111862314054877b0efa1ed435c8bd90b1611943728665097e0fac39d8be50b9e15220c3c10503b6084c0828ab50c26061c3a589f109820cc458141878c26084c58e8ab5020a2c640f68619150e061c2838ad8830f07fc13781868427041410982478642214a109c10503b6197c082871b0ac2084c30b82470c32485c0a48b0c8427158432f82130209091e6138c15048e3192109c0070e96084c890859519bd15862b0810483ab07540c3465f820a184c0d4c1ff03510cce16881ed066518de7398b6c8c2f1d2c0034613820a15a619080068ac331a465a809f276e0cc46b9800709821d2c6ce93ed042a361a2a8c0b3242d0e5e3e8816a842715a46b741a984de07b40c3414b816611740b7405d835201746b68bf90296084c58b80e319e2366426082ff0aa232bc16a9115100a447c4298e0b0ec60e5c6c0455183ba33c2109c05d029633c45fc8d990576501a0a5c05d029606a46b684c10182279a0eec2dd057615420a5c05d035235b4260814b01b62c5a0a5c05d17f206a46b68d9918c60b7c26093ef100a448c1b982151b0101760d4871b00ba2f940a58bbd13ce038c5ff9115100a447c9e5414b83ba06a402e8be5098203040ee81a900ba2f9426082ff0e362a7c5ff82131756052c44b421392c6084a0eec1a900ba2f9426082bd05fe2e6c5ff81dd0c2615845d5461397fe2e6c2db8805223e17d6755847f2859077615e81dd153d0fae6e0821382922fba02ec1a913ce017410985f507d5100e1d9926f094e100c08945f589821c6c2edc2fb02920f221f5d45f057a0bfc66f8d730c6e174c6b18dff054f214c1f58762842701744f382bd03520a9c26082ff042615862fa81f989b607e2153ccdf189e35cc3b988050b6d084e90581950c6d07e69288147241d053634b93f680bb279c0d4805d098207e4060cdd309b637fc1d983e50182483c81c940522f20d0c0a641f993ce06a402e81958982036e26d83b304260f9202ec2bd1416197c6278dd31ac635cc17184cb1c024fbc6b788051bfe447c054874325d2075c30b86130d5e2db425f868900ba326c0ff856080bb4fbc404879f100e1fbc3eb809f032a0a9c06d83a303f201b4038805d0bb61b3a32fcd730672132c6e98d628c6f326c66f8551813e51ec0fb8636890b37042428ca5145603dc07a8551054d18de0ca88068bf735cc58181dd189d17d616a94ed0d0116de18188af0b4f0b8c63443c989b6038c1d99237094e0f248124485899e516a10ac4d724de084e90781470ac90836341865e832b1fbc3d180ed01d2084c10a84850332065410641cf8bfe17ea0d4c1a917f20aec73987a3100e073c9b38cf0839f06a42fa83bd0b4e366417180e30e360be427e81cf195d169e5fc866b162d06a62fa83cf09662ffc17186a31756169c0d48bbd222a149c4028097223e031c7058bee8353038c16a83bd0e3607fc828827305f206a22d3c3cf17fe2a7c2d385b68c43133c00e414b83fe1a2c139814b284117d61e782ff0ec62ffc17184b30bdb1a8c4298baa8bd31a9c37093908bc70b8c63387d51965141e28392f88baf2ce45a48b7f057a4be43bf88ae8ba70b8ca4b45c78b1e09aa2d9c2bd05c61c5c3a78807102e16ca2dbc3cf128616ce26782bd09660b8c3a794db0922149c4028073010e448c00580f68b4f0af419c84cf06622a7a2d2c5d30b7106260c492ea8b2b2ef41988c268ad70ee444043a58b1a0e922b4c33118c9157611a872b26a5156e03a8bca884f1b9421386de821b04340878406827304e49584557902620122a4c3ed0b1618da2a3c6190a45141e46187e511821fd43c644e1896e105a206c2cb0819125e0bf85c888e701d49dc8e7288cf4a9c9cc445583fe) (ReplayFast.packedGroup 6 0x61e0ad800904fa0c3407881c5061e061c68841c580120714694430f858a12c439488ad1172447c3c085b7186a34941a88d2a861b0a3413f8b031a22313c6b682691ae50a366cf8d971a522c6c1348c6684ff0b142588729115a22e488f87810b6e30d46928d2b260e2ba212cc5fb1ad906e6004938b01e207140dc81879ada061c6b941c581e200246cf81871b2d06e6258942c814701ac00481930c16504c05181db038a09646598c9b182a32bc65a82c903724bca12cc0090326504c305811b0642414a0e2c15b061a001c19d831d0389028e00481932826182c0ad8761215e09f40519053023632cc64d8c81196a484c100c4b1298d028e0ad878906763fc48848f7b01a6058480b8259210101ae0f581f103de077c0358009040101ae0f881eb001201ac5fe8bab1796138c5ff406b83be07c40f5800900d6077c0f881eb0012028c160811b0b6e201c3eb912704fe4f3c03a82879ae2138c6b9427f98ce4bcc62740a39796046c5e580a31a2104960ea812484070a6c8a6420197022cbc5a98b6d07be2ce20fbc1f702be058c79c41f7a0f605747ba40fd83e215a202ec0fd00b907560ea8387046507561c0838d071e3d4a0e2d0a51e8e058482f41599966177465741299ec640741bd8f56824b53ac7b040fd97022db42ee8b7c819300e41a740c780ae0322051cc351a5206044bc406b99662eac64d8c1507be320202ecb8116a62db459c82df1315013681590a902c63d2a004c04d0a960022016d0a11fc603647a44009809a07440ea80ff00ba214c026805d03aa09fca0c84bf0d16056416b81a7035a00240168237046a0a8c10087090e0e105ca628419092a01ac81680fd003e015c1d5402d809a01740ea827f02b2506409284bf03ee025c0638287005a1c2438380a311364b0409494b1104504a6917922a814701340ea81f700ba09fc0ac8125012e031c14394190d1600b410d86f10a6e1dd4071871b034e494c05182d7035a00240ea80f9009a0d9c0c4801e805b50640d6868b0daa082c16b81930e4208c40fa82030eea04a4016889b262615c48c98479081607146a294631aa904a6153813d28c63162092c4d9025100b68308f8d203214ec27d802d02490a1e6638cdf050e33da063cb5316da0a1c5c14009897e1a2c05280c7046e08d400482a30e1222f407e427f80ba214c026805d293e1d8a0fbc1e30099075602681e70209017602681e7009a0744187805d051a331c0ea8c351a5632040fb8d250c3247c468d804d112614e20eac28d00ba30d46888cc71a4a12cc6938c81013e0b0c07687a1223e4be4695405d851a017464d830f18ee482c15e8301100e1e8c2dc809703aa031c65a85d31949075660a8c77195e0af49058301100a447c65892f919690176026827f06820a3402e82b924160ba40ea833908fe1a8a13fc04d03d612fc146920b05d2075413f804d05ae1d8c02e91690c3206b40f190b10bae4b04211428d851a0c3e0f5804c851b0a3492c830f1a4a30d46408d1115d2027c25993090f42447c1a8cdd326fe346a0c3c2e3030d0c3e187828d05c60ba40c3c18703ab075462741878612201488f8eab26fe11fca168187158d0c3e146830f1a4a30d46408d11260e22fc3d193d8861f0bbc17482690b66313a174cd6d09fa32ba146cd2b00bb35cc65a805d18d1075627e8c1480bb0b7c27e40518c061592026c05d009a0a34026805d27a601445e5805d009a2ffc1718be50966166c2f6405180ba01443a3804d05aa4d2a028c04d00ba4f4c026885303aa01740268d2b1a22349c1878cc705d21aa40288e73009a12cc2ad87a10f4e1e9488f88330ef61d0439f84870c224cdc771881b07c634141dc836308ca048437185cf07960e0c1e640519a56349c66386a905d21b3468d84cb08ba518c05b8e0b12da07d446085810d2e506429b87f522be190c0289361086204ec1a8857e861f04146e981d500ba34446958d1b1a4e39cc3d0911f2722077c61a41d5809a0754429424983de0a0a0eac24905c6119c187824905760b8c1828805223e0754354873f08561844026805d1dc60f8c40d83b906c619440904467820a09241718dd3061e10ae17182bb060a2014403911f0f464ac47398d62861f220c6b7424980ba092416f81df18d109264418d7284270b5499f4109858e0922026c05d03e2042402e804d17962eac5de82dd061e10aca5f8bef17fe2f9435b80b704250c3e5e58bbd05ba2eac5fd8bff28da1aa440286fb0d450136084805d009a320463b82dd0ac2320463b82dd0e3632c408280e3196a38044418ca5112a326a109c4b3061d0136026810900ba077c66381f700ba30d40c082e50fd6046c0f78b52809b0414084805d009a52fc0ee945f03a901360ee8cf3013e084c17d8cf728be07543f4946d19ce202402693c90f3e334c054846501b9084e9058883289e337a0eac88319bd042602e81f10211061e6e98ca4821301740ef818719022f2c0848b53023630d40c082c100ba11cc68894bf030e30d469381051a56374c109418780ba061c2338b9b17fe0bb40ea4467830e042402e856d297e119c2a4456d996a0b8c2b0c883297e326a2a4d47b10a2169a233c8070fde1f5c3d1805d0c6e4ef42e7809f074507565d586a3297e07520c3c187020a042414282f900ba2e0c6348bff196a046c16f809f1106)) (q (ReplayFast.packedGroup 6 0x1f5c42982132831068e25784c91b22118c27281a3287221640548cef0f460bc40ff826307e603b42bd928907d106760068b0f033a079c54e419d859a0a3458982cb0e2a060442585df115a22d445b87db061620d40ce93ab0232025c117827905262c42117d249045e4abc56b4293a9ee0fc48d68af4851b0b743c284af0b2e2c52145d2eb003d0856592846301dd080612c801881df2c842cb8b2880f3177c1648546809312bc17584c903460a2c272804900f2216489380ee8353054c0c340ef90960c6205fc4c1042901eea55800c80a3014406d8aa9017e304c03d8c1b095a06fc60e40bf80a2003406d8aa9183a01ec60d84ad01de118490c8c0e80f701eca438051183202fc609805101b62aa47068c1c817f014460c8463001a036c5548c1d095e03ba03dc0db00a22aa41158c0c80a3036c028830f03e2003416e807b017e0a342308279001a0b740d4830d08c2003413c82cd058a0a4c100430d85b6312a162c8550f5e12f440a40bf84f206a425684c909ca02fc42c82cd08bd02fe0f380be835313246358c7305de06a425789ab10ae317c27383f1243231220d4d12310aa30b417888fc80f72af4263800d05ba2aec25682cd097a01ec25584e5156617bc1d7407b898e215c42c912308be205403d8399155502fe25684c9287213945c98c291fe62162028c0db061e014400694ab03522ae463784af18e20c3405f41a988c60034a5582cd095e06a4264943909ca215c42c9123223e1e8c89382c505e207fc1378e0f06aa31ca162cc2f185a25749bc941b260a386c6d793ab1c6e4dbc03280af015616ec34f86a5005619b436741a9895e118c1668abb157a131c41284e5064a2aaa028c0db00a20c3a077d2d30a3101460288ab9095e31c40df8c5d017e486441740bf899250e42728c2b017e215a028c00d08c60cec264805101de0bc40ff826f03ce0c7463984af06aa495a077c4c908c612bca1c84e5185a048c42c4051801a130402881a90992118c257943909ca0b144ae8c2f10b20b1c17787a301da03bc0d1828b01320274005431d8fee216423184ad28720b3436e831c8677118c55b833b15760d040f38a908683212c45b83b3106a46cc27483f1155d0cee2578463157a131c99384e5155621643d186c10d2e2a4449e82c70a3d0c766168b930c1230a2187c0db24490c3622882a5105d0ba616a933c85bb130435042c597422e744128b9285830bb41c5428f897a1e8c89393ab1c6e4dbc04b86650b9e0f5c24e828e857302dc356842e851f12f4276841a84a7113c3b8403585da1c5c0c082c7095e375c95d8425006a215c42c88630c361adc2f284070f46205c129808901d9036e00680a301b50a36228845708c2317c1528c4084ff0af413f428788f2122213fc92f04fb18449e142598bde1832107c6bd2881080637b8c2083ef131416e82bf095a27aa0b0c2c1096611cc14a840481fb16d4790400f81fa003a083c28f0809022e0b08fae801f022c007820103ee078c5a981d1020e00243b084db241e07e41ed92a7050249dc1b84201811607dc0f18b5303a230d40078ae9020e349410085cf1a56186427f858f235a3412100d295001d07de08380090ec2022c6408bcb03ee075c5a9811b1a4a34a42ef800f291e00fc10086110c660ecc1f1881b209e0a041ea4201a0aa414c0e3864106e107de0078107011632045e58c351a4a002469482c503ee494493784c31a3634ac9bf836f223e083a0fbc009038b0ecc25e919523ea45e20dcc47902b30cfc0ac91b2811700240458cb3001e06e425a81d1182a0b7c32741b98012022c6598107195e20445d5418785c246bc4028807224603dc19180f482a70b8420a408b8012041c00d8d970572022c0e88c67115e201488f85f51b3d022e004801b001e2ff4045800903ae2e04184809f285a201c25487d70fde146c1d1408b8572002400d8c67115e201488f880717fa054c0838d971b3e022c9bf93c082a70024083801b1b2e2c6c0a981d10bc6367a0a9c00900362ff415c8b1b05c20c0c4029123020e003c0a98c6703ae2e0408d8761116205242424159876a0f6ca04875482a700246cb82691b3d036e25e80da8247449c15840a381c6028a083c10501c6003c051c4bd09b6033492886450d96041a035d12726dd01761ed919506920d5a026c1f71e5241340b09020801f0024035804d001e079c0ed81ed165e2e0459f8b6d16722df45c182c1294a133c07f8a86801f01ac0048153001201ac026800f03a2075ca098b2f17022d4c5b68b8305820802007c00900d6013402e81e30012504c0078be51ae234440918c4f084216dc0c085f7100d003e0049413014634a45fe800f18cd028e004941301460b14258830f0e5222b445c87810b6e2f2c61a8d251a561dcc66340a384fe0a32026c06b0012028c02681e703b62ff45d58be517362fe45ff82c5294a133c07f8a9e809b01ac004804d02a732cc64d8c81196a0afc2588159298d013603580a3001201340e8941317fa2f945ff8bcb058a0802026c15b00d600243b081f3009a04640d68187271607140dc827d02a609649c0418780121d840c390ae809b01ac004804d271607140dc828704b3517c27e41c5a7160ae42db8807224e0a343a282591f120ba2026c0090ec2061c857818700121d840b6804d0a7e18142e294e10619) (q (ReplayFast.packedGroup 6 0x3fc12c94d8829312bc97f87a3100e090401a81e102de288c054814883c3003412c8cee829337fc57840db895e0b0c1a54049898e012205fd123040102f6020924280f7003401a84af097a4bfc3d1885909ca096400680c129b101460ed8034809312bc111404783be00d606d800d009200d40288abd098e12bc97f8e1d0f462ae44038859008e13945568451075e521c1528aba806b012401a800d017a01ec25680bf0292099c22b8597159102fe024807b059612b405e84c7001a096410a81e104ce50bc09187ab10b222e42728287017d0786a1782410f4225d4587407b817a131c0248035001a078456684af00f62afc41082bd15960ce4a5f8ac880f701eca438ac905822b2a0f0c4dd13ce0034024825905b601240f0948704290b6e1208b12842b02f426380490482114a0f0c24115cd052612c8ac4817f118457a40bd801a012401a8acf04b2090458a4049809202fc05e82ef00a2003412c8148817b02fc0248051099212bc115824125fe38743d18441017902fe024800d06a209646304049806a02fc02484ad037e0bac264800d04b205240918859068213920a4c4ad037e08ac16584c925fe027c70e87a10f5649b40f088b901621144230848919a2352418e8d02809302fc01a804904ce00340a481d384b232b2024c0bf006a12b4214800d029232b402482db08c2325a0a4c00d059612b497f809f0f56078445c845108c2122401181491a9902fe01a81d3017e099c00683670686085465543438456099c25792ff0f4611040f88d20842b486430640bf842a12bc01a80bf06863a7c6558cb9243214bc1f88c9486871e843d1911f08824c1c6c540bf845612bc1758035001a02fc1a18ca718fe1864a4388cd19510d0e11584c925fe1e8488f93070686521c68e431d84ea0c720e9c4af099200d4006835704ce0d9c65f8d930586027c70e81e11b4e074c21b4367a89e00321abc4af006a003410a8357197e364c161809f03c217bc21b435785d6132401a800d017e12bc65686a31c3a348ca438d9086a30904028434b813e07821a4c6190aa10ac617082b08687090470e8d888683114423082a5191906760ce8104861b0c3469a86ad199d0cfe8d9833f08f20ed408b848e865312f4060426784820ca4133800306820d0c0f88c888687090419484ad000606fc0f88abe8683115c26284ad09ca215c891800329a2237c567426784820ca4001834100f62b341338cbe86830904194800306822afc1338c88868309041948003001a0d0411594bf15990d06001822b159e3804565433b9c1a34ca194c0a300190c9688f84030cc50c7688f8663260a22a49cc43198082098e25f84170822104a022c6b704c5009e01380448573117415c430f85be06f2168c2cd05a10c3620f844e83ab4d1c09841a588a20752000c00103490a4e170829285f7014460a4035841600d2109c3b30425078626481e109c901264ca804919750b7659383fb16210b3e08d9044858b179c1cd42b185be2aea14bc5df1afd0a4e17782eb18790a3e194840c851b020c0a3902484031c5c177810d040102f605e8c3284c71db4705424f9a6e4e4c6664135826a117a123cadf1652382c589422f908a2fb2100d41b00164de20f4c7fd1a31053e0a787bc828706640b2400389ba000c105803503b60412022c04502ba21940a141cf8a1614340e740efa7ee08a4a064003801a082c01a80ef00050786a14885881df12f407184db019a0674077849f004611e434341b986f2436207dc48d259503be08993c2814b513452740198e3606e2001c0ff001a082c01a9301001a078400c820b006a074405284dd0eca0ef407880e3036603bc7e58fa51dc243ac0f48dff01f6015c9e1819d000640e424687950f260dac8b3883707ea080487f83db0c6a0e7c87c42019dc2092c32090cb206243e20f4c6e71bfd03be0ac9384814b078400c84dd235a11f200cc20b006a0bec07184d900324f241db841d01de082c01a801903a210f40eb81e90046462425e8565014a0d2c1da940922d907a61a183db0a2a0ea20f0c00d0e36082c01a81b98982067606085da81df0ff48ba4035833a014410a830f01b601440ce8201006a07c40ff800d05ba09e422b82cd095e12aca4680ee806b003418780db00a2067410082dd04f2115c166822f037207a40f08a95006a2b820f0c4ad095620d442c871505ca0e6455381810592383c0fa8296837308bc25684ab10b2449c42b87f308ae0b340dc859715c202dc1278aa71c1e07840fa8359151d08be56f8399165108061008215895e10a2100c1f1001a107c26e8247095e12ac10a828f10b106e656d83991645068e18d8504833b0c3c0f8830f03ce036c028830f0402067400681a303722fc449f8bf50092114423082a517ad06e6166826308a208bc13c81b91b1611841528d468373098c11784af051a11840dc8d4a851b0b1c0c082eb0e2a212c45688b5116e101c3ed830b03ea21cc9ca80ec84c712bc26484e510b2449c13182b11b15098e2578597148201246c9422f88a24e1415282ce842707141f241a3895e0b740d18bf129d2165c5fb41a385ba12bc17584c9058e084c91384e52872215c67482f103fe09bc1aa81a284270b74257821304de08bc2cb8451270a1a5c3aa422f9b221b5c6774213858e060417584c9034616241b788bf03ea) (ReplayFast.packedGroup 6 0xefc1d840f181e20bbc60240f187960f2411986e9180609e45f880b30a061334078926d012e1e2c06582968a0711dc1e543c9813e0f245f88c0505de133c281926d0cfa300a281c0a901620cb43618bbe8793301405984cd013e0bbc1b994f524da1ec42598c030f3e2f9c344887d0792116c5ed44fb97c20dcc5eb44878b1a25fc18443d183b6079c244832707a207c41b785df001212121e8c3d103e20dba1e8c1e7001203fc2448485090e0b1c42583d10af222b40388099017d13b6894936e89d30ecc26988ab028e0f92050c0a10e790bce7f080d31e8d0a5e78c8fff01b23f42117c22f05e6178414b42f385e635e2099c1331536177c58444d78cb22c120a4c46d0292135c9e6922d0cf645ea084c17f0211139e208886d0799139611391ea89bb12cc436807508421e64227449988ce117c3ad8410812b025400f43f187b60f343ad83e8821b4eac1f840f785960f9c2bc83d1115a00ac891810d01ea126407b4187899a061a264d2a70ae20f8c8fd85b082a305449b244c786d604f422944c58b5e472c93242a985a606c415493531e4208c404b85d107310fc62dc8466829f0bdc363814e84670fc411981011591130e0a08806846708cc08183f08007000c93f42a780060a9a007c003001d002600180088983000c2ad41578006055a25fc0031619001e0018006895f000ca0944ad8006517a255c003276d12a6001933a893f000c905449b8006250a244c0031735121e0018ab4890b000c633447d8006365a239c0031b35119e0018d7088c7000c6b744618006309a22fc00319bd115e0018cd288a7000c663444f800633d2220c00317dd10f60018d44886f000c6b144318006346a217c0031b0110ae0018d848853000c57b442580062ba2211c003162d10860018d288823000c688440580063412201c0031a490fee0018d2687eb000c5d543f3800632021f8c003195d0fa60018bbc87b7000c5fe43d780062a7a1e6c00317950f2e0018bf88787000c5fd43b780062dd21dac00316710ebe0018b2e873f000c5a4439b80062d4a1ccc00317010e2e0018b82870f000c5b6438380062df21c0c003189d0dee0018c5886df000c631436b800630d21b3c0031ad90d5e0018cf086a3000c6ca434f80062c6a1a5c0031aa50d0e0018d2a8683000c6cc433b800635ca194c0031b3d0c9e0018c68863b000c5ff42f58006353a16dc0031aa90b0e00189e88583000c69d42b58006354213fc003191d099e0018c42849f000c5ec424d85de133c0a088bf0f5e386c07a81858d3a0612119c003190632bc15e92991bd2329c40284d108d20ff47148cba82e3143c0b84049809208ae1e188c684471a5c13141d99c521b4c98241558d06044c088407b8e9a1132009c057075100460018d290022004c2348d208027000c6948223000600446948d371c1a11dc6994011800634a411180031a52004c2698011096e01ec6978d372836485c3d786110c321e8c61d925103a2140c68b407b8006348469482f5067634da009c00300223484694810101662bba008c259000634a42268011096e08ac6858d1700260c4469984650ca20f1a009c0031a2e34a4226801111920ff425b84d10456342c69783ed00264a040a88ebf1d1e4ad474d4013800634a446484b7078e379423281491a6500460018d29020212dc1158d0b00221194699831107fa2bbc2688d371c521e8412c8d371a5e08ac6858d1707da39cc5e881d103c630ec30c807a8023000c1198039045634a401184d11a16096468b87bb069e142c2a1801103b2004c0aa8bd100ea3e6478283911f3d07660018d2902022bbc00f83650aee34da008c01107760762119c0031a521134896854d0466027c64382418d221a14088864b0eb908ce0018d29045611347f38f8104b2342c68b83ed078a34bc7f58f170c9a0e447f4422b800634a4115846f02022bbc1e08d36845734840018d3704662bbc12088c51a52134c177822b1a5e38346e08d330f5e1e8c98286110c3230ec92883e51a2e12942598e73049e53d45e8808d190d09063da83728467000c0808d288457000c694810115de23440018d2909ea1d4c6998d371c1a0f04690415583a2078c0aa8f2516b1088e0808aee842b12ec3a484f6840b1c7438f80308403133c19341f780ee50cc9af41e187da22220e9c003177a1adc5f741bf898652920d2c6891de61f720ced2ed24a1063e0bd85b4829320e40c741258bc22b9206dc125034a036c11983852189036e1c894a280f72d646978d0b15de171c69b40518d7a0812024c2e32561011e26592e8806b000c33c40198bbe17745e3400d87760932001c003009203fc0288019059601240068047006a4f0c308892f097a09640608c7f073231d2028c04901fe011c00c80350092322400681d3001a07dc1948c788033012407f805100920034023801904fe321a00cc049001a006401a4051806a01240068047003232fa024c051008e0124263800d00f62afc17182bd125e184493782b508ae2b1203dc4af001a011c11581bf04b231fa024cc8904562b3a023c04700f60034024845108ae1184152825925fe0b0c2578d4d1a8e138c24d8d0301fe2bd203dc07b0092003422b846101b609646a540dba35a003203dc051001a130438d803509ba0672024c04901b601ec00684af25fe1e8c42c84e50292))))) (q (q (q (ReplayFast.packedGroup 6 0x4b403e84fd283229f203ec30910161f4416f807d09fa1cd40af8167a8322b3a0afc80b0efa201488f861926fe0e94588884f15f504b616f830904d220148918dc109fa506493b88291959034e08c815f025a0b7c1088119061220148918dc101a62de427e8797168203ce1ad83fd0459034e16f8309100a448c6e0880b0fa2084403e81690b1a059c0b5880b0efa201c3d1880522460b7c39a85b9074a06ec06980f282d3363c4278d5c82c713142da412d85be084408c8a8d164a0c242c684fd0e6a201c4058acd0f461f443be812d0b7201f40b3816b074a2bf406c81bb098a3f120afc2df0422057c59482bd096613f42938339159a025c2658691225a2c4a0afc2df02be0c2413488051016448c3e88dc100fa364c4278d6082bf09a45c7408586722ca203ec0610b1e05aa000c0130002134c1894001800221bc00940018026016c28d84f1020206ac0f381ad026e07ac0f181d1032611d422685b5010a0a14113822504320a0c20d84a100020954033807d02be16340c38d0882bf40447bb80d31fd902162da815f00ce02145ae415f80ce057c0428d0082bf061c2c690a882a342640a890ab0c6a429a0a8d09902a218cc85241579a061334059926c82a318c484c41479ffa168c7a0408b81163c447dc815d1f69022e0458f0d02be3c2a045c1630115051607c83771ed1045601f8f3f292a3cba07cc12900ee0e341ba8f5a80ef0e441c781b880b7004c0f581d1007b22ac73681471cb9004e00981eb03a2079c94a81f90209004e007800903d6078c0e881e7020a1d8403b801305ea00f403387bb00b6055c8768f7700c208e202dc2d30d221c3410e846d08164dec11b837103ea0e2c1cf9463076d00f60f581e7001e07440f1810500260bd4004876102a216d42648691043a05a41b6906f1ece43c425480610bba0e0a009c1e703a2078c0f5800f00ee4ecc0048761020a06249ad82d3007a004c02d869108f2167c0b9870f0b86443c972405b898a47e434c81728027079c00781d103c607ac0828189007a48dc03b80090ec2004c1a3841d022a016c01a82832169016e34885208027079c00781d103c607ac0828189007a48dc004876126b60ea400992a70a2a0dc41cd83b507320e0c1288386807b0be407c937b2346016c0a2803d003d01de0f3800f03a2078c0f58105031246140b682f901f2069c29880770d9a11e4a5883ad06be05120d3c0090ec20bd44ee816900ce0db43dd900b1ece0dc4069851882db00240f581e70ec2003c0e881e3020a136c9ad923702da008c17a8e3513ba0f8c812832b04c247ec44c87bb0dd610fa0b6c1e7001e07440f181eb020a48dc8c280090ec2136c0c4935b05a601dc0b683e3266e49941f2835f034e0ee428a8605006206c4154865d231a0a720b6c16d23f610e42b98205055a097c887851122a101de901817300ee47e20b9c3e30106206c1d08172834f079c9ad800f05a6154c47b81a708f211ac26f436d87da0db20b4c38707020d9c22f849900c2163c09e816910150db61fa84030b321fe401d4129825240741c9837d21a90bd613882f4867b0b4c22a432b86da1edc19e832a8a4b133ca52451f95ce2bb44b68af08a3711d43dd451987160e6c1cc84b50a4d024611b81ff01220a0c06585fd279914564b4800080fb2d7c5a68b6915022cdc266807c89db0fb42ee84ec830f27cc57d8d5d1a92061c623436d8f6e14541c2836d1eb514567a983792175062e16b85f30315143e05e80308a1b2c045838e0116150d9e1b3850b0206344a285c3670a1a0af4234850b1ac914361b382bd1af20404582852525323592285c50b25322c12285c10106cd07de25a82e30e9e0acc4038665224e07dc38945059646108c3a78807028211dc5878e01163d0a3e25a8715100a0a3c4034503857a4a621fac00908f90fce171911a87df20141fe84691c5106be25d81ae87930f24201847d0e960d421e4c3c91a5a1d2469743c98eae1d446d042e585ca0c721d8c3f31b060f32186c5df0af10b961fa84e30799094e129830d1a4509c6080827104ce0b940e8824e85cb0ec40048811069509c607f800904e2115c202800906960b2c25a82e505b64b642e985dd087a09641604271869609c41e483b1096a0b7c8d792d7100e21a412743c984fe03fc20282df094509c61a582b504e209fc8a288b90f020fbc1d8427184e20b7c1d8427183fe0be41a580e30c5a09c41d882cb115e10544038e0f05a6093a138c34b059612d40ff81b304e209bc20288af22e6201c0f988750cca1e8c1698534876303fc202435580d2110470083c281ef177407b40f18d3a1844a24406980d203c40e986e917ea0af41aa810115490d560e986e909960ce45cf82e327262f040ff827305ee0d540bc41d380120f6a078c06901e2074c25a872105c60ec41eb94610aaa201c1a9813287630afc1718307026b09cc0ff8805026a201a0e9c2bf0e5e12d417194610e46155440381d30d6e17741a98bb884570afc08084410ba60fa2078c4b50e420b8c11581010882132c3a18611278612bc2aa406980d22a8408083ca80d3140c5f883cb099a03c45e682e1016653441e487af0f6a08cc3d19127118a1ba46018715096a49b46d784b70d22025c20b83f90ff601a41e586e918060b84266894b180a1d043a18e3726de1abc35985bd0a66) (ReplayFast.packedGroup 6 0x4c08081eb03c607440f382bd00ce0b5c048841f01864a64095842d0a1904ae31182bd0602201c3d1929905ae12cc2dc86a3012e04ac2168acb0a0e2b3a095c6e901a7034c42940c38c46140c54184b30d4629f43748a8b1c022a3a048c62303160b5c04880c3028e04ac5b541478c4612cc35182bd02be051c04b85a482bf09a42d9414796861a5c8968b7a81870af453d8a83150a12cc3518a7d115e201c3d180998d2e1f142dc40918c460b5c15e80910602201c40587a30efa057c04c8ac315621ba4a0c8b070b9e030c5854099828e02620afc2bd013e1a8c2dc847f15620ce45854147896612ec216844d08d20ff4184942d0c46201c40587350f461df42dc8097082e1cac34b8147159e2b2c30c83a481330af43398ab30602201c405842d0f461df45888433074a186458a409183160b5c15e8de9100e1e8c04c85b9012e024417084b30d4612ec216815f08a213d439b88530cca121c654415f85c212cc351816b10a6057c609416b857a37a440387a30b72025c25d816b04ae0a3420b416b85c212cc351872b0d2e051c0afc269195902460c58469225a0244020409985ae0264095c46907fa1e5c42780e586c60c6204ccc4d04d235aa033c2bd005a000402d80130202074403384b5061250b440387a3224e4eac1f380970b7e0394561814125323262033c05b03a2004c080802d00ce2c2462a82691afd019e0f381d103d6004c080802d057a0ac418088070f46201488f84b30b721a8c04b809915762b340338b1326fe2ca2033c0670899026615e82b10602201c3d185b90132027404b84b30d4610cc4029299025609a46c98cbf089a44b4348875c825702fc63940f78c720f1431e40f387da0452016c02d05ae1c8402d81eb06ce0004009810103c607440f380f316aa2bac61b80f709ea1d241e48d311c1a347442785771a0e16d495384651e4903de17584b309761cdc34b844d046653d468e40f380b607ac1b384b3000200b4009810103c607440f3851d0d4608cc429851d09661a8c11986e9057a0c1c40387a30b72025c069c55d05061a5c19e409186c61e5a016c05b03d60d9c0008013020207440f3802d15d62c8428e82bd0962128c1198301100e1e8c2dc809701c900b60f380f30022078c0f581d10026040402d802d06ce000404884f509e6034c3d782171a3a09346984091859612cc175844d1a3a370426680b3123a1ebc9368233224e161c04b82d30e4e426c8058665012103ce02d81eb06ce079c0e88013020200b400080f305d612cc3518233057a0c1c402880722461e8c10b85b9012e039407b40f383d6079c0e880130202016c01682eb06ce12cc3518233057a00041838805100e448c3d182170b72025c07280671b15039616991730aaa199412e4067a25a1a64120402d956e30dc63582e1057a0c0494c88070282316a000c05b002604040f581d103ce06b40008367005a2adc61b82e1057a12cc351830104664a644038c5b096e50641fe8469081a31aa016c05b03d600041b381ab035a004c08081e303a2079c016851d00ce12cc35180e480cf004c0f381d103c607ac080805b035a06ac000802d00ce13cc27a851d06ce03cc59084b1235e155439a8807077e05041478b0f09962c8a079c309100a448c10b8309100e1e8c1b384b30d4616e41198097025603cc159866506ce12cc2068419298a100481287bb104e1cc2079cd8b01e61e5a033c1370a3a21bc28d80670a0a2c82033c067057a4a6407bc44d1b15019e23b844d08ea16d48c788052246085c0338d46805b04640808b5515d60bac0168137002203dc23b844d08ea34b468e8d071b8201842c883970f6503de1b380f70f5e085c2268d1c81ef12dc069402d86ce12cc0808aeb09ea13cc01687af0f46034c74f801101cb506411940d3a24e1e8c25987151b5e4dbc1df8141081a34741fc84cd0ff500b610b8d1d0f2e0d8c1ad87bb1a0e039406d4001835606b402d8013020207ac0f181d103ce064c00084f509de00b407b815f15ca26fc06980111a3205a630c9307242e443419188be81a72d3c08c874904ae345427283371a321634069415f82be05a4584874904ae506419b883d0a1905a616f82bd060e201c402911f02822c049bf8b0a82bf0b7c15e8307100e201488f9123042e4c1c0af8d7f028235aa0afc257066e35ac42787bb105103de6188ab1057a0c2494c8805189a0ff47148c56805b004c0d6810103a200b407b86230422051c55d85b318e5051e31182bd0e6a13f41838073100a201c3d185b90132051c05f94191839051ea0c8aa881ef00b40098001035606b408081eb03c607440f38aad166a30f4149807d00221d2412b8c3909ca153c2c6815e80fb133c38b80f6805b004c00084f309ea06ac0d6805b020207ac0f181d103ce01f4016801101d71d74075861904020b2ca5281e109962b8c4278ae681d7177457882eb07ce15e44568097013e448c6448dc10d224f34691402d8e92095c272854f066e00b40b48b5b09664c1c30c88bf242e1e8c05482f30d3603540a383c501d505a60af85810b1e16340a88d091a6a18442898163a42e02cc68f415f82c604b68529095078a3e42069d3070c32230490b87cf0d36035c0b5402d8cca29fc5768af10b1a0ccc30c8ae7005a087ca35909d08ca2b8a03ec11905be034c3a48257066e)) (q (ReplayFast.packedGroup 6 0x2741a084cf224216141e44007811a0274105800681a703fc046409d8466023416683f5008e0d5c069827901fe108c165809d0f5e4ddc1a040d381a60d44023835722420d02060c345091d02761fa84b5224e1ca43d18daf008e0d5c17387151c1e07d43f3819700020f2a04ac0cb034502460068104811b02342179259001a108a046c3f508060afc02383570806174c1a04047801e011c0758422808f0274201804705c60d02023c09d08060fd407180c106a207fc04a937d085e011c1b7808d079621b428580e503fe02549be842f0682132c0484047813a100c0ff809505be0394079869d008e0d02079c09505f2464409d809d08060b7c1fa8001079621b41f081810a161f8413e81bc81cb0fd445f911f01c903ae04e92588183002406040e59c1e0f8416983ca813b02741a040d381fe108a04ec3f501fe0aac2114095812a100c1a083f5013a034c1a8409d812a039404e840281cb025492c842281a709cc2718232812b09d41a880090129030604a840324b2108c04ec3411c02374c2174095812a11f407f842305560d0204ac233286e11f203bc12901f201dc0a28f58811308cc544811b154101be25d800880b70e641d7886d070d014e00081f2807300e418f404d8ac61f2a01cc8c9007244b2009c01306d60bb41a1401385c60b7c193400d801e000412c8dd301fe016c25680290012003400983f4801b00346e980ff00b612b40ef848911060e02006c00901fe016c0268dd3095a082c06980e5001a025400482bd01fe00a40298805100e447c20387a3224e51f408593ab1b5e4dbc71b8089013a14cc32b806f07d21f4c2ec850880df042c11f861b0da204fc43d806d00de493a006c0ff00b6374c06984ad01ca002415e8029052a06041f483cb07e2003440283af018209141e1869d0b510396014800907ea074c44180a308cd034e2568029063a0d0444180a30675025607f805b1ba6025400482bd00a6201c8938259096a4d7c3948533095e195c0048053100a1f8408781b3095a082c0de86110c3a186c82586db0892224433b86d503de039204ac009057a013425680ff080e2014029c85107e1013638b8715065100360d9800901fe016c15e8dd3095a13640ad813d00be22bc402911f0fc21fcc072800d06c206f418e82950e7e389c1ac400d81fe016c00482bd115e201c3d188050fe6136430893c3021a025c04a804d00a6412c00683e4812b056c0d981f280a7184426c804d20960f941dd80530129013600480ff1ba6056c02d813d0366017c07286110cfe044434785a10a520f8c256820b025e034c0548443036a090c2af810f03f61b540268651004a16ec38540d389b248dc151829901a503963af828320c5034e1f1836307ca0ee4041867f10820444a0f85a1025e111c1b840c18eb60afc2ab40678bfe0a8202dc0010052100c016c0090022028c273402989b600b407f802900020f3402d836b001218b442588b50fb606541098410805b00a425a80c105be00b403380010c5a4b5c1aa831c818300a402d800110221222016c029102200a400084b500b6122416f80090c5a00b42aa40678052030407f805b00020ec42ef8066818303fc00082e50051019e25a82bf0e5215e445c809f0f0246bc17d405b83a2030403380ff001218b4014831d01a608ac12c805a81a70c74a3f835505c9030607f806703a20f32033c0291022019a048c4db0339019e01480ff10da212c20888ad223e03fc1a184bd00ce030422940679c160964218405b8c5a12bc25a947911721e0424c83cf07e100a6004832901fe0024210800107b60aec033847300b6113c3f8802880cf03fc004842100020f6c15d800f00b6113c31d842b09960f3c26d93fb26ae119a02dc00101fe002421083db057608ec2e9842b09ba0964233402d84b212ba014cdd30855004e257803a800300a403381e700020044016805b002604040f581e303a202445768ae514fe2ab42c684b709da2b8c23a80eb11a10246014806703ce0004008802d00b6004c0f581e303a2064c3ae8293012234d45ad8d190b1a13b44688d0c81872d3c68a85b5081e3402014c06703ce0004008802d00b6004c08081eb03a2064c16580290526024461e8d19096e134c23b80eb0625024603e89bf02d230c203ec2cb0a4a01f2014cae5155a12dc23b80eb15e206fc189400180264b240098067005a000402d810103d6078c0e881e703160b5c0148b35169e29fc5ab84b3012213d45ad8e0d16a20ff43cb83c101c90246226885316a2247459d402985ae00a40488c31187212cc061844d10a630cc0a58c0c818730c425984f509de30f47068c3307fa38a43d08e9f181a1a5c2898262812300a416b80911a2a034c69a80c30b02163c684847528d6058a061c0c309ea485c13580b307da347c4278d08818704dc42985cf01863212069c6191a69024601482d70b1a024406982851a3203cc259861105d63224a7a83e31a464a9c1ad80fc81a70bac16b88530d2e034c27a809727da348c1fe884f04c503ce2c6818b05ae0a1468c80f30b9e095c09686930082481418b40f39912030e2598e9f28061e9a048c619260e13fc90b88c10b9e1dec12b94190cca1a4c14286e501ae3d149028f4880532b940148ae708d2213c3cb85b515c64a9c079402995da1634556802915e1019e016800100b6) (q (ReplayFast.packedGroup 6 0x35634d80d501ae3c5206dc0db075a0082024c4d3009103f61f6802081e3456418b85ac81d72324395844c81cb00a408240bb865210841ed94a908cd0186030802080ef0eac03b8020815f040401481df000d01661d4832b004300840578d0d004202bc20280e515c603ac6858059049a340a02cc021015e039457180591c1a02ea075c059017602bc01080e515c604a402c80af00420394571840504b203c4680407d8fda06ba02cc0af004201f46858021015e0164202407d815e00840728ae305de101403e8d070ea603ac2268d0280fb02bc0108ae305de101403e837f1a0103ae20f84b5004202bc202875302ae53d404b813718f5039601080af02021012057c10303e200241a582f50852001c16181db04ce039416d402181d60b84057802101fa220c6a140fd8042096409740eb804205f409340af804200045f0407b8382444a024c74906250086010804900f602bc075815f17a903ae0e88021057a02bc267833900f6057c61f40af8092008413880ae80f70124010827100f602be0008a9880f714f4093404980f602bc01082e327de201488f804901764ac41e78271024e2bcc69c84d303b102be17193ef100a447c02480bb25620f3c093807b08d234e203dc12700420b8c9f78805223e012405d92b104e20cbc12c8af48093049c03d8477009101ee01083cf05c6105409380af1a810126010827105c610549f78805024e134c197821515f9008603d80eb025a012408880bb1c1a00840f78b5e80f704b4024807b024d03ae0968049022202ec093874d2566040454c82bb0fe2113457a404981d6049c024810115f9012602482bf05c60c144038141024d03ae024812709a20fbc3a7404981d6049c0968101009203f401081ef16cd03f609684b5024e1d4c25b831308ee125420680fe81d7049c096810100921d4c57e88e115ea138c2658ac101d603f4139847703ed012605d813515fa012457a4135817638346a589e3005504b6093812d017638046a384d10e9e201423483fd1c52040457c412d825a35640578126825b0afc0968af9026a4a646a34135825a2be41268126825b0404093c2db025a003409340eb85c60afc251803b0566096c1f980eb27f5049e096812700120d2c17182bf087a132c1f993fb0d6e184407e82f900120d2c91b83e30946387c0ff827e825b00241a582bf085204b494c843c825b10a4267800906960b8c15f93fb0c2249bc16089910002093a093c12701fa4454402911f1c16003421e412780120d2c09380bb04e6138c13f41279c02374c21e40f1817603c4081812d024e04a67068d02824f03c405d8103025a049c3a68e01025104b61de84d107fa11a47148805025a1d3c5e28c7b05ae088a096c46907fa134471487a127b1049e429812709a20ff42348e290f4220143a784b30ed5049e429812725663834681812982be351a093cbc5174a1fa45eb40f181e20024436834a81e3409c3d788bf017612cc03a941b0152133c177936b0e821a741968103024e340a05dc0f11a1200045ee80bb079e34fa078c103056902ee15a80bb0206342205dcd5f01762bec17082b5057a0cbc0bc40bb82020ad2057c2ff00b31ba43a48477259201645d28c7b079e398c645405980b2044425d87490d1211dc05780f10259016633e84bb0e921ba43ee868908ee04bc05780f11a064d2c57182ef29ea02ec25980fd1a0219c42f8840900b2143c10185710e1903c63a4867d26960adc08880f11a8e040494c8af881e31d2433e812f05c64d2c15b92c9060a149c27e880508fe448c19c80f109f62e5c5ea8395025103c634484770e9219f4097934b056e149c23f83f30d3a1c3c1718305100e1fbc3eb87dd0b9e0e8c0ee80fd062603c413b84d5150102be04b81b68043008409d813d015e0afc94c8d488043008409f80090e921ba415e88a12532201c64687d70fde1f74964809f0b9e0e8c5eb4021899e0afc1ce8021253203f42718135191904fe2818d4a827b04ec0578d5c8277002409d82bd11424a644028d4702be0cbc69c413b85fe056c17784cf0e9a4acc310813b057a19d407e88832532124434e8d3901524cf4174829b053217aa078c2ef099e0aec9f78339100a448c88f941b06e6386c98280a916be03c4620413b97ae38345ee4137896e11dc0958dde825f35340978d0d05b6140c0be412f82060b6a057ce011a96278c0978af500570afc1718305100a447c98284cf224643bc2488807224e1e8c9d5936f1c6e36bc2998667005619d405780ab00ca1a942dd86ce825f040421e412d84e2341a095c48d24cd0446390862d022204ac023411182220022095c747097618ba094d2c91531044623b848a821f506c0c28e1a821b12ec38d846907fa1a5ca0c88951de503fe403839c81fb03fc6608457057a04045698cdb099e03f207fc10308ad03f694c83f30922061466840f985c62642079c009090a0f4400081ef06d61224408800681d719542dd86b50e49039625a807902d1038e3a6852a81a7130420840b18236058201ac007008e1c843af800d006a1b3412490b4813b0afc16483cc811b12c425692d90ba6179c18e404780120234023834f0652113c210800d0856132c35b946305120fca046c047001203fc1a74047800e07c4004844f002218841944007800e011c1ab80d3084602c4173808d05fe) (ReplayFast.packedGroup 6 0x515a01ac001000602bc01a804505c61894402911f0006073c16a81ff05ee02bc4558e6d0c2215d40e381c30c4e044c39f8043040e200c34e80c704d9011600181d7015e04bc0228a8f164e0c242c6880b0efa50642e78059862a18e2023c4750ea9011615e82d50e36075c00182e11bd220148918dc1115639b42ba81c30c4e172403785cf008a005c5bd404581fe1b140334035857a04bc0168aa7253209645fb402d857a0b8c1838805065e2a8c7008259153900a600481db03ae077c001800106ce00a46018bcd057a00b2014c00903be0d9c00180af03ae00a415d802d164237a4402912305c237046c584d108d20ff47148da4805b02bc38d8309100a448c88f802d16462e2494c94190d2e36342e788c909a20ff400b824a805b04bc0e7871b03fe50642e785f1005a2c7c5448e01002e2c3c26883fd049603aa016d41b1c3602a434e85590a1d00a6001800903be0d9c25c81db015e075c000801116aa2bac38d812f1a5a34c47068d1d09a2507423483fd01de506434b80eb109a07542da817104963c9428080768013076c05781d703be06cc0008009005200d40088b5515d634c426782ef025e34b416a871b03fe39cc3d09123223e03d470d936b260a02a434e8d1d0c2200b201ac0010366077c05781db001200a401a866b164500ee3358b20806b00040d981df015e076c00494a9005100b60a7807b055e129400b85cf0b9a01ba014cbcd15420b8425982bd180a1cd46f484cf00e620142488527010e02fa004c1db00120044006852d03b600040eb8b2d025e2f3c2c68bd3015e2a5c17784ff0c2200a4461877d000e4cdc2838bc88053076c0008bd3015e2a5c0eb8b2d025e2f3c2c684ff0c22005c9b580291791003616a812f0e36076c0eb85e1001a221c3eb802d16b6004c00b8496805b000c269871b025e0b540068885223e17840ed80af03ae00b4252801707ca4eb453f402d8e3604bc16a800d110e1f5c2f085c902fe004a014d3370219004e163930a801b17840ed81d7002600345ab40138bc2076c0eb8003002600345ad40138bc2003c057801314fe38342898b5080271784006c01702121722004c009079e0032007c0fd001d003616a812f0e3602bc0d98001057a00342d98aa30fe22a7400985cf026a1a540aa4013815e075c00081b30b6629e400b85c903860b8c15e80af03661fc42d98303153a202c99b877d000d0036000812f015e075c5998aa718120b84184858d0e6a201440591230efa03dc308852d000e4cdca688bf6801302bc0d98001079e2a942d98c0a800f03f4010863e8007004c00681ef000e00a40f681d70012000c008834f05620af41838259100a23942154003801a075c079800103da07bc0038013005a00a40018425096a01e41a14003801a07bc003802903ae000c00081ed002603cc20a802d8052126c1e681d307ae06a426682590881004e00681ef000e00a40f681d70012000425780f300260f340e980030075004e004801300220f3c233401380520b2425a8729116a1f6c97a80d300064b5a007c13b0c7d00360168045001e011c00681df03e218b40048001006a02ec00984b500b2016c2aa85e707860c74700844080b70fec21892b10685016604e88bf118e449c3c092f306060f32023c0a3001d00d626c8035018a45fa006c1f108c6104415e833b0fe2003421b4045805a124c007c00f07a20112007c1b300a60c6c0d9800f00a6001c0148095008e000400380290366014c007809500b6017c02c405b8012096402d40598366014c1908544808f014c00785b508d60232007c00f00a60b34003802900020b4413782f127ce011c048809b274a031c02c409b801e014c00082cd04de011c16892a700b10246029800f05a2016406d843b254e164a023c1ff1c7a4914924402d801e00040168047059a09e4348846d011a07fc36180a5006d02361e881f1000e00a425581db00120004225809101360b2c0464091854e4e32046c0070c3200a4004825900b612bc25a85230e524bdc1eb4047812200b6023808d005a001c0148095897e025204dc399089e026c1a7408d805a001c014800f0012000402383d1059a07fc139869104620464046842b06520d241a7408d87ee126c18e816907ad011e016804581ca001a016c00f000207c40ef8045020a00b400482f90026011c05180ba808f0af418388090f3e202c3e888070f461a4413984b50aaa4eac2e78097046a046471e8419282e114423c805b00c205949df80de808b01140f880010c5a011c04e81df028602dc24f8303100e18b4023808d08820dec1ef8123086d050e00081f10c5a011c04e81df093e0c0c403846107d20f7c091845e816f0edc2e9838a811b127c181880b0fa2201c89387a30c5a011c2e9808d063a0a9c19d84b526de0a1ca738061028501160ef81f10736114c21884c7016e01141a141798c8a47d20b9c0fd02764392010c58f004105c6232802082db0e14010416b871e00820b1c45b0041058622c802082af0de4010414b86ea00820a3c393004105161c88020827f0e34010413d8b22008209dc58b004104360868008826f191c3d641218dde05c205ec51701790136025804c80df01bc090413580de5302097c6e9001104b65888d1f17e6364411e8bf3079e359a094c5430191049e09984d681ff083403340d7852e)))) (q (q (ReplayFast.packedGroup 6 0x117403c804b120a202c030813b151e109c0eb8669157a18540c185d50b8100ce025809f159d009e18488070f461f5c402883f2532012c3f883d901d2539c04b847f09020ae401385cf02cd009e0cf8119159e0b5434b823703fe2b8200ac4cb009601cc0008015152d00765758e0d1a6100563f18035031a2ab2003c0bb000611dc01b8003006601ac05d8015000e012c0398001010604bc305820b0166133420f804f00aa3c7471180d920023f5413d8273044a08a4110821b00a63fd480981c1036614ec7fc802702ba00745a2405580aa015c06391fd01261a442704055819607fc0688937025e182c03b85ab24f2014c34882f7046a47f402a950504c900de20f80bb0096005400380b3025e01ac01b80d10002182c84f808380d602ec00a812f000e107c0008019045e53440349123100a189201bc0010c163e0c804900f078a08bc0428366806701ac20f80bb000e02cc00a8163006601dc0258083126e45c4000812f0c160f1c1b3841f0176012c00a8007016601ac0b1803301060344000812f0c16424c01b822f010b18c490b4037810a3daa019c03301b615bc1b49005201205b478d40338096000c3dd84b70d22134c27b803302521c1c11a40338066032c71a803680d702ec00a812f0002000c23b869100a201aa041d0072012055c78d406b800612e427540519cba05e47364033825e01448048033201501460978051201a00cc8084051828a3c6c0198f1e802b014404180150006000401e860a802b000c72e80148037161400d40158106001c000807300a2005447a80190526370403587ae810b055c86d4083800201cc0038051002a0b2c94c81d7000201cc0038051002a02cc266808301661334039800105de0dcc3d791270b0a08cc4258ba28107006c5ad8bd3023612d4083858480a3012405d401b80e6322200ac011019e4a62003c0bb083e012c0018015025e001c0448051012e12dc3488ddf0802020c00d827306121804402911f048e012c00084b50aaa173c07d81268107012c13d823502ee035c063807680a3021402580010106075c0284085800201cc3e0804b0612201c3d185b927562c2459480bf05c6058c04740838002012c04287a3100e020a042c00100e61f0402593ab01da2c8455d847f0109022623b80028107020c55286251651020ea3094de80a32a34544830d14f1001e097841f009601cc000800315d62a5c00885df15e2132c42588ad116a447c3be8eab15a22ab413981ff03ae29fc028847b015e001c0108ae502ea18e2028c07300962bac0008a97025e00442ef8af11096132c456911f1d562ab40eb8ad104e615e400dc001012e1a4494640158176012c0398001000611dc0288131011200540b18083014e1f0400d806101a62bac54b8abf0022177c16740d381a6027c5678233159a2a4c171841481a703843ce879f0f4620249d5830105c62ca200dca7f14fa006c54640a78e921f72041c089002a020c7368002811f018421a4083800611dc25b80010c161d2409581a4802b000c0398477096e012c00084d31cda499410a8083024e182c2b58117082613841a28097006215e4107801116122a9430080148113000c23b800100a204c403980530392070c04484d30c4e18a410a833f022e0b64305808f0226167c883408f896e0ffc1038413014e1382044c05102c601cc02981c7000611dc00081310096134c10a81c50c16049c83990e7208a3dac044815d01fa2a0a028c0730002012416c81d7000611dc25b804b000201442699471007a049c027808f02c60316873909f1ed605140bd90f4811f47ec2d583ad29620d1c2ba83dd06be081431584a70b961004145405183ae000c23b84b7009601cc00080c50b5651bc06d80770c160d141a384d306be0d74102808307ca15ac1dd8031022e064400f805109c20bf404740c5883e058c06281d702b6012c0008003007a0f8c305812711523f1c7d0876720e503168508f6d21d205ec0a290f68093012400140bb80e6012c05d8aed018a00045518b1f083e034c0eb864915724fbc402911f26fe2c9a069c003009601cc576800115460f3c583805315160c244028807223e1f5c3f780d31596027c19a83a281a701cc0258aed00520b72062c04b01762c7c0008aa3164a212c45c878100e6012c1848aec817f0004001847502b102ee28180b300e600040018d3506e6485c3d786110f4639b4821405b80b6000a05bc4ff16b502be17b88a91c3e47fa052cd6911062fd201dc03b180501fe54b812515d5019602580010032049c15e82e1060e201440391230f46457407a404b8202000a00ac8830021001615d81810c321c5c16f93ef100a201c88f87e10ee61f5c39f8015061e159c025810b255a1f9c3e387c90cb6487c03f800500ca07f443c819b023e175437f401980e600040088019179a177c1628366814700f4001405f80be3dc204ecb7117162e3459880f916ad026e09d81610dc5016e269805a812b160409d84750db10246314811300ce1b2a046c4d108e2512a043c6bb06b651ac2cf8627222101ee7cc8f03028e3e6a026c5bb009a158c0dd861e80f3160c35586e280e7040c001406f812e377a02fcf63078a3c1a02dd2510c8a3972022c171027a194c7b440358b1a1a9c283845d05221b8c0d087df114d00a639080350051010e7368e5d0c22) (ReplayFast.packedGroup 6 0x1e5c0c8815b06b600e401b803b018a425c0b58f46807709ec13b82d905fa082201bc037006500e6004800f004e000c00a84d1009601cc000813300321f046f48023900a38a4117401f801200d4039875d000613448ec835b00461f0c1b28ee3007247eca02834d003d00e6001802723b20d6c01180010012003c3058035019200e41fe881f1bbe1bf402780b901aa027c032401ba1ea439c0a28f6a801f000c00084b9076601441ea4009806a005401380030e3612ec3a48009001e028c6ed85ef008e03c40b8813b1dad003e0018009006a1d2425d871b002a01cc019815b00a617bc0ad8061004216d46e580468013000c01a87490976005401384d100960ff4004800f057a0734184880510121dec00d801d02e204ec02b86ed0dca1a7433284f90659006e6be8e29160d003e00d80098076000c01a8749002a01cc00080091a6a2f4c0f485e10f4e1df4007400980760ff400180350e92005401384d1009601cc00485e11ce61e843d38e290efa003c5764009896600ec1fe8003006a1d2425d8721004e1344025807300022a5c5e791211c522ed43d08e9f17460024427805680770ff4001802709a2012c00083cf09660c24a168805100e1e8c2dc8097225a1a5c5d98e291525003e00e800e8037000c01a87490036005201bc1710276427c0c790f4802b00dc18488070f4600ec119809f0b72005201dc02700060004025803700aa18341fe84b706ce015c18484c30075015ea0c86971de5015602580270006000418488070f4601541b38141013200ea01bc037002901560a68158806f01cc0008bcd1ce61e840258aeb07fa009c00184d11c5234c200dc62d003a000c00d81d700aa16d401b84f500c200847bb401b8c5a012c03980530146056c00d8ae480ab18b4039801d0046000c0eb85b5006e01840108dcb018612e4023cddb07d500de0258073003629fa00ec01d0005006e001862d00360076237933706b60e9c0eb8796803700dc001862d006605c409d84b708d20ff4226801b01fa011c0c79092803700cc0b8800309a201cc5a781d70f2e008c00e801b07ba04dc76b84a6808f03f409d817309ea43b201bc033000612e43168073014649bc2f7856503ae184409d85cf016d00ce0398001000600cc5ab8bcf03de075c6968c39066200f468a4035889a000a019c033006e00d40258a8b03de2c7a01bc1df03ae2e1201ac033006a133c170800700060c2431088052246447c07a8e1b01521a7401b81ef065a362201bc00700e60004001805316ee2d2c02d8325013a0a143a6807c806b368c0f78b8c8067001c025803316ee2c440eb8c5d04d23642019c035009600040198ab9154600145934033800200cc5ce8269181100ce001862d007a0c24402911f009619243168883006500d602580010006075c5458b3105c24fbc4029123223e043c5c64033960e314c1b393071af9009e2348002803b3464421836680373db4874814502da055c87b90c90396437200ac25906cd001e003800300c6005415e92990002012c00381df002a016c20f86230a1a006c4418aa2803738044418aa6802b005400d8e0d0006001c039802700221d3400e40278036005400381df03de000c039800117a6009c4368475054a346200ec01b0006005400381df03de01cc00e8475004f1174059829316b640f4030923a803b21bc001401b800612dc00a80b3099a001c0ef8073003a009c088875308ee0044149812b24da01bc00d4027800e0054059801d00e634d200ed41b0f5e1e8c001806300e6000402d9042802b012c0398007000600540318aec802b012c0398007002a016c5724015800e07bc025807314fe077c5568af105da000454b8139002216740588abe800f001c0138e011c1a001c01386a7003a11740258073000200445758a970596177c4258015115a01d488f8ae52722011c5564027809601cc0138af1004e007402580010066049c1848807224e4dbc5528661161100ce0018027003a012c184880706a62ca2013c50300e634c400e807300220004013803300324dbc4569123042e2e544368c308067007403980110002000c0198b9510be085a019c003000e01cc04a801d0022177c42588b50efa0162013c01d00e60044059800708ba00040eb802717a62d6c42588b30f3e02fc03080de804f01cc008800100324dbc45b830b03d10076039804b000e009c36a841f000200740598037006a383468c82530d9a032c5e980751f090076039804b000e009c00e845d0daa107c0018af100661a9c0238aad012a0bb428f4047809601cc00181d714fe163437188a50efa010a01ac0730096001c013801d0e42117400080351c1a2f4c01b8d1909660cc40b78c3d0012322201bc003000e009c01a8e0d09761c6c001807309a600f41d98ddb1cba075c08e85cf002e2d6a01ac0730096001c013801d00061174578803309961a9c0738abf0d2e506402385cf02760c540504033804e012c0398001152e0b1c5788007003a01fc5728075002900a6033805c804f001c00082bd0fe24a640258aa7000e0c24404877b100e1e8c15e929900961fc40018e73004e1a5c5918b0b008e026c3568ae10052028a013c007057a009c03680710612201c3d18e7310121e7c94c804b0fe2117401994c301ba038424180ad016a24145918b0b159e1c148d688090ef6)) (q (ReplayFast.packedGroup 5 0x240058073001a0af40408301100a004c096800f10161df40088005150a220c2c680431601004602580070012002c15e808106022014134800d1106447c98286111c361a7400380092246506c054800b0c42000c269832f07ca0f8c66e8c4d0772444c05e88a90afa00c423a80410181003e0408011001e054c441832f1ad1004e02580070012002c00082bd01020c04402800d00060124008800f02a60cbc0524011962a054c6c9400d80160004004800700962a74170893f0006003402d806317c62fcc25986a3175216745fa802b17ed0036003800100122fc40068ba900962a74005800317ee00540af802d17c50036000800b057a0024003804b153a37a440387a3100a000c04f85b90c0e2f8a005c007001201cc6918007000200240398bc90006002c68e81ef03be018c02d8c331a1e0604006801125e6179c45a87db002500365a88bc9096e16743a68c7f050a4bec9d4400b800e0024025807315ce003498288bf224e1e8c316800300022f244e29217221a0b1c739884b0156343c0088e6d115615d400b8c7f013e03a40388029001606cc21c40178e360ecc00184d3096e002400380732832073c2e784e9023a075c00b8b50801b001c000800900e62f240258ae70006184430c8c3303ae2d447368d0f10da0f4c739801118fe1e84006912303c900160008009000e012c54e8b1502b607bc0eb8b0f000a2aca00ac06917ed003e20a8b128013000c013800901c6003c013800309a2002400a87bf0ca651aa00ac035001207bc0ef8003004e194c03b92a70002036c71e864b0ea600542e7801900c2022c08a8f25008a04fc799805f1ee606ec6294019801207bc0ef8003004e194c03b92a70c961d4c3168001006605c4017801b003a051400c8f0e803b3f140269070803701dc95380db1c7a01ec834803f1f8206ec0cc8b2a802b009c00184d10012077c0f78001002a13dc18886510c96194c06d80771c7a4a9c0128033266e05c400d40199e0a1d9c7984015896e000a004c009000613cc01a4009804e000c01a80090712036c00a80f10a82232200ac0030012009c06d80350df22322004c0270006134400f849d094a0eec1dc8039001200740439214801300040138003003e1274004800f002a134402580210266006401183088043009c00f849d094a0eec1dc803903ae0004004800f0c16005401b802100c23dac7b28f7102960a047ae4037804e000c00f849d094a0eec1dc803903ae0004004800f0c1600d400a84d1009600dc01d83dd0502054422386f10dfa052413984f8807713440468445024201da01cc0010012003c3058027006a0054025807300a6) (q (ReplayFast.packedGroup 3 0x201c001800116260d4c28640018016003c0088009000e012c00281df0ce60034441800100b60294501802b1ad5004600786d50096001c0048073001600140ef8673001a220c0f78003096e00042ce874d25f60a140088b6b27523262008d44f0009003e001800500c6002c0258009000e00140ef8673001a220c02d8d66800b000c002804b000e00240058081001a220c1b382bd06021d6440240058002001c004800b009602040029445000601cc00682bd06022014009812d001e202c3be803d0766000c26984b70012001c0eb8b7b07ca163430886290c4e024431c8041019a173c14f8256800b000c000804b000e) (ReplayFast.packedGroup 0 0x11001e1b5402580070012002c00281df0ce6003444182bd0602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35530 : (runProg 6 (evenMask 217) (s35530,get4 s35530 0) p35530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h80 h88 h103 h104 h106 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35530 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R Z7348 u28 28),(R u1 Z6 1)⟩,⟨(R u93 Z1286 93),(R Z4588 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5503,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2778,Z6182,Z2778,Z2778⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3823,(R Z7626 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1463 u76 76),Z5198,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2298 45),Z5603,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2978 106),(R Z6524 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4247,Z7827,(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5279,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2497 49),Z5708,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3093,(R Z6712 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u29 Z1044 29),Z4445,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z5410,Z1829,Z1829⟩,⟨Z2628,Z5853,Z2628,Z2628⟩,⟨Z3339,(R Z6910 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7498,Z35⟩,⟨Z1345,Z4615,Z1345,Z1345⟩,⟨Z2192,Z5522,Z2192,Z2192⟩,⟨(R u103 Z2816 103),Z6274,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z476 14),Z3860,(R Z7714 u28 28),(R u14 Z476 14)⟩,⟨(R u93 Z1488 93),Z5218,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5623,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3002,Z6560,Z3002,Z3002⟩⟩,⟨⟨Z906,Z4294,Z906,Z906⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5308,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2517 113),Z5741,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R (R Z6795 u28 28) u68 68),Z3158,Z3158⟩⟩,⟨⟨(R Z1119 u24 24),Z4479,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R Z5430 u127 127),Z1852,Z1852⟩,⟨Z2665,Z5869,Z2665,Z2665⟩,⟨Z3451,(R Z7017 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R (R Z7545 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1380,(R Z4689 u127 127),Z1380,Z1380⟩,⟨Z2230,Z5545,Z2230,Z2230⟩,⟨Z2867,Z6392,Z2867,Z2867⟩⟩,⟨⟨Z555,Z3883,(R Z7742 u104 104),Z555⟩,⟨(R u29 Z1505 29),Z5237,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5653,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,(R Z6604 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z954,Z4346,Z954,Z954⟩,⟨Z1750,Z5350,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z5759,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z6831 u28 28) u68 68) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1175 88),Z4518,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1936,Z5452,Z1936,Z1936⟩,⟨Z2705,(R Z5994 u68 68),Z2705,Z2705⟩,⟨Z3495,(R (R Z7145 u71 71) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3763,(R Z7585 u28 28),(R u12 Z161 12)⟩,⟨Z1406,Z4714,Z1406,Z1406⟩,⟨(R u12 Z2260 12),(R Z5576 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2939 113),Z6444,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4213,(R Z7786 u64 64),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1556 29),(R Z5257 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),Z5676,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6652 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z999,Z4380,Z999,Z999⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R Z5788 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3314 u127 127),(R (R Z6856 u68 68) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u88 Z1238 88),Z4556,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R Z5472 u127 127),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2750,(R (R Z6028 u64 64) u68 68),Z2750,Z2750⟩,⟨Z3536,(R Z7243 u28 28),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7370 u104 104),(R u65 Z19 65)⟩,⟨Z1304,Z4600,Z1304,Z1304⟩,⟨(R u106 Z2176 106),(R Z5507 u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2783,(R Z6204 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R Z7688 u28 28),(R u1 Z414 1)⟩,⟨(R u29 Z1469 29),Z5204,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5607 u127 127),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2984 106),(R (R Z6532 u28 28) u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4251 u127 127),(R Z7836 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5283,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z5714,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3097,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u93 Z1076 93),Z4452,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,(R Z5414 u127 127),Z1833,Z1833⟩,⟨Z2644,Z5857,Z2644,Z2644⟩,⟨Z3357,(R (R Z6951 u70 70) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7517 u28 28),(R u1 Z39 1)⟩,⟨Z1349,(R Z4620 u127 127),Z1349,Z1349⟩,⟨Z2209,Z5528,Z2209,Z2209⟩,⟨(R u103 Z2832 103),Z6286,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z512,Z3866,(R (R Z7722 u28 28) u64 64),Z512⟩,⟨(R u93 Z1493 93),Z5222,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5640,Z2329,Z2329⟩,⟨Z3006,(R Z6568 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z924,Z4306,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5312 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z5745,Z2522,Z2522⟩,⟨(R Z3182 u64 64),(R Z6803 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1128,Z4495,Z1128,Z1128⟩,⟨(R (R Z1867 u68 68) u104 104),Z5437,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2672,(R (R Z5956 u68 68) u70 70),Z2672,Z2672⟩,⟨Z3456,(R (R Z7030 u64 64) u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R Z7551 u64 64),(R u1 Z99 1)⟩,⟨(R Z1384 u28 28),Z4693,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2238,Z5549,Z2238,Z2238⟩,⟨(R u88 Z2873 88),(R Z6406 u28 28),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z560 u76 76),Z3963,Z7750,(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),Z5243,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z5659,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3046 u127 127),(R Z6610 u104 104),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z962,Z4352,Z962,Z962⟩,⟨(R u106 Z1755 106),Z5358,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2554 113),Z5776,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3302,(R (R Z6835 u28 28) u68 68),Z3302,Z3302⟩⟩,⟨⟨(R u88 Z1183 88),Z4531,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1945,Z5458,Z1945,Z1945⟩,⟨(R u113 Z2719 113),(R Z6004 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3501,(R Z7154 u71 71),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3771,(R Z7605 u104 104),(R u1 Z201 1)⟩,⟨Z1410,(R Z4720 u127 127),Z1410,Z1410⟩,⟨(R u106 Z2269 106),(R Z5580 u127 127),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2950,(R Z6500 u28 28),Z2950,Z2950⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4219,(R Z7799 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),Z5263,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5694,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3080,(R Z6672 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4398,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1815,(R Z5381 u127 127),Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z5805,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3318,(R Z6863 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1242 88),Z4569,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 (R Z2029 u71 71) 103),Z5478,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2757,(R (R Z6070 u70 70) u104 104),Z2757,Z2757⟩,⟨Z3559,Z7272,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z1327,Z4604,Z1327,Z1327⟩,⟨(R u106 Z2182 106),Z5512,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2787,Z6216,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R (R Z7704 u28 28) u64 64),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z5208,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z5613,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2988 106),(R Z6539 u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4262,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1641 88),Z5300,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2509 113),Z5720,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3102,(R (R Z6742 u68 68) u71 71),Z3102,Z3102⟩⟩,⟨⟨Z1091,Z4462,Z1091,Z1091⟩,⟨Z1837,Z5418,Z1837,Z1837⟩,⟨Z2648,(R Z5861 u127 127),Z2648,Z2648⟩,⟨Z3380,(R (R Z6986 u28 28) u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7531 u104 104),(R u1 Z43 1)⟩,⟨Z1355,Z4676,Z1355,Z1355⟩,⟨Z2214,Z5533,Z2214,Z2214⟩,⟨Z2843,(R Z6358 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z518 12),Z3875,(R (R Z7729 u28 28) u64 64),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),Z5226,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5644,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3012,Z6574,Z3012,Z3012⟩⟩,⟨⟨Z930,Z4325,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5324,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5749 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3200,(R Z6811 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R Z1146 u70 70),Z4506,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1894 u39 39),Z5441,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2677,(R Z5974 u68 68),Z2677,Z2677⟩,⟨Z3463,(R (R Z7084 u28 28) u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,Z7559,(R u1 Z103 1)⟩,⟨Z1390,Z4699,Z1390,Z1390⟩,⟨Z2242,Z5555,Z2242,Z2242⟩,⟨(R u88 Z2881 88),Z6422,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z564,Z4198,(R Z7762 u64 64),Z564⟩,⟨(R u93 Z1530 93),Z5247,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5666,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3050 u127 127),(R Z6624 u104 104),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z983,Z4359,Z983,Z983⟩,⟨Z1765,Z5367,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5780,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3306,(R Z6841 u68 68),Z3306,Z3306⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4539,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1967,Z5462,Z1967,Z1967⟩,⟨Z2736,(R Z6012 u68 68),Z2736,Z2736⟩,⟨Z3512,(R Z7177 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3794,Z7612,(R u14 Z264 14)⟩,⟨Z1441,(R Z4727 u127 127),Z1441,Z1441⟩,⟨Z2274,(R Z5585 u127 127),Z2274,Z2274⟩,⟨Z2961,(R Z6508 u28 28),Z2961,Z2961⟩⟩,⟨⟨Z724,Z4234,(R (R Z7811 u64 64) u104 104),Z724⟩,⟨(R u93 Z1580 93),(R Z5267 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),Z5698,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3085,Z6682,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4418 u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1821,Z5387,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z5809,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,(R Z6869 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4576,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2047,Z5495,Z2047,Z2047⟩,⟨Z2768,(R Z6092 u70 70),Z2768,Z2768⟩,⟨Z3566,(R Z7286 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7490 u28 28),(R u65 Z29 65)⟩,⟨Z1335,Z4610,Z1335,Z1335⟩,⟨(R u106 Z2186 106),Z5518,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2796,(R Z6252 u28 28),Z2796,Z2796⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3855,(R (R Z7708 u28 28) u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1484 93),Z5212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5619,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u106 Z2992 106),Z6548,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z883,Z4274,Z883,Z883⟩,⟨(R u88 Z1647 88),Z5304,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2513 113),(R Z5724 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6768 u28 28) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1114,(R Z4467 u127 127),Z1114,Z1114⟩,⟨Z1841,Z5425,Z1841,Z1841⟩,⟨Z2652,(R Z5865 u127 127),Z2652,Z2652⟩,⟨Z3390,(R (R Z7009 u70 70) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R Z7541 u104 104),(R u65 Z70 65)⟩,⟨Z1359,Z4683,Z1359,Z1359⟩,⟨Z2222,Z5539,Z2222,Z2222⟩,⟨(R (R Z2862 u24 24) u64 64),Z6378,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z524,Z3879,Z7734,Z524⟩,⟨(R u29 Z1501 29),Z5232,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z5648,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3023,Z6584,Z3023,Z3023⟩⟩,⟨⟨Z934,Z4334,Z934,Z934⟩,⟨Z1735,Z5335,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z5755,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3208,(R Z6815 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z1164,Z4514,Z1164,Z1164⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5445,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,(R (R Z5986 u28 28) u68 68),Z2681,Z2681⟩,⟨Z3488,(R Z7101 u71 71),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7566 u64 64),(R u65 Z130 65)⟩,⟨Z1394,(R Z4706 u127 127),Z1394,Z1394⟩,⟨Z2250,Z5572,Z2250,Z2250⟩,⟨(R u49 Z2907 49),Z6430,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z580 12),Z4206,Z7776,(R u12 Z580 12)⟩,⟨(R Z1552 u78 78),Z5253,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2421 109),Z5670,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3055,Z6632,Z3055,Z3055⟩⟩,⟨⟨Z988,(R Z4367 u127 127),Z988,Z988⟩,⟨Z1789,Z5371,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z5784,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3310,(R Z6849 u68 68),Z3310,Z3310⟩⟩,⟨⟨(R u88 Z1234 88),(R Z4550 u127 127),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z1975 u70 70),Z5468,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2743,(R Z6020 u68 68),Z2743,Z2743⟩,⟨Z3530,(R Z7207 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z314,Z3806,Z7618,Z314⟩,⟨Z1452,Z5193,Z1452,Z1452⟩,⟨(R u106 Z2282 106),(R Z5597 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2972 u42 42),(R Z6516 u28 28),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u80 Z756 80),Z4239,(R Z7822 u64 64),(R u80 Z756 80)⟩,⟨(R u93 Z1591 93),Z5273,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z5702,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,Z6690,Z3089,Z3089⟩⟩,⟨⟨Z1030,Z4426,Z1030,Z1030⟩,⟨Z1825,Z5406,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z5813 u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3331,(R Z6876 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1260 29),Z4582,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨Z2774,(R Z6148 u71 71),Z2774,Z2774⟩,⟨Z3591,Z7327,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7352 u28 28) u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1287 93),Z4597,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5504,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,(R Z6190 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3825,(R Z7629 u64 64),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1464 u76 76),Z5199,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2299 45),Z5604,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,(R Z6526 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4248,Z7828,(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5280,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2499 49),Z5711,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3094,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u29 Z1057 29),Z4446,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,(R Z5411 u127 127),Z1830,Z1830⟩,⟨Z2633,Z5854,Z2633,Z2633⟩,⟨Z3341,(R Z6925 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨Z1346,Z4616,Z1346,Z1346⟩,⟨Z2197,Z5523,Z2197,Z2197⟩,⟨(R u103 Z2819 103),Z6276,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z495 106),Z3861,(R (R Z7717 u28 28) u64 64),(R u106 Z495 106)⟩,⟨(R u93 Z1489 93),Z5219,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z5624 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3003,Z6564,Z3003,Z3003⟩⟩,⟨⟨Z907,Z4296,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5742 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3175,(R (R Z6798 u68 68) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z1121 u24 24),Z4490,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1858,Z5432,Z1858,Z1858⟩,⟨Z2668,(R Z5870 u127 127),Z2668,Z2668⟩,⟨Z3452,(R Z7018 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z7546,(R u1 Z90 1)⟩,⟨(R Z1381 u28 28),(R Z4690 u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2235,Z5546,Z2235,Z2235⟩,⟨Z2868,Z6396,Z2868,Z2868⟩⟩,⟨⟨Z556,Z3884,(R (R Z7747 u64 64) u104 104),Z556⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5238,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,Z5654,Z2382,Z2382⟩,⟨Z3035,(R Z6606 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z957,Z4349,Z957,Z957⟩,⟨Z1751,(R Z5351 u127 127),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z5760 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3235 u64 64),(R (R Z6832 u28 28) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1178 88),Z4519,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1937,(R Z5453 u127 127),Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R Z5996 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3496,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,(R (R Z7587 u28 28) u64 64),(R Z164 u8 8)⟩,⟨Z1407,Z4715,Z1407,Z1407⟩,⟨(R u12 Z2261 12),Z5577,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2942,(R Z6446 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4215,Z7789,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u16 16),Z5677,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6654,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1005,Z4384,Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z5378,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z5802,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3315 u127 127),(R (R Z6857 u68 68) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4565,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z5475,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2751,(R (R Z6060 u28 28) u70 70),Z2751,Z2751⟩,⟨Z3538,(R Z7244 u28 28),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R (R Z7376 u64 64) u104 104),(R u65 Z21 65)⟩,⟨Z1307,Z4601,Z1307,Z1307⟩,⟨(R u106 Z2177 106),(R Z5508 u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2784,Z6206,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z421 1),Z3830,(R Z7691 u28 28),(R u1 Z421 1)⟩,⟨(R u29 Z1470 29),Z5205,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5608,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z6534,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4252 u127 127),Z7844,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5284 u127 127),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z5715,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3098,(R (R Z6734 u68 68) u71 71),Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1077 93),Z4454,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5415,Z1834,Z1834⟩,⟨Z2645,Z5858,Z2645,Z2645⟩,⟨Z3359,(R (R Z6958 u64 64) u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R (R Z7521 u28 28) u64 64),(R u1 Z40 1)⟩,⟨Z1350,Z4673,Z1350,Z1350⟩,⟨Z2210,Z5529,Z2210,Z2210⟩,⟨(R Z2835 u127 127),(R Z6292 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z513 12),Z3868,(R Z7723 u28 28),(R u12 Z513 12)⟩,⟨(R u93 Z1494 93),Z5223,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5641,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3007,(R Z6570 u104 104),Z3007,Z3007⟩⟩,⟨⟨Z926,(R Z4310 u127 127),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5313,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5746 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,(R (R Z6805 u64 64) u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u88 Z1132 88),Z4496,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5438,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2674,(R (R Z5960 u68 68) u71 71),Z2674,Z2674⟩,⟨Z3458,(R (R Z7042 u28 28) u71 71),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7552,(R u1 Z100 1)⟩,⟨(R Z1385 u28 28),Z4694,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2239,(R Z5550 u127 127),Z2239,Z2239⟩,⟨(R u88 Z2875 88),(R Z6408 u28 28),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z561 u76 76),Z4190,(R Z7753 u64 64),(R Z561 u76 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5244,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2394 45),Z5660,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3047 u127 127),(R Z6612 u104 104),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z967,Z4353,Z967,Z967⟩,⟨(R u106 Z1756 106),Z5360,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2555 113),Z5777,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3303,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3303,Z3303⟩⟩,⟨⟨Z1187,Z4534,Z1187,Z1187⟩,⟨Z1948,Z5459,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z6006 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3505,(R (R Z7157 u64 64) u71 71),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3773,(R Z7606 u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1411,Z4722,Z1411,Z1411⟩,⟨(R u106 Z2270 106),Z5582,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2953,(R (R Z6504 u28 28) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4220,(R (R Z7802 u64 64) u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),Z5264,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5695,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3081,Z6674,Z3081,Z3081⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4402,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1818,Z5384,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z5806 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,(R Z6864 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4572,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2041,Z5479,Z2041,Z2041⟩,⟨Z2759,(R (R Z6072 u70 70) u104 104),Z2759,Z2759⟩,⟨Z3561,Z7273,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7389,(R u65 Z25 65)⟩,⟨(R Z1328 u28 28),Z4606,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2183 106),Z5515,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2789,(R Z6231 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R (R Z7705 u28 28) u104 104),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),Z5209,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5614,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u106 Z2989 106),(R Z6540 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1642 80),Z5301,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),Z5721,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3104,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3104,Z3104⟩⟩,⟨⟨Z1095,Z4463,Z1095,Z1095⟩,⟨Z1838,Z5419,Z1838,Z1838⟩,⟨Z2649,(R Z5862 u127 127),Z2649,Z2649⟩,⟨Z3382,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R Z7538 u64 64),(R u1 Z44 1)⟩,⟨Z1356,Z4678,Z1356,Z1356⟩,⟨Z2215,Z5536,Z2215,Z2215⟩,⟨Z2846,(R Z6360 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z519 12),Z3876,(R (R Z7731 u28 28) u64 64),(R u12 Z519 12)⟩,⟨(R u93 Z1498 93),Z5229,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5645,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3016,Z6576,Z3016,Z3016⟩⟩,⟨⟨Z931,Z4326,Z931,Z931⟩,⟨Z1712,(R Z5326 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z5750,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3205,(R Z6812 u68 68),Z3205,Z3205⟩⟩,⟨⟨Z1148,Z4507,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5442 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2678,(R Z5976 u68 68),Z2678,Z2678⟩,⟨Z3464,(R (R Z7087 u71 71) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R Z7560 u64 64),(R u1 Z104 1)⟩,⟨Z1391,Z4700,Z1391,Z1391⟩,⟨Z2247,Z5556,Z2247,Z2247⟩,⟨(R u88 Z2884 88),Z6424,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u12 Z567 12),Z4200,(R Z7769 u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),Z5248,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5667,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3051 u127 127),(R (R Z6626 u64 64) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z984,Z4362,Z984,Z984⟩,⟨(R Z1786 u39 39),Z5368,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,Z5781,Z2574,Z2574⟩,⟨Z3307,(R Z6842 u68 68),Z3307,Z3307⟩⟩,⟨⟨(R u88 Z1231 88),Z4543,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1971 u104 104),(R Z5463 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2737,(R Z6014 u68 68),Z2737,Z2737⟩,⟨Z3522,Z7181,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3797,Z7613,(R u14 Z265 14)⟩,⟨Z1443,(R Z4730 u127 127),Z1443,Z1443⟩,⟨Z2276,(R Z5586 u127 127),Z2276,Z2276⟩,⟨(R Z2967 u42 42),(R Z6510 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4235,(R (R Z7817 u64 64) u104 104),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5268,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),Z5699,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3086,Z6684,Z3086,Z3086⟩⟩,⟨⟨Z1024,(R Z4419 u127 127),Z1024,Z1024⟩,⟨Z1822,(R Z5389 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z5810 u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3326,(R Z6870 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u88 Z1249 88),Z4577,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5496,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2769,(R (R Z6100 u64 64) u70 70),Z2769,Z2769⟩,⟨Z3572,(R Z7312 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7493 u104 104),(R u65 Z31 65)⟩,⟨Z1336,Z4611,Z1336,Z1336⟩,⟨(R u106 Z2187 106),Z5519,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2802,Z6254,Z2802,Z2802⟩⟩,⟨⟨(R u14 Z465 14),Z3856,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u14 Z465 14)⟩,⟨(R u93 Z1485 93),Z5213,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,Z6550,Z2994,Z2994⟩⟩,⟨⟨Z894,Z4278,Z894,Z894⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5305,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2514 113),Z5738,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6772 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1116 u24 24),Z4470,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1843,Z5426,Z1843,Z1843⟩,⟨Z2659,Z5866,Z2659,Z2659⟩,⟨Z3432,(R (R Z7010 u70 70) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3704,(R Z7542 u104 104),(R u65 Z71 65)⟩,⟨Z1360,Z4684,Z1360,Z1360⟩,⟨Z2223,Z5540,Z2223,Z2223⟩,⟨(R (R Z2864 u24 24) u64 64),Z6380,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z531,Z3880,Z7735,Z531⟩,⟨(R u29 Z1502 29),Z5233,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z5649 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,(R Z6598 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z936,Z4335,Z936,Z936⟩,⟨(R Z1736 u42 42),Z5341,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2531 49),Z5756,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3209,(R (R Z6817 u64 64) u68 68),Z3209,Z3209⟩⟩,⟨⟨Z1167,Z4515,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5448,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),(R (R Z5988 u28 28) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3489,(R (R Z7121 u28 28) u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3760,(R Z7581 u28 28),(R (R Z139 u68 68) u71 71)⟩,⟨Z1395,(R Z4707 u127 127),Z1395,Z1395⟩,⟨(R u12 Z2251 12),Z5573,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2908 49),Z6432,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4210,Z7777,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5671 u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3060,Z6634,Z3060,Z3060⟩⟩,⟨⟨Z989,Z4370,Z989,Z989⟩,⟨(R u103 Z1796 103),(R Z5372 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),(R Z5785 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3311 u127 127),(R Z6850 u68 68),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z4551 u127 127),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5469,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2747,(R Z6022 u68 68),Z2747,Z2747⟩,⟨Z3531,(R Z7216 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z317,Z3810,Z7620,Z317⟩,⟨Z1454,Z5194,Z1454,Z1454⟩,⟨Z2285,Z5598,Z2285,Z2285⟩,⟨Z2973,(R Z6518 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z757 80),Z4243,Z7823,(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),Z5274,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R Z5704 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3090,Z6694,Z3090,Z3090⟩⟩,⟨⟨(R u88 Z1033 88),Z4434,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1826,(R Z5407 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z5814,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3333,(R (R Z6877 u64 64) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1267 29),Z4583,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2107 u42 42),Z5500,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2775,(R Z6150 u71 71),Z2775,Z2775⟩,⟨Z3593,Z7328,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7355,(R u1 Z12 1)⟩,⟨(R u93 Z1293 93),Z4598,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5505 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,(R Z6191 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3826,(R Z7631 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1465 u76 76),Z5202,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2300 45),Z5605,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2982 106),(R Z6528 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4249 u127 127),(R Z7829 u64 64),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5281,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2500 49),Z5712,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3095,(R (R Z6724 u68 68) u70 70),Z3095,Z3095⟩⟩,⟨⟨Z1065,Z4447,Z1065,Z1065⟩,⟨Z1831,Z5412,Z1831,Z1831⟩,⟨Z2640,Z5855,Z2640,Z2640⟩,⟨Z3351,(R Z6930 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R (R Z7514 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z1347,(R Z4618 u127 127),Z1347,Z1347⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨(R u103 Z2823 103),Z6278,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z505 106),Z3862,(R Z7718 u28 28),(R u106 Z505 106)⟩,⟨(R u93 Z1491 93),Z5220,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5638,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3004,(R Z6566 u64 64),Z3004,Z3004⟩⟩,⟨⟨Z908,Z4298,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z5743,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R Z6799 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 Z1122 88),Z4492,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1865 u104 104),Z5433,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2669,(R Z5871 u127 127),Z2669,Z2669⟩,⟨Z3454,(R (R Z7021 u64 64) u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7547,(R u1 Z91 1)⟩,⟨(R Z1382 u28 28),(R Z4691 u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2236,Z5547,Z2236,Z2236⟩,⟨(R u88 Z2870 88),(R Z6398 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z557,Z3885,Z7748,Z557⟩,⟨(R u29 Z1507 29),Z5241,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z5657,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3041,(R Z6607 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z959,Z4350,Z959,Z959⟩,⟨(R u106 Z1752 106),Z5352,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2552 113),Z5774,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3237,(R (R Z6833 u28 28) u68 68),Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1179 88),Z4529,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,Z5454,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3498,(R Z7152 u71 71),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,(R Z7596 u64 64),(R u1 Z195 1)⟩,⟨Z1408,(R Z4718 u127 127),Z1408,Z1408⟩,⟨(R u12 Z2262 12),Z5578,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2946,(R Z6448 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4216,(R Z7797 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5679 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6656,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4386,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u103 Z1809 103),Z5379,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z5803,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3316,(R (R Z6858 u68 68) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u88 Z1240 88),Z4567,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z5476,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2752,(R Z6062 u70 70),Z2752,Z2752⟩,⟨Z3540,(R (R Z7247 u28 28) u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7377,(R u65 Z22 65)⟩,⟨Z1316,Z4602,Z1316,Z1316⟩,⟨(R u106 Z2178 106),Z5510,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2785,Z6210,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R (R Z7696 u28 28) u64 64),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),Z5206,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z5611,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2986 106),Z6536,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4254,Z7846,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1637 88),Z5298,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2507 113),(R Z5716 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3099,(R (R Z6735 u68 68) u71 71),Z3099,Z3099⟩⟩,⟨⟨(R u93 Z1082 93),Z4455,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,(R Z5416 u127 127),Z1835,Z1835⟩,⟨Z2646,(R Z5859 u127 127),Z2646,Z2646⟩,⟨Z3372,(R (R Z6960 u28 28) u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R Z7523 u104 104),(R u1 Z41 1)⟩,⟨Z1353,Z4674,Z1353,Z1353⟩,⟨Z2211,Z5530,Z2211,Z2211⟩,⟨Z2840,Z6350,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z516 12),Z3873,(R Z7725 u28 28),(R u12 Z516 12)⟩,⟨(R u93 Z1495 93),Z5224,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z5642 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3009,(R Z6571 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z927,Z4314,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5316,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z5747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3197,(R (R Z6807 u28 28) u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u88 Z1134 88),Z4502,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5439,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2675,(R Z5962 u68 68),Z2675,Z2675⟩,⟨Z3460,(R (R Z7057 u28 28) u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,Z7554,(R u1 Z101 1)⟩,⟨Z1386,Z4695,Z1386,Z1386⟩,⟨Z2240,Z5553,Z2240,Z2240⟩,⟨Z2877,Z6412,Z2877,Z2877⟩⟩,⟨⟨(R Z562 u76 76),Z4194,(R Z7758 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),Z5245,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z5661,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3048 u127 127),(R Z6616 u104 104),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z971,Z4354,Z971,Z971⟩,⟨(R u106 Z1758 106),Z5363,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2556 113),(R Z5778 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3304,(R Z6839 u68 68),Z3304,Z3304⟩⟩,⟨⟨(R Z1200 u71 71),Z4535,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1949,Z5460,Z1949,Z1949⟩,⟨Z2731,(R Z6008 u68 68),Z2731,Z2731⟩,⟨Z3506,(R Z7165 u71 71),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3774,(R Z7608 u104 104),(R u14 Z255 14)⟩,⟨Z1412,Z4723,Z1412,Z1412⟩,⟨(R u106 Z2271 106),(R Z5583 u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2957,(R Z6506 u28 28),Z2957,Z2957⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4230,(R (R Z7807 u64 64) u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z5265,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),Z5696,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3082,Z6676,Z3082,Z3082⟩⟩,⟨⟨(R u88 Z1016 88),Z4404,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1819,Z5385,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z5807,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,(R Z6865 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4574,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2042,(R Z5480 u127 127),Z2042,Z2042⟩,⟨Z2762,(R Z6082 u70 70),Z2762,Z2762⟩,⟨Z3563,(R Z7282 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,Z7390,(R u65 Z26 65)⟩,⟨(R Z1330 u28 28),Z4607,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2184 106),Z5516,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2791,(R Z6232 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z455,Z3850,(R (R Z7706 u28 28) u104 104),Z455⟩,⟨(R u29 Z1477 29),Z5210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5615,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,Z6542,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1643 88),(R Z5302 u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2511 113),Z5722,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6753 u28 28) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1101,(R Z4465 u127 127),Z1101,Z1101⟩,⟨Z1839,Z5420,Z1839,Z1839⟩,⟨Z2650,Z5863,Z2650,Z2650⟩,⟨Z3384,(R Z6994 u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z7539 u104 104),(R u1 Z45 1)⟩,⟨Z1357,Z4679,Z1357,Z1357⟩,⟨Z2219,Z5537,Z2219,Z2219⟩,⟨Z2852,(R Z6370 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z521 12),Z3877,(R (R Z7732 u28 28) u64 64),(R u12 Z521 12)⟩,⟨(R u93 Z1499 93),Z5230,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5646 u127 127),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3017,Z6580,Z3017,Z3017⟩⟩,⟨⟨Z932,Z4327,Z932,Z932⟩,⟨(R Z1733 u42 42),Z5329,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2528 49),(R Z5751 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3206,(R Z6813 u68 68),Z3206,Z3206⟩⟩,⟨⟨Z1160,(R Z4510 u127 127),Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5443,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2679,(R Z5978 u68 68),Z2679,Z2679⟩,⟨Z3465,(R Z7089 u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7563 u64 64),(R u65 Z128 65)⟩,⟨Z1392,Z4703,Z1392,Z1392⟩,⟨Z2248,Z5557,Z2248,Z2248⟩,⟨(R u49 Z2895 49),Z6426,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z569 12),Z4202,(R Z7770 u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1533 93),Z5249,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z5668,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3052,(R (R Z6628 u64 64) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z985,Z4363,Z985,Z985⟩,⟨(R Z1787 u39 39),Z5369,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,(R Z5782 u127 127),Z2575,Z2575⟩,⟨Z3308,(R (R Z6847 u64 64) u68 68),Z3308,Z3308⟩⟩,⟨⟨(R u88 Z1232 88),Z4546,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5464,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2738,(R Z6016 u68 68),Z2738,Z2738⟩,⟨Z3527,Z7183,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3799,Z7614,(R u14 Z267 14)⟩,⟨Z1446,(R Z4731 u127 127),Z1446,Z1446⟩,⟨(R u106 Z2279 106),Z5587,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z2969 u42 42),(R Z6512 u28 28),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4236,Z7818,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z5271,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2480 80),Z5700,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3087,(R Z6686 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4420 u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1823,Z5403,Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z5811,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3327,(R Z6871 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z1254,Z4579,Z1254,Z1254⟩,⟨(R (R Z2053 u8 8) u39 39),Z5497,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2771,(R Z6120 u71 71),Z2771,Z2771⟩,⟨Z3575,Z7315,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,Z7494,(R u65 Z32 65)⟩,⟨Z1341,Z4612,Z1341,Z1341⟩,⟨(R u106 Z2188 106),(R Z5520 u127 127),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2805,Z6266,Z2805,Z2805⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3857,(R Z7712 u28 28),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1486 93),Z5216,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5621,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨Z897,Z4280,Z897,Z897⟩,⟨(R u88 Z1650 88),(R Z5306 u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2515 113),Z5739,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6774 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1117 u24 24),Z4471,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1846,Z5428,Z1846,Z1846⟩,⟨Z2660,(R Z5867 u127 127),Z2660,Z2660⟩,⟨Z3433,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3706,(R Z7543 u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨Z1374,Z4686,Z1374,Z1374⟩,⟨Z2224,(R Z5541 u127 127),Z2224,Z2224⟩,⟨(R (R Z2865 u24 24) u64 64),Z6382,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z550,Z3881,(R Z7740 u64 64),Z550⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5234 u127 127),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5651 u127 127),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3029,(R Z6600 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z941,Z4336,Z941,Z941⟩,⟨(R Z1737 u42 42),Z5342,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2532 49),Z5757,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3232 u64 64),(R (R Z6829 u28 28) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1170 u24 24),Z4516,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨(R u49 Z2693 49),(R Z5990 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3491,(R (R Z7124 u28 28) u71 71),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3761,(R Z7582 u28 28),(R u12 Z149 12)⟩,⟨Z1396,(R Z4708 u127 127),Z1396,Z1396⟩,⟨(R u12 Z2252 12),Z5574,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2921 113),Z6434,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4211,Z7778,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5255,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z5674,Z2435,Z2435⟩,⟨Z3066,Z6638,Z3066,Z3066⟩⟩,⟨⟨Z992,Z4373,Z992,Z992⟩,⟨(R u103 Z1797 103),Z5373,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),Z5786,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3312 u127 127),(R Z6851 u68 68),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u88 Z1236 88),(R Z4552 u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2015 103),Z5470,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2748,(R Z6024 u68 68),Z2748,Z2748⟩,⟨Z3533,(R Z7241 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3811,(R Z7622 u64 64),(R Z321 u8 8)⟩,⟨(R Z1460 u76 76),Z5195,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2293 u76 76),Z5599,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2975 106),(R Z6520 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z776 u71 71),Z4244,Z7825,(R Z776 u71 71)⟩,⟨(R Z1604 u127 127),Z5275,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2493 49),(R Z5706 u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3091,(R Z6700 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z1039 u68 68),Z4435,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1827,Z5408,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R Z5815 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3335,(R (R Z6880 u64 64) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z1278,(R Z4586 u127 127),Z1278,Z1278⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5501,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2776,(R (R Z6168 u64 64) u71 71),Z2776,Z2776⟩,⟨Z3594,(R (R Z7345 u28 28) u104 104),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7363,(R u1 Z18 1)⟩,⟨(R u93 Z1299 93),Z4599,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2171 106),Z5506,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2782,(R Z6192 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R Z7632 u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z5203,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z5606,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2983,(R (R Z6530 u28 28) u64 64),Z2983,Z2983⟩⟩,⟨⟨Z830,(R Z4250 u127 127),Z7835,Z830⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5282,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z5713,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3096,(R (R Z6725 u68 68) u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u93 Z1070 93),Z4451,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z5413,Z1832,Z1832⟩,⟨Z2642,(R Z5856 u127 127),Z2642,Z2642⟩,⟨Z3352,(R (R Z6948 u28 28) u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7516 u28 28),(R u1 Z38 1)⟩,⟨Z1348,(R Z4619 u127 127),Z1348,Z1348⟩,⟨Z2199,Z5527,Z2199,Z2199⟩,⟨(R u103 Z2829 103),Z6282,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3864,(R Z7719 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5221 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5639,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3005,(R Z6567 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z920,Z4302,Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5311 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z5744,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),(R Z6801 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 Z1125 88),Z4494,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5434,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2671,(R Z5872 u127 127),Z2671,Z2671⟩,⟨Z3455,(R Z7029 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z7548,(R u1 Z92 1)⟩,⟨(R Z1383 u28 28),(R Z4692 u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2237,Z5548,Z2237,Z2237⟩,⟨Z2871,(R Z6400 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z559 u76 76),Z3886,Z7749,(R Z559 u76 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5242,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2385 45),Z5658,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,(R Z6608 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z960,Z4351,Z960,Z960⟩,⟨(R u106 Z1753 106),Z5353,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2553 113),Z5775,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3301,(R (R Z6834 u28 28) u68 68),Z3301,Z3301⟩⟩,⟨⟨(R u88 Z1181 88),Z4530,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z5455,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z6002 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3500,(R Z7153 u71 71),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3767,(R Z7604 u64 64),(R u1 Z200 1)⟩,⟨Z1409,(R Z4719 u127 127),Z1409,Z1409⟩,⟨(R Z2263 u42 42),Z5579,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2947,(R Z6496 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4218,(R Z7798 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5693,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3079,Z6668,Z3079,Z3079⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4387,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u103 Z1810 103),Z5380,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2590 49),Z5804,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3317,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4568,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z5477,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2754,(R Z6064 u70 70),Z2754,Z2754⟩,⟨Z3555,(R Z7265 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7378,(R u65 Z23 65)⟩,⟨Z1317,Z4603,Z1317,Z1317⟩,⟨(R u106 Z2180 106),Z5511,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2786,Z6214,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R Z7699 u28 28),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R Z5207 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R Z6538 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4258,(R Z7848 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5299,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2508 113),Z5719,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3101,(R (R Z6741 u68 68) u71 71),Z3101,Z3101⟩⟩,⟨⟨(R u93 Z1083 93),Z4459,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z5417 u127 127),Z1836,Z1836⟩,⟨Z2647,Z5860,Z2647,Z2647⟩,⟨Z3375,(R (R Z6970 u64 64) u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7530 u64 64),(R u1 Z42 1)⟩,⟨Z1354,Z4675,Z1354,Z1354⟩,⟨Z2212,(R Z5531 u127 127),Z2212,Z2212⟩,⟨Z2841,Z6352,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z517 12),Z3874,(R (R Z7726 u28 28) u64 64),(R u12 Z517 12)⟩,⟨(R u93 Z1496 93),Z5225,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5643,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3011,(R Z6572 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z929,Z4318,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5322,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z5748,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3199,(R (R Z6810 u68 68) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z1139,Z4503,Z1139,Z1139⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨Z2676,(R Z5966 u68 68),Z2676,Z2676⟩,⟨Z3462,(R Z7082 u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R Z7556 u64 64),(R u1 Z102 1)⟩,⟨Z1388,Z4696,Z1388,Z1388⟩,⟨Z2241,Z5554,Z2241,Z2241⟩,⟨(R u88 Z2879 88),(R Z6420 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z563 u76 76),Z4195,Z7761,(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5246 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),(R Z5662 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3049,(R Z6620 u104 104),Z3049,Z3049⟩⟩,⟨⟨Z980,Z4358,Z980,Z980⟩,⟨Z1761,Z5364,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z5779,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3305,(R (R Z6840 u68 68) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u88 Z1229 88),Z4538,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,Z5461,Z1956,Z1956⟩,⟨Z2734,(R Z6010 u68 68),Z2734,Z2734⟩,⟨Z3510,(R (R Z7166 u64 64) u71 71),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3793,(R (R Z7611 u64 64) u104 104),(R u14 Z256 14)⟩,⟨Z1440,(R Z4726 u127 127),Z1440,Z1440⟩,⟨Z2273,Z5584,Z2273,Z2273⟩,⟨Z2959,(R Z6507 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4231,(R Z7810 u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),Z5266,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2471 80),(R Z5697 u127 127),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3083,Z6680,Z3083,Z3083⟩⟩,⟨⟨(R u88 Z1020 88),Z4415,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1820,Z5386,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z5808,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,(R (R Z6868 u64 64) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4575,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2044,Z5494,Z2044,Z2044⟩,⟨Z2764,(R Z6084 u70 70),Z2764,Z2764⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7391 u64 64),(R u65 Z27 65)⟩,⟨(R Z1333 u28 28),Z4608,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2185 106),Z5517,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2792,(R Z6250 u28 28),Z2792,Z2792⟩⟩,⟨⟨Z459,Z3854,(R (R Z7707 u28 28) u104 104),Z459⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5211,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),(R Z5616 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2991 106),Z6544,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5303,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2512 113),Z5723,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6757 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1105,(R Z4466 u127 127),Z1105,Z1105⟩,⟨Z1840,Z5421,Z1840,Z1840⟩,⟨Z2651,Z5864,Z2651,Z2651⟩,⟨Z3385,(R (R Z7000 u64 64) u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z7540 u104 104),(R u65 Z69 65)⟩,⟨Z1358,Z4682,Z1358,Z1358⟩,⟨Z2221,Z5538,Z2221,Z2221⟩,⟨(R Z2861 u64 64),(R Z6372 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),Z3878,(R Z7733 u104 104),(R u12 Z522 12)⟩,⟨Z1500,Z5231,Z1500,Z1500⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5647,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3018,Z6582,Z3018,Z3018⟩⟩,⟨⟨Z933,Z4332,Z933,Z933⟩,⟨(R Z1734 u42 42),Z5330,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2529 49),(R Z5752 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3207,(R Z6814 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z1161,(R Z4511 u127 127),Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5444,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2680,(R Z5980 u68 68),Z2680,Z2680⟩,⟨Z3467,(R (R Z7094 u64 64) u71 71),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨Z1393,Z4704,Z1393,Z1393⟩,⟨(R u12 Z2249 12),(R Z5558 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2902 49),Z6428,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4203,(R (R Z7775 u64 64) u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1535 93),Z5252,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5669,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3054,Z6630,Z3054,Z3054⟩⟩,⟨⟨Z986,(R Z4366 u127 127),Z986,Z986⟩,⟨(R Z1788 u39 39),Z5370,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z5783,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3309,(R (R Z6848 u68 68) u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4547,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5467,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2742,(R Z6018 u68 68),Z2742,Z2742⟩,⟨Z3528,(R Z7204 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3800,(R Z7617 u64 64),(R Z270 u8 8)⟩,⟨Z1448,(R Z4732 u127 127),Z1448,Z1448⟩,⟨(R u106 Z2280 106),Z5593,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z2970 u42 42),(R Z6514 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4238,Z7819,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5272,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),(R Z5701 u127 127),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3088,(R Z6688 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z1028 88),Z4422,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1824,Z5405,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z5812,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3328,(R (R Z6873 u64 64) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1255 29),Z4580,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5498 u127 127),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2773,(R (R Z6128 u28 28) u71 71),Z2773,Z2773⟩,⟨Z3589,(R Z7321 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3642,Z7496,(R u65 Z34 65)⟩,⟨Z1344,Z4614,Z1344,Z1344⟩,⟨Z2189,Z5521,Z2189,Z2189⟩,⟨(R Z2810 u39 39),Z6270,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3858,(R Z7713 u28 28),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1487 93),Z5217,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5622,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z6554,Z3000,Z3000⟩⟩,⟨⟨Z901,Z4290,Z901,Z901⟩,⟨(R u80 Z1651 80),Z5307,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2516 113),Z5740,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6778 u64 64) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1118 u24 24),Z4475,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z5429,Z1847,Z1847⟩,⟨Z2662,(R Z5868 u127 127),Z2662,Z2662⟩,⟨Z3434,(R Z7016 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7544 u104 104),Z88⟩,⟨Z1375,Z4687,Z1375,Z1375⟩,⟨Z2225,Z5542,Z2225,Z2225⟩,⟨(R (R Z2866 u24 24) u64 64),Z6386,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z551,Z3882,(R Z7741 u104 104),Z551⟩,⟨(R u29 Z1504 29),Z5236,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5652 u127 127),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3033,(R Z6602 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z953,Z4345,Z953,Z953⟩,⟨(R u106 Z1749 106),Z5347,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2549 113),Z5758,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3233 u64 64),(R (R Z6830 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z1172 u24 24),Z4517,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1934,Z5450,Z1934,Z1934⟩,⟨(R u49 Z2694 49),(R Z5992 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3493,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3762,(R Z7583 u28 28),(R u12 Z155 12)⟩,⟨Z1402,Z4711,Z1402,Z1402⟩,⟨Z2259,Z5575,Z2259,Z2259⟩,⟨(R u113 Z2933 113),Z6440,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4212,(R Z7781 u64 64),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2440,Z5675,Z2440,Z2440⟩,⟨(R (R Z3074 u28 28) u64 64),Z6648,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z993,Z4378,Z993,Z993⟩,⟨(R u103 Z1798 103),Z5376,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),(R Z5787 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3313 u127 127),(R (R Z6855 u64 64) u68 68),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4555,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5471,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2749,(R (R Z6026 u64 64) u68 68),Z2749,Z2749⟩,⟨Z3534,(R Z7242 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3813,Z7625,(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1462 u76 76),Z5197,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2297 45),Z5602,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,(R Z6522 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4246,(R Z7826 u64 64),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1606,(R Z5276 u127 127),Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z5707 u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3092,(R Z6708 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z1042,Z4436,Z1042,Z1042⟩,⟨Z1828,Z5409,Z1828,Z1828⟩,⟨Z2626,(R Z5816 u127 127),Z2626,Z2626⟩,⟨Z3337,(R (R Z6883 u64 64) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4587 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5502 u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2777,Z6170,Z2777,Z2777⟩,⟨Z3595,(R Z7346 u28 28),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35530 ok35530)
