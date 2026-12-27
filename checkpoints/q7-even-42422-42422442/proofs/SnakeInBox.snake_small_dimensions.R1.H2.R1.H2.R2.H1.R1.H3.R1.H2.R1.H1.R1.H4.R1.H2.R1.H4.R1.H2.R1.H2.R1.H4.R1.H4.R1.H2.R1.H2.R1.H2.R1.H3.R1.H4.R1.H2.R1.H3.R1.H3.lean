import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s35824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904001) (lf 7674728330355460833316) (lf 57349)) (node (lf 1368227) (lf 954852741669879836) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 7822284261949826400280) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1130537656821645332) (lf 6241755165) (lf 6241755165))) (node (node (lf 1188989884648439812) (lf 3424565) (lf 9076734940747651481668) (lf 1188989884648439812)) (node (lf 11611234443) (lf 131954483052598) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 9371864809538799108124) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187983) (lf 3178857) (lf 1187983) (lf 1187983)) (node (lf 16174686383) (lf 963853892805378072) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629957) (lf 7822284277342989189172) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8707655911099364409352) (lf 1957999) (lf 1957999))) (node (node (lf 10256632912558071889926) (lf 112161125957708) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 131954818285640) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 9371900864724097204300) (lf 14295802005) (lf 14295802005)) (node (lf 69826975031351) (lf 7674584206371291693076) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1204363) (lf 3514795) (lf 7674728331454972461094) (lf 1204363)) (node (lf 125906229502117) (lf 864785690951942188) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 1080981568514342936) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695248) (lf 792723697592205339) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 9003074071839315427408) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 131954483134528) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 7084369473998944649260) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1130538759688732742) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 3162487) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 783720902826508332) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 1144046258828066868) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 139651064135806) (lf 13745439023113) (lf 13745439023113)) (node (lf 1405154423445291032) (lf 139654084034686) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14430134423) (lf 1130500272620437512) (lf 14430134423) (lf 14430134423)) (node (lf 17249001717) (lf 9002893894868871446548) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 9463472261) (lf 3277079) (lf 8707800048277673082928) (lf 9463472261)) (node (lf 127005875364007) (lf 864786796906020910) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 7895990175650529263644) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3375437) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 131955086164035) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 1080987067414741036) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 1108015258624950299) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 963865987433283630) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948553) (lf 1080987068085829686) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 9445399575458545303564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416393353) (lf 900803493190197272) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 7379472332187444281368) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 1130500272888872972) (lf 15101239449) (lf 15101239449)) (node (lf 17248886969) (lf 7231871356900223533078) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 8560226100085774745656) (lf 2617368583)) (node (lf 15637880997) (lf 963869282075697204) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 7379562406379015110684) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1130537658700693552) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 131956429316192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1080973873409228846) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 8559955857719852957704) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339658901) (lf 94567664214060) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 954863186225037366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 9371900858127027437632) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 8707691943194918322190) (lf 16577880275) (lf 16577880275))) (node (node (lf 12751913102) (lf 774704902311346204) (lf 12751913102) (lf 12751913102)) (node (lf 2056381) (lf 6715425574329711493144) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 14093889002892771967038) (lf 8560181045397803286550) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 548869) (lf 17248821441) (lf 8781587017975575740452) (lf 548869)) (node (lf 29140078338053) (lf 963856087936163868) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559213) (lf 9371810764144247308312) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1130500273559961622) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731907719) (lf 3424567) (lf 9076861041537218084932) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 918839882200670272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 9371900838335818137628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 12953460909) (lf 774704907478728732) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 9371810779537410097204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740300103726) (lf 8560117987306438590472) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 10268893331) (lf 116557896908867) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 1008918476381487180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9371954907919625748556) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 7674638249566820237332) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597587) (lf 3227913) (lf 9076861025044543668262) (lf 1597587)) (node (lf 56628540203047) (lf 900827139401121836) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114341567) (lf 1144046256949018648) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652176) (lf 1130512369127571492) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9597722763) (lf 3506497) (lf 9003074085033454960744) (lf 9597722763)) (node (lf 103915728511117) (lf 918844288233209928) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1130533262801600592) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 3309943) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12148170899) (lf 900814493138354220) (lf 12148170899) (lf 12148170899)) (node (lf 114362766901390) (lf 7896071254737473241142) (lf 114362766901390) (lf 114362766901390)) (node (lf 17114718383) (lf 8560226073697495678984) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759301641) (lf 774708756306296856) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 6715317487938654404632) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 891787497707888648) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001705) (lf 8707754996888236507156) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 9445795912016963928112) (lf 10000375941)) (node (lf 11208532105) (lf 1008913530592428078) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231151800) (lf 7084360458003596869660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3490125) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 1008922871206674499) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 1130537662861443182) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 819754097892048948) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 7896107289032050409536) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314385) (lf 7231952416195958210572) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 221195) (lf 954852741401444376) (lf 221195) (lf 221195)) (node (lf 1581241) (lf 1080958478769815576) (lf 1581241) (lf 1581241)) (node (lf 15101141145) (lf 1130533258238197772) (lf 15101141145) (lf 15101141145)) (node (lf 2089211) (lf 7231952421693516349462) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 9445777902016500924472) (lf 4765048839)) (node (lf 15637815433) (lf 131953476263988) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115941660810297348) (lf 8265006121918684200988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130511270958104632) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 139654084190334) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 1080980470479093806) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 7231799291609604079624) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136316053) (lf 98966986424372) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508531) (lf 1144014370574942262) (lf 65424767508531) (lf 65424767508531)) (node (lf 16309182611) (lf 1080987068756918336) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 8707908115977032499214) (lf 2007157) (lf 2007157))) (node (node (lf 12751913102) (lf 810737553593761820) (lf 12751913102) (lf 12751913102)) (node (lf 1466539) (lf 7896017195049270280216) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1130485979774369812) (lf 2056403) (lf 2056403)) (node (lf 1153061709118619838) (lf 9076734915458884042774) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 8707908128071660404772) (lf 1138821)) (node (lf 10773348927598900822020) (lf 131952335355932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12684992669) (lf 7896125281440327368728) (lf 12684992669) (lf 12684992669)) (node (lf 1008927826794610844) (lf 1130517865746268182) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 84122371432581) (lf 3178809) (lf 9002947965552190685254) (lf 84122371432581)) (node (lf 26941055082509) (lf 963875884313002048) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 1080987066340999196) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130538759554515012) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 3162479) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607917) (lf 864776900026302492) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 7674728314962298044424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 123156242235488) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1008922874427998292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1080987070233313366) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 7674674278363839266836) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1409359877) (lf 3522827) (lf 8707691961886615994416) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1008900880973979692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564847) (lf 7822194192156302082076) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 1130537657895387172) (lf 827459) (lf 827459))) (node (node (lf 13624270987) (lf 3227973) (lf 9076897092324469669996) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 131954818703432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 9371810775139363586092) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 1153059507275825232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1008900884195442732) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7896107283534492270646) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 9445669789237164769288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410057) (lf 810737553325326360) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 7895909108658213191704) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255893) (lf 1130533257969762312) (lf 15101255893) (lf 15101255893)) (node (lf 2023609) (lf 9002947938064399990804) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221666949) (lf 3178785) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 15637815463) (lf 864790095440904244) (lf 15637815463) (lf 15637815463)) (node (lf 565315) (lf 8264952078723155656732) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1130504673351368752) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3342673) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169894) (lf 1008923970718318659) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1080963977804431406) (lf 1663051) (lf 1663051)) (node (lf 1908937) (lf 1153059509691744372) (lf 1908937) (lf 1908937))) (node (node (lf 83418980840616371656237060) (lf 123156241842243) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 954862086713409588) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556881) (lf 7822338327135587500096) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464107210014928) (lf 8707800028486463782924) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 103914386137229) (lf 1008889885857701912) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 7084333434206809341976) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1153059502712422412) (lf 778333) (lf 778333)) (node (lf 1711438234930479164) (lf 7674728322658879438870) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 7674737355146901635140) (lf 13355786375)) (node (lf 1044931881714614408) (lf 878307492667850806) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377247941) (lf 7896107269240841109532) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130533261190987832) (lf 15906709733) (lf 15906709733))) (node (node (lf 148435076464646) (lf 3318163) (lf 148435076464646) (lf 148435076464646)) (node (lf 167129056133164) (lf 774702708455473176) (lf 167129056133164) (lf 167129056133164)) (node (lf 100344827939109294114947084) (lf 1144046258425413678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 8707538817509052563464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6641530511650192507012) (lf 100065222352950) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 963875883037933632) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 1080976074177347656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852433461) (lf 7231799298206673846292) (lf 7852433461) (lf 7852433461))) (node (node (lf 6510092313) (lf 819740898585133084) (lf 6510092313) (lf 6510092313)) (node (lf 1548349) (lf 7084369463003828371480) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1130500273425743892) (lf 6510321749) (lf 6510321749)) (node (lf 8658083937) (lf 9076843001849941131286) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 8707655927592038826022) (lf 1138823)) (node (lf 12148056197) (lf 1144021518205829148) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 8265096191712208519192) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130537656955863062) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 3359035) (lf 8707908152260916215888) (lf 10268844169)) (node (lf 90671650296583557193433100) (lf 1008911876090257472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 7084360466799689891884) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1130533262130511942) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 3482023) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686353) (lf 963856091828633628) (lf 16174686353) (lf 16174686353)) (node (lf 16040730823) (lf 1080980470881746996) (lf 16040730823) (lf 16040730823)) (node (lf 17114734831) (lf 9002893888271801679880) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429905047) (lf 16107307075) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 131955757809750) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419007622332438) (lf 1130484879457419272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 7305793440084505690132) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 7305793455477668479024) (lf 4630618117)) (node (lf 12282290311) (lf 131954482970668) (lf 12282290311) (lf 12282290311)) (node (lf 4362543153) (lf 9371720694350722990108) (lf 4362543153) (lf 4362543153)) (node (lf 843843) (lf 1130500274633703462) (lf 843843) (lf 843843))) (node (node (lf 24740957888517) (lf 3260743) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 1008918477656555596) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 8265060173910305767468) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 1130538761970434152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 819750799357165614) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 9003074032256896827400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 878301993096364056) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 6420241640352802766872) (lf 12416639129) (lf 12416639129)) (node (lf 15101255833) (lf 1153059502443986952) (lf 15101255833) (lf 15101255833)) (node (lf 2007273) (lf 9076861015148939018260) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 7674737348549831868472) (lf 1543577607)) (node (lf 12416589989) (lf 900827139937992756) (lf 12416589989) (lf 12416589989)) (node (lf 1614019) (lf 7822239228152575868956) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1130531061630828592) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3490133) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 6789068426640514777096) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 89620667826204) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 1144013271063314484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609772716176) (lf 9371864829330008408128) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464106941382832) (lf 7674584203072756809742) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120958896808084) (lf 131954482806808) (lf 120958896808084) (lf 120958896808084)) (node (lf 11584834534455200006170) (lf 7895990173451506008088) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 1130511268139532302) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 9002893895968383074326) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 9445624786226239815748) (lf 11208417415)) (node (lf 1400875) (lf 1008906383028650038) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7822338307344378200092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1130538758749208632) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3514795) (lf 9731956875) (lf 9731956875)) (node (lf 106114751783085) (lf 864774701003046936) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 1080963978207084596) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 8707610875103090622472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822230220957683957892) (lf 107215269789760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 918844284810657864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 1080981571735568456) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 8707538824106122330132) (lf 16443416757) (lf 16443416757))) (node (node (lf 1335331) (lf 900809546141335580) (lf 1335331) (lf 1335331)) (node (lf 532541) (lf 1080963976328036376) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 1130517865612050452) (lf 6241820749) (lf 6241820749)) (node (lf 17249067249) (lf 7674593222366639472676) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 90117) (lf 141304358772929) (lf 7674737337554715590692) (lf 90117)) (node (lf 1400995) (lf 954848888547205148) (lf 1400995) (lf 1400995)) (node (lf 499757) (lf 7896071238244798824472) (lf 499757) (lf 499757)) (node (lf 761885) (lf 1130538756333289492) (lf 761885) (lf 761885))) (node (node (lf 9740205143286557491204) (lf 3506485) (lf 9445669822222513602628) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 900825489529700416) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 7896161312436369653788) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 936856480001851419) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 106114751783057) (lf 1008889889079164952) (lf 106114751783057) (lf 106114751783057)) (node (lf 121509793800333) (lf 7896071253637961613364) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 7231952413996934955016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777027746147745798) (lf 112159850332227) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 1144024266179592264) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 1080981572004003916) (lf 16443416725) (lf 16443416725)) (node (lf 13798732086116386390102) (lf 7231871355800711905300) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8707800042780114944038) (lf 1335435)) (node (lf 8412526040113556504708) (lf 878307491996762156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 9371909843336049639448) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 1130500274499485732) (lf 15101305041) (lf 15101305041))) (node (node (lf 1138699) (lf 3350935) (lf 9076861048134287851600) (lf 1138699)) (node (lf 95119232770189) (lf 1144019869408149568) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 7896026213243641315372) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1153030364848504859) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 3228023) (lf 114910844559497) (lf 114910844559497)) (node (lf 3691405331) (lf 810742500590780460) (lf 3691405331) (lf 3691405331)) (node (lf 16040681615) (lf 7379562420672666271798) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 8707754990291166740488) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 734172511369134104) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405158271937331224) (lf 6346382606463792283672) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16577650887) (lf 1130504670667014152) (lf 16577650887) (lf 16577650887)) (node (lf 16577896681) (lf 9445615752638705991700) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000343173) (lf 3293463) (lf 8781587024572645507120) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 878307492130979886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 8264925057125391384604) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 3391821) (lf 86321394720907) (lf 86321394720907)) (node (lf 61027123601455) (lf 131955087138892) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455598217) (lf 1144046258291195948) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908967) (lf 1130538762238869612) (lf 1908967) (lf 1908967))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 1008901983707070510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 9371954895824997842998) (lf 14027399313) (lf 14027399313)) (node (lf 141303419347153) (lf 7674584201973245181964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 828746454143238280) (lf 900827138058944536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515701) (lf 7822194189957278826520) (lf 1515701) (lf 1515701)) (node (lf 1745097) (lf 1130512367516958732) (lf 1745097) (lf 1745097)) (node (lf 2105529) (lf 7305658333195195957270) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 8707800052675719594040) (lf 4764852231)) (node (lf 15637717129) (lf 1008905283517022260) (lf 15637717129) (lf 15637717129)) (node (lf 46734412161093) (lf 7527136358968959959068) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1107982273275625499) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 3490135) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 1144037461594194016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 8265060175009817395246) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 8707529810309797806088) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525703317) (lf 107213927612460) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 963870385479794742) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 7674728318260832927758) (lf 16577880243) (lf 16577880243))) (node (node (lf 1228942) (lf 878296495806578716) (lf 1228942) (lf 1228942)) (node (lf 1564851) (lf 7084360455804573614104) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130534357884059662) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 8560226081394077073430) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 548871) (lf 141303419248833) (lf 9002947946860493013028) (lf 548871)) (node (lf 10773132750418740527108) (lf 1008895937198424092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559197) (lf 8265042148516679974936) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 3473719) (lf 9076897070334237114436) (lf 110510650499207)) (node (lf 1417261) (lf 954868685058244672) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 8265105201110486532124) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 1130534361507938372) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 11879686289) (lf 783712106733486108) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 7896107282434980642868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740300070958) (lf 8707691939896383438856) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10268893319) (lf 116561319952468) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 131955086721100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1144046260438679628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 8707655917696434176020) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 9445795906519405789222) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 954857684640227372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 6641602571436743295004) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1130517866685792292) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3522881) (lf 9076861061328427384936) (lf 11476770955)) (node (lf 130303739076749) (lf 954873077803057219) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1130534362313244752) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256136) (lf 3342711) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308936883) (lf 918828891647868972) (lf 16308936883) (lf 16308936883)) (node (lf 130855844003982) (lf 8265006136212335362102) (lf 130855844003982) (lf 130855844003982)) (node (lf 9372026984762366017710) (lf 8707800026287440527368) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677893641) (lf 774702703288090648) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 7084252369413516525592) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164759) (lf 1130512367248523272) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105591) (lf 9002902902068126203924) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 15637733541) (lf 131953073610798) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151792) (lf 7379508363183486566428) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3178833) (lf 112710479093899) (lf 112710479093899)) (node (lf 34637770711055) (lf 1008922877850550356) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399305) (lf 7379517380278345973806) (lf 14027399305) (lf 14027399305)) (node (lf 16175145161) (lf 1130538762373087342) (lf 16175145161) (lf 16175145161))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 864790094165835828) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 8265042170506912530496) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 9445561705045130936332) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1286173) (lf 954846689523949592) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 9371720692151699734552) (lf 12953526425) (lf 12953526425)) (node (lf 1843353) (lf 1130534357749841932) (lf 1843353) (lf 1843353)) (node (lf 2056435) (lf 7674674279463350894614) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9076861034940148318264) (lf 9597689991)) (node (lf 15637880969) (lf 131953475477556) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115943859833552900) (lf 1080969474154692636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1130512370469748792) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 3440987) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 139654083887171) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 1080981569990737966) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 7305586267904576503816) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 98965710725172) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 900825488254632000) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 9371954901322555981888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 9076861011850404134926) (lf 7852679253) (lf 7852679253))) (node (node (lf 4362313753) (lf 810733699330375708) (lf 4362313753) (lf 4362313753)) (node (lf 2056371) (lf 8264952076524132401176) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395)) (node (lf 1153061709118554302) (lf 9445669796933746163734) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 9076861023945032040484) (lf 1204357)) (node (lf 12148121765) (lf 131951864864796) (lf 12148121765) (lf 12148121765)) (node (lf 864795044384964764) (lf 8265060162915189489688) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135))) (node (node (lf 9731907717) (lf 3211577) (lf 9445669823322025230406) (lf 9731907717)) (node (lf 59926672416805) (lf 963875879145463872) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 9371954881531346681884) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 1153059506470518852) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015053) (lf 3244399) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833297) (lf 900805697045331996) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027415751) (lf 1080976072835170356) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735783) (lf 8560172030501967134728) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 123154966773827) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 131955623592020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 1144046261780856928) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783927) (lf 8560117993903508357140) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 9002839867066505691184) (lf 2483101701)) (node (lf 12282355879) (lf 1008913530458210348) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 7895981168451274506268) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 1130538757407031332) (lf 827427) (lf 827427))) (node (node (lf 909820592747806859) (lf 3293509) (lf 9445840980998586548332) (lf 909820592747806859)) (node (lf 8707709976289488486540) (lf 1144024269602144328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 7527172396562072010796) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 131952939237420) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 8707908112678497615880) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 810731500307120152) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 8264843990133075312664) (lf 12953526455) (lf 12953526455)) (node (lf 14430150857) (lf 1130534357481406472) (lf 14430150857) (lf 14430150857)) (node (lf 17248985321) (lf 8707908119275567382548) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221798021) (lf 3244321) (lf 8781532985775163473976) (lf 13221798021)) (node (lf 12416508041) (lf 864790088998453300) (lf 12416508041) (lf 12416508041)) (node (lf 581699) (lf 1080962877084827676) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130511270421233712) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 1008923977362178134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996939) (lf 7379562416274619760686) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1153059509825962102) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 89620399390744) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 963869285968166964) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 7896125303430559924288) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014896) (lf 9076861010750892507148) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 121506572181645) (lf 1008913529116033048) (lf 121506572181645) (lf 121506572181645)) (node (lf 516123) (lf 7379481339386699038744) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1130494775464869902) (lf 761931) (lf 761931)) (node (lf 1711438234930348092) (lf 8560172038198548529174) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 1044936279761125512) (lf 900827140072210486) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111747289221) (lf 8265042150715703230492) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1130534360702631992) (lf 16443580645) (lf 16443580645))) (node (node (lf 1215997189164187654) (lf 3375457) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 167130062790702) (lf 783709907710230552) (lf 167130062790702) (lf 167130062790702)) (node (lf 100344827939107644646129676) (lf 7084369478396991160372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 7674584199774221926408) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822122132367603810436) (lf 107214598701110) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258023) (lf 1008911879311720512) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544200348022960848916) (lf 8265096218100487585864) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724904574675183108148) (lf 7305586274501646270484) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 158333969596440) (lf 864780749122306076) (lf 158333969596440) (lf 158333969596440)) (node (lf 4362575925) (lf 7379517368183718068248) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130504671472320532) (lf 6510321741) (lf 6510321741)) (node (lf 8658083905) (lf 9445777883324803252246) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 7231952430489609371686) (lf 1204359)) (node (lf 15369412773) (lf 810742501865848876) (lf 15369412773) (lf 15369412773)) (node (lf 8523358271) (lf 1080980469002698776) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 1130538756467507222) (lf 6510338129) (lf 6510338129))) (node (node (lf 110511187435657) (lf 3391803) (lf 9076843033735778336848) (lf 110511187435657)) (node (lf 90673421238059478307651620) (lf 1008913531800387648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 7379508371979579588652) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1130534361642156102) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 3277173) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607889) (lf 1008892088102420508) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027382927) (lf 1080981570393391156) (lf 14027382927) (lf 14027382927)) (node (lf 140203907735727) (lf 9076680864566774104072) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026202252887867526) (lf 16107724944) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 1144031962760986710) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248573974) (lf 1130485978969063432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310421719) (lf 7674728321559367811092) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 7674728336952530599984) (lf 2483200005)) (node (lf 15503646887) (lf 1144021519279570988) (lf 15503646887) (lf 15503646887)) (node (lf 70922862534705) (lf 6715398554930970476572) (lf 70922862534705) (lf 70922862534705)) (node (lf 942187) (lf 1130504672680280102) (lf 942187) (lf 942187))) (node (node (lf 42334217805837) (lf 3293511) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 1008918473160097859) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012103) (lf 1080976072298299436) (lf 15638012103) (lf 15638012103)) (node (lf 197919140266056) (lf 1153059508886437992) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 864786795630952494) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 1080980471015964726) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363537) (lf 9076861008551869251592) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416393367) (lf 864780748853870616) (lf 12416393367) (lf 12416393367)) (node (lf 12953526453) (lf 6641602569237720039448) (lf 12953526453) (lf 12953526453)) (node (lf 1761481) (lf 1130484879725854732) (lf 1761481) (lf 1761481)) (node (lf 16443580601) (lf 9445795896623801139220) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 8560181064089500958776) (lf 2617319431)) (node (lf 11879620745) (lf 918833285130903604) (lf 11879620745) (lf 11879620745)) (node (lf 1630403) (lf 8264961085922410414108) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130533260654116912) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3539285) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 131956428505123) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 1080969475362652206) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 85771571191836) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 864791193677463606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 7674593210272011567118) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120958896808076) (lf 1144003925751349272) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564861) (lf 8264925054926368129048) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 1130512367651176462) (lf 679963) (lf 679963)) (node (lf 70927023792239) (lf 9076680872263355498518) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 8560226106682844512324) (lf 13355901063)) (node (lf 3154485291) (lf 1008906378532118582) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 7896125283639350624284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1153022668266995739) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956871) (lf 3195235) (lf 9731956871) (lf 9731956871)) (node (lf 132503030849709) (lf 900803498022076440) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510062301381) (lf 9371765743541136310324) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218401956012) (lf 7231916385199915925512) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822230220957885309060) (lf 109962102702152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 954873081829687368) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 1080987069293789256) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 8781325800401094754324) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 918823944650850332) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 9371765728147973521432) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 1130531059751780372) (lf 761941) (lf 761941)) (node (lf 17249067233) (lf 6789194542823244169252) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 155653) (lf 17248952545) (lf 8560226089090658467876) (lf 155653)) (node (lf 1466531) (lf 954870333855924252) (lf 1466531) (lf 1466531)) (node (lf 499741) (lf 8265006119719660945432) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 1153059503249293332) (lf 15101305045) (lf 15101305045))) (node (node (lf 1188989885655097350) (lf 3522869) (lf 8707908145663846449220) (lf 1188989885655097350)) (node (lf 11745452171) (lf 900827140743299136) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 8265096193911231774748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 1130517868833275972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222795) (lf 3228009) (lf 11745222795) (lf 11745222795)) (node (lf 132504104607919) (lf 131951597060120) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 8265006135112823734324) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103782) (lf 7305739390291907379208) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 84023517546404981246148614) (lf 112163273441356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 954875280852942924) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 9371909871923351961676) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390070) (lf 7231916391796985692180) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8781587019075087368230) (lf 1597579)) (node (lf 1368103) (lf 900814488306286627) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1080987066072563736) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1130504672546062372) (lf 17248821469) (lf 17248821469))) (node (node (lf 1006739467) (lf 3375425) (lf 9445795929609149972560) (lf 1006739467)) (node (lf 97318390243469) (lf 1144019866924638272) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1080963977670213676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1153059506604736582) (lf 16577847527) (lf 16577847527))) (node (node (lf 792713258540826760) (lf 3252619) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7717969971) (lf 819749699845537836) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 7527136373262611120182) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 9002902895471056437256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 702645109250031640) (lf 1677910025) (lf 1677910025)) (node (lf 1405158271937314840) (lf 6420169582758764707864) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14430036119) (lf 882780298318929928) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 7674737328758622568468) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 9003074054247129382960) (lf 11074084997)) (node (lf 11879637157) (lf 1008901984982138926) (lf 11879637157) (lf 11879637157)) (node (lf 869299194305118384) (lf 1080959578549895196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3440973) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060943) (lf 1144026463994478659) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012101) (lf 7084360467899201519662) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 1153051255569743899) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 131953073455150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16175079633) (lf 1144046258962284598) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347121) (lf 6789194529629104635916) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 237595) (lf 918817891968114712) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 7895981166252251250712) (lf 12416622745) (lf 12416622745)) (node (lf 1745049) (lf 1130517865075179532) (lf 1745049) (lf 1745049)) (node (lf 1908921) (lf 7674593214670058078230) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 9445669815625443835960) (lf 2617434119)) (node (lf 12416589961) (lf 1008905279020490804) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943860034904130) (lf 7822284264148849655836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1130538758212337712) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3539287) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 1144037459110920259) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 1080976072432517166) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 6124994647185017716744) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 95668451541038) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 1008906381753581622) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 1080981571198697536) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 8707800029585975410702) (lf 16309182643) (lf 16309182643))) (node (node (lf 1556630) (lf 783715955829489692) (lf 1556630) (lf 1556630)) (node (lf 1564843) (lf 7379508360984463310872) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130538755930636302) (lf 2056413) (lf 2056413)) (node (lf 1153061709118619886) (lf 8707800033984021921814) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564758318907584) (lf 9076734923155465437220) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 1008892084880957468) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058221) (lf 1080973871932833816) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1130511268676403222) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268778631) (lf 3506487) (lf 8560226107782356140102) (lf 10268778631)) (node (lf 59926403964965) (lf 954868679756505152) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 1080981568782778396) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 1130537660042870852) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171591) (lf 3195245) (lf 1171591) (lf 1171591)) (node (lf 16174686381) (lf 810733704497758236) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 8265042163909842763828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 9002839845076273135624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282175639) (lf 117657408553027) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1144026465202847820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1080987070099095636) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 7231952420594004721684) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 3293449) (lf 7231952435987167510576) (lf 1089541)) (node (lf 10847144912193109418018) (lf 963864884029186092) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1564855) (lf 6715389547731715719196) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 1130531060825522212) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3547567) (lf 9076870070726705397868) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 963880284506996808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1130537660848177232) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248239752) (lf 3449251) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 954857688666898476) (lf 12282388627) (lf 12282388627)) (node (lf 130855843971214) (lf 1080969475899523126) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192107241) (lf 9002947931467330224136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410069) (lf 878296495538143256) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 7379400274593406222360) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1130517864806744072) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 8560226080294565445652) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 7674728341350577111096) (lf 13221601413)) (node (lf 12416589991) (lf 1144021519413788718) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231119024) (lf 7527082315773431414812) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892547) (lf 1153059504457252902) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3244369) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 131955623100483) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 7896026214343152943150) (lf 15638012041) (lf 15638012041)) (node (lf 1974505) (lf 1153059509289091182) (lf 1974505) (lf 1974505))) (node (node (lf 83418980840616371656237074) (lf 3539327) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973625493) (lf 900818891184865332) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1080973874617188416) (lf 114912724066449) (lf 114912724066449)) (node (lf 132506789224625) (lf 9445615748240659480588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1946329101) (lf 963853888912908312) (lf 1946329101) (lf 1946329101)) (node (lf 1515673) (lf 6641611576436974796824) (lf 1515673) (lf 1515673)) (node (lf 1646745) (lf 1130537656284774412) (lf 1646745) (lf 1646745)) (node (lf 2056427) (lf 8560117995003019984918) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 9076897063737167347768) (lf 10134560903)) (node (lf 828759099600830600) (lf 864791194952532022) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747322053) (lf 9371810766343270563868) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130517868027969592) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 139654084452478) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1080987067548958766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 7674521149379438624776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670533) (lf 107214464483380) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 918839886764146752) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1144046259633373248) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 9445795893325266255886) (lf 7852679221) (lf 7852679221))) (node (node (lf 6509797401) (lf 878300893853155356) (lf 6509797401) (lf 6509797401)) (node (lf 2056363) (lf 1080962876816392216) (lf 2056363) (lf 2056363)) (node (lf 137453719142602) (lf 1130494775867523092) (lf 137453719142602) (lf 137453719142602)) (node (lf 1148555360443678910) (lf 8707908120375079010326) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 6789194543922755797030) (lf 1335429)) (node (lf 11611185285) (lf 1144003926019784732) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 1080976070956122136) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1130533258909286422) (lf 8523620447) (lf 8523620447))) (node (node (lf 10268778629) (lf 3277113) (lf 8707908146763358076998) (lf 10268778629)) (node (lf 59926672416781) (lf 963877535526600768) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 1144046257217454108) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 1130517868967493702) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460881) (lf 918820095554846748) (lf 12953460881) (lf 12953460881)) (node (lf 16040730827) (lf 9371864822732938641460) (lf 16040730827) (lf 16040730827)) (node (lf 16175194343) (lf 8707745983091911983112) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159239) (lf 123158389719136) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 1144030863249358932) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 1130480481410842632) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781975) (lf 9002839851673342902292) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 9076626843361478115376) (lf 4630585349)) (node (lf 11745419399) (lf 131952939393068) (lf 11745419399) (lf 11745419399)) (node (lf 2089151) (lf 8264916049926136627228) (lf 2089151) (lf 2089151)) (node (lf 876647) (lf 1153059504323035172) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 954875276826345539) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 8265042159511796252716) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919140266084) (lf 1130534363923857512) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1144008873016803372) (lf 29140480991253) (lf 29140480991253)) (node (lf 184723389907016) (lf 1080973873946099766) (lf 184723389907016) (lf 184723389907016)) (node (lf 141303419363561) (lf 9076842994153359736840) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462613) (lf 819744752580083736) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 1080949682676662296) (lf 12416639129) (lf 12416639129)) (node (lf 1761493) (lf 1130537656016338952) (lf 1761493) (lf 1761493)) (node (lf 2105589) (lf 9003056024455457079316) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1105927) (lf 3178789) (lf 9002893914660080746552) (lf 1105927)) (node (lf 15637880999) (lf 878307492533633076) (lf 15637880999) (lf 15637880999)) (node (lf 614467) (lf 7084369465202851627036) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1130512369932877872) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 3391829) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 131955757334595) (lf 97318524477583) (lf 97318524477583)) (node (lf 12175328511995280900106) (lf 7822284274044454305838) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 8707502788712033533960) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 83572547936280) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 1008905282241953844) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 8265060184905422045248) (lf 132505178546321) (lf 132505178546321)) (node (lf 8892402629997261095088) (lf 9445795892225754628108) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 103364630315148) (lf 131952335323160) (lf 103364630315148) (lf 103364630315148)) (node (lf 417835) (lf 7527055291976643887128) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1130500273023090702) (lf 761883) (lf 761883)) (node (lf 1711438234393477180) (lf 8707745990788493377558) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 1044936280432230536) (lf 954863182198366262) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412670172896167502018) (lf 1080973872201269276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1098979471933243419) (lf 15638241477) (lf 15638241477))) (node (node (lf 148437156880390) (lf 3408225) (lf 148437156880390) (lf 148437156880390)) (node (lf 167130062790700) (lf 810731505474502680) (lf 167130062790700) (lf 167130062790700)) (node (lf 114912724082885) (lf 7822239241346715402292) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 8707601867903835865096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309074) (lf 105564056191040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 131954281414720) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 1080980472223924296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662517) (lf 7674521155976508391444) (lf 16443662517) (lf 16443662517))) (node (node (lf 158336117080088) (lf 864776894858919964) (lf 158336117080088) (lf 158336117080088)) (node (lf 4362575917) (lf 7527091320773662916632) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 1130511268542185492) (lf 794717) (lf 794717)) (node (lf 70927023611969) (lf 9076861016248450646038) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8707691956389057855526) (lf 1335431)) (node (lf 15369281669) (lf 810742495423397932) (lf 15369281669) (lf 15369281669)) (node (lf 4228309039) (lf 9371900836136794882072) (lf 4228309039) (lf 4228309039)) (node (lf 8657838175) (lf 1153059503383511062) (lf 8657838175) (lf 8657838175))) (node (node (lf 13490069641) (lf 3473723) (lf 9445777915210640457808) (lf 13490069641)) (node (lf 90673421238059478307651596) (lf 131954281570368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 3309941) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827497320592) (lf 131951865495580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730767) (lf 1080987067951611956) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 9445615746041636225032) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 139648916652158) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 131956428898400) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 1130493675550572552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323415) (lf 8560172037099036901396) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 8560172052492199690288) (lf 4630683653)) (node (lf 15503515783) (lf 819750800632234030) (lf 15503515783) (lf 15503515783)) (node (lf 8657575993) (lf 7084333436405832597532) (lf 8657575993) (lf 8657575993)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997285959254020) (lf 3342663) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060971) (lf 1008918479804039244) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490512009) (lf 1080980470344876076) (lf 13490512009) (lf 13490512009)) (node (lf 197919140249672) (lf 1130534364192292972) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 945853788350218387) (lf 3506557) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64325255864341) (lf 918829991159496750) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 9371900852629469298742) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 9445795890026731372552) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876937) (lf 864774695835664408) (lf 10268876937) (lf 10268876937)) (node (lf 106115288703129) (lf 6715389545532692463640) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761433) (lf 1130493675819008012) (lf 1761433) (lf 1761433)) (node (lf 2007225) (lf 9445831925420820168724) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 9002902921859335503928) (lf 4764803079)) (node (lf 15637815461) (lf 954862082686738484) (lf 15637815461) (lf 15637815461)) (node (lf 1663171) (lf 1080963976596471836) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130534360165761072) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3359063) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458746023) (lf 131956429054048) (lf 131404458746023) (lf 131404458746023)) (node (lf 1925323) (lf 9371810776238875213870) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 7305577260705321746440) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 107212853870620) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 900819990696493110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 7674638246268285353998) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651824268) (lf 1143997876692082712) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548467) (lf 1080959578281459736) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 1130517865209397262) (lf 614427) (lf 614427)) (node (lf 14093889002893308969022) (lf 9445615753738217619478) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 8707800059272789360708) (lf 13356032135)) (node (lf 7181017131) (lf 1008913531129298998) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172895966150788) (lf 8265060165114212745244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1153059505665212472) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 12953460911) (lf 918817896531591192) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 7305703361494888349704) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 109960827043907) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 963880281084444744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832804037) (lf 9371954905720602493000) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 9076473705580984451092) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 918820090991370268) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 7379562404179991855128) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1130533258775068692) (lf 6241820701) (lf 6241820701)) (node (lf 17249067201) (lf 7674638258362913259556) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 286725) (lf 17248952513) (lf 8707800041680603316260) (lf 286725)) (node (lf 1351717) (lf 963859940924637212) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 1080969473886257176) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1130494776001740822) (lf 15101305037) (lf 15101305037))) (node (node (lf 1188989885655097348) (lf 3359031) (lf 9076843027138708570180) (lf 1188989885655097348)) (node (lf 15772016811) (lf 918839888039215168) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1080980469271134236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 3260777) (lf 1171595) (lf 1171595)) (node (lf 132503030849681) (lf 1143997877900525592) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854109071898132676) (lf 1080969475765305396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493627318318) (lf 7674674271766769500168) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10256777044238889312262) (lf 116559172468820) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 963882480107700300) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1080987069562224716) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798700558169410289718) (lf 7305703368091958116372) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335443) (lf 3211529) (lf 8707908129171172032550) (lf 1335443)) (node (lf 30239724199943) (lf 900814488306475052) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581247) (lf 9371954879332323426328) (lf 1581247) (lf 1581247)) (node (lf 17248821457) (lf 1130511269615927332) (lf 17248821457) (lf 17248821457))) (node (node (lf 80396297311661228071944203) (lf 3408193) (lf 8781713156148537688168) (lf 80396297311661228071944203)) (node (lf 130304007577765) (lf 1144021520621748288) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 7527136367765052981292) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1130531063778312272) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 3277175) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282405043) (lf 864785696119324716) (lf 12282405043) (lf 12282405043)) (node (lf 130855844004038) (lf 7822284278442500816950) (lf 130855844004038) (lf 130855844004038)) (node (lf 16040911023) (lf 9445624753240890982408) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 878287699444989976) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719541) (lf 6641530511643681980440) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650839) (lf 1130511267736879112) (lf 16577650839) (lf 16577650839)) (node (lf 16577896633) (lf 8560181044298291658772) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 9076861030542101807152) (lf 13221568645)) (node (lf 12416508069) (lf 1008901980485607470) (lf 12416508069) (lf 12416508069)) (node (lf 9445602264933595545776) (lf 9371729701549977747484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 3457357) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841409253391) (lf 963886874261880899) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490495625) (lf 1080962878292787246) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 1153059509154873452) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 1144009972528431150) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206673) (lf 7822320312737077985344) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 7674638245168773726220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 221203) (lf 918841536568459288) (lf 221203) (lf 221203)) (node (lf 12953526425) (lf 8264916047727113371672) (lf 12953526425) (lf 12953526425)) (node (lf 1843401) (lf 1130531059214909452) (lf 1843401) (lf 1843401)) (node (lf 1153056760913526968) (lf 8560036930209727168534) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 8707908139066776682552) (lf 4764917767)) (node (lf 15637881009) (lf 1008913530995081268) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 7896071240443822080028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1153059505128341552) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 3359067) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651726) (lf 1144037463741677664) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 6789077433839769534472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 107214061830190) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796951) (lf 131953610326070) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 9371909865326282195008) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 8781587005880947834894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1556622) (lf 878297595318222876) (lf 1556622) (lf 1556622)) (node (lf 2056383) (lf 7527082313574408159256) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1153059502846640142) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 8781587010278994346006) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 9445669804630327558180) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1008913529384468508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 7822338305145354944536) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1130512368188047382) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370119) (lf 3522871) (lf 8707800060372300988486) (lf 110511187370119)) (node (lf 59926403964941) (lf 954870336271843392) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512007) (lf 9371909845535072895004) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1107993268392067099) (lf 7047274535) (lf 7047274535))) (node (node (lf 1433743) (lf 3244397) (lf 1433743) (lf 1433743)) (node (lf 106114751766673) (lf 819740903752515612) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 1080973873811882036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 7305793433487435923464) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429659287) (lf 117660831580246) (lf 14429659287) (lf 14429659287)) (node (lf 9076626847213796245654) (lf 963886878154211412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 9371954912317672259668) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783975) (lf 7305739396888977145876) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3326217) (lf 7674674293757002055728) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1008900885470511148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 7084324429206577840156) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130533259848810532) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3195205) (lf 9445804952201567518828) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1008916280780783688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 1080969475228434476) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1130538760359821392) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 963864887921655852) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855441318030) (lf 9371810780636921724982) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363565) (lf 9076734907762302648328) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759285257) (lf 783715955561054232) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 7526974227183351070744) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 1130531058946473992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023657) (lf 8707800032884510294036) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 8560172056890246201400) (lf 11074183301)) (node (lf 11879637129) (lf 819754099167117364) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620096901296) (lf 7822230220953321111580) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892515) (lf 828759092217905179) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3293521) (lf 95117487743109) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 1144030862041055299) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 8264961095818015064110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145161) (lf 1130538762775740532) (lf 16175145161) (lf 16175145161))) (node (node (lf 83418980840614172431630340) (lf 89620398759960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 918833289694380084) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419117745) (lf 7674737324360576057356) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85837127663780156267462668) (lf 1008895936929988632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499739) (lf 6715398552731947221016) (lf 499739) (lf 499739)) (node (lf 1008923978503880856) (lf 1130538755796418572) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8658002029) (lf 7305793441184017317910) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 9445831945212029468728) (lf 11208302727)) (node (lf 1044936280432230564) (lf 864791188510081078) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840344261) (lf 7822320292945868685340) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1130531062167699512) (lf 6778560549) (lf 6778560549))) (node (node (lf 1215997189164187654) (lf 3490139) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369129474381430828) (lf 702645114417414168) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344237589254090412032012) (lf 9371954891426951331886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 8559964864919107715080) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136348821) (lf 100066498052150) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 954868683783176256) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 8265060189303468556360) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 6789077440436839301140) (lf 7852564533) (lf 7852564533))) (node (node (lf 6510092317) (lf 819744752848519196) (lf 6510092317) (lf 6510092317)) (node (lf 1126004373065187498) (lf 9371756720948718764056) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 792714901499109396) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 8781695096670051434518) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7674638259462424887334) (lf 1597573)) (node (lf 15369347237) (lf 1144000075715338268) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 9371864807339775852568) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1130534358420930582) (lf 8523604055) (lf 8523604055))) (node (node (lf 13490004101) (lf 3309881) (lf 9076861042636729712710) (lf 13490004101)) (node (lf 59926403915789) (lf 1008911880586788928) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1080959579623637036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1130531063107223622) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 3342703) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174817457) (lf 954848892573876252) (lf 16174817457) (lf 16174817457)) (node (lf 14027415695) (lf 8265096207105371308084) (lf 14027415695) (lf 14027415695)) (node (lf 132507192058031) (lf 8781532959386884407304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 16107462800) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558581) (lf 1008923973939626070) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 1130481580922486792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 9445561709443177447444) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 9445561724836340236336) (lf 2483134469)) (node (lf 15503581351) (lf 131952938606636) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 1080958479038251036) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 792724797103849499) (lf 942183) (lf 942183))) (node (node (lf 24740957888523) (lf 3227975) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 963882476215304259) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 9371846803936382615596) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059760200) (lf 1130537662458789992) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 810743600102408238) (lf 64324987412517) (lf 64324987412517)) (node (lf 184724396580936) (lf 1080976072969388086) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192074449) (lf 8781713103371979554824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893333) (lf 819738699561877528) (lf 10268893333) (lf 10268893333)) (node (lf 1515703) (lf 9371648634557661675544) (lf 1515703) (lf 1515703)) (node (lf 1843415) (lf 1130538755527983112) (lf 1843415) (lf 1843415)) (node (lf 17248985273) (lf 9003074038853966594068) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9445615772429915291704) (lf 1006706695)) (node (lf 15637733513) (lf 900818892459933748) (lf 15637733513) (lf 15637733513)) (node (lf 680003) (lf 7527091322972686172188) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130517867491098672) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 1144031961552699459) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 7896071250339426730030) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 5534689829625983565832) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 107212585435160) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 131953476108340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353681) (lf 1080976073640476736) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107209818288) (lf 7231790287708884205582) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120956816359564) (lf 131951596429336) (lf 120956816359564) (lf 120956816359564)) (node (lf 417819) (lf 7822203197156533583896) (lf 417819) (lf 417819)) (node (lf 778267) (lf 1130504671069667342) (lf 778267) (lf 778267)) (node (lf 1711431637323710524) (lf 8781532967083465801750) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 1044936280432214152) (lf 963877534855512118) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7822338331541218279556) (lf 9371846795140289593372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130537659237564472) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3490145) (lf 9731956875) (lf 9731956875)) (node (lf 11879702701) (lf 819738704729260056) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 7896026217641687826484) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 7305658325498614562824) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7822230218758660702340) (lf 105562780491840) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 1144019868133081152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509764628) (lf 8265105225299742343240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443547829) (lf 8559964871516177481748) (lf 16443547829) (lf 16443547829))) (node (node (lf 158336117375004) (lf 878307490923020316) (lf 158336117375004) (lf 158336117375004)) (node (lf 4362575901) (lf 8264961083723387158552) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1130512368053829652) (lf 6510321693) (lf 6510321693)) (node (lf 8657838145) (lf 9445795897723312766998) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 9445561719338782097446) (lf 1597575)) (node (lf 99517413499013) (lf 864785697394393132) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 8265105198911463276568) (lf 8523341879) (lf 8523341879)) (node (lf 8657838161) (lf 1130494776941264932) (lf 8657838161) (lf 8657838161))) (node (node (lf 13490135177) (lf 3506491) (lf 8781713142954398154832) (lf 13490135177)) (node (lf 90673421238057828838834188) (lf 131954280783936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1107994367903711259) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3342709) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 1144000076923781148) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 9371954894725486215220) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 7674737322161552801800) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910037) (lf 139647641436227) (lf 1677910037) (lf 1677910037)) (node (lf 1405158271937331252) (lf 1144037460319125600) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14430134471) (lf 1130494775062216712) (lf 14430134471) (lf 14430134471)) (node (lf 9372058511608756486326) (lf 8707745989688981749780) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 8560181059691454447664) (lf 4630814725)) (node (lf 100617059360903) (lf 878301994572759086) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575985) (lf 7822203199355556839452) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581))) (node (node (lf 9887797112474035109892) (lf 3293515) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 131955086876748) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 1080981569856520236) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 1130537662727225452) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 954858788178526254) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 1080981570527608886) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 5534689831825006821388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393365) (lf 878307490654584856) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 7084324427007554584600) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 1130494775330652172) (lf 1843413) (lf 1843413)) (node (lf 2105577) (lf 7674584207470803320854) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 9445624779629170049080) (lf 1543626759)) (node (lf 12416491657) (lf 954870335466537012) (lf 12416491657) (lf 12416491657)) (node (lf 1728707) (lf 9371765730346996776988) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1098975073886666779) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 131956428505155) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 8265042160611307880494) (lf 1663115) (lf 1663115)) (node (lf 7315742797) (lf 7674512142180183867400) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321931657349) (lf 94568939913260) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 918834389206007862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1080980471687053376) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 7231952417295469838350) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819030159) (lf 1144021517937393688) (lf 12819030159) (lf 12819030159)) (node (lf 1548459) (lf 9371729699350954491928) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1130531059349127182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14093889002893308837950) (lf 7674737329858134196246) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1188963496369373188) (lf 3375413) (lf 9002947964452679057476) (lf 1188963496369373188)) (node (lf 11745468587) (lf 131953610481718) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1080976071224557596) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 891820483057057819) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 954846693550620696) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 7527136372163099492404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 8560081958509419560968) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47832447000599) (lf 109964250185800) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 1008916277358231624) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416773) (lf 1144046260170244168) (lf 16443416773) (lf 16443416773)) (node (lf 69826975260759) (lf 9445408587055846572052) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351843) (lf 918841536836894748) (lf 1351843) (lf 1351843)) (node (lf 499765) (lf 7527136356769936703512) (lf 499765) (lf 499765)) (node (lf 761933) (lf 1130534358286712852) (lf 761933) (lf 761933)) (node (lf 141304358904033) (lf 7674674287159932289060) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p35824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb401a80312489491e0428081034200b401a92459f0240042c084590cea490e262847aa31f07f40d4836b231e0212920c2bf045d48fe45d922d045d48f6417923b914622f48cc523988720bca91bc43503c948d648486b8a427484c435523386d60cf48ac91f2a463003c00f867f245f15fc23d42a185520a841f75221a44221aa1a8c58306a205da8f6c1fd034e0dac0c091ed046148b64788868a457194439552298cbe1ae22d0c5a10bd9489e35c9225a2ca2402911c2c1045d488645188bd232d45b622d84b522d922e62288067093a164490688b90309487e12981a71ffd487633f857f22dd433e22c90cea43701640c2800501054866345875d0f0e16342c8900308b601f43578497093212c490884bd2002242477988f100b200d44169217834a020a90ac37523e5484e451890b0d69484624c84b10d72198c800520f806600bc7a1418388a6121c0c188b986c222e2906c6970b22121a905d1e100ba4826484920781064816478882c87231aac0388496871f0e3c1f18390a407010408891b8a403017c0c1515b83f6456a8f9c1fd23e547fe0cd8013020202828fec1fd06da08c48be86baa3f7219441cc925107147e632b864b23ef169424b51f583fa08bc8c68082a3e71a3c0328230a3e307f409881a306d608c48f7c18523db219c1b0c91510810d761b083dd06b947ae2a28628a3d31c643f2472988661ca28f3c4d70a511bfe09981708df7008406590d68c831bfc32086faa3cb0a748f1c93b10e3246443851e18d1a1ae28efc27b05a5477634182228af715ec2f651db8d521b5439551d9815203828ebc3db03cd4756083802aa3a710b42188242a3a310ac1c451cf8c7e190439550c7a18e0b4a89dd13b07494736451890aa39719ec87e51c9a30a1af28e3c68f238b01a48e1c6b910232044480420f83f600dc14b820ea3831dc41d251bf884e43040f291bd826605da8ddc3c306b146e605480e4a1cf439c2f651a982b646a28dbc201236b1ab412151b38bc6149a8d8c3c9089946be4a688a187b222b445051ad86f2251c444c92d111146ae22c867f08fa18342c481d8a35318340ec51178862445a8c2d1851201469e1e48444a34b02a407151a384060a04015517980ba45e28d0c36d0461467e02e803322f146764128811902222d48cb519b803a196a8ccc69b232f114c242519588a601a4243491b922a246a8c9c32707dd464610086a90cb5463e118918da19620928c5c13b0b4215aa8c4c1cd03562bba8c3c47f0a51461640888b50909460e2bc916ea30324c4413517f924a21f28bed0cb1201233e47888cea2f724bc43c48cba2ca232a8bcc453090a020445a892f104945de25684a11b5545d673b83391c0145ce2b891719272235e49688d6a2df1164263916d808e11ea8b5c65b0f961d842f65169883211023e8c3f90fa1119e2288466a2cf114c2405165925e22d28b1c1fb041d458603680a09edf06ac0d281b11edd1d7e3e5875ea2bf114433184a708cd457626b85088ebf1d7c2f6515b8672199401d8210a2b30e84430892f1121455e099817281d710d43f540e781ce004407550d1885a43428aac4030dca1f528a9c5f10c41113e3e4880308521faa0bdcd690fe6364a0bac175002605ea226c44f07b6113240ac05108ed204e0068815102543de4a088f285f30be487b51518cea11d28a7c665041d12de22d84b6a29b168c24b514b8d121aea40bc891112a204440b8921120e44ae3c3862f0d71002e005800122554526305850ca28f0c9c1c5514580a205da449c8571125450e4978900a2830a2c18e513f8266066a89ec7c90fd944ee4839139922a225289bc45903fe014c01545018cf6140423e51358c1617b2899d12f0d7120ee498883a923b2404488c92f1221206e40d891ca263144c2d485eca25f215c481512d8d06014c23c48579262215a25bc5a5096e125a42fc133009e0d540bb481d903a217a895c6630d7243fc23451298bda0f840ee51278c0e135c29d8508a24b146c28c82e6a2471f2412186a90d5a1fb2890c2010485447e30490b8a23b043c173511b882242da88cc16d02b600aa0b3c15702ce00aa85bc60d216d445e08781e68e531f2439487eaa22b08043578242921f102c225483d922a20f2442c925121d208e4118884a22724c44575111921e249445848dd92862372437c93710dd443e46e89431265238e47c88e2903f207c470510d91c623e4446510b8c1e442620581daa20f22cc478885ca177183c85d5105910224b442547e78f921f9a881c00b0002198c23391018d7243fe4578931120543f636a86f885fb0bf487a50fb910224b449c50f984fe0b8a87bc409088943d61e38444a1e70ef485f50f181b6076a877c203040a0fba86ac41721a9212649b8848a1db437c22050eb8426103415650e98216079a873c13b03c9439622e845f0bd9438e2ae8596a1c309fc20683eea1bf24d445350dd8ad617b286dc40f02c2076286ccafb03d62c4a86bc1db03ae103c0bb50d586420de2869c6030fa543460c681e4a19f19fc23d50cd90aa432e4978860a193253422088ab904622aa863c7e1129221de48c887690eb250c43a50c5826600aa861c21904e524d649b89349283250c4a050c1877642fe2038444a17b103415750bb81be42e620881da9043208442650b782c6076285ac4dd0a4d) (ReplayFast.packedGroup 6 0x23c44849263241e0202951cef300ba4a8a931c08f0f0647848058663200215fc0269262a54b4a9480152aba01619848e452a985ae4a9a92bd25124ad48fe0fe925f059a48fa242c86b114622f424252a780f208041c391b4a4c71164047868d23c248a432e9263200d4a96779805d105e228c45e92a3811e4a863469196a257242c495912aa53f20bc422921aa53b18ac35e4109821200aa94dc6af0d4e3fe4804922383fa488a94cc07b092d4a263d5900ea1bb181c24b801b09ae4372925c08f00fa48c47fc9233201523862ef88e1125a23aa89fc68f116502b605685ec906f402c3da900e8f0719848f042719de6023c17586b304e209dc3e187b10f7a0edc1e6900f201a402c34586610eba1ad44808909125e23c441b88b5124220b494c900308b601f43579115057244fc24c84970b1a16943c18fbf0fb60164804852501ea3d6289fc07d0d5e023c806868b0cc21ad448488f1105a021489f85a5249544fe22d8903126222bc0478661092e12c48008451006a11a42b78f812512016489f8fbea533023c3458453094a0174243920d0b1a3efc03c819b02664a5e7c09295806206ac0415289806a495648488f1105a0202926d0ff23c147c63459210a39b1b5437b5005905e473435b408fa00a1f140474d0ba31a01fa47fc86b0c7a228c47f44bb80f612ea494c45b00f616b424b469f8f9e403a0fbc06523e1023e7ff8d0b1ff207dc80286a1011e126422d925500e2125c926858d0d3e12ec8068fbf0d3201943dc8929201549566858ff91ffe07dc8028ef3251201ec7df836b03524a54806805b010e2184497889107461efc92a52958f5e4012944cef31a163fe47ff900503ee1a8422d808f0932125c2c6924d2512402c935869f20194a263dc9004a4d7016c944526588760e8a685d0051ffe1efc68582571de5342e80281f700fa1a7c80684bb1f7e0dbc8078059200a07dc03e926524d609447fe843b00fe342c1d1489791e2225a922c1af067a4562486c931121907de80287c503ed214626b85ec83ef3ffc80190050f5e1efc3dc92451de607dc1348ffc83ef40143dc900b0f7e403c3d7900d03ee4a547fc41f788761d7434b806906da021c4358861114624bc495885111221e143c3839f07461644198833d033a3efc7c080430dfe072c3f881f6a52b095c80252878cd615bc3b95245a016403c8068fff011e401402e849f248a40048c78f81035e0cf49438ffd22b24a547fc515986da4564043529584a24012943c1af08760e9444a8915105601fa939c92f106d244e4928912a2f745ec17851ef86ea16448f79248a48f07f493949178e0e21ac4518916a31f19d48c7524390d61dcc451891ea29b01a48a6518f8b02490a44cc94311320f62685c895122a20aa047d005248e023c3e2807d1ff207f40388ef300f63efc02a8fff03520dac8c78d0aa483218449788250109463e03d807100fa3fe47798fff00aa01dc7ac8fbf0352007c8c78699201a1e8c80587a9201e0dac9208ffd0d2a402439c86a1003a0ae494387890d421c7c364865aa50f1cac36a87cf200d49060fe82bf1a1702148c6822a86970d2c8b79000811f401492387c5011d22ce0fe9240811f400c459806d00de023c7fc8fff1f7e0dac26687af250d023e0368fbf011e342a459d0031de63ffc02a88b300f23fe492281b1247922ce7ff845300aa3efc3d787b9201a402c34b859106de48343ae88b28907114c2415293884e0782948c36b24914a3e0de928b80860282941c6d1014148ee034923b2491491e9238ef3200a4a0c1358fff0d42116c25f849704ae3fe492684bb25154a368fd80f2a517095c7fc8fff0b1a3efc03287af0f72403480592898d3224a6043875d0f0e24a44355287871e4a160d38bf2a507491c779900504d6400c7ff87af201a095c7fc928180d2021c91dd23b10d549fe7c08fff20160d7419e8be49a173ffc3d787b90b7a06f4806900b06ba3e042c8833d1a1549f622c847aa4f7010c93cc1ad1f014536924808706c6453480652778c1a075a93ac40b03a949ce11782f322f745ec430483f925e20fa938c36b0461498e282847ca4bb11640269262916722ec4598786869716042c1925d20010d1e1a5834707dd49be02e923da47a020a936c4d70a55021e0fe8086a4cb4994907524d86da0dac926900ca4d706a425d8fbea4d31b4c37352678fb61c1225dc6a108b612ea932c45b1c5600b401a803120023e0433a84b308f211ec28184f90af512ee25d91f6a45b114c1ba920d249248b445d52638a0a11e2930c50309f217b28a6c5a703351a7e22d869f0976453292fc693232d4976335900aa4b701748cb52598f12196a494c8a3125523ee49888fb0c7922ce47889289037206c459525783563e02925c1a51f7d491e80292472495495621e900ea34307f402d80878d324682042c0850002021a929c451006a11a2928c1b5227d492e8029003248a1ebc925524388b2490a927c69b22f149362d68fbe850f0a1c1f75181a30222ba923c6a108b612ec24b85a50b463efc8068059248e20b441288f1125e21a441f924d1ff207f434c837504614936350845b0976125c2d1900d0b4a3efc926836f04aa3ffa926d24d0f8a3ffa926c6a108b612ec24b85a51f7e01642c681a9030d490e0289242a497403434b9178a49307f434d8230a48b)) (q (ReplayFast.packedGroup 6 0x90e1a5824d037a010c047806f0142094c1278fff1ffa1ad44808905120e24bc4928915124221f444a92211f7e48e415c824306c648641d1900d08764a22910c13322ae00ac06a860f23e3136c286514d869609340de808f0d1a1ae4480892f10c249c47df806d026645328f7c24f1ff90d2e126808f0cba198c1a5513b84ca3ff2280c4d70a19060e047900323da12748008499030644ec7fc8f810d1a14047df813123de4a92280c24d008e070403680a1049a09947fe808f243a402c330804708b207040fe8f810d661f0c1e4900f0d6a24044978861045e0afc7ac81111e8610fc0e68c0717561d6c93b850103ad47b68c29002a36b1a349105185811e1a3422992ab049a023c3468453243a400433191c8a277060c895c25304994376346881083073ffc7c0808f200609340c1849d20024874805833d1de606e47df90dd24663fe286ec08f1ffe400c346824d011e48748058661049e3ff421c90dc9de73e047ff824d011e400c24e9001243a402c19e835d008e116424c86b31de63fe49198fbf04de01b4050811d1e8607345d3927703ae183c23b4ef3811e3ffc1269003093a400490e900b0cc21a341278ffd1de640343d5900f0876437689d86b49de709340479003093a40041278ffd1ffe4874359877d0f8e10e45f1880717d922be33191c29123021c422d17d0d71060e12681831f7e06e44489001108a400a448c24d243a131c93f41839ffe3e04801824d115e3fe4037900303062242495c20123a60782448c24d1f023ffc4578ff9049e04c4047868d08a624ac263889092573ffc7fe843924fe2ff445cc7b5089922be047922d246622e48064469807a023c331868d08a611a2448d0010cc600f4448900d08d31adc4818931115e11a42b788b98f4a402a448c36f1171211604784858cc61a348e141839ffe023c801868d08a609340c1824f1ff212149384183849a027c04c8f811ffe023c80186b31ffa09bc21c818302fa4a4c5b54183826205f4422818305be4024047868d08a646148a541838402023c34691b5201a16440c14845840208ec8f8484189ae149a37dc60f0df50936779808f2256126425584a52002400c22c824d00aa016c02c8ff91f7e09c635791f6849b3bcc047912b0956400422c84a5200612641388ffd1c56211412681bf0b02014440a847b0c8618fc33f900b108216342d185a5201a3efc34592970eba1e1c4958926908343742e7424d908a3bcc047912b0956400422c84a5200612641388ffd108206ec2d2807b049a125c7fc8687112221ac451890b0f7a402c33086b49123116403d84970d4e40240fe863f0d0e38ac118822f06c60b340cd8f590026077c290847908f6182c87348419de63e040188845011e44ac252900304e23ff47df8131034222442c685a3201a4a5c0c288411257245443391f3245d2246422808f1de644ac25290030f624034495807d112124ae0478ef3225612948018845093212ac80087b1201a116424b86af11233fe46859214908b3bcc047912b0956400422c84a520061264925858100a211ec31f88451f7e169494c48459de6023c89584ab2002116492585810932014423d867f2016205425290031ffe38ac0d491ed0b1a168c2cf900d0d160dbc3ae8787124224ac49788a31122211426b83a1030a17b4198812f0c1e05e28f6cef31ffe06a4047912b0956400422c924b0b021264028847b0c7e1294801849700fa3fe4347927110c224bc412807f000a47b2925d12b09323bcc04784ab200212948018fff08b23e040d7924b0b4a01ec24b91f90c7e1aac357900d1ff2456492283312016495e2bf877aa4973ffc7798f81035e44ac04784a520063efc098924b0b1a168c806868b06de06144208845122a228c483892b0f0e18bc35a524ba25612640478ef3094a400c7ff8f81035e12ac8008fbf2496116435984970d5e09ca46ac93711a948461008272905b23c44168084a41f1d7c2f6813b0ad547c68e981e48af7161c2bd512b84e23ff4779808f241e47c42c685a30b4a40347df92111ffe4a5c89588a3105e211492b529786ea48ba92bc1a5243548461b781a92256228c94f512b8d1644aa8f8c2711ffa3bcc8f8921100b648be1268ff8a42347c49078ef3011e4ab47df9211245e40343459257252d498e0fe82cd045d495e03d808f24a20d8c1c08ff903fa4abc118522fa422483c9568fbf00f647c4779838324ae498a908d20f255a3efc03d91f10376116c047882f105a4a8c45188f11ff2242c43481fd0d1e08c41b1819b00261ae4908865d0cc2198c805922f20014ace2b792b188a211a2957c86b1146242c35c86610f7a402a956cef3255a069493152ada3e2023c41688f110d24a8c7fc9215254b1ec480652a3a3e209c41268ffca3e33ffc8f88ef30362498e0428ef2a3e3483c22d82711ffa3bcc047882f24c6228c02a805b00b2015c4858ff91f7e3d6435782d5092e4a9c8f85263a41e116c1388ffd011e20bc41688a311e2242c434926300f64a8c806868b010e48447fc86af092d4a8e04786ab12524844344868f20124aa47fc529d83fa08c2931c82d11e221a441788a31216483c22d808f1f7e49c47fc807d0d5e498c24b91f1a3e24032938c1fd0d1e49c2931d20f0d5620bc451890b08b6023c03e8497253a4842907d003254a3bcc02e92a31176) (q (ReplayFast.packedGroup 6 0x15c89f491586da49aa47ec05b248923e602d88b291ef01a491648f188a64832477c069252123b60fd914e91d7183c878420d83f60832105c1fb041508460fd8210839f07140e7446588a21192235c45108d523a61cb90d4845707f4115448788a6121a117c1fd045d08b60fe822c915b10c4874448988a61222053c8ad014d223e456888e909f22b4427489b91f2226a46cc8f911ed232647c88d8914723e4464482f914620ba26ac8f109a920664788818917723c445d48c79232231a440c92d110120c649b8830901f24dc40748c3926e230a44ec9431139221e4a1888691cf245449348cd924a2332429c92510a520d64988834801b24bc006463d91fa18f22efc8eb0bbd22fe47685de913b239c2ef489b91de177a418c8e90bbd135645f84d487b322741ec480f91360f62053c831014d0036407800c9033206400648b98ca21be244fc06324bd225e03d91f8912b01a492448618402474a334c1ff23b9083e334820e9087117c8c548378f9247a240bc0692331205622c881485f3109417c47eb88b2454225bc07b096d1d9e3e587668513080c14447e58f921f923f4c7c90fd11b6e3e487ea844707fc111447788b211da23ec45908f91a7e3e686da892f116c24b432f840a0cba2b5c45f0ad5120620290d288f3116423c447588b211d2234c6ab125103ae3e480ea856f01f488a427188b244b2126c2cd03bf07f4946822e830f13fc23c409787d20f941c5408f8d3e1264138900308a6023c34680970b1a12040c1c8bb11e2242435d4097811e09c4801868d230a1a7c24c818300d23fe40c3824d04a63ffc35c8907122a22542639001001615b41278ffd012e0adc036843903be3e04099817703360cc41b1839e83bf09c4801818300d23fe4126824f1ffa094c7ff8439011e1a348c2869f0932061c35c8907122a2254263900100161fb415b820100c63d64036856f08d206b4805900d07461e041b1810f03be448c45c8c088d3f1a7c2c682b704e2400c0c180691ff208040318f59049a061c036808f230a1fb424e900108b2011c05080f9005604cc1298f81056e09c47ff81ad1de51fb63468453244e120234fc18704e2400c0c180691ff20adc126806d00c63d648ff83811ffe0404126818704e2400c15b806d011e4a3c0508f81008e40040d6849d15f50e460c4802a856f09340dc818684e3093413884bd049a061c357845b00da47da138c24d097a3fe415b8fff011e1a3c0fe8271033a116c126818700da46142d28497102e47fc353826506c6402441b8ffc856f3fe4138819d08b609340c3806d011e1acc1ca8861072240348c2869f1eb249ec4214271856e116c126818700da09c43f6486b81ee00aa3f6c1870b4a1fb2430c5a5030d210e050811704dd1fb60478ff90d1e07f415b845b049a061c03684970d4e40248c281b90fda3ffc40b826523fe3ff41b188378582484c1164817849a061c036845b092e023c3478f5904ca01847fe921325351fb612681870372461415b806d08b6125c3539009072240340478ff90d1e07f4715839506da1a7c7ac91ff10c208b41608ffd022e4a3c0508f8100823d0c21681cd07161fb41ee832703aa2e9c5db833d0fb620da34fc08f0d1e0184909808684631a3c0fe88450461061e7df889f1ffe069c44f8fff049a21ac7df808f030e019c02f90031eb2093c7fe852520121a2440b918509ee403435a8901120e24bc48a8921112a1a7a40bcfbf030e019c801886b0d5e0934037881708b6125c44f8fff06de168c80648179f7e061c0339003056f12f41264187913e3ffc126818309ee40347df836f10d61abc03788170932116c24b858d049e3ff421c81870746225c42142b185620f7c15b50078bc614aa485c71d0ea9227e126825310d73efc4358ff890fb18b435a486b849a01940c1808f0d1e13dc806837523e6218643588a31216461435a808e902f3efc40b824d030613dc8069185011e49fc34588452429205e047824d030613dc806868b230a3efc7ff88911ff247bc12684bd00e2116c35784970b1a13dc806836f011e1a2c8c286b9102e240449789210d3f4864805824d09ee40341b787b5201e10ec90f83a289ef12f422d85a3072111ee2f1852886971a3434f914323c1060e126889f2276227c3d8900d0f86403c126808f200647b424e9001008e116424c9185069607f40c1819d0d1a38ac35a8901120a24bc492886110fa48541178fbf057e01b47ac80a102223d0c21f82f5052a401c33d918308f611e42be84f70bd944ae33d925c913f060c801808f1ffe227c24c849d200249e4126804708b23ffc0ce858108f611dc323867b245e492a44fc34b1ffe060c801914d24f10d2e0c1808f200609347fc820100de0d2c24c849d2002094c7ff9279049a067402380a108b2160423d84770cf64884925484d909a0f6447c889e869744ac7c0808f20061a34229834b2391492e0d38fbea2573fe4895924aa4ff44ac7fc524b830606b47ff5185849a023c33086632016487480048b5914621aa34fc1fd08a6218445a8231090e0d8c121c58d0335060e0c19003049a4614047849d200216048b7867b200e487480582431ffe1f0c34f4243811e1a348c28499093a400422c8581102a093490e900b22de191c31f867b04863fe40de922f1f7e0d2c9099270a45f010c03692210141) (ReplayFast.packedGroup 6 0x7ec0378ec30076456c42a885b10ae246c48186b50c6e18e4344868d0ee642b484b856d2246149423b859f0b4a3dac28f8ff500be17b4098800d0a064b1294fc047008a42242d09012826b04d494f92cd8f7242aa94fc135243a422419885a1245b092480945a18cc600fc96a8211212e215c48186bb0d6a129c344922c826b0cc4037839521620924809835d0cda095c855929f0b42425c3578ef30b3e169449590a3026a422401f84a7042244bc35d413580de0d740de80432162404c33683310552411c7618581102a135c2f685030c1e3d4c0b98037052204d4108835910b20f6c8bf838d05e20ae4890492b8a36078a2d0c06f2026095c855929f251e06f40218ec325aa42242c0916f08ee18fc96684a1214604642a884f509f6173c2d0892aa59b1a348f089031202215c8b292cca5ab00fc24e92d504214a7e24c84bd098e425c84491e1007e4a7c48152d784c6404a96ac85712064782969c55f0bd94b4613590aaa59f487c42a52cd842200048cb52cb8ada05da964c33922b64b1e44983a4a48f018415f868f248d48b691690a2a58b02947a952c3a2720e92960c4ff21454afe85190890cea061a95ec51d21454aee16092a3212d4ad61768af0a5570f941595285a35e1f72154c2a9255549c695a927100da3fd2916c51921590aa61548fb904d2099412d90ab20d6404c34792218cca456c88ac85712061ad2154c2a91ed6010c0de9285212e116c03884bd251e048c08e8269049e099412d90a31ea642ac814906b202601843328037222a129c84491c90b0242c48b784770676191c910821125763fd288ad285212e01c425e826520d6093c814928f06320bfc1548f6b222a42b489185a51fea069c9165285a50a4aaa95bd18f21114a161548f6b250a048c8518063037a09a4132825b011242ac8359013094219948f48ff502660d2a942c1bd0086093c81492b7251e0994036826904b641ac1c78ff52156404c477866510c6215c94284a1093a428c84491c90b0242c423b833b09fe4ae610880371ea54a161b59284a56f131c84484cd21560aa47b5806309321212952c25121554a7e42b8210a45b05f4127826501320274814838f20d60dac5f942a984d242ac91690890552129c24e92b6897307dc7fa42a9a45a422412d901304d242ac25c826520d6093c81482a9253e010c8518fb922b6215490f92aea45b09a485584b9049e40a495c8499096a425c91692a4a577433493852b984ca41ac13490ab00d6045c12792b520514ade95790a2a56b011c95b520d907a216a154c2a904d242aa25cc68f25550aa61548f53049e40a434784b9214600e48898903254912e608b824f04ca096c809902920d601ac95a84b9241a425a95ac6650d1e028495a8fb92266456a95ac1b31fea01948fec36b23f90aa608b80410552428c127826504b640a4809868f256a422425392aca56b41ac03592b509324ade050819d037206f490e8ff51f7248cc85852b58cca1a3c835806b0d6e240c480890710ae487c89c915b212e3ee425a91c9014242c40ce81b306760e841b58ff4a4170584207860f03b10aa6054811700d6147485686890082482c12d9013256a422422c818709fe191c90191a508ee00ac15491a8a56b4ab424e92af8a36425a956c03f0cca1adc481911310ae119c8b184e10516480a905c4990972130c84b90892416487c955c24f2051482e331920aa54b096c80986650d714a8e29290aca53f01048a88f52a29f1a3c8a7529b893212c4896908887030e0408782b68a2312642568e2b2155142e28585e30a214a6634d8069058222d294bc6f30ea94a4e100845b0d5e043c9449120a49b198c926803885bf0b7c948c6a9224121ae099886aa51306440155151a2a200e293fc42d0719060609881a3030149ee19383569197232c8cb5279858a1c1a8e6c671239949ae2c4847ca4bf192437b40f580be03d292ec4270895492e272915e8d7b1af429a5249885e0fba922c50308f948fe0329270a29f453c89f522f8daa1ccc395522d9202487e8b28816a433181c283520fa226240c35d520d902e198c8b2920b920247828ffc9090d7547f63318230a27744ec35d48cb919614d286ac6610d7100e601c90d4a3f319ac95851f78b0249f28fac04723e719d423c50e9a1d203d20efc2bf03bd47be20581d8a3db10b40f051e986d648ea8eec329027922c630781d68d7b233445846bb8d7a18ac35d51d38cf614028e4c589219d46660388e2aa317136c05951859c5217b28c1c1c104dd45f62738466a2b3004c0368f58a2a343fc896514fa2fa44b28a6d12d0cc600f44819113256144fe030913ea2871a3c117513b919e2422896c6630d6d448e3538496a22b0b3467050f1845e47ec07a50e9a3f608aa86ac4e722bd3ffe0318ffe916b22d440b50d38cf611e20c1c68d0305403e0998f58a01b1b243d787b90ece196a805c5e70a514026061802aa007202422650018c12075a126c0a504993ffe40b869b057e22d645e88b5045d060e0c191969ffb201c2264ff98cbe1ad27dfc43503cd3e065da81ef180d3d660cd8f43885a079a779c6af092d38ae350849692874394907493780e647fa498c68f23f924be02d91f4925b129490549298d1e1aea448c68f1121249e349923e924b016c8ac49218402448a0c3c459030d0d460df83509233)))) (q (q (ReplayFast.packedGroup 6 0x3fd2196c32d009e0144809917d21110cb629a84e109ce422433a8134855305f4856824d208e18d4814820103be146c85180770d42116c054804905524484015824b026e0cb412a87c1071a0f6c1f282af0a6a138407447c19d86074c385c5210bd918d634a92228553093482382b905e610e421f906b0f8242ca0efc24d208e42b40068f3b1ed618d483581df21961c2c12a902883bf18d4835918d001a3cec126904700ae42b44128833010201fc94f8f53014a0aa47dc8865212e1a4c12a81df20510aa694f8f530932003479d92bb2112127c1549096a577463433a805104c211e480984e10522030294fc0f5212e003479d82a989760aa28c6c00d1e7600cc13090128c6b003479d8635006a00c48448d0ba31e3ee2385c69511f11c2619d92ba8c6b093482390ad058a003479d805704ce20a48bf923889731c2431a870a84cf003479d808100fe06a40d78ff51f7212ec8c79097093e4222126d0ad231a342c7a9825d04ce0944809906b20521a5494f84b9049a3daa25cc499001a3cec95e909700ee38ac28d858d214612a4844918f097612e47dc52bd801a3cec017918d093e42248c78fb9067206bc95e52bf8cde119a95ec07f0f72209c8588857257719b4108517d8cde45f23ddd0b10f7641aa95cc693256700bc8bc52af864e0e32906c893074146360068f3b00b60944814414fa41a053a685c26720d64634856825120521a540068f3b00b609748098033255e342c11782cd1ed6146c84b80f52479342e0068f3b0066342a07ac00d1e7603d424f804d21114abe856800d1e76428c12e826704a2404c835902900661a5494f84990952128c8449097009a19d48c7927d09763ee42b68ff5035e04c419c91c7029e20f4433529fa15a09448148695001a3cec02d825d202600cc133906b231a020c41290cb238e3fd490f924d8976425a8a0d1410415463600681b11e75458634a805b059a02048c6822e90cb003479d81a110b712ec7fa4845a56642c2154c1a51fe904d6259847881eb003479d84990946127c95f400da2c204d484b80710082003483581c1097a028408f90a304d642ac154904704a640a4347924d02223dac89f90cb12021adc2539089243a42c4432883910c6215c03082bf04be404c0ef80f500063fd410885a5067e403c7dc4135801a41ac09a868d25a104d6006906b25a24584020800d20d60aa4823924d026a0064037806b20523dac89f88632196215c48092712146132c08f825f2026211424e908909fe11dc072858105163ee401d88ec908b0aa4823924d026a01bc814806b1ed6211489f4135a2c20104006906b03820aa482381350142094c08f81112052428c7b584a11ffd04d692684990996131c851908924e204d442d8900a2c30034835825320520aa482391611fea019413590ab0d1e097c8098f53006e0a444768855219622cc7b5822f058242b442b8903249a149484b92bd24e3128435b5161a2c23d4a900c8cd0a694586006906b0552411c12f826b04a6404c85590290cca0a44347922d10aa216442b90cb22fe240c89f8f6b22c2428c35b82f109424aea8b0c4cb023249c4957510183724582874d10108cd246e030920090b7487c8144135894e04d2266c06b022206e4050400d8552411c0069029123642ac266869b0d2a425c85684bb0a4a3fd47b5806506d60afc87444cd90b61332916c0370522458a42dc85b202619b4337922c90b7246c13190aa899b246c855800d205213347fa91c710c6215c96b891b21564a7c844921d231e42c47dc833d10b54a7e48d90ab007e084419d87b92161133648d90ab0552411c0069029037212ec84b8069099a3dac459886310ae4a7c844826320264a8c01f8fb90422010c0998331067605dc2c190b0a54700f419c8210a53f246c855921d231e42c47dc8263067a404c42dc03b0421133648d90ab0976425c26682a9208e00348149271254648748c7929f087242c47dc885b067a06b4961527180d201b40dc82a9208e028401680450082404c7a9829122c621548659165112a0d8c93852a3a112133408881191ea6142c85184e709361b346b8529f80da06e448d90ab099a011c90e918f014242c47dc826302220cf495c9012a4e324dc244c58d0911471e032836b2539246e1549047001a40a4347891b212e12f492686b51202432c89f91c71ed601942928ff5215a06e42d282c1045a0d8c49b524d8cc61984916d089243a42c28e3c68f227e08bc7b582c12545246e00690290d1e01a448d9089243a131c8588661238e1284851922d242649c2916c0690d1e0aa48238119023e3dac7a99201814a077a8e3c91b211248748588661001a471c814491b801a40a42d0c0690d1e198c24e91c2801b095c855800d093212f426584c7212e428c844868d026b49347a9848500c63dac956922c801b095c85581350492404c006833b067242c47dc921d008606f42c1908902ee04cc7fa891b0b42425a48dc49d00ce121231cc8d70bbd16861249013001a0ce47dc8043037a04d419d90b10b0605dc0998ff5025e4874844806f251e095c8558ef30b1a24ac85184a70d76240c4809113107e00e47a981111ed6069c900400d84ae42ac1249013026a3b0c2d09089001a3ee40de8581228a05d440a81370c1e2142006c2492026095c85585a121124874858929f0cca) (ReplayFast.packedGroup 6 0x914809803301011c1601a80828587029c0068f3b1ed6015c16190970b0a18ce256862d8a32428a2c2d20523fd14de2f684fb826e15aa161c82522ca003479d84a52541052e3328689226648b207ac02f00ae0202053c2c309f63fd40a580a71ea642b407a90ab0d12003479d853700aa016c02e9029212e16148519151211216942588ef28b0b1abc25b45378296003479d80a71ea6140e017808089f7052c0068f3b014e3d4c0178059242e0b0e0a590ad01ea0b0c85544d38afe0e06029927c829f4014040414b81ea42ac0a78ff50702404c332814a8703003479d849901ea42ac25690a309564224761868304e2014c27a84fb24fa09362bc85ec829f029c7a980f52156003479d84ad2146129484b90ad096e1abc28d90291ed6016c16680a5251a1f020a5c0a71ea6003479d802f00b2052c0d2807e8297003479d80f5215612ac84484a5212e12b48518499014e3d4c0178ec3104e209442b90cb0422052c0a7824d0a2603ca126c4fb0afa11d440a867f1f720cfc858414b81ea42ac856807d00ee052a0a7c00d1e7603d485584a5212e12b48518499215a3bcc28d814ba0521f047b540f38b3e17b2053c0f52156003479d80a7093212b425284ab2146425c844804d09fe20cc13884770cba18fc33f90130ada160425b90b100663ee47fa833f034204c40a78210814f42b407a90ab0d12003479d80a72026199407986b7105a2422079c0f52156029c8098665215a1a240a5900501e5052e1269097001a3cec02c805b00ae3fd48148f6b03620e0483540f381e604be00680811e75029e079800d1e76029c7b580570102029c7b590ad01ea42ac3448825240a216c4888909208e1adc3169278814f029c025824d212e116c0ff8077015200ac09787bb1f7203cc0068f3b1d86146c29084d3208e0a948dc91d90396183c283870b0cd204ec1988ff500b20684041814b107a20aa269d0ad01ea42ac28d80770d12003479d82eb0eaa2e0494d8909240a020402c805b1fea4a4c81442c3a40a24248a540a78096093484b845b03fe01dc054802b01da1eec7dc80f3016a42b407a90ab0d12003479d8ec3022a044c8519047035602149028909225a1adc844865d0cc242c405380591fea04ec38585030b0a11f2053d0ad01ea42ac344800d1e763ee40d58085240a242435b86330c6218b441488cd104a2444413812f1d82204c38385350a6e1c1416182bd09a6186c30f87df014e25323ddc04b03fe03cc126909708b642b407a90ab0d12003479d88651ed602a403b802b02663fd402c8081240a2424457912d0d6e422433087bb216122be0068f3b0096093484b845b03fe21947b58077015200ac0998ff500b203cc0408829119a04dc12690971d86146c38590a303a614d427091a490cb012c07988af10ca411a457c00d1e76015c85680f521561a241628081105248148bf890905e244b435b828b211219843348355216121960068f3b00ae03cc040885b801a3cec02b80f5215642b441290cb048a40a43e0c2cd228503ce126909701ea42ac856800d1e763b0c000802d000600cc01a8031202642247dc868310661f0442d8f6b10ca091481482cd01e647ec8a1486581ea1d542588b8090b71a0c0548077226e04dc290870b0af649123e0c24d212e003479d8035211200cc809868310661f048514833895e061a3e0c0f5215600b40068f3b0066404c01a908900623ee43dd90b10cc2093484b90ad0d121adc48288cd0a6a138425882708f771a0c2c4835508fa035c111424d801a3cec02e90ad01ea42ac344824d009a22bc84445878342020a126d0ad001a3cec02e80f521561a24126919686a3160440a424d849a428c0068f3b00ba42b407a90ab0d1222f445d882f1212161c04181b1034a06ac8358ff51f7204cc1a890d52161161e0068f3b006600d480990890a231a0c2608186849b003479d805d215a03d48558689026a09348cb865d0cc6198401888b7211242c47dc88cd0b1214d4270847c849b003479d90ad01ea42ac3449178826b1a248e140f5849a411c856800d1e7604d484b805d0a2203d424f8f53211200bc8c78fb90b0e209c4128857219618d4814824b20260a44916820b0cda0ce43dd4587a31e3ee40068f3b1ea600bc0d5807e8a2342b409a9097049a411c2889299205114468568135212e1a4c0068f3b0496467c809432d80a247220c3c04d030d0aa601a917883bf13c40c2c8c7117d04d60068f3b026a016442d4135849a411c85681df0a36428c03b86a1001a3cec76182a91f7200c4432807f104a20a4865883f22fe18d4814813509321444254858d211212ec2cf86751fea1c2c09881850afa0d8c93e9121009a014c15c8f5320260a441784135a15a0934823800d1e760aa47dc803110ca01fc41290cb0c6a40a4413885703be04d4844832d0967092c809432d801a3cec018866f04224a8c19f87ba826b20a4466882710ae146c85180771d8619d42598e2b0a4214d427087eb04e204d49699013009a16147a990b10cda48b2154c1df0a36428c03b800d1e763b0c19682a9005a00cc01a802f202642247a98677096649f41388e2b0b0e13e4969432d801a3cec25492b68553093482390ad03be146c851807708b6003479d8081104e20944149113219645fc4668635205208041968f5301520124154802b0266)) (q (ReplayFast.packedGroup 6 0x40a40068f3b1ed6015c7dc8031070241ac0d7807f03023fd431881f32052003479d838120d63ee40188f6b00ae06bc03f8825219622cc82380bd2156209c42b825d20261c2485882f30f6610f485940bd801a3cec7b58fb9070241ac0f990290182015c01881af00fe2094865929d1166411c413885722b6404c0a09089017a428c2568584817b1a0c029800d1e7600c402b81af00fe20ac89c8827107620d40908f53039a029405e80bf05161384105847d072e0aa20a0c38120d6003479d8fb900623dac02b81af00fe481448483a481833ee40068f3b070241ac0d781f3205200c47b58057018210dc0a084b3214601fc41388252226432c31988b3208e0bbc855827309a6422401c82671ea50bbe0068f3b0062015c0d7807f105644e412e82ef202518ce7b5800d1e76015c0f990291f7200c41c0906b035e01fc0c08ff50c631a6c2bec68f212e12ec8554181904a20fc1b5818089a7003479d8fb900620e048358f6b00ae06bc03f882b2272209c42b8141018210dc8ad820b202512ce2be90471f7205040608437001a3cec1c0906b035e07cc81480311ed6015c03f882b240a44e448482f32026082c844825d21561a3c1d2c4ab2259082e029820b0cd10bce4159139001a3cec0d782ef86720e92154c56d02a1099e41388572226003479d803104ce197433b8845095642aa133c04b105644e421b800d1e7606bc111820b86620e920a0c28b018210dc7dc800d1e760e0483581af03e640a40188f6b00ae01fc414917f0282411c15f82ee82830c24060cfb9001a3cec1c0906b035e07cc81480311ed6015c179862b0282428c03f8827104a481442b90cb121222cc11790470572099c18e828b0182082c8094267814e003479d8739215612b435d40c1801a3cec7dc803103e640a41c0906b1ed6015c0d7807f104a4594413883505160a947a980a501821384273908904e2126440b84b1212d050617986310c563ee40068f3b070241ac0d781f3205200c40fe8f6b00ae0aa42be904704ce020c4978827057220d442b831d0516082c80982a504263d4c05280bd102605045ab420b8672082a133c57d208e3ee415482f3001a3cec1c0906b00623dac26990ab04ce209c412825d10ae432c80984b306720ae48a044d38932197433186650cc2422480984d321610bce7dc800d1e760e0483581af00623dac02b807f03e640a417990ab0d1e3ee40068f3b070241ac0d78031240a2424319892d212d18ce31986b885e70bcc851857d208e3ee4154800d1e760e0483580311ed6099c413882510ae432c45f82b90965099e0068f3b00ae099a259c1f32052003479d8f6b00ae029c259822e8afb3ee40068f3b070241ac0d781f3205200c47b58057014e01fc41290cb116612ce34d87ba8553029c39f8737208e0aa485542f39f72003479d838120d606bc0f9902900623dac02b80a700fe20944149205219645fc484857d05e6411c39c84b321550bce0f990291ed6029c89f82bf21560bcc39a843b216515f60068f3b1f7200c40f99029070241ac7b58057035e01fc41290cb0afa42ac8c69047057e342c459518d8afa42ac0068f3b1f7200c40f99029070241ac7b58057035e01fc41290cb104e215c45f82b9045e342e115836b1fea1a6c92648bf863a09741459163202515f60068f3b1f7200c40f99029070241ac7b58057035e01fc902890909671a3c25686b887033ee43e290ab0552411c0f990290d1e003479d80311ed6015c2be808105bb481448486b90cca096480942c38d060e02154c1f32052003479d80311ed6015c053913f10d2481403f8081034212b42528ff52146425c35384b683e70aa4855918d09660aa4855800d1e763dac161904700ae342c809803304ce209c414885710a61c2485882dd1fea06a445f833106723ee42c181f302e90b760068f3b0362342c8098f6b014e1aa41619047055242ac03c800d1e7600cc02b8267104e215c38490b1105644e43d990b324ca0d8c89082dd03cd342e154824b215512ce15490ab1ed60b0c823819d234a422412a906b096622fc19c8d0aa34b0aa4855800d1e763dac02b91a5216246340068f3b006a099c41388570e1212ca0f9c1cb087207ca8d2c2a92599463612a906a917f003479d803300ae01fc41388570e1242c441591390f6642cc21d83a4908b21149519012908b19743418681108a42222bec00d1e761294319909685530aa484b8633001a3cec7b580570afa22fc844500591be164a2bec2a9212e003479d8f6b00ae15f2465c04d08ed20f625891f68553003479d8f6b0552422446580331079232e346800d1e7612948bc42a98d1a003479d84a5055120f6809824720d6003479d8057107a404c02986830d1a129480284e1231a49f426088cb214546360068f3b0afe16048588fb92277198401881af125940160068f3b215a16047dc803122f115f60538ec300fa46347a9804d200a12c477984770a3e15f49695005a31a3d4c80284e109fe428c319913b0a6946368c68633814e00343198f3aa31b003479d9133805e22ba879c665245942b6341805308f940160068f3b211212ac45fc035115f16140404865884643ca42dd17f05e120f634684a5006619940a747078db20a22161d2a5014e3dac0068f3b05861c1c416c4ad094a428c3ddc519212d1c1e0068f3b00ae) (q (ReplayFast.packedGroup 6 0x4c4e22d852ea623027436784ce8dd31ba4377865a8163183405880a90bda0f840ed530f83de07c4577530d8326065c015530b8c2a07142fb8830a6130d549755307850a0b9a982c45908ba141a981c42d03320792980c6130c2a359a97fc42d031a078297ec18f03c54bee0c781e4a5f310b40ca81e0a11b036c0ee507b8a7a49b2794d07b1e52127c84652f781fa125429652f58bf61dc43eb917125e715742ba52f18f6a4122977c16106b94b8e1fa82ed25c515de46b8576a5db14fc8ae52eb8d02088a271c5d909c615ca174c7910fd10b9617483e505c94ba60b19276a56f103c95b52e782061c7418382e6a5cb1fe43c88836a2ab17cc6709154a5c709ec14e52e18fde3bda96fc60921b54b764a387dea5b703540eb52d9816a075296bc77106854b4618b8b80a59b0f1c96152c5900e0e92961c3171ff90bf621282fca41b0f2c90652c1880e0ef422452bd88d23bcc1c5519fa33e24e2199c33311314aee26f80b2860710941818444a56f05840ea52a5880212fc3b8884f127e47ea915c64b24554a7e2118444a5371d842b55293900618a2946c6091ded49361df844887030f241c052458f261fa219ac335039d48f630491eaa45b18148f552238ffa1ca290bc53f025148362058448a3ff21cc41081cea217035488545db868621fc44188991192176c2ba51fb8dca17fc3eb51f98bfe45528c6c609231947de26b8506a3a3152409551c98642470e3b89088a35f1b3413b51a58c121fec77b519f91ae15d287dc4df21f508fe11f91d09033206431e519d8de21bac32d519988361f7a8c6c80523d545e608182e091f3201c47c516387fe1dc43e9514385de165a8a0c21306520d5a067c0cf018a00aa87dc0f901654316193835aa16719ec93e50b1a1da1f4a855c82311b5428e11c8388a12f110486f87d4a1130ffc41f87d2a0531044814506b92821f82823c563027940a630482dea02705841ad4ff584260d627e1c4930cb53ee606981d49ed70c447a9c8071e770f2c2264ef78a8e18a2772c30908993b0e0b4835a9d83023413b48bf8c1222fa685c8070895338649e88d90c4124be37980d70565246640491b091f30efc22648ed88521ff422548bf901647aa459d1e3053521b643b82d08c5b1e04190862c908b108c1d9844887b310c41ec483fa1f60d0a41cc35f106b0fa4157482d82de07623ddcce908c63382319c89b129518c646b85708c5b46bc3f1458986061094225457d8f021f7a269c321113112fe1fd85f9017612ce0a481ce87b303fc0f343a5878e0e0618a844c85e703fc17342ef91c6252a16fc0d303b50b7621183a7217d0b2e11982e08553182488442558c12076a0c0c18104aa01a40338ee484ab060477b80651dd5060602c805b00ba3f0a097c66f245903d625f9198814f1c2419d920c801b01cc8624003830204bc00180a7001a3cec761852301ea00b401980350062404c8448fb90cee15ec93e40f584aa029c0018525212e003479d851d2146128c07a808084ab029c00181810a4a425c0068f3b0a3a428c251852301ea04bc7618827104a444c42b9165102e465c814862b040201d4128824b04aa411c809906b245a00cc384916304223d4c858828b067202a47dc80492392422423384e101d2074c87285ed026e00aa133c133226d08be34d822e83031b4409740f5814e000c00680f51e7504be00180a7001a3cec09780f580ba03d2097c003014e03d4855868d001a3cec252812f005a00d484480311f7200bc7a991970302404c341800d1e7642ac252868d117a22ec417890904ce0d341658581055242b2165c00d1e76067404242678302404c34190ab0006003476190d521620d542c48223215a0a94154827500ea099a154c22301be05d2133c0a908b207fc015813702ae4984856412f801a3cec85584a50d1a4674097420b80ea0b7a0c0c00d1e7642ac0c09097094a07ce346919e8303000c29280a682831074169887707b103d6292909681e306bc91e40bf8ade47e205ec0351259015e34786b8800702fc0068f3b1ed6015c0019089006a0204902890901e202f489690aa817b1f1405e40f1817a07cc814868f0f8a42aa05ec1e3017e003479d8003211200d40f99029017a493c84b40bd81e203d405e813300f616940cd40f5801a3cec05f8f6b00ae000c84480350102209486581f320520d8c1c7929d112a15f2078c1e3036e02f205fc0a7001a3cec0019089093e425c254862c800702f40f99029001a3cec7b580571d8202fc7a9918f0b0242ac0019013006603c40408499095a4b0440a40f18cca00cc3478057104e209442b90cb11da084448c9143253a0c841fd82c70596030644c886d0539000e0f99029017a01448c790ab0d1e16040068f3b1ed6015c341883d24fa425c24c8817116e45e441c800301e102fe06090ab017a014407a91c9216219840068f3b1ed602940178057014e160493e84770d06138480980bf104e20b404040bf801a3cec017883510ae02fc3848211039641ac19881bf02e903d60f99029001a3cec06090ab0d1e3dac24c80f5104a432c02b929d240a24240c0814120d506060f990290d1e02f4028836b1fea1ae4099865d0cca198480990b106aa162411190ad217605e20a0c1f32052003479d8f6b018242ac34780f5104a432c47c82dd208d03068c780bd83e6) (ReplayFast.packedGroup 6 0x14b2a14c5650f161dd49e25427a33a1a7c32d4f1f893a3c7aa12c3270711508e0f2807303cd5086206816b01b20752a0fc933283b25042be541b8bc614ba163c365058d50662458526a817103402180412815505e02080a0a6bb25142be46dba6ce4d7436d528586920fba163c41d06da0b1c94253fb83ca4fec0f35415881a087c0b58356a8270c9c3c9838aa82301b40cd540f80820ab2a06c0130335430621390c0a36f09dc137806f236d4a460379290a147065485150e18862438238bc6f10e2d4476218911c8f33036415641998f3206641c6540ba1d60fa41ab54098c1e1402a03c7f902990dee0bf878106f55016a01819a924310d44905403865204cc1ab540187f21f4a89ec7192279175e2eb87dea23b1c7488e53ff87c60ca43eed1d503cd0b2616487dca7fb1de40b4835ca7f706248ea53f98eee086c1ae53f78de60ac292cc0eb0e1a49629fac21906ad054610c835c829b1c6436d400582a200140a653f38e3a043c83d53f1840a4ef29f7c18f27094fb63e6828307dd4fae20682210eee0d629bbd37705a14fa60f1839183160e429cbc2070ed20d72922c6dd272d165e3f7924481bf037c2cb53e7886a4e8a9f2c2210eee0d729f1c6cd0ea14f860c49046a3ab04348ea43d58d9a0c34109826e85930f541648376a7bf24d43ea437f86524382167c2cf07aa0dfa084c10b02114f7610f816506b942360b5908ca7b711bc28546118c2217b2888d1110dcd4f660ac816b00554f5e3fc93d58f264dba9e9c18d270911b6305846ca7a315bc8a653cfa61a07929e6c40d07d20d241564921924201d40f353cb87d20f7c1ac53c982aa00aa989c45d26254f1e0f290e703354f1619587669037206c05f53c3945e28cc32d53c195ba2b8432d53bf8bfe180c63e469f89ba1a7a9dec3290055165e30781dc846b08d408582e48ab7056401544db8ab6165a26cc4d909b60a229dcc1d92772076a9ddc04b23b1333e20c8ccea773012407253b7881e4ed60ed81d9009246e29d9c7f926d5333e20b8ccea7630cac1f752f588ba4bd29d7c07912414eb6010819a88db11b428353ab815e0a229d4c43522794e2e306938aa74f1fe439453a58a7214029d1c0ed03cd4e8638d82fb0ea54e7e21683eea73b21c4971482d881e20b241cc40d04260c3441c539b8bce141a9ccc21b04ed4e5e18693688483196c3c6824107154e5610d865a8ed71dac47d478d8f1a1e5c32d5393914621ca9c8c70f0e2a196a9c7c32724fd4d3e20781d8a69b084c13b4717881a0bec110827f055d1c4638887170cb54b56250934c8ba71a3c91444e38ba6138a09ac4a1026949c633792d4a29f1a3493846fb894e453a242c49d0909004600886fa82df1de40b751d389ae474a187c427061d4c7e30990e2a467198498f517d8cda4d3a5bcc3ff16f1404e2079012925f0c4c49747c1881a3fd2392c05b0f8100de01b917c89ab115426a41a3834648ca17bc2f70e4915f620f857ca6c7181c9b152bf807e4afa117c069045d458e2fd9162817f00f405f51fb880647ea16fc41105bd20b6306882c907b014441e48f180ce23c29c6c42703cd49ae20590b686fb19f41be51f58cfe49aa264c4c923e93bce03e8ef28cd3014c33450f9884e4bea392c4330e4a08dc87c538b83b2076c0549118a64f05b40ee416f864e05bc993457d8c2e15f29c4c78d0f2e1ba29c3c4d70a7614aa9c2c431021e07a28e9d1d30a114e0e06992b6a7030354974535986261b349ac537f885a0c9c0c683ab26fb1e4c1c6537b8ff203aa9bcc19923d94dde4a087e10fba175c1b9c37311314dd60808126861f0c3c2255373901618a29b8c10103cd0b2e21582caa6df10d43f4536d831a10b41c4536b8e3203aa41ac40d10694da620683c3042620d641a8ff4a6cf1c8c3c787e4a6cb0f941ed830d0de60aca9b1c4d70a7614329b0c075236d15ee028857b21654d7e30781daa6bb1c7c32d535b8a7a140292cc43501d61fa43899258a6b3034c2088213078643ac13b83e90112024c1ab815923450f4621a81e886fb012c155822286f70df41e8837aa6af21840f2535580661994496526b80a249aa9a9c60b09ae4b4a9a8c06d026606cc0cd534f867e08429a6c06902694d2e33286b4a6934454108534784b20d6a9a2c36b0461460e8c180a0a6870e3415b48b580d222d2493c069124d481e2708534a337007c8cd485da54606bc903885c916b1a6c45a52a38cde4a8a9a0d34115ea051458653418292051c57748af805e12b445752878cc6119a257c4af09fb13f4138481b90364a1a99fc2d50a5d4cf60b9835ea64b19fc992533b806a493a99cc1a901094cde02d8080a66b180c20287d490b7216c87952b989464ae28bdc2c122f618d28e2c66123894cc601f866f266204ba98dc43b1509130e33d804709864c6a999c49d0d1a44b2998d10708cd4bd622d852696f3051c97a4b2996f22c4c05d8b28a65f195437e532d8f320e32995c1af06722f92992c4c126494ca65a28b7505da2cca993c3ad06b54c26027930894e30db421d8a70a64b15fc23a532380ba121a990c1ff040209ba98fc68b0d714c7633d84c1263713f423c5151894e4542527c36d149d192632486fca6330164040531787820d5a35ec6bd08cd053e02e865f094a1a340a7531588ce4604040487b90ae21ea42dc85b10b1))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3c20793d903a9548e07391b9081e518c9fa90c30a4e0c9c15b552187861b34136827504ee1d5410c821b0c921bf4a8990b4aa3f01742425465a8ca46e2a8ec649224153eea7781c29e8f039ca7d951d0a663d1c820551d962a07bc5b6551ba5ea53baa8cc27108ea205433f835caa2f19cc33b8358aa2b18548aa5511aa1611da93fc67524f91b3e367927f061a4e9610983c304ed49fe36785412a2a1d1418095112366133c22c83c30b9a1eac3da951724fe103c0ed80a9021a542293fd51723b24e94856847d06ba09cc31f817322ae01d4890832924fd545e10c805106b95446a8a8301062e1b3c22d8077078617343da9517056e430ca8855178f6a1eac1e1832728aa09141ac840f261d545636785410786201c13a827700ea0864a8b84cf08b25452a8bc6cf078609dc10c827500ea201c22d95158b9a1ed4a88d511261d544e22d8075021e47549ab8191056d54460839508aa1f2cd45a382ed16ed54362fb85f30be231e2a85c40f02d601340ea5509881e4fc41ad835903fe4f62a83c60f0a0d541618c812aa42307fc908426d83fe09b2a81c27106b9540623c80150cb553fea4080e8a89f1b9413d944ea9fb0344015532f8c8e4cba324c63f0c9153ee5b581ef162553e69d4843508d20792a7bc09d02554f2602493c884db080413654f58cf611d2a79c3e307b60d7a924c7c9064e4922a78c1b303c953be0b2815523a94c3e9878b1103da2be2a76d27d0a1553ae24b864b0ad53d1e7a384eb207553a603980752849539e59e82ed16554ef620790efa1de4ef41f754e581aa4d7a9d5c93523f1053e017814e8ca3103c32893ab2761538e2a480d3025953862f0813ca9bf179c29745938c26164a9d6c0192759537630682dea9b7040497e54d98036003c0bc54d782024bfaa6ac4d701ae14fc8a454d3885a4dc2a68c1011f7d533e1ed87e885430a84a5754cb8792532aa66c42726e1532e2268315173952c619094b090bb00d442e54c98c1a076aa63c65b002e088a9fcc67d044504e609c83ee8ec70f0c9fc438581b20e0e0af81d4865f10d49ea82e9033504e61c2813885434dbc2059433086a07941c194231f7e03ac3e4813907de0b6c15081d505d2494209cc139065d02561e08219012a09b2197c763065d050613d8140a98b1b2404a821d04e512ce1fe84b2a987445c18e44b38bfa12caa60c1d50ee204fc84441d78c1e057c0eb50c9a19215f2a5fc3f9072e458c86fd0df22d13b0e3bc8ec281bf104406f53278c1a104406c9326a937109c0f248ff8286526a1a1c3f30685075e06d81d68baf07f447f822c859325042eb82c8a97b0fe43ea483f907e1f5aa5bc78b296d52ee30692d2a97351dca0b54b78f2a1ba2a5ac5a70f3d50ee8ea943b005545ae355916aa967051c97954b184f60fec40754af88164972a56c317236152ae265928e8faf0ffc3eb54a98c7e19f42ee54a787320d0a19bc86f101e0cdc14d54978baa1f5287ed0fd0daa525aa52c40b084e0f24224546fa8de33023eed0ef0c1e23ac26b90e70fb94db61da936ca947147428054a1842e09ba2cbc42f0b2d46b61cc837891db102418488ec8ecf107426945698ad21d9a393c41f0e4e1e040bf91aca5074a0c136549f8ef61f1aa4ec7710bf6051c84447278c2e1c9a94fc3b708120c2494f549b828e3212a4cc215012a09da06ec21501ba0ac2a4bc63f0e5543d621390f4a92b0c242138409234d524e0bf9482a90b09bca42827485b303ac16c8fbea9231a8432d53e78aba15ca6f7cdef101d0b4e9f382d2a91f0c5c3f791b0a91b1ff43f4548b862e522640391b08e0f0c5c1d7c3af1ff90b6e16d8706a90f0ebc2265485808a4baaa41c41f0f0246b42be52bd832a4af296bc14925ad470e301814923855206025804906ad4d1e9a3835ea81b51dca0680e4a8ff1994108547d87ea0a72a3dc00f02e551e61ad804f06b151de00c800f01c91b06012801701c112362a086c1091a133aa3ac84f11c951ce38e907aa8e336d43e78db0a8df1b946c3518b850a032c8c5543f8d7e50faa36ca9b0fe62b9a571ca970fe62b8a8f1c20304020b8a14fd1e3053d51ae33e86f88e4f1e043f14241864e1ddc3ba8240850f1f3414347218e421c9c32d5469a8ca4762a33c19525114ec63e593b0a8cb0124025835ca8c7178c26f93b88e0f02bc383508d8c1e103c846546185de164aa2fc5670bd94fd6207816b27e91f7687287dc8ab720b4207860f241623ac008855b269d3f0e295852d09ba3f0a0ccc42d03312ae655c8abd0055517630b945b8f0215f42ae817f22855166872860f1579515e1ab868106b55156216838aa8a7103c0b5835d00960752a28c07b0335513e201829d289b478c3eb544b864e428e21690a2a73f0c9c9cf48a3a0260f8c96048738d9a09ba2ecc5d909d91776137827700de4482060c29d018221cc2ee88a309e14dde3f7936a9033108443a937682a305940a842298452089c40c42c9883a250444382c911310536214814ca8931ff49ea54478ffa4b02a22c60b0a0d510e3bb8775272142fe21390bea8831b343ad47138e261f9a400c27b10990536400814ca87f1ab43e3543d8d6609caa1dc18b03c550e62b385aea86f466c8904799881a087c3cc5435881a087ca075433884e1122a18c6a90e5550be06480b2a85b47540f1542b891a) (ReplayFast.packedGroup 6 0x96c12f94631d0e114422d8e431cde1f343e583e707d607fc3be869906da0e2ca34865b0cba19f43408eb31d6e1d742eb8eb528f6523615f85251bbd51ee721836d0d3201c4116886711ce1e1c2c684bd2245175e16086d30bad51a6721836d07da0f9c35382e31d6a0b0425e8ccaa8c7116c7218e6f0f9a0fb42f587cb07ce17941f581ff0d0612d48b5865b1d720e2c353836d05c63ad41608ccaa88f48a486a8ebea8871a343478e3ea86f39c42618e6ca8673a5c743849f1b5d50ae33186611d1921ee43d82f4a84f1fd48cc54258dca2e2a40dc33d1035504e30391eaa7fb1024188844aa7d30264a8253e1886a511a9efc429291944d626b9134a79f00d433392b099eb15bc67a53c581aa142a9dfc06b01412386470859ca32b1a6c8ca53bb881653225c0cb810a662e2a9dbcc15179202ec5da5399803651ea9cac427279d467e1909492a073458c3b8919e9217242c25584a52071228e1d69412877b0ef445143d587860f520a8c3c102a14d5e205943282af055c9f052898bea4efa0b7c40f02dd45f601d917c861f1024187434b80d20d2a316c41f0c5921ae039886aa17f01cc944500d8d86403281fc40f27b24fc41af503d883e33227e1c5491e8f040409548358b4a0ca203ac075063220d2782c4030fa520d603a810110693bfe26b81010a5520d68e880748e6b059410f83568d7f4bd4015456987f24f7a26ec3c527f9123e2bf835a869347e4593432b8bd614aa194c07b092d0a0e00c800f01c10886357865a82bb135ca83407580ea057420682830e5e1cec38e87150e1e1cf4367834906561f0c3da87ab0b8a16d441a83290442402c29493c508ba196a195c34905061cf40ae840d0e5e1b3c39d873500ea18643e1832b23ce402c294951908ba1ed43d586bf278a4e42195c73d081a1cbc367845b288620d4195822109ba4e44a1485ce8693170c141873d0e761cd4397815d00ea1f0c3da87ab0b9a0d248f38f46869320d410f8221081a1b3c22d848f06564e441a4856902e600ac8d180c905650cae20686cf106a0d6c110832a89bb06dc0f14329a17e3bfc26e835b07c60ca49ab491d923a1ad277ecf03093a3c12485d03d093e40fa3a0d04f093e416a141c15d061a0f0c0ae807505064d3235fc77712150a0e989840d0e921afc36287a90f661d0429586cf0bce4f14141490b84421a12141c65b0506509a26ec327085a08d695e942482bb01d411a84dd1f861cd439d87150e1e1cf43bc85b50f861eac77e91e708f6402c9e2890b02ba4e648cd4efd8b6a3bf48914fc389ba08d403a907b0ef216d43df87c3272a14bc2968fc30e9e05740f1807904e94e563e187bf046a16d43bc807520f613747798eff1f8614ac3a78274a6af51440f04fc38bce178c4854eff82ba3bf603d81e29df73bfc77d849d1df9242ea81858a8a8318fc24b44dd8b8608d20aec16902ba3d640f1423580ea08d43a1872f0a5641ec26e87c30f6a1bf433e9356846b01d430c83c3046a1cf43a5874f0a56179c2a087ab0f6a4f1488b852b09be14b498990bf242209cc861821b1f864fa42e745418a5613742f3931328561eac3da93c526ae07fc9ca4235878601d43668277043208d43da81e703c60f8c1ed835b036e455a11ac3c30d9a09dc10c939904ea01d430c840f0f6a4edc2a085cf28524de4485873b262608d485f852f0a7a518a485c75512161c5438794368a830f0c366827704324e6413a80750a821d549dd84d723ce12c4a8353bb8e2a150403a847d099e123c43081e6846b08d421893072a114ede80993a587c6079a9abc1e723b30f8c1ed835886570cac9c850bf856e4de4779446f8042004c072407580ea1cf4237873527493d1e26787b5215a20d2367c1ff0d9d14064ab81f112f111be03a873d0e2a1c7439d87350e5e0f0c23790bf021a041c41691d90b8609b413a82770432082c9ab827128ce3d1c4bc896705da258a237c3c300ea1cf4291873b0e6a1cbc083810d276e548423793bb04ed11be292873b0e6a1cbc267846f0f561ed422c94690a0217849e2921127215486846950708b21ed4a8453b7900e0f0c03a873d0e6a4edc13a820b21a24c3a9dbc3c300ea0b6c39e8735081e4edc2f2939f041609d28ecc5230c16511423991d92945546e22d95138bd6149a03ac075105a201c2e2930ea87307b44ae407580ea0c34a1c54fb82e60d72a76c2c3054a142aa1cc07507861b349a6532f930a14cc4bf52efa7b20762367c203055d043e2f985f11aa101d603a810f0e961d3c1e2810725ea4844a8d87b502a20e440e1410f80ea1b3c3a483c5021e041c08690d104da09d413b821922424bbc32694faa5df09b413a83910c9a4482367c0750d9e4cbc26b92ef0e82135c1e2810f0a4e434415b8274a5df0f143aa93bb0d8a1ecc977835d28d20594a76532f80ea1b3ca1c932f0c920f14086951b0b7a1ed424b835d216a19f437e54398d9a1d5203ac6cf00ea14f4a1c87450e960f0ca8953bb8586541c9dd850aaa27135c087810d25ea149c908855b2a260adc9818ef2aa27430c13991d90586142aa1cc0750a7a135c29383c30d9a09b413a82770d5e0864a8940758d9e1b341e192112a421d3c13a8277043201d428d8619021e041c2e787ab26064484326802b261a50e2a90c6cd100e548418083c32422041c08692f52a46)) (q (ReplayFast.packedGroup 6 0x219c47382e30b223a740d18df685c70db40fb8cf70f0e1db4700409f8d0620f201cc0630072126412f8249008a0f9c1f5806d013e11a41c585a52202540c89182f1065503be28c8e84813f096c124825f0072027c24c804505c6124416191010b4e1604077449189321224178910085c7126402283e707d60b8c1c59351220203bc1788489891212842538e8089133a5424e8e8485e30f9c11540efa886126402283ed07c20fac34182c308f248742b6835b044624bc06b82b30dba130c17884a11d5e03bca1b8ccb1c8237e4756836d0eba4a7419e924285e30f841f5835b07ce0e2c7358e3f1d4237dc74e836d067a33e2171c499008a0fb41f3910105e239ac72a8e3f09121a941718e9b0582395473583e107ce0fac3d587a50f2e111c7528e9d26a210ec6fb835b0bad1226a318e810f56129c7528e95087604649238dda85e3510c24c87cb0f92127425082f128c61e7c71e83630f4a2254077921285e31e5c352863f008a0fb41f083eb26a21e941ad8223051603bc1788e531cae130c0c382b285e3510c35a890522fe0bd421c8e3b1ce637848bd40ef8cbe1984a158ead09863afa051c2f110f245fc8658905045e1ad43308e48813f00e412f825b0492098c1f683e107ce0fac7378e431cb2027c74b80690d36028c077836306da3ae424886a505c63ad4160863510d222ec24493511bf61eac3d284471d763adc1ad843b0baf0cf466244918f961f24a5a40ef9d2e39bc24c804507ce0fac077838b0f2e518c743849b1d4e4404115c11903cd03be7218e97112a219c89c8e5908720e8c1cf819d035a0cc46fd9351026616d40bb40a384c60924721809f1d2e096c12f8e6f1c2623bc1b58867227239647378439034e0e8a04fc25b04c639641248e4304be028c04f8e431cde384c1b583eb07ce0e241f6822b0a4a0b8c077422b9c8639bc709836b07d60f9c1c483ed0921028e13182491c86097c73780390932096c1f683e707d611a475c838b06da028c115849185c203be72c8e6f07c20f9c077422b8146098c1248e4304be39bc01c849908d23ae41b683eb07ce0e2c12d8e5907da0f8429282e301df111421c8cc88147096c1318e590492390c04fc2c1013d00e612f825b0492098c1f383eb0bae432c01c8e6f1c8639640518e1301de3a5c27b84bd1d720e2ca34883481df00e413185d70492487c72140a380ca23bc1b586351d2e08ac04fd48d1d6900e601c806387ce079201cc2490d76240c88980390d0e1a3c03194428073092412d825f0bae375486587cb0f9200e404f913f253a0d8c05180ef044f1aac2d6879e81df45948658635253a0d8c3e587c90b4e1e7c35288171d35028e2eb90cb0c6a097c0518dd71ce6149490f8e6a8147175c865863522ca021c6f28ecb0a4a205c750409f807209242eb9165013e465c71f409f8492097c01c825b0bae375435d8903222649cc02283e707d607fc27b838b00c61a9c04f8ded014638f425a83e71c72079a051c06d229a15b425e85a50372540c2e780a10a8e0caa04fc6a71c8e116c036935103664c3424880a3014203dc6e982c501dd018e1f583e70492097c27b838b08b61f343e581ff28c6196c71e86811c9202fc6f685a526a100e611384f7044e0004124825b04be175c6ea86bb1206444c865806300d2524c04f8cd305823a6c35294631d0214749438ccb09c2492c01c8e991b860aac9014cd380d237841f083e7045a0d8c222843919a606b46fb85a726a1027e1f687cb07ce1f2415c82e3045a1a94a3d40638492097c12d85d71baa459402281ff247238fc0318dd31bc201b41f083e7088a10e404f9505150a028407b9466aa0b027421c80631ba606444bc91d4a47338fc6f083e107ce111421c9505013e2ff404e8af8813f0f9c04f8a8527f5334e669809f17a1089e124825b04be175c6ea86bb120e44e48b282272471524e89f80691bb548e66f083eb07ce0e2c1f087c9088a10e4a498e3f1c9648e4a828d49013e30243c085bb180535266a78bfd0f02063c6a45505835a37b49a8858d22cd48e669183a3035a48e46f6549380d23a841b68d23074606b46fb92398b764d426f0ce6b00d238ea665ce4100d23a52113c3eb07ce092412f838b2a06332c124825b04be175c6ea86bb120a45fc86582271bc244fc6f2836d1bad378691c8e3a844f089ca824ccb88b60fac1f3824904be0e2c12d85d71baa432c3e683ed0f9607fca4982e11996541489f82c11bc61a9ca31865b1bb219f428c91031bc213946ee550588b61f343e581ff1ba60b1472386a728c6196c71e867d0a32440c72284e51c81332e665809d1671524e1f583e70492097c1c595029c73116c24993fb126d375686583e707d638e4728923f1c12524c1c58e6506da021c44a80611caa3754a81c4bd0b4a06e449b5493a2ca13dc40b8e548baf096c13189010bae1aec72c45d79202097c12d824904c60f9c1f586bb1cde390c2eb8e9700d2524c3be88f706da021c1c58e1310d206e445d91950b1a4d446fd8e6f07c20f9c2228439035a2fc2a64c7cd0f9607fca31865b1d0e1a0405f8eb6a927098c12489010d76175c74b9493116a390aa49c2631d72175c74b82491c86097c73787cb0f920b0475a86a523d248ec709947b86c652d2a31c7cd0f9607fc22c86830cb5175e13185d709ee3ae22ebc2630492) (q (ReplayFast.packedGroup 6 0x3bca3186871c7e097475087a50f56245212ed2132341060e6fe88fd1d7d03be01c8da31c76097473481831cd6518c3538e730d4239bc0778901120a432c46687251bae518c3508e6f0d06014c25884790a36138473684ad0a6903bea3186a11cde1a1c35d84ad1cda12bc077418384ba39a4a3181830d8639ba0c1c0391b4638ec02d84a50305097671d82e31cd6097473780391b46016c242425d8072368c1718e6b093e38ec12e8e51090e1a7424744879ca238ec243848fa53239ca243c6cd0f9a1f2439582b911690b8e3e687cb03fe116c1718e6f0cee5242171ce3b03fe00b401c8da300b60b8c73c8699095644b4255803505e3016c92a42e388b61f342f587cb0bca1f2423485ad0d5645ac24c879f0cba1b241b182311cdd00b601c87cb07ce1f241f583890f0e09740168da31c7639bc705868f05c639e4178848f1cd244b424380bd1cd5121e347805b120224248659165240a2254243817f06c1123e01c8da304ba39bc178805b0f9a17ac2f281ff08b21a0c8b58e6b21ba00e46d1825d1cde0bc424787a51ced123e34790d485e312ac2528e691cd61aaca3142e3807200b46d18e3b00b6382c3c3825d1cde0f841f5921510d2432c902890105c60bc424c84ab094a39a4735809f0cd2123c16142f1a46639dc9848df30062161a171c78704ba00b47378e3b1c16485486589010d1e0a9c077cff91ce100b63c3825d005a0bc40778e431c26016c8d081a910d248141718e87006a01fa1d0c5191d690b8e12e8e43234221a490281a905c619a4198892485c70974721805b054a0e846e340ef8f0e00b417883eb07ce0e2407782e303021c147038e4506de06a432f879717f212642558e3d0b8a0b0a382c2e303021a2c178805b234221a4865920512023fe470a81a9124a0cc438283611d111c160c08669054a37241d0c02f00fd0b8e34582f1061a0b8c35d86b5093212b425584a50c5e197c1d0836d2342219c47387850fb61c14742874f1d251c161618669066224940d48cc88743390471e8e3f095e3912171c901120e24248659139240a4684703805906de06a41d08361066219a471e40ef805a1a2c3c382f10efa09741f583e7071203bc18682e31c0e391c02c81a90e7e1cf43998e411c8a12b432f86b70f8e242498492051bda00c404142e381de1a2c02d91a11262432c24c84ad0956129448086b50cba0b8c19889250352385c39f8e1085c71f343e581ff05c619a4a6386a71d1503be0c080ef0cbe38543828e4481df1a2c35a890121961e5c25691a101de391a3cbc79700b622423cbce0706de06a469a85cd17f103be25584a501de38fa0c0c7cd03011c1602d808710d248140d4808503522494198805b010e21a49028361093212b425282e301de3a2c161809f0afe37fc0d18ec881df1a9ca3180ee85c71df42f485af1d020b0c2b685810afe0b8a178c25d007236bc6cf8d9b242a432c48080650d1e00e449886b50932198c3308da71b6a15fc1614181854e51aa016c78704ba0fac1f3838900721f2c3e4802d030202f46db41818f961f240c08e4b017b1aac05e418180b606043558eb91c3648fc0d48869240a0d84748808509320b0c2c0857f05e10d8625587048303016c22d87cd0f961f240ff94630cb619740c08361017a4d1470d43618f961f241b041818f961f240c08361817a3ae20c0c7cb0f9212ac74880bd8b461e7a016c78704ba0fac1f3838900721f2c3e4802d28c602f443c879728661e7ca21858d030207de25284ab1d01060601c81f71b5502f60c08a71017a36bc6cf91fd1b4d02f65388361017929c63e587c91c26386c7078e0d28861e7c2c68487244a4cca1b0c36b03520d84477923f1d2d0d863e587c910ce21a41b092052436020c2c680350f3e3a4205ece431c0e38fc71e81a90cc602f2016c0390f0e0974343802d1c86367c7038e3f1c9612945389205121243543d28e4894e306a42528084805b00e43c3825d005a1a9475c8db71c363a84252923f03524902016c03903021e1c12e83eb07ce0e24358802d06d6366c7098e0f094a43745384ccba2ca4a82664c1af0b0237a253bc2c30b0237ea0fbc499007236bc6cd849d03ee369c6cc8581058500b6343929d2196240412e802d00723a5c74d914b1b5645dc2558e951d02014c98e87ab0f4a3a6448acea50f9e3a72016c687253a432c4808869240a219c89c863f04ba00e45388915061a00b453b8daf2666128435a8da71b5a197c029931d1b6129de01c81a9094a0e84a1983310cd100b601c86bb1b5e06a41d08083066200b41114a719b36384c70b84a52295245648a849923d124563e48d4507c20f9c69a87ab122a1fcc2248d2c922b3aec2528db88f0f00e413a86c30f0d22ee749849f1b711e1e0ff83eb07ce0e2401c82750cee1ebc3e687cb07c217a4a31865b08b616bc3dc87bf0da2111c3c3879710f222ec7358e5514e23a9245dc8bb093e38347348e8d0b22245245dcda31b360db42c88a7690f336dc750849f1d21205e1b683751c151e5e6cf8e3f093e38f23c3c5e908b616bc1f583e707121f245398aad15661e0473c8e4b06d6386a2ebd42b0d691246313844510190cae750849d1d210bc670181a31d9d0b8ea2182e31c0e38fc6f68e4906de164419e8cf685c70db41718e191bd2383c330833d0eba490c44a42e3a47e) (ReplayFast.packedGroup 6 0xe46d7805b0f9a1f2c0ff8827104a444c86586351d6a1a9c32d94c90cba08746fd925302664b2a171c4a91d4e169425b94510c7e004c11140f1807200b412c82611b5e0f0c11382a508b6390c02d8e590f9a1f2c0ff828b042e03c432d42a59b5e3a1c7218e9728664cea113c6691c86027c74b828b00a6016c72c83ed07c2089c6e382b30f864c7475d8ea70946140c414917f087e0bd2113c09f1d2e014c22c81ff0a22396475384a31ffe377c03980a9005604cc6fd8031249d03c635380efa2f63ad204fd4630d4e3ad4145805b22f63962016c03907ce0fac01680ef013e123c11382751c8603c41c58eb90a0a3a5c152805305c619dc31b8dfa85c71f24186830909620b0c2bf85bf05c50a960788eb906da17ac2f28e870d3a0c3415382a51d66143c6e384eb1a6d1a7603d8eb90f9619dc6fd88fd0c6e3adc0098219043a1dec2e285b5033519de09985a5036e514231bc1af11fa249475b833125d51416077809f044e390c247802d007209d40788eb9234221a4902805b08fe14147439433006a19da282c227013e123c01680ef007209d472180f11d724684434847f240a016c28282a51b8e00bc23e45059d7219a419881b1124906060d78dfa81e31f342f585e503fe18dc3508e8708b2518c8b586a51d2e3ad40788eb3054e060437e85050e8e371c95c8ea681e31a8474380f109320b0c2bf869c81e31a8474394630d4a3ad431b81ff0bca1f342f5845922d63a5c02d86ab1bf600c407846ab924e377c03994630d0e04cc89b80a92566371a350c7a50072118435080350c6e1f342f583e10bca0fac0ff869d1d660a9c0c087330dfa1d1c75a850922c2012c1be8ddf06b601cc05481330d7d1a8624c846928651a7675b87ab0f9e3aea33bc1b1010518de02d80390f961f2431f867d0d020874341821b1d663adc74386371d2e50cc34d867728f64a7231bce871d6e016c3e587c908d216b424c879f06c619dc94e8637103637ec09985cd0b8605da33bc03510c621a48899205017e4f3c0418dfb0ada16860ce91bc88fb00e4040807f093250cc0d78a76844f1b0c0ff867701be123c07787cd0f960f9c1f594630cb611f471f87af07163a841b682268b0f111c98d8ea488fb11f424f86cd0da22ac223ec47d0f5e3a4223ec47d1c79123e04f80ef007207fc6d786770d861f343e5865b091e1ebc6db448f9b3e11f61f383eb0efa0db41c582278d9a2a0206fc7cd0f96116ca48409f81de00b401c86b304ea027c06f8d9f1b4e1a3c33185a11b56089c00080611b2e11f435a44878a4a36ca23ec68f1206444c01c847d0a3636b223ec03922a2457c6ca84e104bb012c15281132371089e01c85a11b561a3c3e587c904ba24048658087253a36dc1b1822684bb198c34786b481bf037c0c1c4a50d76129402e90dc81bf027c01c86b304ea03bc01681ff030638f402d868f01be46848658901126212b47428ff91d121d1c0c040df9d021f2c3e48e9101be16b435584690cba1e7c24c83630461060e255920f005a03bc12e847d0956198c929856d0306481448486b900ae18dc7248487103637b20c1c02d01de097423e84ab091e060c2c38e49017e37b22c3c4ab0cc61f2c3e4805b04620d841b181af044e37da247c6630956494c2b6802d01de097423e848700b606c41b044878266013c3e685eb0bca07fc71f8e4b08b611a48b585cd043605da23ec4ab0cc60f9c1f5877d0d160e2c35c89031202444c86591a11c7e392403d80bf1bda169409981b70335097625586630f961a0412e868b0d72240c48089092226432c9029253234215b43bd83551bda06bc042425d8d0212ac33187cd0bd61f2c2f281ff04ba116c32d916b0d0e1ae448189092226481492981830ada0d543bd425d8f4a3a820c1ce4b1c06016c0d7836081bf1f342f585e51d223a0422d916a813f027c06f84a500ba1a0c07787cb030611f4724857f0ef60d5412e8dec88fb518c343881121a9060e06f809f28c600e4359827501de00b40c186a50f4a518c34383e107d611f49a38669061a0a9424785870d3a06740d78487257236ea34ec4a524dd161e01780311b75123e764913b1bfd121e25291c51d5a380426081af181911f625294630d0e1a0c0298133036e160423e82c30982121c7558ead124e19846ee80730695121e252921f1202435476492b90ba637342828ebe8307027c06f84a500ba518c34380ef0306121c8e28ece890f1a0c3e5857f0ef60d54701825d806206bc90486ba8307129494040df813e00e4359827501de367c03480df0afe0b0c24c87a5126236da06fd4630d06014c01c83e107d636d43308183058611e42c08d99268e0cf4334830d054a037c6ca81cd18a5060e0348499098222446d68db725aa1a946d9409f8d06116401c86b304ea03bc3e685eb07ce17941f581ff0306367c6d5916b071636dc1b6803907c20fac04f84b11b320b0c2bf8db5268e0cf4334830d19f1060ea3180390d6609d412e81831c7e3a6402d82a7030219243a385051d2a22bc6e1418384ba03bc01c86b304ea1a0c0ff84590bca1f342f5916b07c20fac04f84b1058615fc9a38669054e39140c1800284bb00e435982750d06014c22c87cd0bd60f842f287c907d607fc36e825d22d6027c25882c308f215fc9a38669061a0c24152936305c720343e3425d8cbe)))) (q (q (ReplayFast.packedGroup 6 0x24123824507c20f9c22281ff0f961f3404f803900120914123802f049636bc02b805b1b4e019c6cd80ef1b6e198c09a800b0cb64ccc48391391b42368c3e48439152a2a1455385c70b8617342c7878115362a3c4df839f0bea1fc40c1400b9b4e4ccc48391390d1a36846d183e107ce1f243548db3088a10e495091670016440c2c785f9029e1f6c3c083a3073e060e0d69038829f353c2468d6c826b16343f640ef8b4e00b2033c0570012092c01c802f1b5e019c950409f8012092c01c802f1b5e016c6d380570d1a18fc33e8681043a086c6da94471206444c05f8d9904c21a34033800b1b3615b40db91bc80b7002423f87cd0bd61f2c22c86832322149c029c009048e09141f083eb0982014a02bc009049600e40178daf08fe091c12283e107d6126424e91771b4e36b4029c053058500be23f8009048e0914125803907c20fac0c1802f0932128ca1982c31d4e014e2bf858106b603ba017c0090496060c02e847f00ae016c45b88bd119a20bc029802f0062371c6fd85110b023a9c90390ac80b7015ca31868724b5015e00482450496060c72c82471cde017423f8e87006a014c41388251056444c8b2913900b63ad444f80571bbd016e02e87cb0f921aa48cb84830d2e163475c802d0f3e1eac70983631d7606a49324057806a396473780571c2606a44788eb90f4a1eac75b8ebb0cd610ec8e092b080af396473783e107ce1f240d8844508720e8c1b1820b1d6a1a4c991858d005a3ae46a487810b9a3022029c0090496091c23e8e6e805b1f2c3e486ad070e1e7a004c039005a027c0048d9f00a638f425580350f7a39243d88e4b2466240c4849113240a099c05f856d1bda013c1a681bf02ee04cc98c8e0680a700e40048d9f005a096404f83ed07c21a0c0298e3f00ae3904257883305660f0c334405788b207fc34185e50f9a17ac8b58e4b095a1ef42588e4904e248cc27092011209014e01c80091b3e00b404f868300a63904260818709fa36fc0a78e4480a71ef47248661094a0174a318053026a453c723890112121a948b292051c9623c404080851c0e00c40ce8ded069a16048de4009813e00b412c803900120f0c02d822d1b4e015c8bb80ef1b59015e0048039013e015c480805b1b5601a4665422d801200e401682591b42027c02b8901219644fc6cb805b1b5601a431a8db304c21a946db92151b3601cc1e689032226198c24e834b02661ef46cc822d1b69098601c9463090a369a02dc2a5001200e401682591b42027c02b8901219644fc6cb807707860f24347805b06c6240c88982610f7a1f0c3d88db51b7236dc90a8d9b0b4a49446cc80bf1b4e10fca3184b104e219a40778d4d0d4e4a5a152c009007200b412c8da1013e015c48090cb227e365c48884990a4a36cc160863500ca366c2348db70f8636e43ed84b8845b127405f405b845a225416084871b55015e0048039005a027c34786b50cc21ef46da4009813e002402b84a500b646d2133c6630956494a02bc009219624044349205013e1a3c01687bd04ce1ad402d865f0cc2015c74e8ebf095a140c258912b1b99099e01687bd0012432c480809f0d1e175a078c2ab0df9002602d809f005a096400484ad095612941e180f11ca603bc72b40f1a27e18d407880ef1d02146474540ef81de19a2078ceab1d2a14946ee40ef80a60fb41f082a480af197c3308ebf1d5a12bc74e4009813e00b4004805701e224a202bc03501dd002604f800900ae242490280f1006a4cda078c05b005a096404f800901e2240431a913f1d163764292921f1d01015ea15805681e31a3c02d8e53006a198c0778e610d72198c48189092226481492980bf06c215b46f8819d009e0d340bb8133034a3822077c6630f960d3c340877b0ada4ac487f80568013027c016825928c603bc00480f10d4e452c72e40f1801239543c18e610d061f2c1a792568013518c02d890122ca002472e86a725423952004c0f10012395a078c909240a016c040802f0a223702004c909240a240c486868308b2016c34781fd0f9a17ac2f281ff01e219a41458081001200bc0188dc11be20df472d865f0da604d437388fb1caa13848b591f51cca1d7473040f1869a4a546f840ef80b6027c347802d04c218d407780f1069e0d347648dff0cc200c4113c2f10d6d03c602d8635227e378c34184590d1e4a743e685eb0bca07fc1138ecb22d63a6c2c28503010a372c1be8ebd0ba624048b2919502fe385c03980f0844f016c31a913f1bc6518c3be92150d62385c03b80f12266372a078c05b06fa02a475e91370ba604cc4848dff240a4a52077c09f0d76027c02d90dd28c61a94353913f1bb63a8490a8e0f0b0a01cc02d85030102370c01880a904ce37da04fc02d04c2390c01c8daf04b20fb41f083c301e2384c07782271d0e014c334809f1d2e128c75382a58a224c7415942279b5e016c23084a928663a9c3e187b10f7a3aec75c8eb706ea1a643ae929d10ce239c3c287db074103be1e18261007236bc02d82591cb21f343e581ff01de3a1c01a8081104e209488990cb0c6a3ad41138e9708b61a9c32d865d0cfa119c75984e50a323a9a113c8f70f623ae2077c05b1cb2518c334809f05163a5c47b8eb90d4a03ba078c02d076e0f0c1e682611c8600e46d782591cb2089c7438035054a03c4171933708b6) (q (ReplayFast.packedGroup 6 0x1bf451988530dca20a478a907500ba00c403f44eb878a265409f84c18132070a25cc5c515961734557899508c62af425bc53f043910be193842f26f912be22d845906321b340c0448f9dfa1294255904a891b1b349e044878c8a195c22c8331072e1dc43bd9054890b171456585cd155e120c54d864508b6195c231856f157a482c533877b072e3c3424f905c89074b3410b446b87f242c221dc3ff21da458a1d3c327074e0d6a1d1c6530c8a005c0128485074610ec0e6848301d21bf47aa846703da1b944d644678dca28ca21dc46b134d0e8e24286530c8a0e8c4ae843b0dfa278c3728fba8747121400b80250906119c07481ed07463d02242cabd13fe07b44e3443b89060c3c4d3843b141d120e24189d303d626541878a9a890707bc0f68957061e26fa23ec427249911ae50781f112ba53344fb44679466005c0128abd01d202ec7a0443b83e227da1d1c0bb13590aae87283eb07ce0f8400383a308760aac232c1b703c90aae0038e3508b23a4c22f8e050b160aaa21dc35f037e0d621d1c4591d26001c1f083eb0052005c1d1856d0ade38148dd8176874711640038e350f9200a400b845f0746162c2e185b5087605c405e89c315662ab452c833b1cfa467c1db8a72817b116c75284591d260f8400f8017093622ec75880bd014110ee00383e107d646ea1d1c00707c20fac1d191bb14bd0e8e0038e350052005c198833f02ee38121d0c45d08be3b442f6439f885e228a1c3c615284d0d8687b8620869f2b0c3728a38869b0e0405042f5887a10fc81642f18e12224c1cf42e38ca61934322865727821fc457642ab8ade0cfc52f424588b6116412242218aaa0882152c43103cd099e088847a84c3181c98242598da64442123c4ab1e3d08b6329864d0c8a195c9e1822d14cd091682f9057093a41a2116c30b04260ac2113c5430439088622d84592621087622d845d020214a210bc6530c9a191432b93c083ef1f2487241878ade11aa002c1cd035a00120c1c439248d06064858efa829f139c99841358cda0cec21c887b0419029e01d80a681e319948a740bf8d1e089a05ec11f03b5027e02e92a0810b01a44484067806a06c4496405b80b6128c24f8e8480b736b424d8da680af07dc6d5849d1b4d014e3a1844a80734c3c5818b7303d62c6a017d1771b5a129474a402d9d2e3a1c24d8ea680170b1464b40098f961f2405e400787da0f9c1f580390012092c1228247000e126400586af1de6518c01780531b5e12a40168ea680a7126477986af07da0f9c1f584ab094e00b46d6402f89323bcc35783ed07ce0fac6d38e87095a3a14016d125106a168c9a1400b800e002c004824b007236ac74b84ad09563a540298e80800f002c00482470496001c0168e6b00ce3a5a016c009049600b40ff80570d0200bc357807d043a016c031406780ce1aea02dc4b71d4e3ab40788df90d7643fc05f402f805e00b4003800b0012091c1258e811d0a39a474386af0d7624249029339096e3832017c02d001600240ff868300ae014c74a402d800e002c0048247049607fc016868100ae39ac74b805b1d0200bc35d405b83fe0024016868100ae002c02d8e9904963a5c00387cd010a138427386fd0556370a042c663006a483c233405b8012092c00581ff005a1a0402b82450a6200e43e685eb0f96179436e805b0a0e133c74084e5155235c48c8875480b7001c004800b03fe00b4340805704963a5c1238e6b28c61a1c914802f9212481499c80851c1e06740d78df70afe217a016c0070012091c12581ff005a00bc04f86af00ae518c32e821d026a053c35b89031212444c902805b1cd24ce4706414f9d0e384c01a84e500b24c5209ac0570cba01f407881351cde39a473b93d11be504d60a78535026a139490292351d0d053e46888cf105e24240429229030104d629a808509ca06bc6fa40f188b604cc01583e7020e079a04fc02f0dba00b4003800b0012091c1258e6b1d2e019ca23405b806a492a017c02d000e002c004824703fe00bc02d868300ae39ac74e90d500cf242490281b10109016e017802d000e0024123805b0cfa087410d8e711d123afca2389031212444c9028267017e4ce4042856d1bfa168470a405b805e00b4003800b00121f340ff80571d3a3a0486a803522a2240c6e1911322be13840788e9880af1f343e5845b044100be005800904961f343e581ff1d2e3acc22d86af00ad00b6003800b0012091c12587cd0f9607fc3439463005a00bc74b8eb308b6015e33e865a805f00241258245048e002c003868728c600e40ff802d0a621f343e583e107ce1a2c344802f00ae19f432d845b1cd6133c74d8ab10e5e161a02bce7100061aec4849205267203bc70a402f8016002412287cd0bd617940ff8e551cca396c22d867d22d500b60178e691d0e3a043458e910d76242490293391c1a16b4016402f8c5600d427286bc800f002c0048245049600e43e685eb0f9617940ff8daf1b56116c35794630cb6369c32e867d0d02085c10d84511b6236d435d89031202444c488802f1b6614646d6850724961394003846500ae1daca38868b1b721eac6db40578ee21b8464e402f9b4236bc6d88da70bd6179438086890da600bc6d687550a0e1394689877108c900be28d92791b2d002e02b8009049600e40178daf0d1a016c6d38663244e) (ReplayFast.packedGroup 6 0x123c36e86f313c6100c67087d4897314f4197448f88b2142c24780d712b9123e10e86c08763117422c85310762541c285821d002e0094070832f12ba07b42338f6b12ad123620490f487630ec419787330e5e1bcc36e93b3091a52bc24784b78fe21fdc553448f865e1b7437983b1091a1cbc39994af096e17d424787d4896f14c422c845d065e1b7437983b1091a183c28480b50e5e1ccca5793b3126624ec4a08871096e28ec55392e327e6293225bc32f0e021854257c7e10836108438e8a42891f0fe42018a22891b0cbc9d987011432278c30a87f10bea100c38e87d513ce24cc210906a87630cbc399872f0dba4ecc380861f266a186c0f68933128212344d0846712ae1f84226841f076225ca246c5310439120e3d8844888cf07bc4bc432f85160cba1ddc007055d0d1622d84592106424c24e909c80af015ca19432f8ca6193488b872a85eb102c22242cb81fe3efa145d4d1051508b6214822c85174ecc4cd426781d61eac9d44245894a3c42116c7fd2419088622e84590e6e1cb4a8341dd865e48da0ddc7f72801060621a82e882f3183c87240318062077454d403182f2299c21b81810fde10f4a36803108b600a400f8459086a4dbc0f2832f0b9a0f1455781b70f5e06e41dd418182f2299c32986450052007c00b8459004a060421c81bb13a607ac4ca8a0f081e20b4a728acb15722b841108aaf08c6173c981822d0dfa119c1e19050845b05e4533840f05d6193400f82df01a617940ea93cd21c244841ea422781a604a20ddc181087205e45338029003e005c01281bb048a2ae42e68031155e089c1e287bf1f2d089e22c8169037e2b2c23187bf20ad06ee21c817914ce00c422d84590b9a2abc0dd8227037e120a113c03103760f1422d8459077506ee22d8459038206f47c68f93093a3e3a0c0c2270b9a06041228abc830306ec113818114662abc2ff91f91272235c01885c50b7a2b2c569846327cd06064ca830b155e116c22c80990301089e0dd83f902f2299c4e981eb132a283c207882d159617eca72826705960bd414582270b9e4c0c53e84170736110445389350faa1b741164227844e265217ac0170052009400f89d3132a07ac507817914ce103ca728ab9105a2b2c2fd81bb0062194c3228a330dfa119c8fc89391276235c46382f508b6116423190850ae641d425085d88597005c0148025003e2ae401886530c8a116c22c81d301a61bf42338fb31f523e2c7cf849d023a04842678aae84cf005c0148025003e274c4ca81eb141e05e4533840f29ca2ae41fc82df03ee076c519846715ce02d48fc841b127624fc43888ab28fa4b8c220827914920e6c07f82ff059629f2122c4b7132906ee32b86450c9a194c2464179848a283c0f589d302f21dc40dd4179848a283c0f589d302f206ee2e28aca82f3091450781eb13a6265419880310c8a116c01480170cae11642b6877b02f23eac7d081bb0b9a3e5455787c5093a3ed2122c3310062194c3228029003e005c32b8025132a123c565877b0ee2099c0bb824503ea1bf455c84671f6d099e2478acb0ee217ec4ca83f30062194c32686450052007c00b8657004a16f4569855d207215d421e88db11ae4f04411893904ce0d143eb8ab9040e1b7423380d306260ac2247c9950c1a121e872848587ce4dc20ddc395072e06ea241c48f0e823c221ddc48f1f250916014801708220912133c45d08b2183c2a980d50a11091606994dd02ee075210bc31b11f107761e481dd1ffa085a0eec6530c9a191432b8317278100c601881dd090e283a0eec03113a604fc329864508b206ac0ee8acb028e299c207934f03aa17943079459132a034c12282670dfa119c78a856f1e71099e09f803113a60774565814714ce4d3c2f294590c1e103c0ea81ad0356194c32280d30dfa119c12287bd1e15091609f803113a60774565814714ce4d3c20781d508b6047c13341dd827e00c44e981ad03ba1acc22d845908be183493b85c303b2162c55787bd132a102c3da848f048a04447df946c83bb265401889d3027e07745338143028e283c565860d23de2a6c1ce845f08b218342c586530c8a07d4a6e8abd0dfa119c3de87b920cd0776241809d0062077454d83bb090a2abc09f882d221649d45658abd08c612e20eec483013a2abc09f84af141e103c0ee8abd105a2b2c23183c303aa12e655e803113a6194c322845901a61bf423381ad20a112be01881eb13a5120e2418a0f0062121e4e9814314ce2654242ca0f13a607ac54d83152181120e01889d3027e194c3228995090a120c565814714ce103c0ee8abd035a075406984670dfa3ccc3e28f0a83bb183c06a81dc8907121401889d3027e117c22c860d0b1606b42414485806206ac4e944838f721ef478443a7880e0e9a1dcc43525f506ee0dd8a7c85eb089c557403180620ee44ca813f0377063426040318b8a2b2c2e68aaf0b7a2b4c4ca8483153604fc322865714fa00c45338149141e1dec0dd8463157a07d630792da83771dc42e2845b08b2121c83b81bb0f623f642c8908a806329f42e68aaf132a120c54d845b08b20f1427581b90062283c0e681f5091e12e47a48f032096413c25187bf209a415c09082f483eb13ac0dc85cd155e26542418a9b087212bc10b4031878a26540ce86530c8a116c22c81cb24164e0c24281f5157a))) (q (ReplayFast.packedGroup 6 0x116c8d990da843b0094130801f0062119c4ae41f781fe4bfa05ec8d71189016e2e28016803f172c00bc025002e007c018828b096d007e00b821d003e188c0fb805b043a00944bc405b8fe6268200fc0170fde088422f90e4802f0a2401882f30c12087400f801721ca171c050897f00b6189c05e42f3843a00944bc895703d62572144c21d004a1402130c00108b61174080852e843b0984018821d051207c44ec4289843a0094550426188be121a111c60925c108762a4821c80b7116c22c805a844317943144025a99a00944cd417988120c2487a4025804a04561889488807b034c15640358a9214b2012d4cd004a045413084fd006100a63f891f8804b00f41108549006a00f44038289022a005c01280e5081600a400b847d02ee49d201ec03d006b00d40bc403d807a0c544cd403d84c2088401e94cd0ab100f62058221007a150c111403d8512102c08a82210052005c282927502ee0efc01e42e3862e0f248d742898c1a00d487242238002116c012941b277104561118317022a266a12cc6150c262b62111c42721ea445c1e38645002e0f742038223089a19343df87ab04ee17740dc838c822b0c540008115084a0bf41ef82f2822b0e943df83c701320c543268645003e005c13b82750446219489040538d9a1d6201ec427088900d62f287c904c20eec01a87bf08960b8c3dc8288806b0eec1f083e70ca61914265803500a61be201ac4cb069e138425c83bb000e0f841f385e508b6007c00b845d08b2143c08a8507006a1264257403589c2001c22c80351ca6389c1498a390a9628a201ac0070002116c01e80351d3638a434484c0807b199c0038eb51c5a396495f829304b100d600f868d0cce13048748007006a00f46ce94ab1bd5141e003800108b6116474c8ebd1c5e3a247598693007e19bc24e90e889970d3c25c83bb0bca117422c811b0996141c32986450e8e1be2265c50b07760d3c00387c904c2194c322845b08b2152c26586f905c636c474c8e2f1d123acc763866f0f86019c738450b87760d3c29c84b90776046c22e8459069e179436e85078a1e1b041f0801f0a0e4a3c0ec450788b20d3c1dd845b00ae14f4558434f84c20d3c18b826107760d3c00086530c8a1bf422588070ea5112e1f083e70e921d342254505802e009408a80e4869f194c32286fd000e1f2422d845905c60d3c74c8e2f1d123b1c3df87c30f6a3acc7388ebf067649c225cc001262512be02b918304a61112247c007011e0a4c72b43bb8002546a130c00108b6117413086270a4d0d1e1f683ba84c3000422d845d068e098222fc00108ba116c1a3c6230a4d0cbe25084ad1e1d016e02d8e951b5612a474042618052007c2e585b7293643940cd83e11089088697a8001800200c4110860921ca0cbc8f580010062088430483e103b60d1c00383ed065e005c012873b0e7a1cbc157826101c90e8e4028628874317ec2ae814720710aae21681e485130aac1d04221800200c41108607065e153c130872f23d508861448221065e0004018828910160e8c1d8c42727f90e8e19782890ca6191437e8317065e0004018880b0eb61ce43e2900285130a241a3897885130a241a3c00100620cbc2ab821c85130004018895d03d6172c4ab4001865e00041d182890e024ecc1d8848f0c2a26141a289790be6117a144c32f0e3a0ec43f88701091e0a241d886150bea43441a34289874600041978017004a109c14484b901c90d1e31088f312821f84210841f147d0a262828653065e12bc2138029002e009493a91090bca18340bb850727fa4d5c14483468a0f1cf48df4505874613f6a1c8956895f1c7419743a387460872247c3a3043a1c0424783b10c2a0cbc00089850e3a259c21087e1128a24d499784af12f2109c8fc89630973201c9fe44af83e217344ab448f8fe20ec61d1832f276608744d043a3865e4ecc25c8615074617d41d885310c420cbc38088f3128212ba1d1c3a3080e0cbc39f873b24b90e8e1d8832f0e7e1cec1d1848f1e764ecc553861514aa14c42fa85c5151e13ae6709162891f0cbc24793b3097315244d0448f8bea0ec42988701091d0e8e1d8832f0a6200049d98701074607c44e389df0be6123e30a845f88360d843f043a387620cbc39f873b0a624ecc38085f5074626fc4ef861506c21f8420f948713710e8e0f683a313da117c52a43a3800217d41d8832f0e7614c49d98029002e123c1d181710c1a117c55383ff0c2a188447a89350fa61da4155445f865e1cfc39d94ae874717d430c83a30a62116422f860d0b1616d43b491ef26020ffc67087d2891f0ec4197873f0e76191401480170cae1dec0bb848f140a52bc547448f828e12363b88fbc87630cbc9d98221096d0d164bc87f513410886197873f0e7646c2000c32f27660004a4784b680030ec4270832f08b6117422c8345044212e4a83872f00010d16197848f03da0d142a9873b0e7e119c79d8956868b0cbc1a2873d08b20ec424784eb0a1607b410e84670d8212344ab4345865e0ec4275845909c2116c84190a52126199c27e8739213a0d1434690e9006a00fc798825b011d13f61d8832f09d6510209ac293026913ae270832f08b6116439787310e5a00068419093213a0d14331868d225a43a4480800119951306331803f21d1123e2fa832f2766286430a83b10972) (q (ReplayFast.packedGroup 6 0xdd424e84a11d263ac413284c31cce0abc76382931945015612980088063002401887c51d7500c600480311c0a01f442b890300aa3b4c3458007269638d2018c0071c6a199401885eb0bca20f42c0867b102a3b1c270805f1ba2143414b820f10b2221493485191d99017e0188581102a00240df805100be0f9c27f8eb1095a36e403893710141017e1f3805f03c901f60038e3522fa1ef4768405f806201547698009000e38d441a863f0f7a20f47688e05246644bc8be40318062016603f8eba8063017c6dc8031000e38d4749866f007e0154769868b017e44b472689091de648142d2808100b2387202fc0311d2601547698009038201f475d868b00be3ac404282651ccd02160038e3507ce053c6e892ad03cd017e0388009000e38d428c808d04ca3b346e8814b1ccd00c67498009000e38d403f8ebb0956129c6dc8eb100e2070428c8ecd011a374402f86af1c9a099473382c10061017e0388009038202346e880551da61a2c0038e35007e11440fd88350a3638746f3805f010a381409880a51026218c90a82531c99023608f9416810b0024947811f0246094c6e88e671236393203fc7c5001101f6135800880ab1ec4004ce7d010a36e403e807f1d76015400480071c6a199401984a523c2240c42b808c80ab001c71a807f1d76199403e80551cfa02146dc8ed30d1608e41188ea5094a4d548f0819d035206bc4808e1d1c0a45940998243264508e603f8007010a09ca118c07d0d5e08be15b8835270901fe14580011cfa001c71a80851b7200cc3e683eb0bd21ee4768870910aa432c8d08e4d0402403203ec07d00fe3a9477986af07ce0fac41a932c80ff000403e8201010a39f40038e350f9a0fb43e583e107d601fc75d86a30cb619cc33a86712a2e094476888bb1d8e399c157833b0526326a046c3c7042101fe0038e35010a36e473e81b126a901f61b18e7d000e38d40428db900660f9c1f58e4d07160e24234808c80ab39f40038e35010a36e401983e707d601541b1807d00fe39341c4807b011b3a9444a886310ae1c2476887a3078e51fc75d407f8472015203ec3e707d60e2c03c838c80ab39f40428db90f9a1f2c2f4805500fa01e47528e1d035201fc76985af06de1644698823d117612948cd86751d7501fe03e8ea51b72001c71a87cd0f961ab48cd86c926aa3aea02ac0551da601fc004c0091d4901fe726869b00aa3b4c73e80071c6a02146dc80330f961f243d28ed10e122154865822f238e387403985a71bce1e7c16686a51d99015672680551cfa001c71a80851b7200cc1b6808710c6215c3848ed100fe01ec752808d247501fe73e80071c6a02146dc80331c9a01540438869240a38740d4807e811b48c445d40859cfa0fb41f383eb0bd20214733823100d601bc038806d1bce0b847268ea51c3a0e2415f836b011a3b4c2d78591199908c673e83e707d608c41a783450f5e095c1c5434f800e38d419d87b91da10d1611880071cfa0f841f587b906b200043d78ed30f9a0fac2f48257201a293c72642318002001c71a8e7d010a399c3e583e10f920fac75d834f09ee3a9434683c707761e941a2927106b23ac474984a10462011c6878a571c9a50fc3ad879f296e434a1e3c0071c6a0cec3d28ed08777000475d834f09ee3a9434680071c6a39f40428e6707c20fac3d2834524e20d647588e930942011c6878a570eb64e24869434f9d76001c71a8e7d010a0f841f3844707d63b4c3e3921d1d260d3c1dd838d078e49c475283d18d5e20d21e3c1b9000e38d419883391c0a010c2c191bc87774874749868b000e38d473383ed0f960f841dd8e05008606f42c183c706621dec0bb867902663b1c1578e1d05260dbc650839d17790f1e0038e35007e19949a443bb800e488471a434f800e02141374345800e38d43329115000e38d4879915b1ba2381408f928e85e7001c137408d800e1ebc8db4085811a09a475d824f1c9a0bcc04281231cfa001c71a83e707d64a3c702915b10aa432c91f8e1d0372440400980471d26127475284f70b4a0e2c0cd408d84d23aec1278e4d05e639f40038e3507c20fac00d800f011a01c40368ea51c3a12744778e9310c648c442b835922b6381417ec58102ed0bce17e808502460bcc1348eba85e739f40038e350cca1a3c35c89031202215c865915b247e381470e8289808601b40d980a0810b39f40038e3507ce0fac14482691d7619941798ed30d161ae448090cb049e39341c580851122485475280611c3a540c6f342f385e60bf61278e4c85e7001c71a86650d1e1ae4481890110ae432c8ad923f1c0a3874099806d08d206cc1a58ea48463001c71a86650f961f2427b8ea500d24b5476686a504624d141b194b51c390a2e3d78ed285133ac41348ebb0942129c7528e9309ee48743e3421d80021824083821d07ce0f840f288eb001a076210ec0010a76135c30485ed043a036c8ea8261826e439c12cc3db03b10876304850d0a1215ec80040c787a216b4296405b87d20f7c1ab40318522216a012c001018e53f200fc001019a402200bcf6f1db2067c7734001803e00c41308001043a25b2000c025002e0a2c2de898f00b609644c585f113420d14000862121a223cca0e8972843b016c4c58025002e0a2c2de898f13420d148b18933128215f48688972800314c410e80170002) (ReplayFast.packedGroup 6 0xc46598a27144a32dc02f80651b7a370c6e48dc51b9e03c434686df120623ec3bf87ec80cb001c032808f1d2a3aa4879868d225e48a2032c00707c20fac27384e9029e39c471783591d7e0cec64d405f9cb6395c2748dc080b301bc0e0812f00b2015c2f583e107ce17942f4928f225211142938627007101662f581190a4d015e02084cc806f093c02a8037000a002401981c10f6a018c077800700ae39ac7148e9d1d4237dc098923280af029400391e11206240442b9165013e36746d1915b1b3100de0048055000e0f841f5824f006e1ed41ac4037806e002402a803303e6001402b87b50382029400385eb0bca17a402c8e251c4e46140338d9c80b30164041806500be547c6d1405f814a0cec0338db480b32f9402c8e6b24e239a202cc1b11b5649c46d3405787ce0fac028858124fa18fc01b9145003604cc89087ab071900de1f38464800b07cc004805500660704359800707c20f9c2f287c907d617a4002824f005e015c3da86270e9e0d6440687ab086e00dc028820f0b0206dc93e8477071a18fc27f912103b6536201bc007006e12947358e291bee06c49644037800e36746d18d99001706b49644005806e01bc0f9800900aa00cc0e086b30f9a17ac2f287c90f6a001431385cb100a16fc040802d286245bc02f80470cf6028423b850d026a0444250800a800b0f8402a83e7088a001c1f583e100aa00243da83590f5600dc037803303821acc1f385e9000a01740de928f041e08ac0164005806e07cc00480550066047c35981c1005a011c02f80810f9220343d583e707d600143aa9291071a4dc488040058d6600b43da80a50f56001c3e48059216644ac0d1856d0b0201fc35a89031076215c8798e25000a37aa08fc0090f9220343da800707d60f8402a83590e86001c1f683e1055e0f9c2f2811f03b600c464c8c2b03de327a08fc041023e07ea01bc055006e00ca09ac0071cd638a474e81351d3107ce02a81c10bd607cc16b933e845f1574108c5fb2071083e2c091450b9e04cc2d741f38002002402a80330f961f3410082370cb607cc1f683e705ce083c02a81c12a25083e359800704ee1ed41f083e70f92189c08c8445101a1d0c342804703f744040f241f380aa08cc0e0820b00aa00242f583e107ce1f2438e84910a5107a6023847683830fac77985a307ce1abc41a838d045d068e34586891d9500de3598036829f19fc33c8e88826344bc8ad4087808606cc0d740859d5a39b470881a31bf1020e74e833b1cd50196734833b1d1900ce01987bf00110176003805d1c4a38c419e8dea80bb45d419d833f1be500c600380311c46370414b8e5a80670154019803700ca01746fd800707d60f841ab8e591cde0f9c2228439035a2f8c04c8b4a80bb019401b800704de06f41f3804300de028402e822b1d0e3964737843907ce0f8422280071c5a0fb42f585e51d4e04bc0888dc7055a142414884e7194d017672c8e6f08720f9c1f08445000e38b41f5805f065a0d6464c805d052604c2032c0071c5a39bc01b826f00de0ce46fd83e107ce11140de80071c5a0ce46fd804306620f9c050805d0222079a02ece590872001c71683ed07c217946e382ad03b60a4437f8bbf034e384a01bc00704ed00ce00380550012019413983e703ca0f4403c8201000e38b46d780331cde3a5c02e8085006e0674041882710ae1c243da8eb6806f39bc0428daf010e00da042c0071c5a36bc01987c9010a1d3c31387b5101a3adc0d8843706764b1c3844087800e0f841f5814f010e0cb41ac81bf80a20bf2043c0071c5a39bc1f083eb06ae021a0a7c0071c5a39bc1f094030266021e9958dfa806f00046d78e9700ba001c71683e71d0e015c42e8dfb026600dc6e38049005601a605481e6806f001c716812f006e3a9c08d81b115f500de01b91810a05019602a814f00ca093c0038e2d1cde0f9c72181af0026010c0238dfb1d0e4a8c42a90cb037e50442d38eb9010e01a40308e972a06377a0dfce4307ce0fac1b1838b112a11a474b41af80da028408b81e680cb001c71680551cde00241f083eb1c2606bc198835906ae0cb4743824f0cde00fc72180650422215486580870f423ae20d7c14f000e38b402a8e6f07ce06bc19d83391d6e37ec02181bf0142045c0f441bf8086006c2c18176835f053c02a824f1c2639bc1f383eb0712390c1b581a717c1053e1f3814b83720792098d12b1d6504be1f381e6817f09f437094971131029600386650cc238c2051d3ab114d00b6244802c810b00bc7538daf09463a5a040ce591cae128472a407f9b8e37142508dc280fb390c71f84a11c81002e175807d1d56002c6ee407d891e3aa2018c00700fa00c4717407d85260a446e4405f800e0fb41f082ad22560d1a02cc72f21f901563e1800880630a546de400980b200243d880311d4a01546dc84a5000e07cc71a40559da6002402a807d04a6017a03ec2650011017e0188ea51c9a01b400481c10d1a001c71a8e6700be01f474980851d6202346e892cf025d01f603681c1000e38d4332921d1da248cc1a589030266215c03e8e0480bf39340368009038200c4752868d000e38d424e84a11d263ac4023921d098602348808ec71ba2046414b8de7057e028a02aced300623a9400480071c6a0fb41f083e707d617a470e85af0b220154726839311ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61a0e3c4170832111451e40bf88b609b40b88443017e26c40f88a62817f072405f81c68393254c0f88990838f4c843668458817f08040fc81ff072a0edc22f81f1145e254453c8417064211142258a45088209ec45288a7113224d40e381c91cbe38dc71080bf0ede1db4104445f840207e40ff89b51352253c4e78417064217d422289af05da09ec8b4846b114a229c3b7876d113224d40e381c91c6e388405f8209841208a222ec3212939116e3de93210d9a09b40b8845995ba07c44ea41bb8bea06ea225ca2f05da2912223c17d0b290b1616682c5202d11161008203086245e2221c3f307ea286a212c6150fc10fb63d8936e87d7292c1e8ca3505da2a721e3c5f50fe23c12136c42704d90eee40383808727213425f4391872228d2136c3c904da11121c8c6e5157d09b6136840b089a195432786470cb20bf450888092782265c04c81ed13a909b68d891a7088609b21c6c38d03e207b44f9438d941607ac54b434d83fe172c0b8838d05c60d3212bc60704ad0d362e5834d13a90e364048015003a0e042e380a0869b00542e58171101200742e3834d0b9616fc00a802702ee16dc1c687c50f5e0bc400bcf6f002e069c0d68ed6871b05c41e49210871720241c042f184020074013820528aa066a0b8c2f102e2005401385cb0b7e05dc2e385b7071625a41ba8a68871718240ec8411003a193c24b8647002a49f401390d700460e2c4cb8987014225ec07281470a9e0caa1c5c60903b20e261ed937086eb2014946417185e2172c3278647002a0074013865902e20dd41c4838b0b8e155c2df85b70ef649f424b8391028607ac541838d15150e46323801524fa27e45008147071b1dc47d58fa109363ec21c5ca1103d62a721b7c7fb06dd0e264ba81eb12b10dd652881eb13d10bc62e5895313760bc494685cb1362191c00a80270cb205c44d1836f0b7e276c3bd89c90fe60524246436f803a009c0ee436b82fa520a1b1c6550c8e42ec20886f70d9d0d3e1e6834b813209b21a3c201002a00740ff928326410d163fd818086771fcc574432b86560cec7d284a91f310cee24f84a31f350cae76e8edb09363b7a17ec6cd26410bce99086cd14210bc640289d485c30054013820503fe0d641ab877902e50b5e19091ac80e701cc03d847a855f5094599429785ce478c03f40e38032003c071423f864e08fa121c5fb1061088e1118d41048634b43fb82431a5a088c6a08297055e33e495b81f117f10abe5b38297044635041578bf901324ba469d9163127a2364a6893751a8a14c430a9152855f090c696822303e2350214bc2231a82090c6968a7f03e22fe45b380cd018603c4149c10103c50a2e21880ff03c1088e1118b6684fb0bb48b44223844609f40fa94e5027e103c67c85b70b7e34fc1178d3a84fb34dc2e38d3504fa16fc69d427d844640a465291f91272235c37285ff0b962fe430484630b6e34fc5bc855d19f215cc09f934e84d714c431442578a7618a211bc40b0c12095411b81d884a3079ca118066848753345b342418042006c0c3423d8f3a1e6c0054239a822004c8804237a936083c9c64231900610a43f4422b83ce00040f2421d8e461c7c005420f8152012400041fb83ce0f6c0ed41f38daa1a9c00541c1900a014a0dfc53b09ae181c2e385b70b96001410e85ed03ce479c0f1813b085a51420dec55d0c261652006c6070aa218a2000c001001906de0009394835f0004a8041a380024bba0c3c0012a11059e000903e829f00049f8414b800253ba09ac00121dd04c600093bc825f00049e4412380024f6208fc00128cd0426000943a81e300041c840ef800250b2067c0010481029e0008720814b00042ad409f80024e42043c0010db5021600093fa810700049ff40818002475203fc001021101f6000925880cf00049c5406580024e22031c00126b1017e000919c80bb0004388405980021e3202bc001261901560008166807f0004374403b8002446201bc001019d00ce000886a805f000485f402d8002468a015c0012321002e000865a801300040154005801201540198005006e1ed401780a5005a189c359800707ce1f241f5827304de048c3a787ab0ab220341c584e1086e002c02b803f1c4a39dc6f98e69007645f4883818680af1acc003827304de0f9c04381e4807f001c1f583e106b217942f4858b00ba015c6f58ded1c0237d401f836d05e1015e00381ad2592387c7138e3106da33d2005c0071cf238cc1958071251e002c701402f80aa00cc00286b3000e0f9c017804704de015c0f2402f800e01540198005287900b635980070bd60f9c1f5802d00c611a441a838b0d4e14aca818272805b1acc00383e707d601f4017802d008e48743d5838b00b2015c02f819d037a02142508e6b1d4237dc74e8e29102e029a02fc7ab005e1acc01680470bd617943e4805f0142047418c8315101a16fc859850d08ed017e00383eb07c200bc359802d243a0d6400d8089037e021402e84a11cd63a841b68b4880b31acc1794057837206ba01bc00500661acc02a800707c20f9c2f281e703ca09cc13780570372045c0ed92d1006343645b5400580661acc02a8007006e09dc1f3814b006e00140f9800900aa00cc1f381e50002070400387cd07da17ac3e583e10bca1f240778059232250c432e872f0e760abc29480572946) (ReplayFast.packedGroup 6 0x540f941f9802a08720e3c015047906fe00a822a836f005412841a3802a06fa0b8c015046d007e00a801e804b00540124001802a00020b3c015036d037e00a80de829700540d1412f802a059a091c0150295047e00a812e8213005409140f1802a047a077c0150211033e00a80f0817f005407740a7802a033a052c015014d027e00a80a4810f005404f4085802a021a040c015010901fe00a808080fb005403f4067802a01f2032c01500cd017e00a806480bb005402f4059802a017202bc01500b1015600a8056807f005402a403d802a00fa01dc015007500de00a803680670054019402f802a00ba005c0150015002600a8008803b0d2c0ea4015802a080c0b881ff017e00f400e82b529a2186400a845b038e2a8c54e8015069e26ec17e839507860edc5288a6d064212e4a4e8a910b6a2a2a0eec791275102fe1708171003a0ad430c82f303f21162013c421218d00760b8801d002a080410281ff069a0e3420783590f7209ba00ec2b5003a009c54b82f303f202fc3f781dd08b502fe15a8015040607fc05f803d08b10bce15a801506c60dcc0e341f9802a0d1a0b8c17103f20b8615a897484db4764a78835c83f300541368015088a05c4520834f03f20dbc1a682f3071a0b8417e840d06760f44281850082e3005421b83f102e20d0a15ac01504d905ce20794e4802b005418c82b5002a0c543f7833b06e64a340b943738caa193c323865909d24f0215ac373056a005428384fd0caa191c18582ff0df2142c12b853f0c9e19640fc94db29ae0404a68879f0a09112e06a860f072304040fd42b589fa0dcc22580150caa193c3238201040607fc080911729a24dc439583db0dee14341c880d3056914368158f6d215e018434a82cd21e1112e283837309fa005432a864f0c8e080408094d126e210c4395830b0df20e44225902b1eda0b34857450b8a7e0354a044373802a0c5400a84fd0caa193c080911729a22034395854706e5141e18a80148a0b1954327936f0e5649b2281ca1f13e602ec54345019482287c543827b080613fe37291e523f10dce149801d004e14b41b985a51eb113f618c80148147028c22044eb880647e437288b289d31fdc54e445b89d22b8a170c2e106990e8e38c907a860317d427542098642203a0e4c7012831008e42185ec802b265c18b80150602259200ac97509fa116c175830d12ea00544c0860f01ca0724905802281cb153c1d1402392d20d340e4820912de52fc2e28986802b257c4ba83f9002a008c27091f901ca24fc455916909fe25a41a68397039243444b744ff881e4adc12a845889fb1fdc3f98991041a2672274c7f70fe22a8a26ec7590daa1d6a266c275008a09ba11cc1b9047111e631f84788997158489a44c38026003c0cd44c18aa64f12067c3ad019d05ce0b9834c88fb101c23e4247894e091a25cc399233d110e18984428483004c120442f875a10ba25bc22318b90cde3fd93d4858f0fec19b4229859a0b1a0fec1fd045112bea1193c68593107416442cf883a0b3a24cd3ad2819033e21580ce8923185c31641a3881e068a153c2a729d9123e33894a8891b101496b4489905a5442243c3c51d85119e18b8d0a81070814041407d8ff201f2232c23d0fd10ba621487fd05d1117e0f280331f7d116e1f8897488b307244ba444b93ca29040f781711489110e06b93f687e325640f78171132100f6208803c86770cec54e438d87860d321b9c64f003a0404a6d85470b92125c2964343869e07e60fc838d13750bc61cb832106850a362bc8842835f1fc42be4171835e07ac21b8171051a0bc41b982e0851b10dc14642f18b720bc21f5c31302510bc6178843702e205ce3fd85cb02e6533c1f84173802a009c0ff85cb0b7e05cc1f543f185c20054013820503fe16fc3de933c87d71ec43d2835c85e3172c21b8171035e193c32c82f10f3e0eb421b817105c207ac1b9d1d70202254a178c43702e20f0c013801d086e05c4178819b05c20d2e1ed81e485e308041d682f1071d08363ff936a835f083421b8959142207e4402800d13f620144d186550c9e191c00a801d004e19641b785c70b7e28544fc81af0b6e05cc50087f308c63e8c0cf8fdd02023d62179c015004e07fc00687c30b7e1ed4a7d428d878605c2106c28d041a08244f789590f5e0bcc04c921085e70bcc50083c50f4e1eb41b989e8868f0f3417e42f38efa105c1fc843703fe13740b889e914160e5c19087f705e611044528941110e0e1c1bc8a1502fa48da106c5c504190bce17583cd05e5083610489ef07f228042fd820d142a1fcc1a387690fa624cc4a0857d06950dce1cb8771079a41ba1a3c3cd041a2854500820913de0d1c4f483970ee241b43c0834b8b7a281a1a3c1ff23b24dc44ac420d841a4dba146c7f70b96282a106c7f914210826100820526d9071e0e383cd06964c843668996838f09b405f81c7068e0f0c0b88038838f02fc13681c702e207e61c689a303de273a0e3c0bf07864c8436681f90caa191c17086f907e20f6c1988201002a009c0ff83eb0f661ea41ae914702e6071c2b68209206640c42208e4f1ff6405481a866d114a1d743b9891f103a083453f828d06e50fae17083db040240dc10487af228d082653f839b13a907e617083db04da0804101917907d502fe00a801d004602fc1e193210f72)) (q (ReplayFast.packedGroup 6 0x2622280c56300fd117e1798fbe888f111c0f889f4888f17d42238a1708a6115c309859511ca223c3fe944927be27c43be823707a60b5c23e89ea888f10dc2808504852302f40e68a0d15920a4429a4341807649da187c5ff15750a460e6882d14ca0a441548a990fe612e453d842d1326079c179c0fb08bd0a460e68abb132617fc0e6882d14ca0ffc30b845108ae114c22a94dd14621b941798a9908361fcc1ce91f9126624e449d893f11ba143c44088c7115616541eb84f30882067c148834085e71834228845708a6115488491ef084e02d406184f30076230407d88dd088e0782154c40b084e06da05ec1cd0552143450682f3132607342818abb0bf602f42f2856d14ca2de41a186e50fde1fcc518830f153115b62b690ad08a2115c207950b091246ac2b788d30ae604fc1af81d507c60fa40619423026115be30b845708a623742878595034a15ba05ec5fb039a114422b845505be28c43728b7914ca103c9a781db027e02d42b980bd09e5140e0e689932216539454c840f0fe60e8453242f385520bcc2c6856d0aea185c22884570bf6140a2bac1cd08a2114c73f8da5097a173a179c2a90bf6185c228845708a606940d582f30b291436154856d0b1a073422884530a1a15ec73f85cf097a15d46d2457b8ada16340e685cf05521434229856f0aeb17c4228845708a606940d582f3037915be25884c71b511506038854122d915a64ad89f1020247b2286c5f10c2e114422b85038a1e0bf4469850289db201c23e42a9839a13b41548ae503e21432154c569039a0aa428ac1f10a2915a62ad8561a9a2256a2adc47d054113b60e684ed0a6b2b94135c1cd04d513b60f884ed0a1b267c285d4cd1549140e0cf857289db07c43fe85148907102c213846686770c6c48742a9a6d62b7a135d4d1132507360e684ed067609ac28584830a6a285c30482a923de02d409f850d08a2115c22a85028463053450941cd8ac213b42ad850b271a120c229949b02fa17f42e3845108ae113c11884650efa166446f88d50ae6147419d826b090615b42e3845108a618a48388607039a232c7a7455b8ab6142a276c50b0906158427681c50bfa152c28244ed8676095c28584ed02e227f2276c5690ac2185c27688c111ba142c22b8453088e526a276c33b04d6142c228845509da13bc36e86e5016a0aa450989e108120c4495593fc8ad30cec24185ef0bf2095c77b89828ac316dc283850a86772024285426b8a16202419d85ef04d50cee28588090a6218a419d850b0a6a156ea66899e8a6b142c214814d26e2266219dc33b0c12140428585b70a6a185c28345358a16120c228845708aa177c46b85730a6a152e0be949a8a6b120c2db85051412172c0a289cc8a170cec28585cb1379142e19d85b71526142c4fa81c5090617f40a2845108ae15cc469850f154a1456a6889768a1f115c22a86171139142e241845108ae142c28788df11aa14462fd85728a1f16dc19d8a930a1e2a9430b845708a616540be817f0555143e28584830b6e0cec549845108ae114c21a923702fa17ec2b988d311ba16643be913d153d142e3048483067604fc0a3934f14a5120e19d850b0b7e120a286c257158908de22b8453046d120e2e589cb0b6e171c555850d159e120c5018803089e0cdc9c6949b08fa119412b89370a3a130c52e817508ee050c19544838a1a102c2df8acf0462200c21484828a1b0cec285850d0a1e14442df8a028a232024170450f8a8e16fc4c4450d8a1a07142db85bf158e185ca4d817d0c060bf2286c33b0a1716fc54642ab855629ba283d4cd1319141630b82fc8a0717e427780bd0ae514060e284fd92b653344fa42fd88ae114c17e44e9a9d617b2232cfbf0a4a53e222fc0f7007607d222dd4d1133111663f7825686c715a44a2433b86760d8c22c88050b9627140f5923d13f911661b18445900a504a1f8c1d707c310d404043638b960cec56083630723095c3f781a286e70f6c12a434388a2115c8b1877122e50cee1b9833b0686285c3048aeb100a18a42ab899e86870cec1a183738ff64dac1b94237846e40121b9c3730b960d8a1b9c7fb06df18243e485b727aa172c133843505c21454257433b8b6e0cea1b1c36f14250cee2df833b159a0d8c40281eb14060dcc4c4433b8b960cec304839107c247ac946899887c3182427085c708a2114c3f7880515aa26641d090290526534c5358a370c824d3c24486e50cee41d21c8d18d13ad0cee2fc845708a60e444e689a50c2e071419d823711be16541e8c17d05250e460f58a131412256c3f98391128215f4a6989f0872307ac50483a113d617e4228845711a624cc2b8857323f252f43b4813f13c21b7441c438d88ee11d4007854086e7155c170436f83d6275a1b1c5cb13950d3e1d690c4869b054c077434b8c120e421a3c45708aa185c319857c8687172c0f589dc867707ac4aa4199864e066217ec23711be1652179c8df11aa15ca170c6090c5106160c284ee856b115c22987810b39026e04d812684c318c42ef4251864e0eb4a2b8057255d08f619383a927ea428c004423788aa115c418422b8a76479a03bc0771c55087607881e4807f063497f81c301ee03ec01f420f89ae183c03f820507ce0f840f2800103b1081613085ec840714ec4204015802a1192100c01508bd07fe00a820e83e7) (q (ReplayFast.packedGroup 6 0x264a1a1d4cd079d0b7e28681e68557007430181c508ae114c22a88e084c31fbca5241ff884e07fc9c6420f8a7211b2100c495036b032c06d800882db10d4100416783ea03543078514815b157c30681e303ce07ec02a83e7015902f6083820e803b02f40da826105be108c0b3801d0b7a255200ec16d003a0aac4d582f188223ee2155c16d03ea00744e285f50fe21854228845708a6115401486e522aa24cc49d85310a66227446389c109e6122c05a8e7f0202131c093401d831e4bec97e801d07c60f6c07d81d929c2007a0b6c7f10c2a05b40288343088e0aac17889b3046214340f181e7032e01541f2801f25750d0e306815b062105b609f8343088e18340ad816d062314340f1831103f50d0e2288453068639fc2d28292888f272c0af82f182a6143497e41678846111c3f88615299a109c9c682a903ca26240c982ab12d6059c0b5807e82cf109ca1182a913120aac4b5809f13064e342fa845108a649d417880a90a66059c4cc897d009a0104245807520f1111e3f884230fb2111c15581f114a625dc207823129ca2a2423381db03aa178c0b5845a88cf17d405a80d30ada2882223c44703e22a32223c5b508471fc43ec8423156e119c53082ab158e111c4e681f10a0e2a4a223c5f524d6446c22392e888cf1f643f88423156e141c2fa8a9303e227344c692b72706111e05a856d1459108e21189cd131a442c0f88a928847482c53082ab0b8a2b1a16fc1cd036a098405e8ad1039a0b7c2de89d085bf073416f8a99299a264a16fc1cd0fe6108c4c983d9148e111c518841129ba034c16f8ac903aa178c1558a6502b2508422dc50d0a06079c02a83e50165111e1fc87f3083607341768441114e24d48fc844b1575108e0e6839b260629ea1dec4230816119a1d3d3530b6600121a1c45708aa17ec31c845108ae14420ffc1ff03c90c460618054861f508403f40b181620d02130c0bd04c20c3c3c8936f0ff2116a187d3b315a9098605e8ad704c2267a17ec807062252ba130c50b039a2b942de81f113b9089e1898226846f47e417690de8463159c0c9815923b906d627e895b017a28240e68a0d03e2536c4d240bd88a606d418789f5046202f450b92371f7e05f411b87fd1d46149407540bd846206d413080bc846306d418789f5039a28343f88231142d08de0da8237039a283430982fc861f0c3c0da8560861f06d40e68a0d017a285c3fa826184c227c40c68568846f06d40e685f5141906d605e8505036a08dc1e789770fee2664868897104c24ecc4cf42f188a21154310915511ea2584461841125b213ba130c61708ae114c3c094610af908de11b8261039a114422a9275016a0bc455d830f09e61b9451880d9019214d2187c1cd24d62b242288457118223144a088d70ae21da43b8822d14ca2b941de83a70fde15f453d42f1846e49d405a826108a21154309898305e213bc461822d11ea111c31042f18a6617344be4237846e07344c9816302c204fc130898908a2115c229857311a623742c9877d05e20d0c4b542f18fde1fdc3f8936f154908de0b08163039a264c4c4896b055608b422341b5817a06d485b92e907ba0f6c06680c3046d09860e685f5061d08de0ab850d019e07820dac0bd0a0a06d42f785d10baa17d486d8260836b152c0a9815f027e114422b82370ae6234c46d88dd104605840a9815f027e07342b78a650a1e140c155877114f606d43f782f126ae2a622b7c15302be114c0de817d0a0714340f14237839a2b24286850f1f7e29d42818acf0f0208da2a5c1cd08ae114c2a58ac9156a184c2b7927503aa0074546841102fa1fdc5158595221e47e22a5c1cd0a962aec2c080cd018615d429a8a988b0307342288457256e075453284110ee228c42bdc57122e247ea2bac1cd08a2115405a80cd0186034c0678a3105161b9452384f327264b8a2a5c54b0c26115c229856f256e0754208857511be16540be801c8aeb114422b88d5126a15c43b88a5b14a628743fb91f88adf033406180cf052515b622884550dca13cc463893b23f200a43fb8aa48a9749d406680c30a6b033ca4d4261839a2b241308a648a0b02f4307850501aa07d428ac1d702a607ec286c0fb0a19143e97f82910a1b03dc0044505817a17141e78989241625ac15587ef0fee111c150897687a7109c04043cf839a264a155c5fb06850986228845708aa17ec3b88260817b073405e89d1134a17d40e689d10c26163422b84530a0a1df42c9850d13ba0aac3f787f70ab626f2155c45508ae237c418843507ae0f3c1e988e5111e24d43be923702fa508c28789cb105a0aa44d989bd11d20aaa287c7d30ed205f43be834313661e4c4db93ad09860de41ca81868a1b07344e885050efa143a282c1cd13a2143428289dd0a1f1fc411b4505839a274422984570a1a164c46f861308a211544188e9f0a0a3a3a286c50d13ba10d489e89d68a1b1e04155c9b729a62552148c0fb25f108de309845708a6164c11b881f07a64b7205ec291017a05fc2a581f102fa0aaa280c5012269140e3f88ace888f1fc44cf40bd852202f42818447084e14343f8840b08ce2baa286c7ef0ab5140e05e85030521141625884648a0707c43f88515154902f605e8291088e114c22b86130b2a237c49a81f10a062a344bb94dd144247e454494e505e6475a281c2a9299a) (ReplayFast.packedGroup 6 0x4f2c87540e381c6505a2ccc7f117bd16562f59419000916463d585ae8b1f0c840a194a68b0f1fc46ac43838d9a0f341c145858fe234222c1c7f716e916063fb87f11ad9025e2f0939a805700ac04b457796ba14cc5af457589ae14f4293456fa6822c5c57f814316a115b620881d88ad3402c2d741c784260c3485e4015886a1bac37881c7002a1cbc9d44199875a06622b3c39716c115865b791631695156e37a86ed00150d7e1af87a706ad153e3d087ad06b514e60039284848b3ca4123824520e1144620d8421207913fe27f8bfb072e2fba27fc39b073a33ea059c5e3016513be06484ee87e30284880806b03c501f621881e703ca064c03e430f8a66454a150c4ff07e2109c18787ef27fa144415084678fe22e82187c467271a0aa498182fd061e14e45c9454b96be11745a7453996ae11745b34467a71a0aa42fa842721f22bfc1878af508ce14e229ac7f11851119e1ca84668a230c3c9c643f18b7a0fc43f7851103e21fd40c08b068a231fbc288818116ed14463ec850487e316f427f90bb0a6a07c457e85f30a964c0c57b841103ce078c28883e50326065c57f83f100120364a1081d515ea1dc409f8321072e42222a5c30f15ea16d457f90bb15fa17cc9818af7072e14e69818af7064210443b89089027e07640ea85e10192036403f8055027a0f8c0f2453595f214d49818b5b03ce078c28883e516de0fc402a942108ba2d2a29ad30316b62be4208810d061e01945a5851596de11761cc845c8a234c9c056450f8c2a0c02285c231284202fc03f819700aa141e01683f0861f08c418745058fee1fc45bb44ffa92a16f4987417783de2c7200dc01b001e05da27ec70129bd13ce00d849689df03640044433a22e335a1d4c761027615aa17bc3a904260c9c9cf805b2146505414081590011017617b871b08661b343fc93a10fce1e2402e44d58d9a0f34a4c4489884e11b6403920c868f07e41a3446b8c8622e21c2c4110709119e18482f488b703242f080ef019e04f2182c3051ea50f2e26a845a87070c34a5041d783ae183c05e81e3070607ea128c40d064e063421692ff27da048c12841fd8796109c86887fd12420214a62808081c3038417d401d803a07f222dc01d0c79114e14080f086ff1da4922433f8af244d217dd3632166449a173c7750eee021a163c8cb102a4002024c40f009109fe49a94bd04fe1f4214bc411036d09fe2ea82c68217107416b405985f609fc20884310e2e4ec43cc805905ce0a5c0858105067e0dfa1f8c4df285d0d1e3d093a8867f17940a542bd884252c20d1d423013d03963f887f71acd02a621487fd2499028e5cc80a3061a02a2051c0a901ca530c5b881a3172e20142e58b2f080602a41758b0103d62c64170854f0e7e2e1c15e80eb16a62e6c1ce87f30836028a0d1cb71165e02a417581f10fee07bc5808b1903462d4c88b8b4121a22d8ca5f85c5171d068e20180a905d6116c13d834682c71ff42ad40e597320c5c054c0e50b9602a2072c0a901ca08345cc40498c1209540ec804900d103960b18b7117361fcc0548b0103d62c6430481a316a60e740728b2f0822447c0ec804900d22d8c190949d0b7e2e3a072c16316e21fcc0f58b1901522e6430485c701ca2df45c385bf23f217fc5c789390ee2051c23185768347058c5b887f301522c040f58b190c12103c9a7825502d601a45b1839b034642ec5cc8b87105a2e3c05485c7100a2df424484630786415a0d1c1a3057b103c12a8609269e05ac03493b50932078a034c42d00d208720b1c91901532e5c0b1845316e207c458090d116c6445c5a081ef16321fdc1fc80a9165e09ec176845b16a652fc1cb8b8f22d24ba41f888a7016a2e1c43786e525c502a68688b63246e05f47df843522362e3c0548b5322c624cc4438b9911d21df489e40a9a8424adc05480ce82c70d1c5cb8b9b0842114c5b887f503de07c458c8b010bea0fe415e8b2f04f60bb422d8b5321a22d8ca5f8321072e2e3c8b4846b25d2058c45380b510de37bc19f829888b74adc90580b509fe2e1a15ec3f903e22c040f78b190fea108430a911b171e115c5a991630ee224cc49f89410fc243445b194bf06420e5c15e88a1079a39ec3da8e7488af508486d92b702c2178406480cf03ca0f8c09e80ee88a72e645cb84531632115640394ae88a72e6440381ed1e762c02228c0130ad502163f487890109111e1e293e4884706d41a043cf8c0e153c9b943838196033a1a3d11716810ad603b875085571b2c71541cd803e0e0a00ec01d039a07b40f782b512ee255487c898d0c260d1c3fe923726de05f41554347803a07140e685f7056a07bc4bb81ed12aa43e44c683cf133e0d1c8688970856b00740e681ed03de115c22a94d1299a26f455286152616237c149810125fe536c0be8a93056a29ba155c77d05550f3e0e684230fe20f3a211d23702fa1fbc9b7877d039a060430e93b305562b521e7c01d039a07b40f78aa513ba267c9628aea86871e543c5800a84d7040429f926c839b00740e68343153209ac0f589d084d7007430181cd088e2aec21183cf003a0d0c54c826b15ca106c0e2845708aa226c4a587e10e022b7c83d81011325111e0e6801d04d62b940e286011326108ca6994db14f60d1c5684423839a0d0c54c826b0fe62b921e7c1cd04d62b9430b8ad129b6)))) (q (q (ReplayFast.packedGroup 6 0x438c6af459b886653340f68c6a8867002c1dd93010c3610cc0808549044e32c48aa85331a9e0c64a7b443380160eec30d8433260217cc080854929a6445c9b88293044e14441ed817d0b360764099900f28a214b438087e1128a251c4a58935103e23642d786210f0212e429990e30c5620b48fc8ca88c57006c2e18cfc8b37401c23d870108fe1f844a28947126a207c2d787810b3518760f19351024910ce9808d6708661084a6981010a924dc414983db044e32ac8fc893312821f8438090070a5a076409994508c37002c1dd930103da31b40f68c670be6534c1498c5502fa15f43c089471296207c46c931f0c42319429985c30b91022e07e808a875f0c6c1d745fd83da2c520c0c7ef030205ea2f8c3f507e62c8a005d1170015014e18380528baf15542eb408b811604aa2f7c7f7181117ae1e482f48bd31fdc2e945e78fe21fdc6584233846609ca2efd1f91649176e215919280a71c7402945d38fe231b22a5c93500510726094812b008203a2005c00b05d2152c0e4800b182e07b46408b8d08aa362a2a5c1c90016174c57e930303da2c541548b850fe2152c2768b8a8ba7533400541c98ba6072467881c90ba62d1400581c90ba62f740f68c4526060aa424587f119a233a422e8cc68baf027409641c98016174c2eb81c9299a2e820e4c7f108424e3420594cd05424ed42f182a10c2a0b045998933128245543f0853103922e022ebc00b0ba6175c2ecd4cd1609175e0f694cd1639115618d84548bab1fc458f45d3a916002a269c7ef07010b1613d84d2858347e459942bf857e0b147ae82c11eb5163e044812a8ab347e45e44311963e02ec59a42bfa086409415f8f668017002c18885590a621fdc0f881ef15fa2f545d794d30202122c1498bf5015a2f9c0c98197181e52fc00f82eb02510bde20882f6839b004c0e6434d82be0d32188c4e10621145691585148a730ff42c7435386a614e22a0c40d2281135618684d489971f2c265417b8b0205ea25ac4b50a8102a620380a88ba31a4493343118ab2002c29885330c3e07bc0f883110b762eb45e98afb2606122c080829317e62f940c98197072e0fac11b8bc0862330345da83111609169e20c841b19cd15662d38bff16da04049bc8d571a4a031c2c381ed18c6122c05685588b4f002c2dd85331a9a2ff45b580c70202353c9bc87f11a46172424580ad19fa11746a3431182020a4c2d381fb0326033418845c997fa07b463045b98fe2353a2d9c7f11ac116be8fc8ca08b33064c0cb801e89e30c6409440c7886a040438c8549018e44f21c9c27b0725093e0a28d008017093c0f8930309e2002c5ea8af3179e17cca68810126e20a4c2458599015a0f6c0c98197179a2f5c00f839706425302005c4f1049e07c40f785af05421fdc005810c8b5f4c0ca68810126e20a4c24580ad07b60f940c98197003e4aec0ea80550086049409382eb0a9214d460d8bed297e12da278d303049e07c40f7930f175e2e9408094d105262edc0c981970fea2ed42a4805b07d62e8c11b827b05da0e542758207063221ca13ec05503c9094e1fa827c846f0fe411b424f8016093c15085050219093e278800b260604049b8829307b610540c981970b5e093c24580ad003e17d40ed82530c2a188447989410fc21c042d2941a84a7094c697424f801613c42d78293032e064c08081ed049e318c63586150a920fac8aa8c2e8b5f0a4c0cb819326e20f941ed81010b5e007c2c090fb03aa152402a8043024d16be0f687f1049d13c657c800b1812185408087f109e2122c0568be306023002278cbff17a24c0c5f8800b18121fc414981970326040430a841d0be62eac603854907d62efc8fc80bb0dca24cc49d8941118e1f84278870109a214aa1f5c03707d5002e981818129a2002a056c60d015a03340fd455999fe11746a8448b8462122c06680c30a1a01540f1452f8ee20e6419081470bb5122e11882490a060154232c50d01650e4e20081c506420e4a129cd6108ba3422127d4d118d90926207816b03a9043608681f116da2ddca8a8b26821b2c1c578951515f902ce0f383e5016607ea050c7b72909016e15b91210e2a14b2005c5bb0916002c232810d00b601d412780a104a60924021852e80b7002c02d452f8f6a0d7228ad1cf03e5093e36683c3049d122e2dd800b08ca016c97287ef0a5e14c428b800505424c3ca5d85f509161452297c00b08ca016c086852f04161f0c2d7452f8016016c15087c30f7e1d54a8e85ae80b718642ac8b810542016a232c465054218647df81e7101a0f6c2dc873b0a5e506c26f85b28b73078c0cb81e70c323efc4068465001614b43e1871510c216ba245d50f0c2a188447a89350ac207c495a8af288cb125424582b7001611943e18619101a16be366824e88cb122c232424f84de09d402280a080b7190499482af2081002e2dc82a1063a1d2c3a7873d0e8a1724a14807504b6093c035805b216a149c2d7800b0bce137c3b185910086015202dc3c32852122c24980a100861d8c02d869f0015172617587ef0b6a14562e48b5b1696145457c45c983e22bcc57b8af5297e2bfa2dcc1e705420c741ed873d0e9e14ac26f90070b674ee498745a184264d34a05826f00de061c06485a08b5f1e5435845ad8d8e002a10ac215281d169e245847a8b4718fc92f45a18426) (ReplayFast.packedGroup 6 0xd2e60a8b0507d60d2c8148bb50c0240a45da81c529a20a4c080854729a616dc614817d0b7e2fe41d78c211836185c3c0857d0aba25144a38831103e13448c3859c86972c141f583d9182a301c5e48bdd0dca53441d78559127621c497180b506964eda1a2c33706890fae58183eb077630921f5cb031826301461284f10bb610fc21c94d1184e534c5fb83130bfe0fac4a28935297a500436e876926d2163a2edcc2509e2304c2ff8c0529a62fdca688c270fe6176c5f583eb128a24d4a5e837f28010fae2be8c1f0a920a4c0808193032e0faa2edc7f3082e0fe41cb84410876229460c89410afa16d460f44f1982630945e384f107b22f6a278c6e5180a0fe42ff94d1184e1fcc3ea893b10e24b8c05a8549020213c22c7cbeb06420c4c2a482930202163c0be83eb2906064c60f45d783260faa2c7c0fd0b1d17565d4878117610ec640583b08b5b1b14378875a8b131c342d6875a8aab53d43f5875a8a9f007c0ed4523872e2ea2281c0b509cf151c241c101025111965d58c0102922f8a1ebd02d205e139c7a243bda0ae3d2c273906487032bbc05d8af084130ffc10443458ff603ac1a2860907010ebe61487f3180d0e0621a87c91f7e148c257433b8fee355a0a7c435246e508ca024131881e1f2421a8033246e508c7df93ad0986053c098810905b603ac2a793a884c30cec02c826103e22db2130c26102c6019219dd4d100c90c6e91b82911f7e064400f82490a190bf62fa94bc84c3019402c94d10bf9077e0ef8c4d028e31e20efc143028a3442032c05903be01946c541df8c2a016400587f103e207b40ef8d5318c62db4a698d250afa12e40bf8781128e33fc40f882d21c635420efc05900ca53345c540c18afa05fc316406584c203043f7806500b21fdc6ac81df171909863f880c083bf0c6ca5740c183e201640608d5903be13b468a41df801601646c283a11b0201940058807084e0bf41de833b0bb50306032805900161854060882d03be13b45b68d5129a6516c6924217928e207c87141df8146085c6a940c180b2002c06081df19fe11545a741df8972077c692845516bd077e1de8b6d074200ec6a840c1814611546a9406583e2016406081ed00c90306060805903da17f46318c81075e13b462b84b918990306005805903da31ea032c7f11901016602c87f700b2019406081598c3205eca68858281830164130806500b207b43f783811639022e205858880cb01643f7936b00b217542418505222e002c02c85d70baa120c03280e529a61fc498086190a920a4c9b8861b02b24eb41f182e7016a03042998d4f011601cc0ef408b8a92052c18c808a81834dc41f18293020233742f38d2f105a16cc2ae80c103bf0f0c23240c18a921b9420185f3018201ec1eb852909a2077a0acc82d081e09240ea81590a0614349a881270aaa173a30dc1010a920a4c803852d275a4d3c03d810888cb103ca3c8241030e007c23240658baa120c02c80650a0917ae0bf878121c5019603285d70baa120c02c800b0bce03942c287f10dca17ac5bc8d608bd7187c2f387f11a5e0c841fd83890c1a34bc8d481db003e02d407d80c1222e3372060c6e50be6107413d80c105d602248e8406580b2175424194d30a0900ee1488f4301ee01941a0803b07ba033400f80f1208d176e20584270c1a4eec9da849903c1175602c85d503da174a2eac05903da53342ea44dd89ba123c37e45d780b21fbc1d881ed001618642e9850529ba173c18980d30bad10ce3b894b2821b103421683ad064e4314a3c835927da4fac1a98057021901660f8805885ef1f2417b40338822034c019430988220c22085c17f021501662ed80590866534402c45db80b2058c02c81ed299a053458e459b8ffa0e02229c3a116dd00ce91b8fbf098600cc0ea4433886a501c5ba4309886a06da02cc1f100b10a1614285da85830564286830b0c39066e0698411284242e40ea82910bca0564016939e821b114c9c740598866066c5bb82c100b2002c219819b01464c041848b4b081e20b45b78349021a24cc298894111ba445c2be8b3b16b6108421687e103ce079438093b502fa141e8d9847f03790c26219819b0016028c02c810d074214cc5b785c316d50166005843303364c041608b750016028c2cd8b4b00b22cec21085070fbe251c416881f16de0c2487145078efa1e045ad83ad064e10b49579415032a0644078807f0a0d166e25c83a116b62dbc14bc42d052d0c260be817f03ca10b45ad42c188664c3c0cdc43303360b045ac84ed17410b0600582c10146102c21383a1036e2e5216ec427061217aa160c1ed163d066e219859b0016028c213862b0c660abc30d882d0c620b0459991170026003c124893b080607945a2819b016a21c413d82dd0c6b0bac14e463389da002c0518635084e102c40388450c6518d62be84b9128a4eac591463396920e840db8b608bbf23cc47a8941126a15f42ef462b8016028c17e862b105a5084318c4270c2a2e4c2ae938d03ca041c0be80f1044615f4316c781228518ae00580a305fa186e213840b16ae0e840db8b928b3710cc30d859b0c2a07b458491550a662c4c58e84ed161a170c1d08b168c3704540f68b1c8b37002c05144338866166ca668d6c8b37166c219800b0c2a5334a6982231aca15f43c084b902fe251c683881f105a)) (q (ReplayFast.packedGroup 6 0x4c7a14cc17d03771e042be82ef263d04360f7810d03762cdc58587f7241616f422b8b3d01462c848fc90d112662ce44a08b450afa4ecc5a341bb83de043414c82a1014606ec5868385066a0f845ac4335a1762d3c309911b16a21fdc8688b49035e252c46c830f0b9a2d320ddc1ef08ae06ec58f80859f7e10d41e280850102048c9ee84470eea0d1a0ddc1ef04a22c3c1e282a1014606bc4a2893503761da49ee8334853310640f7810d086e0a645918b0d0fee0bb413d835316b243447df80ed03ae2d3c11b91f909d60e54499820710ea477c380937b2752187418e91b686a71fdc30a81d7169e1b948fc8933127624f44a0887111b24b8c05a90d125d22d245a881af061e028c2dd8b4c8533043421b83c505320d4c90585f509b2079c10085090b060c749948641055e4bc226cd2b7016a482c1f1843509b2404a284d2b7016a482c2fa93b30a0e136659a950f171a1da4a27435383de2c7c9bf8921086a10dca038081063a025214cc10d078a10dc30c87d90c2a1fd426c85bd01460d4c0b092b7016a434414c85df0a12143618e9329101a190415790488a13436c86892b70bea0f1428382b785ce1884a3b83c50a62401c8d9920323720aac15b90c28a0f404ca29808285330fe4a738b2b16be09ec0d7894510de24d414c93970375136690583538b7a028c1e281ef21a22c3c0d78781128a251c49a881f03761da40a8808301020f6c243835b162e05542ce433581061f0217ecc390afa30b2042c435010a111c0b283e084832e542be8b608403482ca3292b683e703b483d414b8a7a01fc100907b23ce1bbc0f9410d886e17d43fb850d085a07c4987833526062c1420783ad064e028c9eb8613160e0434298862111ea24d40dd876928f2090403f81e6821b4c0c05183ad03e22bcc21b930f0fee052c49a810d0ab606ea0a5c613083220b457f842d128a237c3f083870e021df495781e7284605f408385070295043698180a303e210dc987882d15fe157419383ad081e2bcc21683f90fee17d443788d5126a0bf40dd8769021a43141ac8af1027e0d4c103827b0dca15cc14c8afd08c202d430784d90a11156e3b4810d2569143628681f11609143628681f115ed14369d98335086e07c49878af3160e156c3fb85a10ed206ec4998941035e028c0058231211a14322d0c395105a2bfc12094530a1a028c2be8781128e207c2cec59d263d1436005850d013d156e21b930f07f21fdc2ad82a1014615f4318894505d624d40dd83c30ed21b342d0455b886e4c3c0f883f90fee2bc495a82370c622bf4051809f211a08c4286c197017d080630784d700fe4d6c1008528866b07c457a41398f9210d4075936f1f7e04e491b429f8c060fec05d829f23f224cc49e889910420cd2199c55301aa04a2029c54900a50a7e37280bb053e47e214dd44d053500fe18a803e85a75354265855a807f0c6401f8d68827b135c30591492396457201fc03f0632347201fc30b222e0b4c18c813d05d600fc1cb94d31a8100fe2258cc107e633b4648841922d209ec0e281eb0876229444c8c251b1a0c8401f8d4085a70c6468e831902f61fbc175830b05fe48dc075936f27aa05f4380877d199e33046768d4104f623a4445887705a5087617980ac831f10b410e413d862a0c6468e82ff29a20c640bd880d031e0bac185813d28de3b142d3839d195a355466c8d6b0a1a0fec8fc827b08420cca2d3d46f02f6195c65c8d5507f2338c2d3862b04f609fe13f88a68caf51bc0bd83ff0bfe1f5449f88ab0c5635a2286ccad0a1a355230ec0eb0f524ea209cc2db02711786399874501d5143666c827b09d504f618583190c81047e9a88292814b040c05282e481f70c4c30e40cf819e17840f281e307c603ec286811f0279024604880ce8bd7185c2f546558a9201ca329c54927d1193e18c94408c9b0c647e14647820207822a6c54d29ed150e04e85428c8b0af44a2463d90da252231cc1010a7e49b428a91e68c6f11cc284462b888245a420d8cee8c3b18cc048862a8bb70c641dac0991f85070e07b809907d6070a01fc099076a00fa0c7c18f1b0d07de05a809a831f35a42ed87d902f6039c0c785ff27de07dc30e8d911a8251bc1b1857c831f176c3ec880d02f6039c676818f0c5b0264316418f8bfe0fe420d864128de330476294bd046e09ec49994d3113225046a083670afa3fdc0c78d908a87150c0954633a6e20a4c1f281890316033c01b90fa8c63106c864462d861618ae14981010312062c30fc0370249187614580ff0312062c01b858e8bfb104404c838501a607541d88153001203f418581248bb753446c9458f81320bfc09243eb82aa0594004409b8a86026a1d8c28121f50d2e65680bb18d1039e1f580e706962c14405922d15fa2c1445f83b115fe2bbc57892a509da2bd21c5c51d25250d2e073838b07d5039e073858f15f1039e1a583eb0b1e2bf42e3918d0062039c1c0c5b70145039e40285bf15fe171c23193b3160e1fcc07385f927662c1c3f98aff0702458ca0094bd06fe2bd21c0caff0aba24cc49c894111ae15f42b8857315ee1da4086856e81cf039c1c08af11e9a1b94a7a8f548b3b05f405f458f87d60d2c2acc557100a171c2db847b8c5201ce149810100e6401c891847a875f1b941d791f889e3507c8fc43afa73a24ea199c3331265) (q (ReplayFast.packedGroup 6 0xa4013858500be025407d805f299a025401480271a123264014802700be02a467f94db1a064dc42168cf3031a15f2054c09b00bd025602f94cd00be00a40138be3012a019201dc03b05e6056c0f09411024d02565f1844b03da3122048c0271a0d017e014805f16ad021638081dc8107102c0ed405f804e00a45a583c9004e00a49618b4a808b09bc26693f8805300a421a937100be00a4042804480bf00a402293e1008a00a402f831d26fe248421a8095010101d60fc826680bf4ecc01440458052534401480a9005210d43e4930f1f7e48dca11840f0fba041c005810903aa011417b9421010604d4151814f025e0d7c3db936e808b1264237823c8053009c0148045299a176c6b685db0b7a4c041e28131018618642e2810126e20a4c0b2809b07c60f6c1f3818900ea017c2988091290203a426f852b245615ac30840758bb6160202fc10f1aca0d842be8d2c808b00a4031802716ea009c5bb87f1004e00a402f83c5008a0a842068251014617145b78b5b0f0215f44a28947126a207c240931f0ed205f49ee81e30106048c1ad404588420f140e28027164e100413d814b00ea16f405190d116b615f44a28935101e0f1c18f876904da011404083db06b605540d980be82972c9c2de80a302962db41a4893321a225042be8b5a829716f4051827b080210841e281c521a22d6c3c0857d128a251c49a880f103e4cd436e81cd16de157498f859302fa0d9c1b8847f03c6407c105857480bf017c031c42725820f4c3da815080bf14145888b770b7a4c0490584570c321434905840f216e0f1422b85bd014605849a790d100be141c08782b7256d017e47988f5128224d42be85af1a4900a6013819b0296533402f8c090fe2017c5d5817317fe122c6018c0900c600a45df406380c6301a014c0291266534c4a0829080bf01940b985d300ca05cc635806502e6068c02f81ff83ee319202fc17318ce31b430a855d0182017c62a41a380ca154c14c81011dfe479c39e8495052604a40c980248297066c013814b0fde11f4013819b0a0a052e0d18af90346098410f930f211a08a40a5861504c2028c416809f16de15740608b5b085a0eb40ff422983462dd20f9c70103e5087e0d18b76829750a4118814a8347101c1df81a3056a087c114842705ea101c9c681e52846041c084927504ba49eca0242b589da2ed20d1c42704c2068c2768b1c8453109c0d1421f83b6002a0ffd4e925f1076e30791ef03fe076a0cdc027033608a40f687f1043d0a66080907b0e2a1524a14803d0c9d08a60cd80270452002c032821f299a2ffc6018405180e17dc9b894d307ca2fc42be8945126a47e43ea8bbf0dba071a148c57d17e108a60cd802703da087c30a8421299a040429f8eff23ce1c0423f87e1128e207c60381f718020a4c0be81bd0b4a300a10fd4cd181107de2a980871dfd073629e80870b8641ec15a88408337066c0e1c1ed1609066e0e584ed261d0436380826a819b03540fa816d0086014409685e10981009e08680cd004e066c0f78c5301df04049b8829307b606240c5801f039a02cc077419b821a176c0664091a6e20f94149937521f60242066c0cd29a20432066c027021a07bc066800b00ca2fbc5d38be717d22fb408094d30a922f8411381af177606362a58944819b07bc013810d089607c45d34027804e04340c6819b019a030c09885c529a207bc6208c3b187e311c3c087f50afa251c40f83d1263d03360cd81ef038603341308ba4838701945d28bd517b22f7c3fa8bdd00c62ee401489331282534c2be8bce833716f4005418d821a026c0868173004e07bc0f88ba480bf040483d870f05ce154c8f3842d064e0eb432392bd03220654365802500be1f1c25e807480bf017c9ed8056810f1c5426b84cb010e00f4238944482634bfc1d5818d0522070a013c10d29a2009a066c31b0261016e25b857d1919009e013810d019a07bc0f88027021a016c0fb800b176a066c17880d328420b020fbd0bb1769016e189810129a60a4c7e1854900da016c1ea4165881a4dc431983e30e69033620693710c660f8c0b2821f262d009e08687f703de009c06183f9019a30e4176827b0b7a323c309809b190247e43729155127614cc438810118ee07dc14e40cd804e030c0f780cd0b7a17146198c3129ae0a4c14c8c2c819b009c06680c303de1064080937129b6535c14983e307b605f406782ef090e08a2177c2ef128a251c49a881f23f24c7c3c08c5685df10940d78701096e315c2a491f90a5a24cc23f88dd037908a663c84f118b1033e3298c8c819b009c04dd4db02020a4c0c4818b0135009e0f781f1004e2f2c5db82ed04f6122c0b98c17046e13ac1ca820729a64dc4614861b05ce4762013c1ef03e2009c5d1848b105a2f145e194d305260a645de4027804e0334416800b03de07c4a69829302fa033c380861b1842305427884b6819f002c13d82ed07ea10642128945128e25244a68935103e21dc45591f905a245a45fa8c1105de303a066c00b03de07c45d791f9126625041c394d30ba9009e13d82ed07ea18540f781f10832112c080853f24da534c14991e70e022ea42128819004e2524452887722d20b445da822906da0c642a684691cc5030e86d92b7019a030c067409b8a7e479c012926d0136448a10dc3c30632086c2ee42ef86da) (ReplayFast.packedGroup 6 0x1e3c389408b8fde1ca43f7808b00a6160207fc21101fe066c04a8bec81ff5344031844b00c609ac29f810123ce1a9ca6680950b1a084488b829301fe18e4194820b03de054460040ffa9a60a4c0be813c812b018c0ad81b9012900eea7283db03ea035401d4095877602540f681f1074207fc0314095812a53340318211004e0c1c07f83330336090204ac3bb00c6025409381b98896018a093c3d9024d04f65d58bb703162ea2093c21107fe08f409e825d29a606e40e281ef18122fc4322812683732eac5db80cf175104f603185530626035c241406380c60c5403182ff29a2009c09e8261039608440dc426184c204f618c8063a99a445c03194d103960844013813d03730a4ca69817d04d904f6108800b0a92040414993711f86534c1ed935103b2150c0394063a9a208440de8063037204f2136c00b037a30846038c29031612da130c211037a3e0212ecbbf03de2e8a128cc0303de2ec2120cba703de2f8a11ecba503de2f420ddc403019d06e60808542827b04f40f78bff0a66172209ecbaf0a662eb2031c211027a002c0de81b903de018c980862111e62504a6981268373084409e800b037a2edc5d586150c4223cc4a094d30371058629f8161037649b439182d2843f00841e083eb0a8108463168002810f14f404340638016018a060c6170181083e2fd91c8806717f401941fd8a8e3d1a0fcc5fb086505863058160827b06f409e41d788160c0a0e6c331004d01960ce806480b3138402c40c5818a0ec20dec19d04c103ee1ff852e81f3135c305853f02c203e407d41bb8a7e03e204ad2e50129062e190839729050626190839706d5056e9f9802682830c445c640ef83de2d6a001c5c50005016e14580ff03160624012858e806b0fcc02d4003806a05040778163246e434421a9117275e075c0c48fbf276601fc994831d0c820abc0af901920923e2c0ad81310f561ed47809031000623f482241418282445c01381bb01de00d45968b85167e2e4c2448b6f046e43442b341bb81de06ec0a0911703b64344013850f22c624cc4a0857d0b9a15da0ddc1bb01de00d45bb842708da2e820ddc0ef222e10dc01390d1168e543ca5f8b688283075c01a40ef81de00d60a0803521a206ec5969117004e07340e28b8516c206f459f41bb83760ee401a9117004e083c0e6d117037600d40fe81f9163906ee01a819b03762cb458b81c503de2d445b790f90146445c10841bb806a05040dd9117004e073487c820f8146082e2ae820a839b07bc0cd81a3164e2d2c5b6911721a22cec5ad8511072506ee01a81cd03762c4487c80a28377073401a8b1121a2109c0f2817d163e06ec58741cd806a066c5868b09222e2c2c17690d1297e2c3a01ad4d1006906f613d841d053d059619e8378806b00d40b281ef037a5334a6d8d5a837b05940f78035037a53340e2819b1a02445ca698cd51a4e07349ae41bda99a35820b2c0351912536c6418165299a31920b2c19b189e30c41fd911729a630fc62c80cf85da016e1cb8630806b0504a86803503de53340cd805b019e445c9b894db29a610546a98cab19ae0e4c69440cf804e4fbc681405b838a184c2ae805b031a0524a69829302fa06ec6928ca1097e211c4258849113a235c47a84e30c41016e0cd8d5919624a946844035a99a534c88b81412a1a00d408094db019d00d60c6861302024dc4149841502fa083c01a88a511e618840dd8c2d0a624fa41fd84b718d6059462240358b1a250446e8425037a1c0423f803500b5083e3098c811872317c6368c47072e094c45488d9061e173463b416585da0e5c8b441418336026c0b281c503de083c868821f165a2d445b78b6108020c848688b611f7e03b43fe8f3b01d60bac16c870102822cfa10fc09b02ca083c0f783b9033606cc051855d04162d2a107c16503de071404d819b043e083c5968b5116de43e4051830504232cfc8688b9516c21914120420f82ca026c10781ef038a066c0d18561164e2d2c2028933029208442ae80a326064fbc5ad8511058a2cea114d3030145087e04d8b9302ca07bc04d8b75041f43e4051855d222e009c105c149042105960b2809b163a05340fcc19b08261fe409c41b3a22e07f20b2c09b162e06cc96690d1036643e404d9117004e2e840b291628367026c0d981db8b7a028a0d9c09b0346026c86881b30afa251449a911722c6009a0e6cca9057a349a0dcc1ef03720e1c5db41b983de07c42ea8bb683672d6c0f78b0e83472c7c0f78b7683370cc40c6d117004d0596499894100b505862b1812282b706e491b41558fee16ca0a8c4d7041d053e3fb85b882971fc42f7413d8bee17cc5d741318f860fb2053c287014d04be3dc835c824f0a4460440fd8212075207cc60b09ae03f407c80250c6e0022091c7c910a1043e3fb8c0681f704f429540cd8fde0e92054c03d26b502563fc855309ae0e8c38c883726ce03f42938789055600f43a8406384c2300a02fc0f90a5100a636e864e804f009c014805f00c653342ed8cda80c7009c014805f00c633149668cc680c7018c59d405f804e00a402f8095299a336a04ac05f00522d1202fd3b300be533402f8029004e33145e8806502e607b461e405f8052017c2768b3680bf00a40138b3a805300a4a68805e8123154c066402980be533404a80290121025602f8095258a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2459887f3075d01d61e284571f7e10d432882010eee01d204ac003012a2d52058c0031a3902a60018b54812b172c0018b430006025402c83ff27662e7c3f990d116ca0c841cb8781019e0b2459889332236021a04ac00300b212245b94087a2c62e42040c00319d901960018b7280c7172c02cc003173900be0018d8c804f000c6b4400ba996000e02c80650016018c017841b000622944a0810d0849000e03281ef010207c4001800b004e2ec41ec8ba503362e9c981818d00b2018c21b825304ba03745da408180b206e4005402f804e01640058063000601940f881ef01622edc611817303ea08749818bef027e30745fd84ff041d009e02c800b00ca07c407f400b800601940f8843700b24c3c01380a300164c0c0cd8af715ea0e5c0178af300fa041445680db11620d0409f820f15fd00be03281f10006016421b930f004e028c005819b15ea4c0c57b8397054217c457880b1160e4ad413d8253114a206458287010151009e88b8065000607c40588b0700b2009c57983f301022bc40678af7010e2bfc03281f1000610b45798437261e01640f3942303ca041c1a0802f016a036c1d78afc810f000c03281f115e610dc0408af104f64ad42fa802707e602c4583841b261e01642ae91630ee208bc0ac843b127214c419c88d709d60a6c2b88afd0dba11840ae408180ca10dc001930f082207c401380b1160e01640408aff264e46a414b80bf03122bda040c065086e000c987841103e2009c0588b0700b2458c1178933027e25040ea81af01b203240c78af68007445c0a68059042201940f7808100060a840518027010e434458781af06420e5ca41894502fa24d426a81e5017e458c1f18157162d021e0328059042207bc0a68b1c81030164108800300ca07bc0588153163d019603283d9010d019604394cd010201940f681cb004e01640438063080a071407f8251260602f406e8bbf029624cc04a40dd8aa6035c379831326ca04a406e80f704f902f604080650396053a04ad1630365021e040806503964c3ca4580650386020688b808700b2000c7b5805904222cec01380590422019400182a10146082c5b781cb0162068c2108087080a17dc0e290d101de06bc3c08321128a251c4078849126a222413c933509021b7418684d501020f8c1ed8157056602fc05a817d02ca073a043c059000605e40af406580ca021ca66948b1639021e0328163261e066c62480591756021c04a8c672606315422e85b518c9021e6358065a22e021c0b1948b016201940818b04810f01640dc802702c6016405e8b7502aa2be404380a326060e9c0ad408782c6055429881b500b2163425c812316b6170c21683b7036e0f7404381e5257a210205ec163036a1854013805902aa05dc05e8b6f02c2185405e8b6f0c1e016425c8b5b0b8610b400284d703ce508c8738107084505de0b1815500b206f40bb8c00837b06d430a80bc836b02c45bb416382c60164108814d1621057e02c815e831b0e742914105820a462a054c53d108212540544151a3ee0544239818c815315d429e860f09ae1654a2f84930bda06d42b280a88367300c1d38c00831b0014280417789ae183c603853d010e170c83d80050a02036c31b403b843a00ea032c08300c9058e02c8179000505861d380a281f352ec05140b1831a02c407c843502c24dc49874161a766058402c8211016205da0b0c05901f2057e1088b7482b3184c05ec059060102c6a6880b1029a07c49d98b048163534405e82a10016183c21a92371f7e508c0ee8193036a22c40ac855f0161056602c8003066245140ac415b95f22dbc22e8b5a82b314748ae412388a62be205ec0f9086a05347df9423020e048c1a0815501b602f20aac1bd15f1048e9d98fbf029a1f240aa860f2176135c09180bd040a15ac94d80db275211aca514155837a2c120a6c05902a6000a01ec53d0ff200f2005c05900160a84001414b97a205545f840f9a446166c013814d033a01640de87c90ffa0ba40b193d527be028c07c877d0c2607b41d08b0f162e10740bf82d7029622320a6c8ed00b2000c0a685d8820701648858062807b1c6441b936727c61e2401e405982b2040c02c846682b3523c08180590a09054e0ad8153069a056400c84ee82b70e1404083e30822075422d81d882b3057c0a9834d00fe02ca0aac27b0ecd040e08193b302b1040e0b193b30366040a0a5c8e309b644d2081c05903862c7207ccaf303da2c2a02cc4d300b203e2072c10328e50166072805926ee052c0f685e880b30164072844b001503962de805980b24ddc072405989a601620a7cf8103da07c4635405980b203e630c94d102f5030e01e80c280b3134c02c40c38b121d5a04cc4650116093a02cd37700b217a42ed81ed0295022e0a1814718c9016630c809900b20354885817b0116058407c408b8186026402c910b0c3205ec04581cd0b1a1fbc91b93d503ea043e26191bc80b3030c04c805900ca14d202cc099018601643f78429062a243a02cc33b00b2043a061c0990fde030c1d285808187059c116808b039a17142e687f70132341c6a680c30bfa32ba061c33b1abe15742f9846302790266225809929a201941dd814a81331fdc0b385cd018617140a780990626538a0a7d2c529a2161c0a7815508c615742c285f50bce04f63b8857a824f) (ReplayFast.packedGroup 6 0x64c0cb812502520094366864f07861372092c0650632009a07dc0fb03860c0403280d1004e04049bc87ef00a606340b18299083e1524a6d823d007e083c1908143080a180c0e281e30252064c0cb80b5006e073c40081d88053050c20286030a9200a417940fb80ca0404013830101a24de43f78053031a058c14c841f29b608f4092844b091602b40ec822f041e09b413d85ff01f50346032810126f20a64a6d823d01a2122c05682f081a3019401383190202009c2a480d109be14a42d281e281a3040488b818d04d6009c2a481c903c60bf4068805484d7009c135870f0a92040418582c5092a065c2b4900b0b2216b41a142c5804e04042a482c484d7040488b818d004e1524135852b25ee137c0e482c58bae078a0e4c22f038610140ec82c504f647e4372893b039221c431a42f185e2083a180d3b3004d0bc622e826c84ff106413d827f04a505b60ce803f246e0bc47c5816d0086130c7808597036241243e1903085e300fc0d6813120610316062810106164dc414983e50326065c02a94350c3d0496069830b02020314149812501260152027c04f05e10bf60809216848f31d40f58d4c848b0bf41228247065d0bfe76d8edf094e3b8217ec24505fa12a424d8f2085fb3c4c251907285ef178c31442dd85ba355c173d4cd00c50b76031818983120b740f580e6831331fc1738d8b234a0622173c2dd01ce0b9c3f982f729a634da17bc2dd01ce0e6c0c483d919ca40a465d82ed07ea18c42db8d8285cf07ac63f42e38a8e018a16ec5cb0311088e0588147190d018e02c806316ea088c3f98ba10fde0dbc16e422380c62dd402c822305bb2c740f582e684470b74051805900ea2c1411180b107420b8a111c2dd014601d4582806316ea01640248223105a2d9c5d08b9305d31e040bf821680c70ba40588063160a016440485bf17260bdc5b38845260610240518b3316f2095ca1242f785d202c402c85bf17261dc40008b1d00c62c1429c8883119207e41c042e985ea0162173c5cb16090b8e2df8b9285bb16dc02c411982323efa027c04f02d90ade0ec81eb056d088e96f8344818307342e58bc9197e030409c81eb1666533465740c1839a16fc65e855d0b962f240008caf068a330c3f980c1074202c40248222839704e40e585b70b8e07ac16e94cd101252b459942dd995e201416e847b164d0b765938557195d0aa60f58cae839704e40e682a9100e072a154c139295a072e0f581d88273072c17381cb0b6e0b741548c3102721fbc1d08c32855316fc0e54139986e072c17381cb1612155c31486050b6e30c416e833118660aa409c42dd85ee30bc0e585bf18620b8c16e85b718650b7661682dd18721fcc17e8947103e17ac1748ba285c7072c2df8c2b21a206641718c36842f185c10b919885ef30ac0e582f5901211f216ec2dd186d0ba62e581ca85cf172c5d142e3986630c45d182a9185e157416e8c390fe60304616842d03ce040458442dd841a072a09ccc2f1856104c1d081390fe630e2154c1cb101652b214ec40123fe0a720b8c4d70a7608ac28a852a8107181c8fb404b85de16d4051400181064e3416e82e705d2000493a91b92406012c171400182e2000404182e905420b740ee86e5080617fc154828726060ad417390f901ce04fc17984ed01510bce1cc83210ee220fa174c45505cd0006a6680a300ea0ba4a4d93ad05ba0bcc2058083093200040ea42f385d253340518075084e130c0f242ef83460ad405484b902bd0ba6213840b0766112440382e782e20b5ea6680588003109c9c6800103c90b4e1fc90968593070c3f981bc82971f6c348814b0f0a18ec317891d0ba1052e348892311ce244c483887d0ba102c605885bf1a322d5c0a594d319f1052e16b8d2105a6346c2ae814b17da03043f982c885b318141c542d7a9a22d5a169c5b701610b26a668d068007000c47f403f800600fa073c00301cd0b16001834a8583000ca3742b780062f1a15ac00316c90ace0018b42855b000c5ed42ab80062b6a150c00317110a7e0018c5a8537000c6994299800634aa148c0031a850a2e0018d72850f000c5c8427d80063062136c0031ab909860018d8e84bb000c6bb42518006322a127c0031ac509060018d90847b000c602422f80063552116c0031a9508760018bea8423000c68b420f80063412105c0031a3d08160018c1e8403000c5fb41ff8006309a0f8c003184907be0018bb283db000c60541dd80062cc20ecc003195907360018cc08397000c61a41c3800631a20dec003192506e60018c72836f000c63e41b5800631420d9c003190906be0018b1a8347000c581419b8006310a0c6c00319b106260018d8682ef000c6484165800635020b1c0031ad505860018d8882bf000c5cf415d800633ba0adc0031af505660018d7c82af000c6b7415580062dfa0a9c0031a19053e0018cde829b000c65a414b8006172c68e41239a9a1fcc6bf410d80062dcc5b2839716a9041e00187ef0fe64dac5cf410580e2125a081c609269d03fe0018b551722083c5b240f780062dcc59882ed168503be03a81da81bb104401684ef0559021e001808716a903660018b3116ca2e242788b9e819f1fcc2be4075a22e172c0018b4300ea4b3402c40958006364a03ac09524164adc22b80b500ea02f2064d41f0fa502f60018b73173e)) (q (ReplayFast.packedGroup 6 0x534c042410b8fe61e040bf84b9042e054c416828a81d705640f580cd17060dd46bf40d98aae0702014c2ff00523e6c2568f9c805312ac2548fac8007000c0f7821d029209f2001c003005206d2015c6d90055033606c8c75019a523c63040d9819a31840dc80eb0372042c63880d918ee043c5d690d1010a15f44a2893522c60432087c1b9021631c41d0810d8b7e31ba06cc0cd18c206e49c6810b18e2113c06c8bad07420b64637410b8b6e06e2075c2f51895033621b80cd006203662e581b8819b036463b80cd18e2185c3f9841b037231d42ab80eb100a31bc2fd83190382193c38086dd06c61f82075c5bf037103360669303010903660dc80cd066e0212066d4d1037231dc06687f3037216fc2db8c6f28ba31c2066c5cb175902165ae829b1a6a01762db88050caa3bda02cc5b108ed00e6000802d810a03340bc801d035e021401c80cd00b2057c03283f7056a180c3f980d9072a043436684d5061a084c760821f005a071c36e87d500ba24ca06cc1af010a00e4066805902be01943f982b501b202a419091c30b8a0a1a06cc1af010a00e4066805902be0ad403287f30c06042c4a2893528020dfc99a405d9282042a02cc0d90566017402c40d98572248400e838300cd0336066801c8073434401c929f010b007404280cda91600e2042d3b3010a4f4c042830500ca10c40af87f3019a036497d80a2819b4fcc042c1af03ba10040e280cd0542522c0af82b30842077413d808500ca03dc86882b50fe6042c4a2894712922534407888910ee22ac220836906ce0d9407581f3059d042e2be81da81d7108431e87e2819b07740d784e10176522c05e82b28173522c00e40b7a916018a04dd2e5003900be15a802f2766057a017c06503460e6c1fc87f30c6200ba04ac095041e0fdc0da409587e60ff40e140858c2e00ba040c0612196031202dc5eb221a0dea017c0250145009e403801d85ae007404083d900c50076017816102ca00740f88095004e016c012806302c200740f880330391016e0b08027005e0cc400e81f100b6026c0428063030207ac0bb923703ea117c0874085804e05840b2802f003a07c40e682ed013610d420b839904a6229443a8887010a0904085877d27521c0405b4085914a21d4013816102ca0734176809b086a105c04280b7a746477a04dc16102ca00bc00e81f1012b02540bd84b9004a090202dc1cd05ba016c0bd802702c20594017801d03e20e6411b405b85ba009c0b08165005e00740f881cd05da0e6411b802f066200740f88063058219040c0816c805f00740f8816102ca02c403182e7004e0e6c0f58177081e05cc24582dd005e1f2416592371f7e10d401980812846130c9d681cd026a08dc16d87ef01d500be058801d03e20b9c01381eb02ee018c2458241105a00bc0b08165012a05eca2e401d879a018ca6880630136033404d85bd048205840b280950afa251449a801d0102075c17c8177266a016c160401d82d605840b280950b7a09042be894910ee251449a88490136185c20f82ab04f6100c27882dd221605dc0e28603266a120440782bd0dc61b843b4831f064a0c8c058840706b604fc0b481cf005e02dc14a80b90aba007412182d10e060f2a04dc0950b7a09040b08165004e05ec31681cd09e2026c0c4416b8c5a07320b0d4d300c5057625c8298824b009412741078b7e11da072c1a51dc5031e3038850818b1a54931409996de07ac58b408b8132022c62440ada05e06b47c4407f8162050c11140538c0a4b4a01bc037031a10840b14037883610640ae4029828a0842012c02500fe00fc01b8029089603142a482dc805300dc03f94cd00a604049bc80250b7a02b406387ef03021fcc9b58161052206f40ff80290249031e06380e703de08040f881f7072e0c848e1827c818f07ac0bb829f036e11740fb81b2815b06d40f5821c806f01fca6680530202009401f85bd09c2039c0568549018a00dc0f581b4806f01fc012803f0202533402985bd09c2039c0568549018a031c01b81eb059100de2de84e101ce01fca6680530202009405681eb073a00fc2a480c5222e0a4c094819b0326065c01b82370395031608082930b3204a2056d379016205940c0845d03d600bc056817680ff4c0c15a805900fe01942de81a3004a02a4083845d0b6a0a1a03fc07f00171fbca56800a80ff00040d785bd03460094054814326060ad41cc85b501fd009603f802529a2018a03fd3b3004b01fc062807f0b7a00940b582ad01ce03940f8416b804a01fca668053091606640e493f302d5066603f94cd00a6122c0cc81c983d605da0ccc07f0a92040418c812900fe0c6401294cd00a6122c080816b08624b9c38e930707d20f7c1e194fe82d707ac0cd402580fe04049bc94cd00a6122c1498193032e05ac0f5829f027205dc1cd8549063204a401282c9046e06da0b5c07f0526065c0c985bd01ce07c4012831905f904960fb826080ff01fc276806280ff445c2de803900fe0acc207934f0a16075430780b5017901fe2de81a303320ad4032839b02be01fc05fc10700b101fe15980650b7a00e4981823102d6142c15a80bf00fe015407b81dd03ce137c05983f504f6094c1f381d3114a17b440c85a909f903ee416803881a309e413d911d0319014e0328101004e4de42a480d10fde014c07d80c503c6) (q (ReplayFast.packedGroup 6 0x1f6069807d0127172c04b407d80fa034c2df80c103d601f404982dd0176180488b831505d6336c6af811904f60332060c07d062a0c2c15440938126034a03ec0d3061601f409c8375061601f406985b7018101f6069807d012700343f794d1088a042a03ed1170632534408f80db188a325418a8c6b05ba01f498184b70fe608dc1cd85bd176901f6a68811f0632036c6468c95062a31ac88b8c4501a60c2c2e585bf012e01f416e8c87005619043728b790fe608dc05883950362546478a407d823e0c6406d80d30b7e321c2e58097191a0b7408b826504b6024c0f191d722ae1b9403e8b790161036e069860901b60b8408985bf0b9616dc3df82c7024200b408b811d03f5048603d93710202403c12c40e9a75a130c074411f8b8e034a089c0d303c60794089837282330c541858119195d039607281ab033e3bc2072c0e51ef1046637282dc80b312c402c8496819306ac78a400381920674001880500fd03260ce856f0192046208dd08f106a3f9208cc07f06321552064c19d0006151403f40b987b6451a033c8cb03d204b2019c0e1053e019c09c800b0172070c1fc80d329a24dc4149801d004a06f416483db07ca05f47e1892f04a200cc9a89289042603243b494f281c3534c00540678016019ca69829e80cf002c069801d0172070c033839b076a07ba033c0b90386002c88b819b05da0fd408c8237036e019c07041198172002ca6882c881c306f431880e0821f418482680b320b104363af87c681c3009412840219e6202d484940138042004c0704097812e0074073845900c6007407387d90217029c2e38004814f445c080810b03c5025e08480970ff6013a04bc1090016039c033c43501a6007403380970aa6190c053410b8a76135c93680c702e24864915828c821330a4084880503fd0426073825703fd03fe97691d322de04b207ecf25015e3cb2042c27504ee3bcc04240f189ee03c207dc4b3220a123207cc6d300c21a54166891681ef152400e40f19de60e3a077c5bd0719037606e85b701e90376366801c81b7034c3048121023607ea06cc6a70651034e18c801c819b051414e401589560052065c4a90029031625380148187129400a40bf8946005205ec4a1002902d624f80148167127400a40af89360052055c4ad002902a62fc813c814f1fe4061403d807a1192037c4c500dd027e18c80d880774e0401d406180c2031204dc72d2399025e3fc8126812316ac1d4408b833e06b47e540878b6e026a042c2c3005901f69d2835680f316fc311853680df039c2e087ea80cb00b429287588013024c044800880bb06b40d38f7680b7158c2c54029802a00a4715832a80af534c08f81fc8097193400e403d833a022a01cc20f049e05740b14033836a070c0de829f03160942016c4cf048a0052015c4630029002e005802d007a103c0199249085e0e7c03c802b021202bc05580b2805700f4016800b075a00cc3c9840f24920c9c86294570eea00ac9d4403382be00f4016800b02de0a1c01c8065064e103c019804b03ba17ec3f980570ed2500449c893f11ae22ac02d82b30856029a02dc1a30072019412981ad004a4bcc051405782be00e403287f30096077401e800b075a0c9c016840f28a60d641038057056603dc13d805b09d602d49af82a080b700e4005803d005a02f4a25809e80af00f400583ad005a103c1938359000e0a140c38195047d012e005801d085a00f40058327075a4fac0169421081e4fb402b9147255e01e4186804b000e0fbc14082a301f9012e207940301b9002e005802fa7660072005c15f005e1fcc0058064805f02e4025815f006600b401e882d050e007403282b5034600bc17580f70d9a0f0c02d807d05d2028a02dc2490432010413b404b809600ce2de80328097057c00e8065056a00f401681a3005e0e6c175821301f6508414383c30d9a0f549a6822500de016c06e8231014500f601e8039017e019201ec0a9007200b403280ef034600f41438147073a03fc1d08228807b017401680ef009600f414b802c80bb00b4184803da22e077401c80f7003a00e403280a9005a03bc0d1839d0566094c4538935010e08dc13f860d05421b742e1803d09ae14f49ad800501f2032c06d82ef085a03c40a881e0806700b403a80a2806315e404b4015810a00cc02e8031010a00542e5822c80bb021400a822d00ba3532042c091299a034c404804f0b7e0bd440480eb014600cc0668b7b169a1dc40fc88db109e208c2598539010a21142048b29079e018a075c5b70049034e2e58155258a0072048c027295a056a013c809004d00ce00a8033000246346a64033803a0054a45822c802b005421b80330122303412383451afe048c2df85b71aea35e4a2e83a1010a012405840918b960052027c25701cd00ce00a8445006600fe2e580e68067005440285bf03d603341b782e10b6e03ac2ab80a316f61fcc1d0945d169a0124042401582aa00742ed810b02b2007400a93a7029d00560858159002a1fbc00e93d50572019c3648033007e04c4490848f04ea04643ad40338216056400a87ef003a019c3648435024e0ae49ea821a802b0054085815927ae056a00ac1ed002a07ac066401583da02141cd810b02b2056c04883d902ae053c11b814d0616034c0198015009e0ac2085c02504ba07b40f580cd0216) (ReplayFast.packedGroup 6 0x16606280bd1f3e01647d4408d898e07a202ec01f01ce06c40d38ed7011a3dcc0a88f7501ee016c02e80e30ada52e202ec0e7034e06c476b808d1ee605447ba80891efe10f407b8395017609a402e80b31ee2011c08340bb9e7e02c422680011622078c0f280bb277e0f6c1f28215164d023607381b1034e3b5c1ca807109ee3df406e8f7501ee146404680891ef602c479f8f7f0fca1f6c21e81411dca2dda06ec0e7034e06c476b8059029e031406e805c80b301c4023805882a302f4057805d09923dc20a7c1a71ee105360a680bd018a3e620a6cfa7015e3e720a4cf85015e3e1a08ec11d1dbd051e06180bd1dbd051604e8579027d050e1db84c2827f00e42f6413d80e600ca09dc2e5057e1eec81d405988f2016209cd351008610b40c882de824f049c7d6412f817a3f4a096ceed1dd20314777412b8276146c8988f58804b01ec28d802482532ddc0f58b1e824f3e940598f9a824b1bf436b852a824701f407a80770255047e6af802b05b9002e1c8800a822b048c00540838106002a02cc0590015004e009800a809f013c005403f807e002a037c06f001501e603c800a813f027c005405380a6002a063c0c70015041e083800a82130bdc005410383fa002a080c2c7001503fe17d800a81fb0b8400540fb8406002a074c22b00150386222800a81af070400540d5866e002a068c25700150036006800a819f095400540b1a002002a054d1eb0015029e893800a814716c400540a18b82002a04ec6050015025e402800a812b14ec00540938ff6002a044c6270015017e312800a80b7188c00540578c12002a02ac6070015012e2e5800a80930124038804a8093002c2a880050092449c025811122464e1a025c00b0c0e4bb4088822a8093002c2a8860700fa01241158111067e03fa024c33f0969010602080491e5e031479a4049802a032c84d4041a10e3c6c055908080235344022800b00fa151c0fe829309ce0104008805509be169402f40118022040403e8542808b16fc00540118016357c2fd801118d610140498c6b29a6002c6af8d651ada01f46968503012d00460058d651abe157403e9029002232bc16e802b015202c402b810280774d8c00540398016189c2f291eb006f0b8c0054005801600143f78220806718a4005402f9fa23f7c0598fe2804b44c4807401f8b8e002a00ece2b001e47ca005c0a300160094025809d0b9e00ec025802500160074a4580a3005e038400f83950786097c0248033008a1c0402d86dd006e0adc22180e703d60a64127820f02c60c8439340378066011438081c500160074a458095004a00bc070807d006e049c08f803903d6093c0b180d1092100e6051802f01aa08f201bc603005e445c00e948b006e028c01c823d055a0bb4169405b801600742a487c30c9d0126025800b01120e24097403b8016012c044801d0d9a1524070911700fa44849488755008a00cc01d94dd0c910116005801d0d9a01f42a487550dba1d643f780252916028c01780e1266a24cc4a0804903d6080408480cf0409007e012800b003a1b34051854901c201f400f804500b60f5405380e90251016e005807d003a1b34137854906fa120a022c07d105a5374022401f801601f400e86cd04de012c04e80890a92193c3f780a7025203ec06b80330c1a0ccc113812f003e09c405081d100b5035e012800b003a522c051802f01c2445c01c823d055a08040848205043a039c0dd80d7056d03ee005801d004a028c070882d07aa03a614981f701d1029e080800a8073009400e948b005e03840f580388097012c00540a38016176c00e4087a4fe01d603e804702590126070829902c615f4092403f890a029a010c0fd004100d60d88ee8800300d45b6800116be1c1c031400180ea2e3420f8049169e00fc0738399064200d45b68001162a050c0058603080a07142df8b85091a03ec179887f00c6226408a828f165501d60248b4f007e039c1cc8321006a2db40008b15001616fc0438b85014607e4855848c8093002c01a82f516d900fe005803516da202409e8f3a806b0124051803f169e04e45c6800b0fe600d407383a10b7e2e1201ac139171a1fcc02480a3007e2d3c20d90d100ea2d7c58a839706421e04067818b006a07144a2894702fa082444481e506ee10c415d8b3c809300fc5a7930316be04fc0a2403f8016012401f41458b7a039a024c139171a002c0f58b15009220b45af8b850fe651741c0413f82722e3400587f308ba12e45c285b1014504f618b80628273018c106800a825b013409641358a921514005411f84161fcc10740d58fe60422008c07d0aa20354a72803b02ce07d409683db0022010c0df40b5823e02d2097c60d2352153a093c2990fe60a42091c60723e103de2a380f681173f2c07381a501163c1c7c88071251500860109082816b41f484780b51e5504867f281a51e55047e08f80af017e3c5208fd07501963c8a08ecee1017a3b7208cc11d0232032c0628f08823b4134783801520c1046678180ab209d045e0d581a51f5a3ddc05f85a51f4d044e7f180cb1fa5042e3e2812e81fb03f405780bf1e3903f679380cb20f1030606090911e5a02d483f40dba132032c79940d3818a005479540cda0c63c2c06590508183030483b80bf1e31030606580fc80fb034c2ac807c812f05142f59475039d)))) (q (q (ReplayFast.packedGroup 6 0x20d431f80eb01b23bcc022808304ea018c04b801d8ea20c3409240178022007c075801d004a03d400c8017007238440658d9a8033007c075801100b6048c0114017804a1efc0198011003e03ac715801901ea1ee402580e7008a03dc00b851302364e6400d80790eca103c7fa93b8804b004402580e70006007c0128015002e00e402d808901d60114289811b00f204dc94d810c804b0044495801f002203ac038912301e213dc00e8ef3004a3f2c0628fcc804b4ea400f80450076009401380c51f8e3fc47f7836d0fb634f40158d38804f3f8c7e28fe71fd20db40a540259fd603147f9401d803e03ac0088ef30096039c00180271f923f0400e8fd3006a13dc03880f11fb6448c1b68fd702963f7404b8d2d03d612da00ec0eb0096039c07a80348023007400886cd0049008601780bd016a3f3a00ec003006e00b40258011003e020400e8043004200ee04b80258526018a010c02d021214a414993be803b039c0d6805c802300dc02580e70006007c075801d00da004411c8289282e02c40108023035a0272010c01f00060114040803b0d9a009403f4011803a03ac09c807d003a012c0738003004e007c022801101021efc1318021021602c401d803d03be0ef421f83d680773e447c680af1f1d004603e804b01ce000c013801f008a004405681ad087202747cd86cd023d004603e804b01ce000c013801f035a02740a484390d9a0042010c7bf021201da00ec01d000600b43df81090136149a00ec01f000600b43df80210f7203043e7801c804b1ebc3dc810b069e092c05c40238d9a018a007c0a31dd500360438fe101563f7a001c0030072016c044801f01d60114006842d03ca079c007802309ea0242011c0390a2e0092007c01f008a014a006c003003e0114029804b003e000c07b800d008e0fc2006c0030112007c02282c301d6012c1398277001a003c0f184c3254e02ca007c08926c202ec3e3400d85aa0a92001c01f008a0b0c075800d00ce008c001923701264dbc133823904e64aa413b4003808a012c075801f007e008c033800f0586014402680470986030c00181e501c210c407d803b23b609ca028c045009603ac00f8023000a003c93e847701c203fc02a84f9095e10c48e780fa807f00141618051065a205493e90b30c8600fc27d9260807f01548f881bf07b6476406781748047019c007801f0096011406a803f00a2008a033c01f008a1efc03787ea804700fc023804d085a079401182c3000609cc13b82330476135c293922f007500fe8598477031e01a408a400d80fa007c022806701c20034049803e8187013402880b0817f01f4137400f81d6011400f8ef3096a0b0c0078e2b04e5003e00f8045058603ac25a8ef3001e49fc13940bd818a02bc7f04027804e4b0c226807d00c502ee04a932480c300e403040b5825e00ba059d0cf0f8d028e77780bd1dd9008e02b80050202008c05840a1823a02847d380bf1f59000e07395190006047405081b11f25008e02684f924fa190c01140918bda250c04887c6814304740a380ab1f4902760a68126802b04b4089801501563f42047c3271de608d2043c0bf01863f8a042c2af003902060878081015e031482d408381ee01f40424081a09e02f48254077822214a203ad1230eb101be02a8032806301f4081401d806e01dc00e80b500621fac93f804d007500c60378075006e020405f801d016a01dc050918f1f5e3aa401880b123123d42037c08100ee007401b80b51d32463c2bc8fa90356031c0374075803a00dc05a807701063a6403a408380ee007401b80b5010202fc7548074806301348f9927f0062498203ac08726ea01d42bc926123e5020603b80810f7e3cf2040c7ef01a2007401b80b500ee01143f54077806e007403b8f231e5602f4799407780ee02ac05f909480ef4264061908e80a719d404a8474804b016c2f68145051a190c23a401d803a009402980771b6224ac030c05b00c101de02d80151d6624ac030c07b0166046c0ce812a80a7009400e80d301b5009601b80250976014c76a80eb00ed014e07681e2804b00742308025019612ec0908052804b015404a91f6803b0094030801d012a020c26b8055067e03cc064401d804a0074030ceb31d1219d406f401d803a00de09a803680a7012c073401d803a0204012908509763f5402580e703521f14066401d8102009400e806100a620543f58117017501861c6809d0499007613880250a42147c0478ef3071a00742bf835120223da4853902721523ecc03090cd22f9023e0408025092620d4051835101761fac7d981a11fd9009601280819e2a02042d2808f06a2039405d408f8102167c6d880c6810336c406e8ef31df236c41388351071a3bd4771809d0afe15e43858f390bda3b548be851f10aa020479b40258156009407781071de6038c1388351071a02742bf857902363ebc0d0808e8237144c09f408f815611fc7549023011e428408d870b22fa1a9c7b28855213e432c392410781de02ac2d28107012a0482083c35101c903be05580bb012a3aa4077859f018d03be05d80e3812a3aa406ec33f019300ec063804d24fa190c31f84f30ad502ee07380a101dd0096055907d01120094025804e8167016c44b8513012a04fc07380a11085009602d8e89033a02cc06480251f3d02ce7ea81a51e29) (q (ReplayFast.packedGroup 4 0x1402d805f0032007427b8071020a1f1c325863f0ef600940d380e7033e008c7c980c51f1900969478355017d008e039808a803b069c08c4005803a00140188062800b007c0758011001200140258045020a192c0f182930e1611449df401d812e02a2002c01f00720012004c011003e018400e8005001100760118011003e20d431f8897008a11a425d805f0f8e1dec0758ef304260074139402380be007c0088061097603ac06c8835008a19243a8801d0106021200ec01f01d6004406c80610976017c41a863f112e011423487c70ef6401ca81842d011d002600f8011008a225c42188350c7e018425d80eb01b21c2c2f684d109be008c0048025012e007406b4025803e012c008806108d203ac06c93a9112e20d47798003008a00948ac9100804b18fc343807d014a0afc6748cf119d60b742ae802b0bf2185c09d8f631d06408448d81848013008c00f8011097603ac06c88351de6000c017807d0012027c13785a3004e0b74099802500b23eca012c4e5004a3e147ce8f5703063e0a017c011003e20d431f889708d212ec07580450472018c2168097011e527a013c01f0096004403084bb106a03ac06c8ef301ce000c12d80d70b460b740d680252062414480e8f610df6419a012c4e52036414c07c8f5e8047007c00880610976) (ReplayFast.packedGroup 3 0x4c00a87c3009606940274013806e000c3e2802d0f86007c075804b008a003c03d83c301fa46f42b78028802309940388074801f000c075804b02850036006800e8017012c073800980aa00dc00187c30065001e001801f009601141e18006800b000c00f80eb076e08e2001c005012a001400187bf01a1001e00d928e8007004400f80eb000600240168ef3000a0154022827304ea001c153800b014e135c009828309d1002e00580048023007c0758009008a020a004c00900e2001403580e88013012c0028003003e03ac0048049282d0026002805500064572002c003003e03ac025804501ce00447798009002e))) (q (ReplayFast.packedGroup 2 0x40098007000a013c005801100c5004e001801f006e1f0c075813c801700840cf809c800300040818013000200dc00187c30f8a078c03280628003007c00187b1006e1f14020802d0f86011403e8013002a002c01980d100ae02dc000813103c6149404c802b1e3a3c5c3ed8128802b000c3e28037003e) (q (ReplayFast.packedGroup 1 0x13c000803700061f1400f80eb008a0014004838d08ee205400780a1033e0032002c00100061f0c02280d10119000601b80030f861f1400f80eb0096) (ReplayFast.packedGroup 0 0x2580030f86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35824 : (runProg 6 (evenMask 217) (s35824,get4 s35824 0) p35824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h79 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3299,Z7523,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4162,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5005,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6224,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3566,Z7746,(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R Z4500 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z5164,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3793,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u84 Z1234 84),(R Z4745 u8 8),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1967,Z5601,Z1967,Z1967⟩,⟨Z2787,Z6824,Z2787,Z2787⟩⟩,⟨⟨(R Z533 u15 15),(R Z4014 u8 8),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1394,(R (R Z4864 u8 8) u56 56),Z1394,Z1394⟩,⟨(R u108 Z2177 108),Z5801,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3018,Z7207,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,Z7589,(R u65 Z28 65)⟩,⟨Z927,Z4327,Z927,Z927⟩,⟨(R u29 Z1568 29),(R Z5043 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u44 44),Z6353,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z189,Z3596,Z7809,Z189⟩,⟨Z1124,(R Z4540 u56 56),Z1124,Z1124⟩,⟨Z1824,Z5443,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6596,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z3850,Z395,Z395⟩,⟨(R u29 Z1255 29),(R Z4799 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R Z5649 u56 56),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),Z6850,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,(R Z4048 u8 8),Z567,Z567⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4900 u8 8) u56 56),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2219 108),Z5984,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3079 124),Z7254,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,Z7662,(R u65 Z62 65)⟩,⟨Z980,Z4378,Z980,Z980⟩,⟨Z1628,Z5109,Z1628,Z1628⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3671,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,(R Z4607 u56 56),Z1155,Z1155⟩,⟨(R u108 Z1855 108),(R Z5499 u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2660,Z6681,Z2660,Z2660⟩⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,⟨Z1328,(R Z4820 u8 8),Z1328,Z1328⟩,⟨(R u103 Z2062 103),(R Z5698 u56 56),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2877,Z6916,Z2877,Z2877⟩⟩,⟨⟨(R u108 Z611 108),Z4083,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u84 Z1453 84),Z4956,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2281 108),Z6056,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3096 124),Z7322,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7706,(R u1 Z100 1)⟩,⟨(R u84 Z1030 84),Z4447,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1712,Z5138,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6484,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3719,Z294,Z294⟩,⟨Z1195,(R Z4696 u56 56),Z1195,Z1195⟩,⟨Z1924,(R Z5547 u56 56),Z1924,Z1924⟩,⟨(R u62 Z2743 62),Z6758,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z497,(R Z3991 u8 8),Z497,Z497⟩,⟨Z1359,(R Z4842 u8 8),Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5737,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z7123,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4131,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1488 93),Z4979,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u61 61),Z7364,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3309 124),Z7542,(R u1 Z7 1)⟩,⟨Z900,Z4167,Z900,Z900⟩,⟨(R u93 Z1528 93),Z5011,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6248,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3575,Z7761,(R u84 Z173 84)⟩,⟨Z1091,Z4519,Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z5177,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3799,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1238 84),(R Z4753 u8 8),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1972,Z5607,Z1972,Z1972⟩,⟨(R (R Z2811 u39 39) u56 56),Z6833,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4023 u8 8),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1407,(R Z4871 u8 8),Z1407,Z1407⟩,⟨Z2182,Z5810,Z2182,Z2182⟩,⟨(R u124 Z3026 124),Z7230,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z7625,(R u65 Z32 65)⟩,⟨Z954,Z4332,Z954,Z954⟩,⟨(R u93 Z1583 93),(R Z5053 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6368,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7834,(R u65 Z221 65)⟩,⟨Z1135,Z4556,Z1135,Z1135⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3856,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),(R Z4803 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5657,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u103 Z2833 103),Z6857,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z573,Z4062,Z573,Z573⟩,⟨(R u84 Z1441 84),Z4909,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2230,Z5993,Z2230,Z2230⟩,⟨(R u124 Z3083 124),Z7260,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7681,(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z4404,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1655 u80 80),Z5116,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3677,Z281,Z281⟩,⟨Z1161,Z4655,Z1161,Z1161⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6692,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1341,(R Z4826 u8 8),Z1341,Z1341⟩,⟨(R u103 Z2066 103),Z5711,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2883,Z6982,Z2883,Z2883⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4094,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z4962 u56 56),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u108 Z2286 108),Z6084,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7343,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z7722,(R u1 Z104 1)⟩,⟨(R u84 Z1034 84),(R Z4454 u56 56),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1736,Z5143,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6496,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3735,Z298,Z298⟩,⟨Z1199,(R Z4718 u56 56),Z1199,Z1199⟩,⟨Z1940,(R Z5568 u56 56),Z1940,Z1940⟩,⟨Z2763,Z6769,Z2763,Z2763⟩⟩,⟨⟨Z501,(R Z3998 u8 8),Z501,Z501⟩,⟨Z1364,(R Z4848 u8 8),Z1364,Z1364⟩,⟨(R u109 Z2128 109),(R Z5743 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z7158,Z2946,Z2946⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4138,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1493 93),Z4985,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6172,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3260 u111 111),Z7375,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7552,(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R Z4174 u56 56),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1534 93),Z5023,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2381 u126 126),Z6264,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z178,Z3581,Z7773,Z178⟩,⟨Z1107,Z4530,Z1107,Z1107⟩,⟨Z1799,(R Z5183 u56 56),Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6564,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3818,Z380,Z380⟩,⟨Z1242,(R Z4757 u8 8),Z1242,Z1242⟩,⟨Z1976,Z5618,Z1976,Z1976⟩,⟨Z2817,Z6840,Z2817,Z2817⟩⟩,⟨⟨(R u79 Z550 79),(R Z4030 u8 8),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1411,(R Z4884 u8 8),Z1411,Z1411⟩,⟨Z2209,(R Z5853 u56 56),Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z7240,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3370,Z7638,(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z4351,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5095,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2493 49),Z6392,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,Z7846,(R u65 Z233 65)⟩,⟨Z1144,(R Z4576 u56 56),Z1144,Z1144⟩,⟨(R u108 Z1846 108),Z5463,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,Z6628,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R Z4808 u8 8),Z1307,Z1307⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨Z2869,Z6862,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z582 16),Z4070,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,Z4915,Z1445,Z1445⟩,⟨(R u108 Z2269 108),Z6012,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7269,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,Z7692,(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),Z4426,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5122,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6452,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3696,Z286,Z286⟩,⟨Z1170,Z4675,Z1170,Z1170⟩,⟨Z1871,(R Z5528 u56 56),Z1871,Z1871⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6708,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z485,Z3955,Z485,Z485⟩,⟨Z1349,(R Z4831 u8 8),Z1349,Z1349⟩,⟨Z2071,Z5718,Z2071,Z2071⟩,⟨Z2887,Z7011,Z2887,Z2887⟩⟩,⟨⟨Z714,Z4103,Z714,Z714⟩,⟨(R u29 Z1473 29),Z4968,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6100,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7354,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,Z7733,(R u65 Z118 65)⟩,⟨(R u84 Z1038 84),Z4472,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1755,Z5151,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6516,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z3756,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4736 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1948,(R Z5583 u56 56),Z1948,Z1948⟩,⟨Z2773,Z6774,Z2773,Z2773⟩⟩,⟨⟨Z506,(R Z4003 u8 8),Z506,Z506⟩,⟨Z1374,(R Z4853 u8 8),Z1374,Z1374⟩,⟨(R Z2157 u44 44),(R Z5757 u56 56),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z2965 62),Z7178,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z796 16),Z4143,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1500,Z4991,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6188,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 Z3267 62),Z7386,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z7573,(R u65 Z24 65)⟩,⟨(R u84 Z923 84),Z4188,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),Z5037,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6284,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z184 84),Z3589,Z7803,(R u84 Z184 84)⟩,⟨Z1116,Z4535,Z1116,Z1116⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6584,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,⟨(R u84 Z1246 84),(R Z4762 u8 8),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u103 Z2009 103),(R Z5634 u56 56),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2821 103),Z6845,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4035 u8 8) u56 56),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1416,(R (R Z4890 u8 8) u56 56),Z1416,Z1416⟩,⟨(R Z2213 u44 44),Z5964,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z3035 124),Z7248,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,Z7643,(R u1 Z42 1)⟩,⟨(R u84 Z970 84),(R Z4356 u56 56),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1623 16),Z5101,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2497 49),Z6404,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z264,Z3647,Z264,Z264⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨Z1851,Z5476,Z1851,Z1851⟩,⟨(R (R Z2652 u20 20) u60 60),Z6668,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R Z4814 u8 8),Z1321,Z1321⟩,⟨(R u103 Z2057 103),Z5679,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2873,Z6875,Z2873,Z2873⟩⟩,⟨⟨(R u108 Z600 108),Z4076,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1449 124),Z4952,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2275 108),Z6028,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7285,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,Z7697,(R u1 Z90 1)⟩,⟨(R u84 Z1026 84),Z4432,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5131,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6472,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3713,Z290,Z290⟩,⟨Z1184,Z4692,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6753,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,(R Z3978 u8 8),Z491,Z491⟩,⟨Z1355,(R Z4837 u8 8),Z1355,Z1355⟩,⟨Z2082,Z5724,Z2082,Z2082⟩,⟨Z2891,Z7087,Z2891,Z2891⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4108 u56 56),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4973,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),Z6132,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7359,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,Z7740,(R u65 Z128 65)⟩,⟨Z1042,Z4494,Z1042,Z1042⟩,⟨Z1761,Z5158,Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6528,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3763,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1229,(R Z4740 u8 8),Z1229,Z1229⟩,⟨Z1957,(R Z5594 u56 56),Z1957,Z1957⟩,⟨(R Z2782 u126 126),Z6813,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z510,(R Z4008 u8 8),Z510,Z510⟩,⟨Z1383,(R Z4859 u8 8),Z1383,Z1383⟩,⟨(R u108 Z2164 108),(R Z5775 u56 56),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z2988 124),Z7183,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z830,Z4150,Z830,Z830⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z4998 u56 56),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2334 45),Z6204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3295 124),Z7493,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3300,Z7531,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4163,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5006,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6228,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z165 u20 20),Z3569,Z7747,(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),Z4514,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5172,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),Z6537,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3794,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1235,(R Z4746 u8 8),Z1235,Z1235⟩,⟨Z1968,Z5602,Z1968,Z1968⟩,⟨Z2805,Z6829,Z2805,Z2805⟩⟩,⟨⟨(R Z534 u15 15),(R Z4015 u8 8),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1396,(R Z4867 u8 8),Z1396,Z1396⟩,⟨(R u108 Z2178 108),(R Z5803 u56 56),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3020 u60 60),Z7217,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,Z7607,(R u65 Z29 65)⟩,⟨Z934,Z4328,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2472 108),Z6356,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z194,Z3613,Z7810,Z194⟩,⟨Z1127,Z4550,Z1127,Z1127⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6597,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z3853,Z398,Z398⟩,⟨(R u29 Z1266 29),(R Z4800 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2019 103),Z5653,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),Z6851,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z568,Z4050,Z568,Z568⟩,⟨(R (R Z1438 u20 20) u60 60),Z4906,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2223 108),Z5988,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3080 124),Z7256,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3428,Z7663,(R u65 Z63 65)⟩,⟨Z988,Z4380,Z988,Z988⟩,⟨Z1645,Z5110,Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3672,Z275,Z275⟩,⟨Z1157,(R Z4608 u56 56),Z1157,Z1157⟩,⟨Z1857,(R Z5505 u56 56),Z1857,Z1857⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6684,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,⟨Z1330,(R Z4821 u8 8),Z1330,Z1330⟩,⟨(R u103 Z2063 103),Z5701,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2880,Z6951,Z2880,Z2880⟩⟩,⟨⟨(R Z612 u80 80),Z4084,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4959,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6068,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7323,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z7707,(R u1 Z101 1)⟩,⟨(R u84 Z1031 84),Z4450,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1723,Z5139,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6485,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z3722,Z295,Z295⟩,⟨Z1196,Z4706,Z1196,Z1196⟩,⟨Z1925,Z5554,Z1925,Z1925⟩,⟨(R u62 Z2752 62),Z6759,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z498,(R Z3992 u8 8),Z498,Z498⟩,⟨Z1360,(R Z4843 u8 8),Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z5738,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z7129,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4132,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1489 93),Z4980,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3237 u61 61),Z7371,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3310,Z7543,(R u1 Z11 1)⟩,⟨(R Z904 u20 20),Z4170,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1529 93),Z5016,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6252,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,Z3577,Z7766,Z174⟩,⟨Z1095,Z4526,Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z5178,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z6556,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1239 84),(R Z4754 u8 8),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1973,Z5611,Z1973,Z1973⟩,⟨(R (R Z2812 u39 39) u56 56),Z6834,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4024 u8 8),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1408,(R (R Z4872 u8 8) u56 56),Z1408,Z1408⟩,⟨Z2187,(R Z5813 u56 56),Z2187,Z2187⟩,⟨(R u124 Z3028 124),Z7233,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,Z7626,(R u65 Z34 65)⟩,⟨(R Z957 u20 20),Z4343,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),Z5089,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6372,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,Z7835,(R u65 Z226 65)⟩,⟨Z1140,Z4563,Z1140,Z1140⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6616,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3857,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),(R Z4804 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5658,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2835,Z6858,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z576 16),Z4063,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1442,Z4910,Z1442,Z1442⟩,⟨Z2231,Z5996,Z2231,Z2231⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7262,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7688,(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R Z4406 u56 56),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1656 u80 80),Z5117,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3689,Z282,Z282⟩,⟨Z1165,Z4656,Z1165,Z1165⟩,⟨(R u108 Z1862 108),Z5522,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 Z2671 124),Z6696,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1345,(R Z4827 u8 8),Z1345,Z1345⟩,⟨Z2068,Z5712,Z2068,Z2068⟩,⟨Z2884,Z6991,Z2884,Z2884⟩⟩,⟨⟨Z671,Z4095,Z671,Z671⟩,⟨(R u124 Z1458 124),Z4965,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6088,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7345,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z7725,(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),(R Z4455 u56 56),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1737,(R Z5144 u56 56),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6500,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z3737,Z299,Z299⟩,⟨Z1201,(R Z4719 u56 56),Z1201,Z1201⟩,⟨Z1943,(R Z5573 u56 56),Z1943,Z1943⟩,⟨Z2764,Z6770,Z2764,Z2764⟩⟩,⟨⟨Z502,(R Z3999 u8 8),Z502,Z502⟩,⟨Z1368,(R Z4849 u8 8),Z1368,Z1368⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨(R u62 Z2952 62),Z7165,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u16 Z789 16),Z4139,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1495 93),Z4986,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u111 111),Z7376,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7559,(R u65 Z21 65)⟩,⟨(R u84 Z920 84),(R Z4175 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1552 u126 126),Z5024,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3582,Z7775,(R u84 Z179 84)⟩,⟨Z1108,Z4531,Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z5186,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),Z6568,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z382,Z3821,Z382,Z382⟩,⟨Z1243,(R Z4758 u8 8),Z1243,Z1243⟩,⟨(R u103 Z2004 103),(R Z5621 u56 56),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2818,Z6842,Z2818,Z2818⟩⟩,⟨⟨(R u79 Z551 79),(R Z4031 u8 8),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R (R Z4885 u8 8) u56 56),Z1412,Z1412⟩,⟨(R Z2210 u44 44),(R Z5865 u56 56),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3032 124),Z7242,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,Z7640,(R u1 Z38 1)⟩,⟨(R u84 Z967 84),Z4352,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),Z5096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z6396,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3639,Z7848,(R Z244 u77 77)⟩,⟨Z1145,Z4588,Z1145,Z1145⟩,⟨Z1847,Z5464,Z1847,Z1847⟩,⟨Z2628,Z6656,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,(R (R Z4809 u8 8) u56 56),Z1309,Z1309⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨Z2870,Z6869,Z2870,Z2870⟩⟩,⟨⟨Z593,Z4071,Z593,Z593⟩,⟨(R u124 Z1446 124),Z4916,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2270 108),Z6016,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3089 124),Z7278,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3471,Z7693,(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),Z4427,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5123 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6456,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z3707,Z287,Z287⟩,⟨Z1172,Z4676,Z1172,Z1172⟩,⟨(R u45 Z1880 45),Z5532,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),Z6712,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,(R Z3974 u8 8),Z486,Z486⟩,⟨Z1350,(R Z4832 u8 8),Z1350,Z1350⟩,⟨Z2072,Z5719,Z2072,Z2072⟩,⟨Z2888,Z7029,Z2888,Z2888⟩⟩,⟨⟨Z715,Z4104,Z715,Z715⟩,⟨(R u29 Z1475 29),Z4969,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z6120,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7356,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,Z7735,(R u65 Z125 65)⟩,⟨(R u84 Z1039 84),Z4476,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1756,Z5152,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6520,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3758,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4737 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1949,Z5587,Z1949,Z1949⟩,⟨Z2776,Z6798,Z2776,Z2776⟩⟩,⟨⟨Z507,(R Z4004 u8 8),Z507,Z507⟩,⟨Z1375,(R Z4854 u8 8),Z1375,Z1375⟩,⟨(R Z2158 u44 44),Z5769,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2970 u60 60),Z7179,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),Z4146,(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨(R u29 Z1501 29),Z4992,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6192,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 Z3268 62),Z7387,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z7578,(R u65 Z25 65)⟩,⟨(R u84 Z924 84),Z4318,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1557 29),(R Z5038 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2444 16),Z6288,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z185,Z3591,Z7806,Z185⟩,⟨Z1117,Z4536,Z1117,Z1117⟩,⟨Z1819,Z5433,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6588,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3847,Z389,Z389⟩,⟨Z1247,(R Z4763 u8 8),Z1247,Z1247⟩,⟨(R u103 Z2010 103),(R Z5639 u56 56),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2822,Z6846,Z2822,Z2822⟩⟩,⟨⟨Z562,(R (R Z4036 u8 8) u56 56),Z562,Z562⟩,⟨Z1419,(R Z4893 u8 8),Z1419,Z1419⟩,⟨(R Z2214 u44 44),Z5968,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3037,Z7249,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,Z7644,(R u1 Z43 1)⟩,⟨(R u84 Z971 84),Z4368,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1624,Z5103,Z1624,Z1624⟩,⟨(R u49 Z2499 49),Z6408,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z267,Z3649,Z267,Z267⟩,⟨Z1149,Z4603,Z1149,Z1149⟩,⟨(R u108 Z1852 108),(R Z5477 u56 56),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6672,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R Z4815 u8 8),Z1322,Z1322⟩,⟨(R u103 Z2058 103),(R Z5689 u56 56),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2874,Z6876,Z2874,Z2874⟩⟩,⟨⟨(R u108 Z601 108),Z4078,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u84 Z1450 84),Z4953,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6036,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3093 124),Z7286,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7699,(R u1 Z91 1)⟩,⟨(R u84 Z1027 84),Z4435,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5133,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6476,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3715,Z291,Z291⟩,⟨Z1190,(R Z4693 u56 56),Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R Z5538 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6754,Z2731,Z2731⟩⟩,⟨⟨Z492,(R Z3979 u8 8),Z492,Z492⟩,⟨Z1356,(R Z4838 u8 8),Z1356,Z1356⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨Z2892,Z7099,Z2892,Z2892⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4118,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z4974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),Z6136,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3216,Z7360,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,Z7742,(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4495,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5159,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6529,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1231,(R Z4741 u8 8),Z1231,Z1231⟩,⟨Z1961,Z5597,Z1961,Z1961⟩,⟨(R Z2784 u126 126),Z6819,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z511,(R Z4010 u8 8),Z511,Z511⟩,⟨Z1384,(R Z4861 u8 8),Z1384,Z1384⟩,⟨Z2171,(R Z5779 u56 56),Z2171,Z2171⟩,⟨(R Z2997 u126 126),Z7184,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4154,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5001,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6212,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3296 124),Z7501,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3307 124),Z7540,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4164,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5007,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2356 109),Z6232,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3570,Z7754,(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),Z4516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5173,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z6540,Z2574,Z2574⟩⟩,⟨⟨(R u79 Z340 79),Z3795,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,(R (R Z4747 u8 8) u56 56),Z1236,Z1236⟩,⟨Z1969,Z5603,Z1969,Z1969⟩,⟨(R (R Z2808 u39 39) u56 56),Z6830,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z536,(R Z4016 u8 8),Z536,Z536⟩,⟨Z1402,(R Z4869 u8 8),Z1402,Z1402⟩,⟨Z2179,Z5806,Z2179,Z2179⟩,⟨(R Z3021 u60 60),Z7228,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7608,(R u65 Z30 65)⟩,⟨Z936,Z4329,Z936,Z936⟩,⟨(R u93 Z1581 93),(R Z5047 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2473 108),Z6360,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,Z7811,(R u1 Z195 1)⟩,⟨Z1133,Z4551,Z1133,Z1133⟩,⟨Z1828,(R Z5450 u56 56),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6600,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3854,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1267 29),(R Z4801 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),Z5654,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6853,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z570 16),Z4051,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4907,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2224 108),Z5989,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7257,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,Z7679,(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),Z4402,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1653 u80 80),(R Z5111 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3674,Z276,Z276⟩,⟨Z1158,Z4619,Z1158,Z1158⟩,⟨(R u108 Z1858 108),Z5510,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 Z2665 124),Z6685,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,⟨Z1333,(R (R Z4822 u8 8) u56 56),Z1333,Z1333⟩,⟨(R u103 Z2064 103),(R Z5704 u56 56),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2881,Z6971,Z2881,Z2881⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4087,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z4960,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6072,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7324,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7711,(R u1 Z102 1)⟩,⟨(R u84 Z1032 84),Z4451,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1733,Z5141,Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6488,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3724,Z296,Z296⟩,⟨Z1197,Z4707,Z1197,Z1197⟩,⟨Z1936,(R Z5555 u56 56),Z1936,Z1936⟩,⟨(R u62 Z2754 62),Z6766,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z499,(R Z3994 u8 8),Z499,Z499⟩,⟨Z1362,(R Z4844 u8 8),Z1362,Z1362⟩,⟨(R u109 Z2121 109),(R Z5739 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z7147,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4134,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z4981,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6164,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3258 u111 111),Z7372,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u126 126),Z7544,(R u1 Z18 1)⟩,⟨(R Z905 u20 20),Z4171,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5017 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6256,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3578,Z7770,(R u84 Z175 84)⟩,⟨Z1102,Z4527,Z1102,Z1102⟩,⟨(R u103 Z1797 103),(R Z5179 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3811,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u84 Z1240 84),(R Z4755 u8 8),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1974,Z5612,Z1974,Z1974⟩,⟨Z2815,Z6836,Z2815,Z2815⟩⟩,⟨⟨(R u79 Z544 79),(R Z4027 u8 8),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1409,(R Z4875 u8 8),Z1409,Z1409⟩,⟨Z2189,(R Z5843 u56 56),Z2189,Z2189⟩,⟨(R u124 Z3029 124),Z7238,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z7633,Z35⟩,⟨(R Z958 u20 20),Z4347,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5090,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2491 49),Z6380,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7844,(R u65 Z227 65)⟩,⟨Z1142,Z4568,Z1142,Z1142⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3861,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),(R Z4806 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5659 u56 56),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2867,Z6860,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z577 16),Z4064,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1443 124),Z4911,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2235,Z6000,Z2235,Z2235⟩,⟨(R u124 Z3085 124),Z7266,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z7689,(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),Z4420,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1657 u80 80),Z5118,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2513 113),Z6448,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,Z3691,Z284,Z284⟩,⟨Z1167,(R Z4659 u56 56),Z1167,Z1167⟩,⟨(R u108 Z1864 108),Z5526,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6700,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z482,Z3886,Z482,Z482⟩,⟨Z1347,(R Z4828 u8 8),Z1347,Z1347⟩,⟨Z2069,(R Z5713 u56 56),Z2069,Z2069⟩,⟨Z2885,Z7000,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z682 16),Z4099,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z4966,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6092,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7347,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,Z7730,(R u65 Z116 65)⟩,⟨(R u84 Z1036 84),Z4470,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1749,Z5147,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6504,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1203,(R Z4720 u56 56),Z1203,Z1203⟩,⟨Z1945,(R Z5577 u56 56),Z1945,Z1945⟩,⟨Z2770,Z6771,Z2770,Z2770⟩⟩,⟨⟨Z503,(R Z4000 u8 8),Z503,Z503⟩,⟨Z1369,(R Z4850 u8 8),Z1369,Z1369⟩,⟨Z2136,(R Z5749 u56 56),Z2136,Z2136⟩,⟨(R u62 Z2953 62),Z7166,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u16 Z790 16),Z4140,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1497 93),(R Z4987 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6184,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3263 u111 111),Z7383,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z7567,(R u65 Z22 65)⟩,⟨(R u84 Z921 84),Z4186,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,(R Z5025 u56 56),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6276,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3585,Z7782,(R u84 Z181 84)⟩,⟨Z1111,Z4532,Z1111,Z1111⟩,⟨(R u103 Z1809 103),(R Z5189 u56 56),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),Z6572,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨(R u84 Z1244 84),(R Z4759 u8 8),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2006 103),Z5624,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2819 103),Z6843,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4032 u8 8),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,(R Z4888 u8 8),Z1413,Z1413⟩,⟨(R Z2211 u44 44),Z5956,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3033 124),Z7245,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,Z7641,(R u1 Z39 1)⟩,⟨(R u84 Z968 84),(R Z4354 u56 56),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5097,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2495 49),Z6400,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨Z1146,Z4595,Z1146,Z1146⟩,⟨Z1848,Z5468,Z1848,Z1848⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6660,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R Z4812 u8 8),Z1315,Z1315⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5668 u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2871,Z6872,Z2871,Z2871⟩⟩,⟨⟨Z594,Z4074,Z594,Z594⟩,⟨(R u84 Z1447 84),(R Z4917 u56 56),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6020,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7280,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z7694,Z88⟩,⟨(R u84 Z1024 84),Z4428,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5127,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6460,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3708,Z288,Z288⟩,⟨Z1180,(R Z4679 u56 56),Z1180,Z1180⟩,⟨(R Z1894 u39 39),Z5535,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),Z6743,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,(R Z3975 u8 8),Z488,Z488⟩,⟨Z1353,(R Z4833 u8 8),Z1353,Z1353⟩,⟨Z2075,Z5720,Z2075,Z2075⟩,⟨Z2889,Z7030,Z2889,Z2889⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4106 u56 56),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z4970,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6124,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7357,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7736,(R u65 Z126 65)⟩,⟨(R u84 Z1040 84),Z4487,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1759,(R Z5153 u56 56),Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6521,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z3759,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4738 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1951,Z5591,Z1951,Z1951⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨Z508,(R Z4006 u8 8),Z508,Z508⟩,⟨Z1380,(R (R Z4855 u8 8) u56 56),Z1380,Z1380⟩,⟨(R Z2159 u44 44),(R Z5770 u56 56),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2976 124),Z7180,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z4147,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u29 Z1502 29),Z4993,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6196,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3274,Z7390,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z7583,(R u65 Z26 65)⟩,⟨(R u84 Z925 84),Z4319,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1564 29),Z5041,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2445 16),Z6292,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u84 Z186 84),Z3594,Z7807,(R u84 Z186 84)⟩,⟨Z1119,(R Z4538 u56 56),Z1119,Z1119⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3848,Z391,Z391⟩,⟨Z1251,(R (R Z4764 u8 8) u56 56),Z1251,Z1251⟩,⟨(R u103 Z2013 103),(R Z5643 u56 56),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),Z6847,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z565,(R Z4046 u8 8),Z565,Z565⟩,⟨Z1425,(R (R Z4894 u8 8) u56 56),Z1425,Z1425⟩,⟨Z2215,Z5976,Z2215,Z2215⟩,⟨Z3042,Z7251,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z7646,(R u1 Z44 1)⟩,⟨(R u84 Z972 84),Z4374,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u16 Z1625 16),Z5104,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3651,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1152,Z4604,Z1152,Z1152⟩,⟨(R u108 Z1853 108),(R Z5490 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6676,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z455 u77 77),Z3878,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1323,(R Z4817 u8 8),Z1323,Z1323⟩,⟨(R u103 Z2059 103),Z5692,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2875,Z6877,Z2875,Z2875⟩⟩,⟨⟨(R u108 Z606 108),Z4079,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1451,Z4954,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6048,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7291,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7702,(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),Z4443,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5134 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6480,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3716,Z292,Z292⟩,⟨Z1192,(R Z4694 u56 56),Z1192,Z1192⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5541,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6755,Z2734,Z2734⟩⟩,⟨⟨Z495,(R Z3980 u8 8),Z495,Z495⟩,⟨Z1357,(R Z4839 u8 8),Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z5733,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7110,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z722 u77 77),Z4119,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1485 93),(R Z4975 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),Z6140,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3233 u61 61),Z7361,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,Z7743,(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),Z4496,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1763,Z5160,Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6532,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3773,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u84 Z1232 84),(R Z4742 u8 8),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨(R Z2785 u126 126),Z6820,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,(R Z4011 u8 8),Z512,Z512⟩,⟨Z1385,(R Z4862 u8 8),Z1385,Z1385⟩,⟨(R u108 Z2173 108),Z5782,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2999,Z7186,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4155,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5002,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6216,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3297 124),Z7504,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3308 124),Z7541,(R u1 Z6 1)⟩,⟨Z883,Z4166,Z883,Z883⟩,⟨(R u93 Z1527 93),(R Z5008 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6244,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3572,Z7757,(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1083 93),Z4518,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R Z5174 u56 56),Z1789,Z1789⟩,⟨Z2575,Z6548,Z2575,Z2575⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3797,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1237,(R Z4750 u8 8),Z1237,Z1237⟩,⟨Z1971,(R Z5604 u56 56),Z1971,Z1971⟩,⟨(R (R Z2810 u39 39) u56 56),Z6831,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4022 u8 8),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1406,(R Z4870 u8 8),Z1406,Z1406⟩,⟨Z2180,(R Z5807 u56 56),Z2180,Z2180⟩,⟨(R Z3023 u60 60),Z7229,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7618,(R u65 Z31 65)⟩,⟨Z953,Z4331,Z953,Z953⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5050,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u108 Z2478 108),Z6364,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z218,Z3615,Z7833,Z218⟩,⟨Z1134,Z4552,Z1134,Z1134⟩,⟨Z1830,Z5455,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6608,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3855,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),(R Z4802 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5656,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u103 Z2832 103),Z6855,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4052,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1440,Z4908,Z1440,Z1440⟩,⟨(R u108 Z2225 108),Z5992,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3082 124),Z7259,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7680,(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z4403,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1654,Z5114,Z1654,Z1654⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,Z3675,Z277,Z277⟩,⟨Z1160,Z4651,Z1160,Z1160⟩,⟨(R u108 Z1859 108),(R Z5517 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2667 84),Z6688,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,⟨Z1336,(R Z4825 u8 8),Z1336,Z1336⟩,⟨(R u103 Z2065 103),Z5710,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2882,Z6974,Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4088,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1456 84),Z4961,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6080,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3100 124),Z7326,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,Z7718,(R u1 Z103 1)⟩,⟨(R u84 Z1033 84),Z4452,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1735,Z5142,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6492,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z3733,Z297,Z297⟩,⟨Z1198,Z4708,Z1198,Z1198⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z6768,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z500,(R Z3996 u8 8),Z500,Z500⟩,⟨Z1363,(R (R Z4845 u8 8) u56 56),Z1363,Z1363⟩,⟨(R u109 Z2122 109),Z5742,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z7148,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4136,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1492 93),Z4982,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6168,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z7373,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7545,(R u65 Z19 65)⟩,⟨(R Z906 u20 20),Z4172,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5022,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6260,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z176,Z3579,Z7771,Z176⟩,⟨Z1105,Z4528,Z1105,Z1105⟩,⟨(R u103 Z1798 103),Z5182,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z6561,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3813,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1241,(R Z4756 u8 8),Z1241,Z1241⟩,⟨Z1975,(R Z5613 u56 56),Z1975,Z1975⟩,⟨(R u103 Z2816 103),Z6839,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4028 u8 8),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1410,(R Z4883 u8 8),Z1410,Z1410⟩,⟨Z2203,Z5846,Z2203,Z2203⟩,⟨(R u124 Z3030 124),Z7239,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,Z7635,(R u1 Z36 1)⟩,⟨(R Z959 u20 20),Z4350,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),Z5091,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6384,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7845,(R u65 Z232 65)⟩,⟨Z1143,Z4572,Z1143,Z1143⟩,⟨Z1845,(R Z5460 u56 56),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6624,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1304,(R Z4807 u8 8),Z1304,Z1304⟩,⟨(R (R u103 Z2029 103) u111 111),Z5662,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2868,Z6861,Z2868,Z2868⟩⟩,⟨⟨Z579,Z4066,Z579,Z579⟩,⟨(R u84 Z1444 84),Z4912,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2241 u111 111),Z6008,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7267,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,Z7691,(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z4422,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1658 u80 80),Z5120,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2514 113),Z6449,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3694,Z285,Z285⟩,⟨Z1169,Z4671,Z1169,Z1169⟩,⟨Z1867,Z5527,Z1867,Z1867⟩,⟨(R u84 Z2673 84),Z6704,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z483,Z3899,Z483,Z483⟩,⟨Z1348,(R Z4829 u8 8),Z1348,Z1348⟩,⟨Z2070,Z5716,Z2070,Z2070⟩,⟨Z2886,Z7001,Z2886,Z2886⟩⟩,⟨⟨Z696,Z4102,Z696,Z696⟩,⟨(R u29 Z1471 29),Z4967,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2290 108),Z6096,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u62 Z3169 62),Z7353,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,Z7731,(R u65 Z117 65)⟩,⟨(R u84 Z1037 84),Z4471,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1750,Z5150,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6512,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3739,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4733 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1946,Z5580,Z1946,Z1946⟩,⟨Z2772,Z6773,Z2772,Z2772⟩⟩,⟨⟨Z504,(R Z4002 u8 8),Z504,Z504⟩,⟨Z1370,(R Z4852 u8 8),Z1370,Z1370⟩,⟨Z2156,Z5756,Z2156,Z2156⟩,⟨(R u62 Z2964 62),Z7177,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u16 Z793 16),Z4142,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4990,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2329,Z6185,Z2329,Z2329⟩,⟨Z3264,Z7384,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,Z7570,(R u65 Z23 65)⟩,⟨(R u84 Z922 84),Z4187,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),Z5028,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6280,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3586,Z7789,(R u84 Z183 84)⟩,⟨Z1114,Z4534,Z1114,Z1114⟩,⟨Z1815,(R Z5427 u56 56),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6580,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z3825,Z385,Z385⟩,⟨(R u84 Z1245 84),(R Z4761 u8 8),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2007 103),Z5633,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2820,Z6844,Z2820,Z2820⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4034 u8 8) u56 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,(R Z4889 u8 8),Z1414,Z1414⟩,⟨(R Z2212 u44 44),Z5960,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3034 124),Z7247,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7642,(R u1 Z41 1)⟩,⟨(R u84 Z969 84),(R Z4355 u56 56),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1606,(R Z5098 u56 56),Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6401,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z255,Z3645,Z255,Z255⟩,⟨Z1147,Z4599,Z1147,Z1147⟩,⟨(R u108 Z1849 108),Z5472,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6664,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,(R Z4813 u8 8),Z1316,Z1316⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5676 u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2872,Z6874,Z2872,Z2872⟩⟩,⟨⟨(R u108 Z595 108),Z4075,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4920,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6024,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3091 124),Z7284,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7696,(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),Z4430,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5129,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6464,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,⟨Z1181,Z4691,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5536,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z6748,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R Z3976 u8 8),Z489,Z489⟩,⟨Z1354,(R (R Z4834 u8 8) u56 56),Z1354,Z1354⟩,⟨Z2076,(R Z5721 u56 56),Z2076,Z2076⟩,⟨Z2890,Z7043,Z2890,Z2890⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4107 u56 56),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1478 29),Z4972,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2305 45),Z6128,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7358,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z7738,(R u65 Z127 65)⟩,⟨(R u84 Z1041 84),Z4492,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1760,Z5156,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6524,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u84 Z1228 84),(R Z4739 u8 8),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1956,Z5592,Z1956,Z1956⟩,⟨(R Z2781 u126 126),Z6809,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z509,(R Z4007 u8 8),Z509,Z509⟩,⟨Z1382,(R Z4858 u8 8),Z1382,Z1382⟩,⟨(R Z2162 u44 44),Z5774,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z2987 124),Z7182,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u15 15) 16),Z4148,(R u16 (R (R Z801 u8 8) u15 15) 16),(R u16 (R (R Z801 u8 8) u15 15) 16)⟩,⟨(R u29 Z1503 29),Z4997,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6200,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u62 Z3280 62),Z7391,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,Z7587,(R u65 Z27 65)⟩,⟨Z926,Z4326,Z926,Z926⟩,⟨(R u29 Z1566 29),Z5042,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2455 16),Z6352,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u84 Z187 84),Z3595,Z7808,(R u84 Z187 84)⟩,⟨Z1120,(R Z4539 u56 56),Z1120,Z1120⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6593,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3849,Z392,Z392⟩,⟨Z1254,(R Z4767 u8 8),Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z5646,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6848,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4047 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4897 u8 8),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2217 108),Z5980,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3051,Z7252,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,Z7654,(R u1 Z45 1)⟩,⟨Z979,Z4376,Z979,Z979⟩,⟨(R u16 Z1626 16),Z5108,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3668,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1154,(R Z4606 u56 56),Z1154,Z1154⟩,⟨Z1854,(R Z5495 u56 56),Z1854,Z1854⟩,⟨(R u124 Z2659 124),Z6680,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨Z1327,(R Z4819 u8 8),Z1327,Z1327⟩,⟨(R u103 Z2060 103),(R Z5694 u56 56),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2876,Z6901,Z2876,Z2876⟩⟩,⟨⟨(R u108 Z607 108),Z4080,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1452 124),Z4955,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6052,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7312,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7704,(R u1 Z99 1)⟩,⟨(R u84 Z1029 84),Z4444,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5137,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6481,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3718,Z293,Z293⟩,⟨Z1193,(R Z4695 u56 56),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5546,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2742 62),Z6756,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z496,(R Z3990 u8 8),Z496,Z496⟩,⟨Z1358,(R Z4840 u8 8),Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R Z5734 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7118,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z767 79),Z4120,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1486 93),Z4978,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6148,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3234 u61 61),Z7362,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3563,Z7745,(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),(R Z4498 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5161 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6533,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 Z1233 84),(R Z4744 u8 8),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨(R Z2786 u126 126),Z6823,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z522,(R Z4012 u8 8),Z522,Z522⟩,⟨Z1386,(R Z4863 u8 8),Z1386,Z1386⟩,⟨(R u108 Z2176 108),(R Z5785 u56 56),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3011,Z7187,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4156,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5003,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6220,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3298,Z7514,Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35824 ok35824)
