import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s20794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264952078723155656732) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 91269867372582) (lf 31339370061863) (lf 31339370061863)) (lf 102762974726248130400632852) (lf 3326247)) (node (node (lf 110512261177481) (lf 963862685005758504) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688749) (lf 7305649318299359805448) (lf 62125695688749) (lf 62125695688749)) (lf 120960373571738) (lf 3342691)) (node (node (lf 1204243) (lf 123152819290158) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 666610813397794830) (lf 499763) (lf 499763)) (lf 1941613) (lf 810742501865848876)) (node (node (lf 10478164980977407000588) (lf 698134917183275016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745223) (lf 828752495148138532) (lf 57730333745223) (lf 57730333745223)) (lf 2072701) (lf 7379454313390888255504))) (node (node (node (lf 729663413244969092) (lf 963856089681149980) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 89464347826477860678582280) (lf 101165472284728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12617969311018801217558) (lf 3506485)) (node (node (lf 15944059559941) (lf 8265105207707556298792) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282388627) (lf 1098953083654111240) (lf 12282388627) (lf 12282388627)) (lf 16980353237) (lf 3441021)) (node (node (lf 954848892909928580) (lf 963869283820683316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 675621313334919188) (lf 4094074909) (lf 4094074909)) (lf 62129722695729) (lf 1008906383028650038)) (node (node (lf 1302673) (lf 666609718919331852) (lf 1302673) (lf 1302673)) (node (lf 15638012041) (lf 1044926379994775590) (lf 15638012041) (lf 15638012041)) (lf 3293443) (lf 8264952072126085890064))) (node (node (node (lf 1220741) (lf 1008893184392413214) (lf 1220741) (lf 1220741)) (node (lf 3154468875) (lf 1099008061853302892) (lf 3154468875) (lf 3154468875)) (lf 5973401673) (lf 3260743)) (node (node (lf 7527046286980976582788) (lf 900814490990870572) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424759956) (lf 9003056017858387312648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1990885) (lf 954842291477438480)) (node (node (lf 100615985488007) (lf 9298122883533751631926) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 8560181044298291658772) (lf 4228309023) (lf 4228309023)) (lf 7852564533) (lf 963886874261880899)) (node (node (lf 29140078338053) (lf 891797947900542990) (lf 29140078338053) (lf 29140078338053)) (node (lf 14832738445) (lf 1099008059235991600) (lf 14832738445) (lf 14832738445)) (lf 3293455) (lf 954842293356625936))) (node (node (node (lf 13355786375) (lf 8265060166213724373022) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 666607514862911496) (lf 130304812884133) (lf 130304812884133)) (lf 778333) (lf 3539285)) (node (node (lf 44531361898505) (lf 1135006070465789998) (lf 44531361898505) (lf 44531361898505)) (node (lf 828762948696850582) (lf 9002749775282748817420) (lf 828762948696850582) (lf 828762948696850582)) (lf 2007269) (lf 1008895937198424092)) (node (node (lf 5972860937) (lf 963882477960216652) (lf 5972860937) (lf 5972860937)) (node (lf 125358017413252) (lf 1098960780235505686) (lf 125358017413252) (lf 125358017413252)) (lf 1990839) (lf 6641530507245635469328)) (node (node (lf 25841275035655) (lf 85222217875478) (lf 25841275035655) (lf 25841275035655)) (lf 62127843385361) (lf 3490077) (lf 756690506821730332)))) (node (node (node (node (lf 90119) (lf 819740901605031964) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 972868789379727398) (lf 57728185999399) (lf 57728185999399)) (lf 14564368595) (lf 3457325)) (node (node (lf 900812294115631238) (lf 7896026211044618059816) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 26941055115281) (lf 747672308155727880) (lf 26941055115281) (lf 26941055115281)) (lf 6510321693) (lf 3342697)) (node (node (lf 14161191059) (lf 819754095744565300) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 738668409583337486) (lf 1007679) (lf 1007679)) (lf 68726792233005) (lf 1008900885470511148)) (node (node (lf 10537312397) (lf 738675560167014408) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852041) (lf 1098968476816900132) (lf 48933703852041) (lf 48933703852041)) (lf 139104664527069) (lf 9297915697060171284496))) (node (node (node (lf 2483101701) (lf 1134992876326748188) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 972886381565771846) (lf 128104447402121) (lf 128104447402121)) (lf 14564384979) (lf 3424567)) (node (node (lf 42334217805837) (lf 9298167911833444024360) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 8560117987306438590472) (lf 64324987297813) (lf 64324987297813)) (lf 16980353181) (lf 3383707)) (node (node (lf 1237015) (lf 1135006070466281524) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 8707601874500905631764) (lf 8389107741) (lf 8389107741)) (lf 7584161873) (lf 918844280247222339)) (node (node (lf 1843345) (lf 76974068727820) (lf 1843345) (lf 1843345)) (node (lf 13758980235) (lf 1044926379995037734) (lf 13758980235) (lf 13758980235)) (lf 3514795) (lf 8264961079325340647440))) (node (node (node (lf 1543577607) (lf 8264952079822667284510) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 630578717843881992) (lf 1417261) (lf 1417261)) (lf 6510288981) (lf 3424585)) (node (node (lf 25840603766799) (lf 918828889500385324) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 6051198665889813790732) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 1134996725959720976)) (node (node (lf 963857191810515078) (lf 7822338331533634011208) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 581699) (lf 8560262109091584475156) (lf 581699) (lf 581699)) (lf 139104664576181) (lf 1008923970718318659)) (node (node (lf 88255274414891845003001860) (lf 1062934733740933134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729743) (lf 1044936275599687736) (lf 13624729743) (lf 13624729743)) (lf 3457297) (lf 9298122862643030704144))) (node (node (node (lf 11208417415) (lf 954849989938020382) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 8559955857719852957704) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 778323) (lf 3539287)) (node (node (lf 44533509398541) (lf 100063074762798) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655861) (lf 972854491231944716) (lf 3825655861) (lf 3825655861)) (lf 7047274535) (lf 1134992876326379548)) (node (node (lf 1261056277933637640) (lf 1135019264605814860) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12027664485213765386246) (lf 972859988790345750) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 958553) (lf 9297861653864642740240)) (node (node (lf 88858040197222780681601030) (lf 1044920335768289302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 101553901350691461164236816) (lf 3440927) (lf 7379472334386467536924)))) (node (node (node (node (lf 1204357) (lf 9298059818845317169180) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 108862053597232) (lf 57727649128485) (lf 57727649128485)) (lf 134704738771093) (lf 3457327)) (node (node (lf 11476770955) (lf 7822320299542938452008) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 8560036922513145774088) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 8389369933) (lf 3457393)) (node (node (lf 1946329107) (lf 7822338320538517733428) (lf 1946329107) (lf 1946329107)) (node (lf 1548459) (lf 1044913185855242254) (lf 1548459) (lf 1548459)) (lf 130307497500845) (lf 1135001675037114412)) (node (node (lf 10551960965571011592206) (lf 891797947497889800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14564270279) (lf 8560181053094384680996) (lf 14564270279) (lf 14564270279)) (lf 1139544861982818492) (lf 774698308261478416))) (node (node (node (lf 9463472261) (lf 8264898036627138740254) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 118757658394704) (lf 128105521160329) (lf 128105521160329)) (lf 14430036119) (lf 3440955)) (node (node (lf 112711552868493) (lf 7527082324569524437036) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 8560181037701221892104) (lf 101716973740197) (lf 101716973740197)) (lf 6376054815) (lf 711647910458277904)) (node (node (lf 5838725143) (lf 7822338321638029361206) (lf 5838725143) (lf 5838725143)) (node (lf 2072765) (lf 81369229557780) (lf 2072765) (lf 2072765)) (lf 13577312604388730732592) (lf 109958679560259)) (node (node (lf 319523) (lf 972862741059141644) (lf 319523) (lf 319523)) (node (lf 12249124504285802504266) (lf 1062950674377408560) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 3211529) (lf 7822320286348798918672))) (node (node (node (lf 2617368583) (lf 8264961087021922041886) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 8559919828922833928200) (lf 59926672416781) (lf 59926672416781)) (lf 729161) (lf 3457357)) (node (node (lf 10671480971) (lf 8265105209906579554348) (lf 10671480971) (lf 10671480971)) (node (lf 11437233557518980268054) (lf 7969660049559096819724) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7852564517) (lf 774708756574732316)) (node (node (lf 7896026205551422750854) (lf 9298113886230101524552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369609417) (lf 738672807629848598) (lf 15369609417) (lf 15369609417)) (lf 139104664330421) (lf 1135030259721961507)) (node (node (lf 125905692598437) (lf 81372115238932) (lf 125905692598437) (lf 125905692598437)) (node (lf 53331750395977) (lf 8560262136579375169606) (lf 53331750395977) (lf 53331750395977)) (lf 3408153) (lf 6198817663272125448220))) (node (node (node (lf 2751602697) (lf 9298122870339612098590) (lf 2751602697) (lf 2751602697)) (node (lf 26941189316623) (lf 7305586267904576503816) (lf 26941189316623) (lf 26941189316623)) (lf 679963) (lf 3318163)) (node (node (lf 10035389090457605750796) (lf 1008918473160097838) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825639465) (lf 828739302619283468) (lf 3825639465) (lf 3825639465)) (lf 7584161833) (lf 86868935335966)) (node (node (lf 253979) (lf 9298167936022699835476) (lf 253979) (lf 253979)) (node (lf 14430052551) (lf 9003056025554968707094) (lf 14430052551) (lf 14430052551)) (lf 860249) (lf 6715326490739862650896)) (node (node (lf 92370185240710) (lf 90170355744804) (lf 92370185240710) (lf 92370185240710)) (lf 14430150867) (lf 3178789) (lf 9297933718055750565916)))) (node (node (node (node (lf 1335431) (lf 9298077833243826683932) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 129752774836272) (lf 31339370061833) (lf 31339370061833)) (lf 48934106488855) (lf 3195187)) (node (node (lf 1155085) (lf 918826690477129768) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 74772159791112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15101305037) (lf 3449251)) (node (node (lf 5704687637) (lf 8265096207105371308084) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 972855590743834638) (lf 1400987) (lf 1400987)) (lf 130307430383788) (lf 1008905279020490804)) (node (node (lf 10671546511) (lf 1062934733338279944) (lf 10671546511) (lf 10671546511)) (node (lf 119310502125705) (lf 8560262117887677497380) (lf 119310502125705) (lf 119310502125705)) (lf 925793) (lf 79172353769488))) (node (node (node (lf 10000375941) (lf 7527046288075924013086) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 1044953871208480856) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 5973401685) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 8264961094718503436332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 1098953083654373384) (lf 134702591025317) (lf 134702591025317)) (lf 15101296856) (lf 89619861717008)) (node (node (lf 47832447049751) (lf 9298077847537477845046) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 8560117993903508357140) (lf 12684992669) (lf 12684992669)) (lf 2007157) (lf 963882476215304259)) (node (node (lf 1400995) (lf 698140415144149006) (lf 1400995) (lf 1400995)) (node (lf 15906480331) (lf 129749620490288) (lf 15906480331) (lf 15906480331)) (lf 3195149) (lf 8265060158517142978576))) (node (node (node (lf 4765048839) (lf 7822320294045380313118) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 639585919246123016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 123709622493385) (lf 3391829)) (node (node (lf 9346855575561) (lf 9298167914032467279916) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 6125057699778824273932) (lf 12416639143) (lf 12416639143)) (lf 15638241445) (lf 900805692213452828)) (node (node (lf 3825393673) (lf 8265096220299510841420) (lf 3825393673) (lf 3825393673)) (node (lf 15369674957) (lf 747680006884605974) (lf 15369674957) (lf 15369674957)) (lf 1135041812513849524) (lf 5829873768000938803216)) (node (node (lf 8412526037914533249156) (lf 1062934734143586324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750395921) (lf 1099005860212703312) (lf 53331750395921) (lf 53331750395921)) (lf 3375389) (lf 8264852999531353325596))) (node (node (node (lf 92918464454791) (lf 774711497971826728) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142112670088899674126) (lf 9002686722688942260232) (lf 11142112670088899674126) (lf 11142112670088899674126)) (lf 1810587) (lf 3473761)) (node (node (lf 9731956877) (lf 1135023662652096558) (lf 9731956877) (lf 9731956877)) (node (lf 12416639145) (lf 1062926485121794060) (lf 12416639145) (lf 12416639145)) (lf 15638233288) (lf 810740302842593320)) (node (node (lf 1269907) (lf 1135024762163953750) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 747687703466000420) (lf 1646665) (lf 1646665)) (lf 1693417238545760312) (lf 6346436645261274316816)) (node (node (lf 26940786663461) (lf 972867689868099620) (lf 26940786663461) (lf 26940786663461)) (lf 16309182611) (lf 3162407) (lf 85769423536156))))) (node (node (node (node (node (lf 90117) (lf 810733702350274588) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 91267719888934) (lf 26940786663433) (lf 26940786663433)) (lf 12544308436063486623764) (lf 3424553)) (node (node (lf 756683911430455428) (lf 1008898681950552104) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189333009) (lf 738665111048454152) (lf 26941189333009) (lf 26941189333009)) (lf 1810525) (lf 3178857)) (node (node (lf 82814444134824463330082835) (lf 1135030259721961518) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499755) (lf 6789068429939049660430) (lf 499755) (lf 499755)) (lf 68727060930637) (lf 900814488306475052)) (node (node (lf 10478164998020038606868) (lf 698136016694919176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964745) (lf 90165322580004) (lf 48933166964745) (lf 48933166964745)) (lf 8389566573) (lf 7895963147455695224848))) (node (node (node (lf 1089541) (lf 9298122869240100470812) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 1044936279022436408) (lf 128104447402149) (lf 128104447402149)) (lf 12617996333166656798742) (lf 3522869)) (node (node (lf 24740957921293) (lf 963862686750916648) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 7305739390291907379208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14832803997) (lf 3473789)) (node (node (lf 954862087519248530) (lf 9298122882434240004148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107765) (lf 6789140490831622602772) (lf 8389107765) (lf 8389107765)) (lf 7584194641) (lf 1008906378532118582)) (node (node (lf 1843359) (lf 738675560435449868) (lf 1843359) (lf 1843359)) (node (lf 128107668906121) (lf 1098969576328527910) (lf 128107668906121) (lf 128107668906121)) (lf 3326211) (lf 810727105280507920))) (node (node (node (lf 1351813) (lf 86868935163934) (lf 1351813) (lf 1351813)) (node (lf 7181033515) (lf 5239505895649074839560) (lf 7181033515) (lf 7181033515)) (lf 5973401673) (lf 3293511)) (node (node (lf 1171471) (lf 9298059827641410191404) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 639588116121894924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876131) (lf 963849490866397200)) (node (node (lf 118208171532423) (lf 1008906379606097974) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 972858889278717972) (lf 4228243487) (lf 4228243487)) (lf 7852433461) (lf 1008922871206674499)) (node (node (lf 55528894341157) (lf 85221681266702) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 891813886658396216) (lf 15906480269) (lf 15906480269)) (lf 3375377) (lf 9298113855443775946768))) (node (node (node (lf 10134610055) (lf 918821192918990878) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 6789068426640514777096) (lf 130303739076749) (lf 130303739076749)) (lf 761939) (lf 3359063)) (node (node (lf 44533509398543) (lf 900819985864507438) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515577) (lf 747674507178983436) (lf 1515577) (lf 1515577)) (lf 16443547813) (lf 1008892084880957468)) (node (node (lf 5973155861) (lf 9298122895628379537484) (lf 5973155861) (lf 5973155861)) (node (lf 125358554284164) (lf 7969822184643240591382) (lf 125358554284164) (lf 125358554284164)) (lf 1761463) (lf 7822122127965194256400)) (node (node (lf 56628003282983) (lf 891797948437413910) (lf 56628003282983) (lf 56628003282983)) (lf 62128917192721) (lf 3522845) (lf 9297915703657241051164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297978754052024352796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1044926383417786406) (lf 57727112241161) (lf 57727112241161)) (lf 134704470319253) (lf 3359023)) (node (node (lf 900812294115631236) (lf 8264961092519480180776) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695672337) (lf 6789149491433807593480) (lf 62125695672337) (lf 62125695672337)) (lf 6241820749) (lf 3178861)) (node (node (lf 12013723795) (lf 9297978767246163886132) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 747675606690611214) (lf 417835) (lf 417835)) (lf 110016824868412175078228012) (lf 1008900880973979692)) (node (node (lf 8117414155484147122316) (lf 747682759421771784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874249) (lf 828752496758816804) (lf 57729796874249) (lf 57729796874249)) (lf 139104597409980) (lf 774698303832293392))) (node (node (node (lf 1409392645) (lf 6641584558137745408030) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 1044943975603830854) (lf 101716168319113) (lf 101716168319113)) (lf 14564384967) (lf 3473719)) (node (node (lf 81000834017446539126980612) (lf 1134999473396514856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 9002839845076273135624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9298167940976408625308) (lf 98966985793588)) (node (node (lf 2080563219) (lf 8265042165009354391606) (lf 2080563219) (lf 2080563219)) (node (lf 1548469) (lf 747678905225494548) (lf 1548469) (lf 1548469)) (lf 7584161841) (lf 954873077803057219)) (node (node (lf 123155906789520) (lf 828747552983023628) (lf 123155906789520) (lf 123155906789520)) (node (lf 1663115) (lf 8560262118987189125158) (lf 1663115) (lf 1663115)) (lf 3547567) (lf 819734304535265296))) (node (node (node (lf 2617319431) (lf 810734801861902366) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 6789032397843495747592) (lf 24741897609229) (lf 24741897609229)) (lf 729173) (lf 3457353)) (node (node (lf 81604190059559036492267526) (lf 9298077842039919706156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 666609713886167052) (lf 31339772698647) (lf 31339772698647)) (lf 7852597349) (lf 1134986279256612880)) (node (node (lf 963870386419851410) (lf 918844282663174216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 614467) (lf 9002983966861419020308) (lf 614467) (lf 614467)) (lf 134706483601589) (lf 117655261069379)) (node (node (lf 88255274414894044026257412) (lf 1098963530759962638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663119) (lf 9002983986652628320312) (lf 1663119) (lf 1663119)) (lf 3358995) (lf 1008885488885170192))) (node (node (node (lf 13355901063) (lf 9298113863140357341214) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 9002677715489687502856) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 778315) (lf 3359067)) (node (node (lf 44533509398537) (lf 954873077803057198) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655849) (lf 1044912086343614476) (lf 3825655849) (lf 3825655849)) (lf 6912794663) (lf 918821190502998046)) (node (node (lf 1261056277933621256) (lf 8265105231896812109908) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12027736542807803314182) (lf 1044917583902015510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 958521) (lf 6198817656675055681552)) (node (node (lf 88859811084653856798556166) (lf 1062934734277804054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5839167571) (lf 3473695) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335429) (lf 7822338307344378200092) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 10402529328) (lf 31338833158153) (lf 31338833158153)) (lf 16443416725) (lf 3506479)) (node (node (lf 13624254603) (lf 7896107275837910876200) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 9002758780282980319240) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6241755165) (lf 3482023)) (node (node (lf 29139004465171) (lf 8265060178308352278580) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548443) (lf 1062927584633159694) (lf 1548443) (lf 1548443)) (lf 139104127393965) (lf 117653516083246)) (node (node (lf 10551960982613777399830) (lf 85221278613512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15638012103) (lf 972867685371740196) (lf 15638012103) (lf 15638012103)) (lf 1024113) (lf 9297933711458680799248))) (node (node (node (lf 10000343173) (lf 756691606333358110) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 127553751547984) (lf 828755251310133384) (lf 828755251310133384)) (lf 972895731106496662) (lf 3473723)) (node (node (lf 95118293049477) (lf 8264952087519248678956) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025331) (lf 972852292208951304) (lf 134702591025331) (lf 134702591025331)) (lf 1843297) (lf 756694357259911184)) (node (node (lf 5838921751) (lf 7896125297933001785398) (lf 5838921751) (lf 5838921751)) (node (lf 12685058221) (lf 972858889278455828) (lf 12685058221) (lf 12685058221)) (lf 2007283) (lf 1135017068199903304)) (node (node (lf 417827) (lf 972854493581082636) (lf 417827) (lf 417827)) (node (lf 12249052440094493458444) (lf 1098987168514752560) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3227913) (lf 8265042144118633463824))) (node (node (node (lf 4764852231) (lf 819742001116659742) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 9002641686692668473352) (lf 33538124849165) (lf 33538124849165)) (lf 123709622509781) (lf 3539277)) (node (node (lf 10671480967) (lf 963864885774172204) (lf 10671480967) (lf 10671480967)) (node (lf 11437260579666835849238) (lf 9002677717688710758412) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906709733) (lf 89620667023388)) (node (node (lf 1543675913) (lf 9298122893429356281928) (lf 1543675913) (lf 1543675913)) (node (lf 13758963845) (lf 7969732112650693017622) (lf 13758963845) (lf 13758963845)) (lf 134705544077493) (lf 1135030262339436640)) (node (node (lf 125906229502117) (lf 891797948303196180) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843418185) (lf 9003056051943247773766) (lf 62127843418185) (lf 62127843418185)) (lf 3424537) (lf 6346391615862070296604))) (node (node (node (lf 4899086345) (lf 1008893185466564638) (lf 4899086345) (lf 4899086345)) (node (lf 25841409253391) (lf 675614716265152520) (lf 25841409253391) (lf 25841409253391)) (lf 104576584825608356753915930) (lf 3375457)) (node (node (lf 10035389090457605750792) (lf 112157702848558) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 466997) (lf 7969822179145682452492) (lf 466997) (lf 466997)) (lf 7047028777) (lf 1134996726899245086)) (node (node (lf 221203) (lf 1135023662652325972) (lf 221203) (lf 221203)) (node (lf 13490512007) (lf 747687701318516772) (lf 13490512007) (lf 13490512007)) (lf 860217) (lf 7379409277394614468624)) (node (node (lf 819747502366670982) (lf 828752501791981604) (lf 819747502366670982) (lf 819747502366670982)) (lf 16309199059) (lf 3195173) (lf 819740897712652316)))) (node (node (node (node (lf 1204363) (lf 8265096193911231774748) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 129750627352624) (lf 57728186064937) (lf 57728186064937)) (lf 12617996333166656897094) (lf 3375413)) (node (node (lf 15944059559947) (lf 9298077839840896450600) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282405043) (lf 972852292208689160) (lf 12282405043) (lf 12282405043)) (lf 16980386013) (lf 3187075)) (node (node (lf 46732801187861) (lf 954862084565925940) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366039781530) (lf 1062927584633421838) (lf 103366039781530) (lf 103366039781530)) (lf 138554371571884) (lf 98963563241524)) (node (node (lf 87421510402190) (lf 1098963530357309448) (lf 87421510402190) (lf 87421510402190)) (node (lf 128106595147913) (lf 828753594659766310) (lf 128106595147913) (lf 128106595147913)) (lf 3162371) (lf 1134986279256440848))) (node (node (node (lf 11074117765) (lf 8264916051025648255006) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 1062968269717995608) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 5973401685) (lf 3162439)) (node (node (lf 7526974222789667537028) (lf 819749697698054188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 8560262102494514708488) (lf 134702591025301) (lf 134702591025301)) (lf 843877) (lf 810737552788455440)) (node (node (lf 84023517546408279781031942) (lf 8265096208204882935862) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091053) (lf 8707691946493453205524) (lf 16980091053) (lf 16980091053)) (lf 7852679221) (lf 1008918473160097859)) (node (node (lf 1466531) (lf 738675560569667598) (lf 1466531) (lf 1466531)) (node (lf 13758980237) (lf 134148203872304) (lf 13758980237) (lf 13758980237)) (lf 3244301) (lf 918813496337596432))) (node (node (node (lf 9597689991) (lf 900806794409476126) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 7969633025762309292040) (lf 95119232770189) (lf 95119232770189)) (lf 123159866687700) (lf 3424597)) (node (node (lf 26939175854093) (lf 1135001672419770412) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639127) (lf 738667307924226060) (lf 12416639127) (lf 12416639127)) (lf 16443613413) (lf 918820090991370268)) (node (node (lf 5972877321) (lf 954875278705459276) (lf 5972877321) (lf 5972877321)) (node (lf 14295867525) (lf 82468741185558) (lf 14295867525) (lf 14295867525)) (lf 1103514964915290292) (lf 6198808649475800924176)) (node (node (lf 8412526040113556504708) (lf 1098963531162615828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 62127843418129) (lf 3391773) (lf 711654510547943452))) (node (node (node (lf 110512261111943) (lf 8264916056523206393896) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142112669538808283150) (lf 6125057697579801018376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1728715) (lf 3514795)) (node (node (lf 9731956873) (lf 1008923970718318638) (lf 9731956873) (lf 9731956873)) (node (lf 12416622761) (lf 1098955282677628940) (lf 12416622761) (lf 12416622761)) (lf 15638233256) (lf 1008898686447255592)) (node (node (lf 1269899) (lf 1135030259722092640) (lf 1269899) (lf 1269899)) (node (lf 48933703852103) (lf 7969741127546529169444) (lf 48933703852103) (lf 48933703852103)) (lf 1024123) (lf 756683905322778640)) (node (node (lf 31338833174565) (lf 1044925283906158628) (lf 31338833174565) (lf 31338833174565)) (lf 1089988771796639890) (lf 3211559) (lf 1134992876326207516))))) (node (node (node (node (node (lf 286725) (lf 9297969746852769595420) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 891803996086911014) (lf 57727649128487) (lf 57727649128487)) (lf 12544308438262509879316) (lf 3375405)) (node (node (lf 900799099506311300) (lf 8264952085320225423400) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695688745) (lf 8560027915313891016712) (lf 62125695688745) (lf 62125695688745)) (lf 6510321741) (lf 3211625)) (node (node (lf 10134659219) (lf 138546787516462) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 666610815545278478) (lf 516147) (lf 516147)) (lf 68727060930605) (lf 918828892922937388)) (node (node (lf 10478164998020038606860) (lf 698139315229851656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259986953) (lf 972867685371478052) (lf 57729259986953) (lf 57729259986953)) (lf 8389501021) (lf 8264898028930557345808))) (node (node (node (lf 872488965) (lf 1008892085954936860) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 1062950677531951160) (lf 101716168335497) (lf 101716168335497)) (lf 12617996332616565440534) (lf 3359031)) (node (node (lf 42333143965709) (lf 9298122875837170237480) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 828737103596027912) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 3506557)) (node (node (lf 954862087049461892) (lf 1008905280094470196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 738671708118220820) (lf 4094009373) (lf 4094009373)) (lf 7584194609) (lf 100066497790006)) (node (node (lf 1286289) (lf 747682759690207244) (lf 1286289) (lf 1286289)) (node (lf 1044953874296258696) (lf 8560118003799113007142) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3449251) (lf 9297969740255699828752))) (node (node (node (lf 1105927) (lf 7379508364282998194206) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 5460866824533992112136) (lf 11611234443) (lf 11611234443)) (lf 729175) (lf 3342663)) (node (node (lf 25839664226315) (lf 7822338316140471222316) (lf 25839664226315) (lf 25839664226315)) (node (lf 9002857884217955877012) (lf 639588118269378572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990819) (lf 1008895936393117712)) (node (node (lf 118209782210711) (lf 9298167919530025418806) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548473) (lf 1044916484390387732) (lf 1548473) (lf 1548473)) (lf 68727329169461) (lf 116555749425219)) (node (node (lf 88253503491431971867082756) (lf 972862741193359374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062970472097464460) (lf 8560181064089500958776) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3408145) (lf 8265105194513416765456))) (node (node (node (lf 11208351879) (lf 9298077834343338311710) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 7305577260705321746440) (lf 846771849111306380) (lf 846771849111306380)) (lf 761931) (lf 3408215)) (node (node (lf 26939175837705) (lf 918834384642424878) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813353) (lf 828739301008605196) (lf 31339772813353) (lf 31339772813353)) (lf 1876133) (lf 85769423708188)) (node (node (lf 5973155849) (lf 1008918474234003532) (lf 5973155849) (lf 5973155849)) (node (lf 125358554316932) (lf 891795194960723990) (lf 125358554316932) (lf 125358554316932)) (lf 16242098358) (lf 8264843985735028801552)) (node (node (lf 30239724199943) (lf 85222218137622) (lf 30239724199943) (lf 30239724199943)) (lf 12396644407632368042000) (lf 3359007) (lf 774704900902060060)))) (node (node (node (node (lf 1106053) (lf 8265042150715703230492) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1062940781927301158) (lf 31339370061861) (lf 31339370061861)) (lf 16443449557) (lf 3408175)) (node (node (lf 1006739467) (lf 819747498674798632) (lf 1006739467) (lf 1006739467)) (node (lf 62125695639569) (lf 7305658325498614562824) (lf 62125695639569) (lf 62125695639569)) (lf 8389369941) (lf 3244397)) (node (node (lf 7748434236364146507923) (lf 900818889037381684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 78070694674446) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 110016824881924623227781164) (lf 94568939651116)) (node (node (lf 1302559) (lf 85221278351368) (lf 1302559) (lf 1302559)) (node (lf 57730333745161) (lf 8560118002699601379364) (lf 57730333745161) (lf 57730333745161)) (lf 139104597278908) (lf 7527046280379342618640))) (node (node (node (lf 2483134469) (lf 7527028273677414498334) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 1062958374113345606) (lf 128105521160357) (lf 128105521160357)) (lf 119311441649815) (lf 3506487)) (node (node (lf 95118293049483) (lf 819749693805674540) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 891787498379329544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510338135) (lf 734172510832263184)) (node (node (lf 3691175955) (lf 900819988549009462) (lf 3691175955) (lf 3691175955)) (node (lf 1548461) (lf 6789149498030877360148) (lf 1548461) (lf 1548461)) (lf 62129454063665) (lf 963880277192015939)) (node (node (lf 1335331) (lf 891797947766325260) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 101160438923312) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 9297978747454954586128))) (node (node (node (lf 4764803079) (lf 9297969747952281223198) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 630578719991365640) (lf 26941055082509) (lf 26941055082509)) (lf 6510288969) (lf 3391821)) (node (node (lf 9961448974183116652550) (lf 8265096202707324796972) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437260579666835947558) (lf 6789068428839538032652) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7047258149) (lf 711654507528044572)) (node (node (lf 963870385950048390) (lf 9298077857433082495048) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 9003056024455457079316) (lf 680003) (lf 680003)) (lf 139104664461525) (lf 1135024762163740739)) (node (node (lf 99517413531813) (lf 738675560972320788) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630351) (lf 972886377069412422) (lf 1630351) (lf 1630351)) (lf 3277079) (lf 9298167898639304491024))) (node (node (node (lf 13356032135) (lf 8265105202209998159902) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 6124994647185017716744) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 680011) (lf 3391835)) (node (node (lf 10035244958226898321416) (lf 109958679560238) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 466999) (lf 1062926485121531916) (lf 466999) (lf 466999)) (lf 1908841) (lf 954849988058832926)) (node (node (lf 1269787) (lf 963886876006727764) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 1098960780235767830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852597337) (lf 6346391609265000529936)) (node (node (lf 88859811120682653817520134) (lf 1098963531296833558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7718232147) (lf 3490079) (lf 8264916049926136627228)))) (node (node (node (node (lf 1138823) (lf 8265060165114212745244) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 118757658394672) (lf 57728185999397) (lf 57728185999397)) (lf 9003002018649834406036) (lf 3178801)) (node (node (lf 11476787339) (lf 8265042157312772997160) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 828737101985349640) (lf 1466419) (lf 1466419)) (lf 8389369885) (lf 3252619)) (node (node (lf 3557007381) (lf 918833287546896436) (lf 3557007381) (lf 3557007381)) (node (lf 1466539) (lf 1098956382188994574) (lf 1466539) (lf 1466539)) (lf 138554371768524) (lf 138546787147822)) (node (node (lf 10551960982613777399822) (lf 972862740790706184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512009) (lf 1044925280483409956) (lf 13490512009) (lf 13490512009)) (lf 1024097) (lf 900799095143514128))) (node (node (node (lf 11074084997) (lf 9297915704756752678942) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 129752774836304) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1777753) (lf 3506491)) (node (node (lf 112711552835717) (lf 810742498443296812) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447589) (lf 1044909887320621064) (lf 103916265447589) (lf 103916265447589)) (lf 6510288977) (lf 774708755769425936)) (node (node (lf 30238650327059) (lf 8265060179407863906358) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058205) (lf 1044916484390125588) (lf 12685058205) (lf 12685058205)) (lf 1990867) (lf 1135017065582231619)) (node (node (lf 1351843) (lf 1044920335097200652) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 118753162035248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3293449) (lf 900799097828081680))) (node (node (node (lf 2617434119) (lf 9297978755151535980574) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 5460875831733246869512) (lf 59926403915789) (lf 59926403915789)) (lf 119311441764553) (lf 3244369)) (node (node (lf 711647915559436422) (lf 9298122878036193493036) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416639155) (lf 7969669056758351577100) (lf 12416639155) (lf 12416639155)) (lf 16443580645) (lf 85766403637276)) (node (node (lf 3825393685) (lf 9298167929425630068808) (lf 3825393685) (lf 3825393685)) (node (lf 14295834757) (lf 747680004737122326) (lf 14295834757) (lf 14295834757)) (lf 1135041812513980628) (lf 1135030259721961539)) (node (node (lf 8412526040113757855906) (lf 85222083919892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388905489) (lf 1044953867785797712) (lf 44535388905489) (lf 44535388905489)) (lf 3490073) (lf 6641539521041959993372))) (node (node (node (lf 4899282953) (lf 9298167906335885885470) (lf 4899282953) (lf 4899282953)) (node (lf 91276186993368266130636814) (lf 7969669054559328321544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1810643) (lf 3408225)) (node (node (lf 10035389090457605734408) (lf 1008922871206674478) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 466985) (lf 8707691942095406694412) (lf 466985) (lf 466985)) (lf 108807456308923179341512744) (lf 1134993975838007326)) (node (node (lf 1286299) (lf 1008923971792142422) (lf 1286299) (lf 1286299)) (node (lf 14430036103) (lf 6789149506826970382372) (lf 14430036103) (lf 14430036103)) (lf 729145) (lf 711647913478176784)) (node (node (lf 100066766635142) (lf 891802896575283236) (lf 100066766635142) (lf 100066766635142)) (lf 14295916691) (lf 3227941) (lf 918820090991198236)))) (node (node (node (node (lf 1335435) (lf 954848890426392604) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 134150821412912) (lf 57727649128457) (lf 57727649128457)) (lf 103366625961301253300994070) (lf 3391797)) (node (node (lf 24740957888523) (lf 8265096200508301541416) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 1044909887320358920) (lf 12148170899) (lf 12148170899)) (lf 15101304989) (lf 3219847)) (node (node (lf 117110136348821) (lf 9298113875234985246772) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 1098956382189256718) (lf 1548349) (lf 1548349)) (lf 7584194665) (lf 1135006073083625524)) (node (node (lf 1302685) (lf 698136016963354636) (lf 1302685) (lf 1302685)) (node (lf 15638143177) (lf 91264834207782) (lf 15638143177) (lf 15638143177)) (lf 3195139) (lf 7379508356586416799760))) (node (node (node (lf 1155205) (lf 774706004842872862) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1062977065811017832) (lf 1400875) (lf 1400875)) (lf 6510288983) (lf 3211591)) (node (node (lf 7527046286980976582794) (lf 7527172396562072010796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936804533563976614036) (lf 9002983960264349253640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 843843) (lf 900799095143686160)) (node (node (lf 118208171532435) (lf 954863184077553718) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091037) (lf 9002839851673342902292) (lf 16980091037) (lf 16980091037)) (lf 8389566549) (lf 112157702848579)) (node (node (lf 1351717) (lf 747682759824424974) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 1044953867785797680) (lf 130305886871693) (lf 130305886871693)) (lf 3162383) (lf 9298077826646756917264))) (node (node (node (lf 10134560903) (lf 9298059819944828796958) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 6051198663690790535176) (lf 130303739125925) (lf 130303739125925)) (lf 119311374647496) (lf 3473749)) (node (node (lf 44531361898509) (lf 1008905279020367918) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388631) (lf 6789140486433576091660) (lf 12282388631) (lf 12282388631)) (lf 1941733) (lf 954848888547205148)) (node (node (lf 5973155863) (lf 9298113888429124780108) (lf 5973155863) (lf 5973155863)) (node (lf 125358554317000) (lf 972859988790083606) (lf 125358554317000) (lf 125358554317000)) (lf 1135041811574325428) (lf 6346382602065745772560)) (node (node (lf 1368103) (lf 738675561106538518) (lf 1368103) (lf 1368103)) (lf 62128917192777) (lf 3440925) (lf 9297870667660967264284))) (node (node (node (lf 92918464454789) (lf 819747494782418984) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189365801) (lf 738665108900970504) (lf 26941189365801) (lf 26941189365801)) (lf 1728667) (lf 3162467)) (node (node (lf 9731940489) (lf 117655261069358) (lf 9731940489) (lf 9731940489)) (node (lf 101717040857256) (lf 8707836057283482812428) (lf 101717040857256) (lf 101717040857256)) (lf 128108407095464) (lf 1134999476013858856)) (node (node (lf 1286173) (lf 10402881584) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 8560036937906308562980) (lf 57729796874311) (lf 57729796874311)) (lf 1007731) (lf 6641584550441164013584)) (node (node (lf 22542605918217) (lf 1062939682415673380) (lf 22542605918217) (lf 22542605918217)) (lf 12544308438262711230546) (lf 3227943) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 548869) (lf 8264961085922410414108) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 91269867634726) (lf 31338833174537) (lf 31338833174537)) (lf 12544308438262711230484) (lf 3391789)) (node (node (lf 900812293645844612) (lf 810740299420041256) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695688721) (lf 9002749773083725561864) (lf 62125695688721) (lf 62125695688721)) (lf 8389402717) (lf 3309929)) (node (node (lf 12013707411) (lf 8264961099116549947444) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 675618012652552206) (lf 516139) (lf 516139)) (lf 62129722466349) (lf 963864884029186092)) (node (node (lf 85837127663780156267462668) (lf 698140414741495816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333810761) (lf 1044925280483147812) (lf 57730333810761) (lf 57730333810761)) (lf 114852565098911132447113276) (lf 756683909751963664))) (node (node (node (lf 1409359877) (lf 9298167905236374257692) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 108862053679174) (lf 128105521160359) (lf 128105521160359)) (lf 119311441748167) (lf 3408183)) (node (node (lf 42334217707533) (lf 1008898683024703528) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 7969822176946659196936) (lf 64325255864357) (lf 64325255864357)) (lf 14832738461) (lf 3539325)) (node (node (lf 954862087519248516) (lf 9298167918430513791028) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107757) (lf 8560027921910960783380) (lf 8389107757) (lf 8389107757)) (lf 62129722499121) (lf 1135007172595253302)) (node (node (lf 1843357) (lf 85221546786828) (lf 1843357) (lf 1843357)) (node (lf 1679563) (lf 8560181054193896308774) (lf 1679563) (lf 1679563)) (lf 3482023) (lf 7379517363785671557136))) (node (node (node (lf 1006706695) (lf 7822230222052832739358) (lf 1006706695) (lf 1006706695)) (node (lf 94569476931722) (lf 5534653800828964536328) (lf 94569476931722) (lf 94569476931722)) (lf 6510288981) (lf 3408201)) (node (node (lf 25839664226311) (lf 8265060173910305767468) (lf 25839664226311) (lf 25839664226311)) (node (lf 9002857885867424645268) (lf 5534689831825006821388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16242213026) (lf 79172353941520)) (node (node (lf 819742003734659206) (lf 1135007169977909302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1540280) (lf 1098959680724140052) (lf 1540280) (lf 1540280)) (lf 139104664576213) (lf 1135023662652096579)) (node (node (lf 88255274378863047984037892) (lf 1044920335231418382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663175) (lf 972878680488017976) (lf 1663175) (lf 1663175)) (lf 3440913) (lf 963849492611383312))) (node (node (node (lf 13355835527) (lf 8265096195010743402526) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 666607517010395144) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1007709) (lf 3424599)) (node (node (lf 44531361882121) (lf 1008906378532012078) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 76971183046668) (lf 3825655861) (lf 3825655861)) (lf 7047274567) (lf 1134996726765027356)) (node (node (lf 1261056277933637652) (lf 9298167931624653324364) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1630279) (lf 8560181045397803286550) (lf 1630279) (lf 1630279)) (lf 958569) (lf 702640714223419408)) (node (node (lf 56628540203047) (lf 972862741730230294) (lf 56628540203047) (lf 56628540203047)) (lf 12396716465226405969936) (lf 3408159) (lf 6641602571436743295004)))) (node (node (node (node (lf 1138821) (lf 900805694897848348) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 101165472088112) (lf 26940786647049) (lf 26940786647049)) (lf 14564368533) (lf 3440943)) (node (node (lf 9597722763) (lf 9297978760649094119464) (lf 9597722763) (lf 9597722763)) (node (lf 91882494582086001678942224) (lf 747672310303211528) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241820701) (lf 3285391)) (node (node (lf 1220629) (lf 9298059832039456702516) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 972855590743572494) (lf 1548467) (lf 1548467)) (lf 139104127590573) (lf 94565516730412)) (node (node (lf 10551816850382935736334) (lf 828747552714588168) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12101460473106039095304) (lf 891802891542118436) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 139104060407996) (lf 8264916043329066860560))) (node (node (node (lf 2483200005) (lf 7895963155152276619294) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 1098987171132375110) (lf 128104447385737) (lf 128104447385737)) (lf 14564384919) (lf 3359035)) (node (node (lf 112711552835723) (lf 1008900880973807660) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 7969885227341442498568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510338079) (lf 702640711203520528)) (node (node (lf 3691241495) (lf 9298059833138968330294) (lf 3691241495) (lf 3691241495)) (node (lf 1548445) (lf 747678907372978196) (lf 1548445) (lf 1548445)) (lf 7583965233) (lf 109962102440008)) (node (node (lf 303139) (lf 85221547048972) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 1044936275599491120) (lf 59928820162573) (lf 59928820162573)) (lf 3178761) (lf 7527172381168909221904))) (node (node (node (lf 1543626759) (lf 7527091324072197799966) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 7969624018563054534664) (lf 59926672416805) (lf 59926672416805)) (lf 794713) (lf 3440973)) (node (node (lf 9731956871) (lf 954857686519414828) (lf 9731956871) (lf 9731956871)) (node (lf 11437260579666835947542) (lf 666609716033650700) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315693605) (lf 756694358065217564)) (node (node (lf 963870386419851398) (lf 8265096218100487585864) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14295867593) (lf 9003074038853966594068) (lf 14295867593) (lf 14295867593)) (lf 139104664461493) (lf 123152819290179)) (node (node (lf 95119098552453) (lf 85222083657748) (lf 95119098552453) (lf 95119098552453)) (node (lf 13557612686) (lf 1044943972181082182) (lf 13557612686) (lf 13557612686)) (lf 3375385) (lf 1134986279256981520))) (node (node (node (lf 1122313) (lf 963857189192777758) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 675614714117668872) (lf 26941189349415) (lf 26941189349415)) (lf 1007699) (lf 3440987)) (node (node (lf 10035389073414974177288) (lf 1135017065582231598) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825639465) (lf 1098955282677366796) (lf 3825639465) (lf 3825639465)) (lf 7584161865) (lf 1008895937332641822)) (node (node (lf 237595) (lf 1008922872280514644) (lf 237595) (lf 237595)) (node (lf 12027736550504384708614) (lf 8560262110191096102934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7852597305) (lf 6641539514444890226704)) (node (node (lf 100066833784994) (lf 747687708499165220) (lf 100066833784994) (lf 100066833784994)) (lf 5839151123) (lf 3522847) (lf 774704905331245084)))) (node (node (node (node (lf 1204359) (lf 918820093407363100) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 127553751547952) (lf 57727112224777) (lf 57727112224777)) (lf 1761367) (lf 3244337)) (node (node (lf 7453250302387237781643) (lf 900812291967615016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 891787497708060680) (lf 3691421747) (lf 3691421747)) (lf 15101305045) (lf 3424633)) (node (node (lf 5704491029) (lf 9298077846437966217268) (lf 5704491029) (lf 5704491029)) (node (lf 1466523) (lf 7969822180245194080270) (lf 1466523) (lf 1466523)) (lf 138554371768492) (lf 1008905283517022260)) (node (node (lf 86441664369572064459407374) (lf 1044920334828765192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906183) (lf 1098968476817162276) (lf 128107668906183) (lf 128107668906183)) (lf 8389533793) (lf 1008885487811018768))) (node (node (node (lf 1122437) (lf 7379472335485979164702) (lf 1122437) (lf 1122437)) (node (lf 1044928033423917192) (lf 134150821412944) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53332287348821) (lf 3350935)) (node (node (lf 112711552966797) (lf 9297969755648862617644) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1062924286098538504) (lf 101716973625493) (lf 101716973625493)) (lf 12986944728738600517712) (lf 774698305241579536)) (node (node (lf 47832446984211) (lf 918834387058524214) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091061) (lf 828743700665794580) (lf 16980091061) (lf 16980091061)) (lf 1990835) (lf 954875276826345539)) (node (node (lf 1368227) (lf 1062934733606715404) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601153036) (lf 127550328799280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3326217) (lf 9298059812248247402512))) (node (node (node (lf 4764917767) (lf 7527172388865490616350) (lf 4764917767) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 639585917098639368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 123709622509769) (lf 3375445)) (node (node (lf 1187857) (lf 1008900882047959084) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8707538819708075819020) (lf 101717107859607) (lf 101717107859607)) (lf 1908965) (lf 810737553593761820)) (node (node (lf 5972877333) (lf 1135017065582559304) (lf 5972877333) (lf 5972877333)) (node (lf 15369576581) (lf 7305658333195195957270) (lf 15369576581) (lf 15369576581)) (lf 1135041812513980596) (lf 138546787516483)) (node (node (lf 8412490009117514285188) (lf 1044920335634071572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192781) (lf 1062977062656868432) (lf 62128917192781) (lf 62128917192781)) (lf 3522841) (lf 7526983236581629083676))) (node (node (node (lf 79791760605864921497911300) (lf 1134993975838375966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142112670088899674150) (lf 8559964864919107715080) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 1810635) (lf 3440993)) (node (node (lf 79724190736521) (lf 116555749425198) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 972854491232206860) (lf 12416639157) (lf 12416639157)) (lf 128108474212521) (lf 774711505823563816)) (node (node (lf 1302683) (lf 9298167937122211463254) (lf 1302683) (lf 1302683)) (node (lf 117661167575174) (lf 7305658340891777351716) (lf 117661167575174) (lf 117661167575174)) (lf 7047159865) (lf 9297870661063897497616)) (node (node (lf 1384489) (lf 90170356006948) (lf 1384489) (lf 1384489)) (lf 14430134419) (lf 3309861) (lf 1008892084880785436)))) (node (node (node (node (lf 1335443) (lf 9298113862040845713436) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 891813891691561016) (lf 57728185999369) (lf 57728185999369)) (lf 12617996333166656897046) (lf 3424565)) (node (node (lf 42333143932939) (lf 954855487496159272) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 1062924286098276360) (lf 16308936883) (lf 16308936883)) (lf 14832804045) (lf 3416479)) (node (node (lf 810733704834072708) (lf 8265105214304626065460) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 675621311187435540) (lf 4094074925) (lf 4094074925)) (lf 62129722695761) (lf 963870381587324982)) (node (node (lf 15100797085) (lf 698139315498287116) (lf 15100797085) (lf 15100797085)) (node (lf 14564270217) (lf 972868784883105830) (lf 14564270217) (lf 14564270217)) (lf 3219847) (lf 7822230214356251344912))) (node (node (node (lf 11074183301) (lf 9297933719155262193694) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 1099005862830047336) (lf 3154485291) (lf 3154485291)) (lf 6510288983) (lf 3227975)) (node (node (lf 7527046286980775231620) (lf 7822320301741961707564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 8707908112678497615880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 106994141370981130044981282) (lf 918813493921603600)) (node (node (lf 118209782145171) (lf 963870383332311094) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 891794095449096212) (lf 4228309039) (lf 4228309039)) (lf 8389566517) (lf 1135019264605519939)) (node (node (lf 29140078370853) (lf 85221681004558) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906611405) (lf 1062977062656868400) (lf 15906611405) (lf 15906611405)) (lf 3244303) (lf 8265096187314162008080))) (node (node (node (lf 11208302727) (lf 7896125284738862252062) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 6124985639985762959368) (lf 130303739125901) (lf 130303739125901)) (lf 123159866671304) (lf 3490133)) (node (node (lf 26939175854089) (lf 98963563118638) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282290327) (lf 738667310071709708) (lf 12282290327) (lf 12282290327)) (lf 15906676901) (lf 963856087936163868)) (node (node (lf 3825377289) (lf 8265105227498765598796) (lf 3825377289) (lf 3825377289)) (node (lf 116561924391044) (lf 1044917583901753366) (lf 116561924391044) (lf 116561924391044)) (lf 1990871) (lf 702640709794234384)) (node (node (lf 30239724216359) (lf 747682760361295894) (lf 30239724216359) (lf 30239724216359)) (lf 53331750363153) (lf 3473693) (lf 8264898035527627112476))) (node (node (node (lf 110512261111941) (lf 900812289283047464) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189365777) (lf 6789140484234552836104) (lf 26941189365777) (lf 26941189365777)) (lf 1663131) (lf 3309923)) (node (node (lf 79724123619464) (lf 1135024762163740718) (lf 79724123619464) (lf 79724123619464)) (node (lf 516157) (lf 8707908114877520871436) (lf 516157) (lf 516157)) (lf 15638003880) (lf 94568939110444)) (node (node (lf 10478020865789331144716) (lf 129752774959212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535120453641) (lf 9002758795676143108132) (lf 44535120453641) (lf 44535120453641)) (lf 1007723) (lf 6715371526736136437776)) (node (node (lf 57727112241189) (lf 1098968479434702884) (lf 57727112241189) (lf 57727112241189)) (lf 12544200349672429731860) (lf 3309863) (lf 7822230220953321111580))))))
set_option maxRecDepth 524288 in
private def p20794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ae66b80848057324c5418b9500560e6c1bb8431195608c46624cab96a22e2c655859c99af00cc0aa8b248f4f00cc041479d8066058e0b18b248bf70e8c2cec15d172500ae6498a83172a00ac1d08231006e021a015cb8f171616742fd83a3172605740b18b51164a18540198adf010603ec5c18b09005607c60db81f08bf7022c043803300622c9456f815516a203ec5c18b0919ae00ae5bc8201005516765c581f704522de45c1859d07462e4c275805906920bb42228ca700060db22cec1f71716167404282ed05e600cc3ce87a68b3b17ec5a880fd0b3a2b7a638c40f08b917ee275805906920b2c653860101fa03ec31b8adf161219140468c7102620db22cec02b01f62c22015c4eb00b206c41a48271011a07ac63885fb0c02063434e86370b3a19141b6841718c2052459281010056002a3cec79d05360cac15e4cdb96f22e2c07d8b8316120804138887e8c2b00c407e8082852307ac14886150bf1336601880fd0109335e1148c95874232f2649cb9519263252669c03d19a5320e5bc8c83194d32162178c84992f125c25c4c6f872e31ba001c0030c850f061648c97194d0eee628802107820eec084848099ab134c01e839319a70f0c1b04cd1878232c2649ccd117262e0c06b80df01ca2c246498ade99a333445c14c8b820a00e40c48c8a992f325c3004c9398b206646494cd181ca2b7c4fb8ccf89ae0e7401e836106c633361e083bb08121202654cca91715314601c80d701be31445844c8399061802665c4bb187d32ee03b816502b605840118c7917162d4459281890576157264acb9519763252664c15316a1331e0db81f2998b0e4c65ec4d709f932ee65d8b8b197a2de4661c2031705330620982bb0ab532f66108b51197a32fe0ad8b92997b054c5928c9f881e135c64f4cbb84322e0a65cc4eb187d32de16c81f2992b2e5464a8cb5872632ce26b84f899630eec2404caf82ca2e4a656c5db0bcd32ae1cb8c1c993310b46544c95972a2e3c64a8c99172932a60ac8b50993f010464f4ca7836213ac0f64c9999322de46528b5117fe0b640ac8b8a994b06dc16f81f4993301346508c9900ed328601180271941328e03b815300463286592840f09ae327e1ce8362993b06645844c95972615d45c58c9d192a2de264ecb93171e324c5c1857517160b6c27581b1009a0d240b08445164a0db46028643033219c458485ff193709c40f54c998b6e325e31b8645189532566108c9382b62d42648c1651715323e00684e1081a0d8a646c189001a005c645c40f024132262b38b96990f0b6c21780078ace00166048b96800719c42ff400180d22de40358b8f09d6018c584800300020014003827118e207ac0c686010c6e19141b68417190b0b6c0a54c838c6e19141b5436986920da2640c53309c2131a63fc4e1081a30f263ec03918a306246284c7b8aee15b45c582bb172d31e6014802515bd31de33885b498eb01841bb4c7389aa13f2638c1b104e207ac06585bf8bfa1a542df4c6f885a0dda347c011001a051a2e6c00d02910b1e34785cc858708c41d1808a829f0b1c18782c28297053c00b814a98db0e9c1e7455d820a047a2acc55d09821562351c6a30c131a4c3044c6b847e09e2634c4e503b5319e04780b898cb14cc2ab4c638a6613842ab4c61820a052262fc0a710291a2631b868898bb137428b4c5b8d3618ec1b541c7835e00b412a81c698b3023c06a4c5797ea0c6c29b82a298ab14cc2ad46298d3218a2629c26704da091405d4c51811e02ea627c17b02ea02ea626c1b9048a008261fc04d187d312e275836b86920daa624c34900b20db2623c31306320992622c0410241310e02d8c1a988331043d2853d0f3d310629f85430f8517ce03b85f30d3a16c230bc6950c2d185634d8614987f0d241b580770c761a6c2d7465b8d32196a61ec39f006e0d8a61dc4c70a6a120234bc39d09f116962d2869698731a6c31d4c37835e071a61ac05d010915462a8858c8183041409040bd817a003c0604c3387b203c22a6c171068204bc0c945478a9a151c2634c31866230be24d8c26985b107c33385e89857164c4124c29894a163a613c58d0b1e309629984db098d048e0918011024d022e045800d01110d7e020835e8b3f002c2cf859c8ba71a642e94c2389ae0d72610c1b705ae089c0f94c1f899a071a60ec42b06ed306e04a80d4983304140a64c17836a010c0104c1587e21202609c49f090130466058684981f13940218360981b06640a3801b01a9302e34e85f2981314cc2b2409782f6025a601c0a5014e1fba2f2cc030bc9301e1958346980b04140a34c038d5219ca600c2e3068d2ffe0db81f48d1b0cb41a345bb8d2a16ea311c6950d1916ae2d5862297fb19cc331c6a90cc52fee2ed86748c0f1a7c30346678b4a199a345c61f0d3217722f0c4bf0bc21a2a5fcc61f0d321a825fbc4d509f11a462d486a48b4f169c3484bf5837206ec18d43a9875212025f9c5a70b9203c22edc69f0bb52fc60e6833304c9187634f861c97df0a5c1564bed88720fac2004beb87d6107a5f4c50504b12f9e0b78495030516b62d68663083d2f9613c830b059d2f8e270836297c31a6c2fc46118d261842305c6a90c152f7e1f884148cfb1aa42f245ed8cf617b22f0c69b0cf916a62d485e097bb05bc051818501e22f6e2ed869f0b89) (ReplayFast.packedGroup 6 0x15be3358472886319b4239430d8c6a0c321ddc63106190a8e319830c8533186414c41038b96040a005c59b001509b62d0800a848f168c005422980b2329a112c1b518d1071e26781c683df0164625410d82f204320edc1b9048d07660db81ee831705d40c541d7836a076a0eac1b503b1066e0da81d482bb06d40eb404f83760a8a003c177033500160348c20800300045c7800500b230645bc4001800e000403c8b928003013c00085770ada2e2c5cb843105b63022027c00716a20eec02f8225171605540ae8b25172609b40b180fb1612013c114426d844a2e2c5a8815d1726001c1cc856f00ae2e3a134c269062209b2112c007044a0eee5a88b790776001c02a82288adf001c114c00500f30e642158c74800b001c0008b8f00f200141c08b9318fe2e5c2b78c87171500160008adf000a2e2c3448078800b01e40008b8f09ce0bd41768c83000215dc0028b9280f300040038b5100f22c940ab822880f32e0c0038b8f000201e41c0822993ee2e4a03ccb51000230645bc80790992132c1148b971726104c2998c7b0ab501e65c78001040a139c1a480790c6e180465381330c8530666458b8b044a001a5cac4dd19a52b7e2b88b92844b017c112863a950718dc3004005885e0012114c229000d27de63f8c888cb30e9c1e2464386da190c33886870a5613d20cfc1b7033d18ee0db8cb68c5f1a7c32c43bb87762e4a093c349024d07b60d881ec800f001c5c145b581b201da002c2df000907d60348ca4800b00042b7800480f3191400084e706d5001e541800700f2105c0fa8b8f02b610c45a843bb8ae200020fac001071a08741a484e7009a0db431d869b02ca056c0b085af17162d4459281050ada2e5c15d8cbb01ca2b7c01c8189023d01e6541800703ea01e40ad8b5100d605841dd8b2483eb00045418007086a13b41d2807903ea08dc000821d071a224c21a843f0876225464b889083eb18bc0ad8b5100d20b5c60c412788320db203cca831922001e0038b93150627dc0fa837900f210b42138b5102a62e54592407980f22a0c0fa8379000e2e4c0938c710b6a2c9203cca83000e2e4c5c58c9917162a0c03c81f506f231c45c941f5800e2e4c54181f5164a31442168cc898a32a0c5c98127000e07d4592815f171616d60a98b5100d60b6c1a282fd029a302408582c483eb001c5c9842b1726322c5c58007150607d45a8806b0777041416d814c83eb01240fa8b790002087464e83bb00ee037c6288b088777000427485b50ce217fc62883ba993b31e46468c9b87223072649c4e9074531460338c50800f001c5c943bb87462c22003cc8b1716001c5bc8b8f15060eec5a8804d0002139c10e8c8503322c2406f82710a560a421ddcc8b17162a0c0008153164a32240f9c53309c23302003c127036e322c5c5800716a201a416b81f2800f00045c784e706922a0c1c2804d000e105c1b6863b0d3616bc6458b8b036e049c10e8153164a0eec03b8c79191a32da003cc8b000e2e2a645c573000131be2168c5187220dda093c00109da08ec0938b510d13321c0004127800213b411d8237024e07d603681b705b207d2093ca8302a62c94024800109da08ec11b8b8f0692139c1c28007082e0db431d869b0b5e049a1ddc041036e27dc06f80e516122b7c032808f0775049e020840f00020874214868900ee31e40c482fb024d1a264fb80e515be3344628400780020b6400345b78b6e1a2427a4c058d1216da5cac40f06be117c3cec49907811e560358c6e8c5f058459245fb80d610c41bb45bd8d3616f22fcc5830a1900065ca800106f232ca2cec49f08120f061d38480852306c4148439b81f6021203cc15f164900ae354862f061900065ca802b0002019c5848061150601ac5a8806d16f2011465f8b83072e06c410180df04e2328c2da86710bfe07a4164842b0aca130427c400180562e5403c800104623252114c4c9081e30f2000cb9500562e3c1148b7909d62a0c03c839b1706018c58480450406037c1d185f90d3616bc0008076874706c41018c9a87372e0c5a88a830736056c5c98153164a03946468ade87372a0c5a8815b172632841148b8f16f20114661807709d60d242db85b50c6e19c432285ff06da04cc653422980f2089c00c819f85b207ba03cc19f171601745a8859d00be016c58489f7074608a403c8b8301b6333c56f422999b6022a03cc05f16f2016c5848079170609c43ca419f97162e3c5418caf171601140068ca900d2018c5bc8b0902be2c940cf80d919162b7a0cfc207194201dc2da8671085e17fc2078ca70182116c164819f02950226269851880572e546498a830056035c044839b045208c404542298736035c5c5822918de2e4c3ce80848453035c5a88b8b073632aa0b1c0330109022601580d719262a0c5ca80890462020c0b18cc51705058e6498a83172a00ac044823101ae020c0198b2505862e4c0ab8b5081132e3c06b8b8b0452022404183a30066058a114cb8b0bf62d441a480d703ee08a45bc8b83036201642758cc5010a0e8c66b83c106da190c33885ff194e07ac1648271193a30121e0c41716f2016408283c10299335e5c5816382c62e4a662c0d7001e00c456f80db1612066406a45fb81ae33142fd8088998b015c1a480d703ee08a45bc84eb0596329c30086370c8a0db420c8b930746)) (q (ReplayFast.packedGroup 6 0xaa43f388b1013e044400545f988fe11e41e28d15041e133c5f185f50b76188c2f881af01ca0944037802306260c641358d130eba03fc1e68a27145e149c1d785f88ebb008c0ba878d0eba1adc1d7809f0082002c08889d49a27002402380ab075e344a68ac20f099e2f8c2fa85bb01ca09440118d15015600242f9837917ed345610784cf00460ebc0208d1506f20e4c2f9804d144d34561d783ad184610344ea81611461344e4e18d11879a289a67ac17902f6305c1288313063209ac23f847919ea0f140008d0f8a4e2322686c0371301342e02180371311342607580e5135d341e16b868e943f274c0af8a1e99fb01044e689dd82f205dc0af815313e6277416b814699f701044e64cf5875e00020b2c1651361316e62d8cf5136d316e126825113f91ad6189831904d611fc23c86b51432269c68283c513e2095438283af14251ad60bc817b182e0c4c18c826b19f6316c35a817902f6341c67e80209a0f26944ce89a304e2093c67b4cfd8d6a0944189831904d61ad462d8cfb1a0e1bdc261847f19fa0f3a683ccfb08fe11e468483c51a0d340e0bc817b1a0534260fb8d0898b71ad4189831904d633ec23f8479078a316c0fb8d071a1326940fc820513462f744da4d0782f205ec1288705075e305c50381f90001316e1e6817902f6341c1288705075e305c5038a270042000427580590986071c1b085f106f2316a683c17902f626bc2938d051346093c38680209a0b05e40bd8c169a0706d4010470582f205ec38280209a0334040fc820f131534064f78203131133fe67f8211040a27ba67fc9fb03f2282a35ac313063209ac67d817902f626dc5068021036a130c4fe824d03f21bdc67e8a2d09d626dc0da89fd049a1bdc0ba86d1005a130c67f870506c202941bc86b5187e02044cc4cff88fe11e41e24cfd88fe11e41ca83c506c10e561ca8393046d33ee0bc817b036e008267cc4e7187d33de0bc817b0dfe008267ac24f1345064609881908aa3128419b855099e701b40f84cf181520612677c489195533b609e8143004133ae2a4854f098d33a6144807101e9339e2448ce5864a028c0c24ce3884e0f3a670c33d0b19334e2548cd288db11b41ff458f8a02163a0cbc297032d337e24d858e821b0fdc0864cdd8662163a157c31f037e0bc4157469189be0572318c53507f5184e30982788337137c0cd46138bda184a0c3ccd70d22061a238c2ad0c361884015863108e2100266dc23f0502096266bc5090922161a669c33d0b1d333e1f58439083d3326136859a998b13741b145ab855a16ac3304197868212c409c8197059e330e31485e8998307f45d04cbf8bc6198265dc3f1086532de0ef82cc995f18443154cab822a060a5fccbf9055932a623583b4994f14244144ca58cb60ff2651c133059d328614b802a993b0ecc31285de9933138c0cd4c938bb61742648c4dd0a2930ce41e80a90fb52d5e05380c904fe06546198a6d8b9217aa02bcb571922016402b8a6c99232d5c546805514e12d5e024804b009a2d5a2f9cbe301ca17ca645c1db063532260328bfe96a3133401485b10b5e302c5f0863503922d4418f823f0545321e01480e50be631fa151c4e900962d440f68297067e09e430882a298d301940f844e589ca31a21f4c4b507d1308601f8c2080d301a416b8cc69907199420d4c7f899a2f8a63dc4e500860d922dbc4e7070a00a426685b68b6b009402385b498d3010c1b145b78b6e01da213c4270901314615b811e9897316c2f84655808219521e4c3c90901308611684d9183f0adc0ea467b8cf616ba60cc39709f930361c9836097d314b41be84f497c700b41268c3697bb13640ae4b978742021233fc52d0cfe13d2148c05104e213a41484b93806202125c7c41906f60db25c5c4e503a904ae095800a970713940ae4b79806a020a5a8c4e9041607aa093c057024d2c9629783e69613178c0c24adf875a14524fbc29b05791aa601b80828d3f11fc1e740918122076a34ec4e9040a16fa34dc4d309f51a6624c84b88d2b12cc0d5469380ba020a344c47709711a0626e83648cff1a0c33dcc3903dd0c3e1a3830f05c119c6099836c8cdf132c29484f48cdb00dc26b83608cd70a6c15f45bf84e216fa049c0930175192e3258b8d16ea08145c0465f89ba196232ac41317c519464fa84808c9b014413884e903d5000e0f780030451014e029864c88f711ec1e7464d83de13ac138864c8b7f03342df81ea8c9b191454181ea8c97192c5c3820116f9192e104821b16e511de23b83ce8c930c945ee464380c6303231cc32717d118de0238c928747012c1d14635835e307a319c4d70d2d060e0b78182831f05c40c7419582e206522c3c57b0b0d072e0d781ca838b06bc0e241c9835e07220c2c16f0309061e0b7818682ff05bc0bf418182de06020cbc171032d064e0b88192832305c40c841e9836207a21b6c34906d907ae0d881ea86df0d241b745ef8c7217ba2f1c6390bc5175e31c85d68c6319ec32f45d58cf61752123c637048d09b6338826c8b8319c42e046258d26194230fc6930c95172634985c88c331a6432446038d32187a300c6990c0510c634f84308b971a7c326456f8d5215ba081c6a9020516e635486248b471a5432a42998d3a0a622d0c69d0b71002e34d800a897f1a0425f459b8cfe12fa239c66f08e5) (q (ReplayFast.packedGroup 6 0x27d2002c02d049a01640a881c9038e01340258049140a27d44f18d03000a00fc50f41c7805a00946848077005a0864101824d00b205440e4800902f205ec60b89ef038e27ca0e4c9b5132e28cc5158d09009a0dfc012817902f6305c4fd820f038b332c2f9415180b2054465a899702f605e40db80210082275c0a989e918de07120e3c2270d3505960b289aa82a332d402c802d063205e4189817b136a265c50580e50406305c13289fb046e09340a88778838b058451c41af82f205d401f8c50835b08645114111862611e4088412b805200944d1405980b20de4095899306fa0e1c4c88c1d132904ae189831902f605e402c8c1704ca0de40168177071a08741c583851a1228c44d78c790002289c0d7824d18fe0f341bb85f101fe270c21686b70eda0234023812b13c9057e0a989d4829302a43c54059805a016410e85711a1205244d889af0a5a057a0a4c17b02f2305c01680591a1215c40d681c7039205240e241c9805a016468481ad038e08742b884ed02f205ec4fc80010a5a0e443978897004233f411b41c7843a13b423f847908fa1944643804b008e012450289c113c631a45ff82d70475071610e8c87008e0f344e24149843a321c023804902920f344dc415f993605e40bd8c1702bd06b601281c482bf268c4d6804d0b6d05461e680fe80b326040168009063205e4189817b182e09944c4824d09ba05e40bd8519132614b4460870d06a60082016c059142e00b40a88577141d05460bc817702a20b6c0a3415193c2016450b802d02ae273c0f9856d143900b602c8a17005a05440af80371319057e10b821f041627c45078a01007e273c0bb8d07099d054602c8a17005a054401b898d0716284a0a4c17902ee10b40a44151805a00dc02c8a17005a071c0d68023142a269c4c6815102be049c03b41c7899a010c4f8415f8b62302c0af8023008601044f889cf03920a941548c551439057e6058023008627c40af81c882a305e40bb804d009601245088a0113c210b416f8150835b1374004412781ce284a016c02d142901e60fb821f042e283c60f89f0805b016450b897d134e05e40b6817b142600840da81b7098627c4500802d099a13a40ff812700f213d434286830d0e302c5f08c77186e0724129824b02be30f44c685b50545057e207840d139e0aa450e407987160df44c680791421049e02c8a170a52284a02cc17902f6072c02c802082232fdc2c6405980b228541898319036a09940e5800909a6269c50981b513e200b41898175062e327c1ce89cf06c6103450e82c509a20aa436b8701014602740e386bb0d5605d436b81b7140206d44f881ad03ee14340e4898d0bee03ec4df811100a209b202cc9a7036a27c401681b70012049c0fb852106f2284c1ca83a114222634026805901ce16bc03b4127886a057c64a898c80b306dc500805909d606d44f8817902ee2f8461c812706da278420b815105b60b2450781fb0451057e4d381b513e200b40db8a0106260c64132817503fa012c37b86cf02be028c1bc80770b5e30e41c981ef1421072e00484d30d2e072a290c4d309f114362868a1109d60dfc61f415f942a11e425c8a13096a0e2444a40098d6a057c021803713e226340e5800903ee085c50b84d7038f0e7427e40098d6a057c50c89a70396010c4f88255006e263401181c70bea17dc2dd8c770a42285c50983af01ce0e2c055800900ed14860218041073a269c50c89f104aa273c189831904d611fc23c8317078a284c61183af081a287416282a9116114363ca84cf82a627820e5c041139e00dc4c681611429057e35a81cb02bd071610e8cf882bf26dc0118043006e010462d89fd1332276410780e5099e07140b08a3b02a627ac2868a3d0c6a17c45f0817902ee057c3478149144a0b2421682d7145a08a4506450d8046054c4f58795145a013403b837f1469071610785b1181630dc0e284c909a20a94520850d02c228ea286c313081a0d746148558899f00dc4cc80e5008627f4107804113b2008c1ab8355099e16c46058c37038a13441528c551481133e1bc807702c2013451d839114590a4e0ba82931189072e35a803703950a4e08b87ea8397072c35a82931a1a26541288313063209ac23f8479078a264c1d784b9096a231a0e5c313063209ac35a82931a1a0944011847f08f200dc1e289930a4e0ebc074878d01fe342c2678041130a148445e83cd039626442fa837d0c46265c2868c23081a160c4cd4521899e0e741c88997132208442738be91822071a0e5c4cf04a2071c0e581f704220aa44cb8c7313350a4e0bc817b182e14844d780eb0a4e1ad40118c5b1346133c10785f90bea185c14945f998b630dc4d145218bf20394128806f0d6a0c4c18c826b08fe11e41e28521146e0ebc5198a270086087400081af18fe17c41e680ff1386011c3ae4a378a4211fc23c83c50bf20394128806f0d6a0c4c18c826b0f1a03fc6888251146e2f8e1c583cd145528de02081750fd622f41aa88c5079a1f9e08b89d28a4311fc23c83c50bf2039412886b506260c6413587e71a1e01340bc817b1466148410e85b7182e00023f3c04d01ca0ebc51980430a4208742db80008bf3094435a802306260c64135847f02ea11e418b8cf5037a06bc267820f17c617c468a83c50bf20d2402685f306fe28dc02082c513aa) (ReplayFast.packedGroup 6 0x185c63b828f00ee09240138225056e2762065c9eb1392283418b8393045a286451282e104e20b2c47140b18162266404fc38b071207a451e8a3b13d6327c04f40b19a0a0de400489b700760c4c18b8061145a0df41bd8a3d147608bc26c8bdd0cda327c64781d501620b0c160403f88fe00fc03281f2813f054c4ec403f801226dc01d8d028013026409a89c903d607bc0e58999019605b40e5899901ce04d44e4809903ae28f40048025009601dc2d78c3917c216c40d8847f08f202641e2817502ee019c0318a2d13d600fc1a484eb04520db41168139026e20b43e8809f0b3d075e0e5899901ce009402580770b5e30e45f0816d026a27240bc817b09d207b460b806700c628b433889ea82db072c4cc802501ce04d44bf816d13fa075c51e838b042e088c506804b00ee321c5a84223826a272404c80650011075e09a89c90132075c0f7ca0d00ca00120ebc9fd03d6072c4cc81fd03ad07ae0e58999013207aa0ebc1cb1332012c26b802501ce11fc23c8099078a01dc2d78c3903de075c1b041ef872607bc51641cb826a272404c81ca826b04d44cc80c308fe02641e78061001104d6061847f013204d400281f380da0f3a09aca0d0196026409a81eb88fe11e41e2837f071628b451e84d7181a075e0068008826b023406e8047141a04d44f580250b6a16bc0058271143104d65068047026a07a42da85af187207bc51681eb17c207b416481d683d713a451e83930bf507a61bf838b071228b451e87951475075e2d78c3902f205dc0f78a2d00d6051a09aca0d0197080c50c400b836216f45f081eb03d2032c25e81350015072e02d800883930dfc5f141c7838e072406c80dd132507264c080e1135d071e4c1899d01ce270a093c1271402087450541278406082c50b411180c20f3a01fc9eb02b22892001c98d06260c64001826b13022664128847f08f2264c1e285270221000e0938151024e134c002803f1306006418c831308f2000c34d822d04ca309c28b400380c6261c032898b00ce26444c782cb000607161bc852082a307dc34d4127800a00fc4c18067132201944c584eb131a00644cb820513260df4640899b099619fa088c3af1191027612482fb03ad00fe4c0898d005a0014022808d013a2644036898b007e1a744cb403f931a001404e899100da01ac18c898b04e204440e38987130200341898151007e134c09381c504c9071e4c3898b062e263c1708201059621f20e2cc19184226540ab8984824f2f74093415182222634002809d132201b44c5827106322604006831304d626645ee8251024f340443c4111931a001404e899100da262c13880c3063226040168313022209ac4cc825101fe1e2a088c09d132200141b9852103ee001404e8991131a01b44c58981011a00b4022899709d216fa04ec0c300f900fe124803e80a305d40bb81aa807f09343488988805b00fc01680511a12260202cc17902ea009c0958c51133d014601f802d01d203944c9404989d60dba01fc02d000a016c01f899d01d2270a01fc0db01c626ba016c005134e00b44df80dd142500b602d812713190016002802d036e0122016c02d02f605dc06a802d01f60012016c31306320164132803f000a00b40a88051013a09340f98048819b271c1388a0a813b27bc13889ba80a300fc016815101d20c64088831300b209940ba81c50dfe1b4c126809d13ea27bc4dd8051019a17042ff8cb513de33fc32689fa838b0014024c17902f601220a8c03f022226b402c89a3005a26940fc899d02a232d44da415181c614b4148411188fe0d9c1e7800502f605dc07d80d480fb11fc1b383ce80b300140bc817b00b100fe002817902f600fc02cc1b5006a008201fc03f140e26bc002802d06320c4c1328001049a07e407d89c304e221e403e8cf6807f26bc01680591386036c01f405982f605dc06a4049806e008201fca07135e0014016831902f20c4c0bd89c304e21ae4010803504ca0004126878a800b00144c98151144e0134024802d1a1226bc02c81c908fe0f3c01f8089140e31a408881f7038a000201fc151005a01640e48009063205e4189817b06f200fc60b82648113080c65c404982f205ec60b812a800b00141d6802d00b205440e48009063205e4189817b182e0994044400582f205ec0028049182e2622088c22318d101260028313063206f41328981005a0934004805902a20724269817902f6022427c8353044d00fe269803e800b0024016805902a20724269831902f20c4c0bd800506f2305c132803f8222145a002c02d1a1201640a881c902f205ec00289ad007e083c024403f82f205ec01f8049982e268a01fc04d0012134c18c8313037a00a413280770b5e30e4044804903de2692002c005005a00fc1898319037a0994684815103961c1445e804106aa0a4c0e389d283970c4c18c81bd04ca00b40bc817b0396089e01081f38a5e1c320e5c313063206f4132802d1a1205440ba804106a60d6c3f488bf0fce071e1078025009a071201fc02d00b205440e4800908fe0c640bc831308f211f40bd8d0504ca194401f8d01036e277467d8020807f01340128d0909a601dc2d780891872071a002c0050b5e30e4016824d0492002402c81510392134c01f8d050112071e02481ef13dd01260bc817b036e00841a984f8807f09340bc817b182e)))) (q (q (ReplayFast.packedGroup 6 0xf0c4c58c4f00a603e44c14027932e264427381b706f200ec004817902ea05ec26e803d078600841b280bf008a103c1248263130a2624017809e804b0e7404e400b8012011c0e28025001601a40448008804b002c0238cd50011002e01d806900da009c002802d0016009400c8009008e134c03c851480170114513813700d6019c4f2800b02b22882012c0ab075a0014022802d004e01b4023803b07260e744d68a29004a01dc2d985a30a5e0fa2013c047009a0094013808d0256267c64f8c2102c90236004806906ce022623f83c3011a313a026c04d0012011c269808907861452044c069009a0024044836708fe0232044c17502f602ec28980b8809b0014023836701561a7c0318065009a00ec01680770b5e30e4036804d01120da44ef8419073a2822036c047001201b4290408d81f20f3a036c047073a284c004806d14220334026804709a600ec1898479142a0234002802d134e006401280770b66168c61384b50a2a0eb41f2408d801201a40368a11019a013401d817502f602341e180bf189e092413180d713e201dc2d88c0b199630da066c37f142502ae023809d8a420022036c047001201b450a83970a4101b604e806b00d90276023800919aa0012036c15b13c101a6006803d0009016608c81170ec1012e08a817e808f002402c804706f22e52023c04700b2285c01d800902f205d40bd84dd007a0f0c5ca8365017e313c124826301ae27ec014804b141606dc010804500ee16c46058c3709a201b2025c02901ae01bc02580770b6216bc6058be1186e12ec26883a3147e271c20683cd0749011e02c803d00b200241e1809d026e02ac02c803b02ea05ec05f8c4f0492035c03486350bee31dc03b804b008e03e44de4069989e035c004817b02ea02fc1318137007627c44f7804b00ee16bc5f0863700d102ae04e8059001205d40bd80230052009c26e83c3172a0d9405f839104c627e44e684130ada27fa034c3cd00d1027602c806f0012033404e80230052009c1e1817502f602fc13189cd09ba2e541b2840f07490276004817502f600f404e80d70155027607f809d144d03fe01e803b01d604442d88077008a013402380ff01f22702088cc0b01d601bc01d800908fe05d423c847d02f613741e18b9506ca02fc1d2840d0492098c31a865113fe013427384cb00ee30145f440ff82f605dc026804701aa2702066c03b0012284402680cd011a01dc2d88c0b01fe0f0c0b640ff8076002412482630c6a27c2046c17502f60232066c0d7001205d40bd803d01570f0c05d409f989618d204ec03b19f101a60ba817b00d226ea046c023005227c4034c3c304c602fa02cc00500d2019402c802d013a023450b8a2b136a282c0128088811b00ec02c8069013a00240028045003200b41898479011a139c61f836b004a18fc26e89a7135e168c2968c2715be0f9a046c03b00b201a404e8009000a011400c847f08f211f450889ad190e194426f808d098d02760e48a33070a289a046ca2b0ace14cc5174079862611e4613406d990228fa034c69f00b300b4002806f007601b40338059188e08dc07f80790ef61de4140878680b301bc002806d00d208e4035800d005a01e402c8379001202341c5838d13ca3314518840f02bd02364f481af03d10166033806b00da011401d8059136a27a44e38a0b019a027a02cc03b001a0114036806b00ce0274005c9c313ca26bc5038059004a0234138800a813b006400484df098e019c0368045007614b404e89bd133a13a4012807718ee1a1c27a84cb0a66272a04ec06d008a003401d80590b6216bc2d08be10c9a2694012808d0012137c006809d01560eb41b98c0e80b301dc2da805880f30014033806d003200ec50089bf142e269c50984e9071616d463b8687190219bc50e4069800a00b4037803b00d2285c509838b022101a6002806700da00b4037803b00d2033403c811180ce0dcc07f878080f30e2c5038271138501a60028067005a01bc07f877a807700240348151022207dc001898d132e00ec108898880d305440fb8127035a01a403c821d041e27a44fd84df0076001400681d5056e07a60a989d680f305440fb89e1142e085c4f884df00760014006807902a6273a0d6c1ad043e087450741ad835a285a01dc03b03d107ae6808a0113e207f44c641e989be098c0ae41d781ee0012088c11103970034018800482db0c4c23c851b0a32136c2c64111816207dc04180cb81fa0012058c47f00b60442004c0091469027e01285b5011a002e00585ae807f0c64189817502f602ec05e803b04cd002604f8009136e00fc18c831304ce03f4058409f9332027c065413782f205ec0db806d0041032e01f89fd0052286410780cb1392038402380770b66168c0bd8009136e00f40ba83190626099c05f83ad164904d613380b0819700fc00489b706320c4c13380f9016305d40bd803d017100fe0bc817b182e00fc4f58135143100fe065847f079e286402d8999007e28340658a2d016200244db80eb040619ec0228077004e056c4ec8c8d147504d60658a2d016200fc506806300ba27244cc820300a5032e03589eb00ce27240308999008a02c401f8a0d01962864138820310fe0e440ad8a3a8197272407089eb016200fc5068009136e00ec0fb80cb147a05645128a1904e218dc29685fd0bfe) (ReplayFast.packedGroup 6 0x18140768173013224d408e84a71276062c22585fa81ff08fc60382fb05ee07640cf8577066a0cfc07f82d31062184c02640ff847e035c0ef84e700e22a243d384cf096a020c29c818b0d1e03fc2538b55025e2182260c2f705f6236445c887b00e2139c2604293980e067c06b81ab068a0bec17b857703b210dc1df823f0c02251440382930146177c3048639128518060ec8c070bfe183c30088a88c1f164c453860180e2133a2ffc17717ea320221bc8af117221ec0388437098117f622288fa8bf7043c0b545f98bd217de2e981668beb2fd461344e3857a138c16045f385360c6a266c4b1087613322f0c9430ac625d21b6c5ed061908ee11a823b00be2ffa13ac87506da0b5c13a45c18682239a048c0910635168619280a304fe08fc2d085bf854609620f2c1e703ca33220a3c063028d16f617a807102d516ee0f385e08b6f016c04145b5807a319a1dfc3bf120516ce62c800d18cd16c62c988d68b5f0bd40b440ff864e03fc35181728b470d0c30582788b430c9404e81ee842b08545d0459f91b2028c4134589951629ec10a8a908aef15dc13f828310f515de4418289115d15c647a844b02d515b61f58549896201f2293cc9302d5091e2478246848712d40188242897712ec5c38cc1153912ee293820b042e2dca123c1170305067e123819f0666035c2a880470a1a01445fa84bb0562309c2c48365098e0a7c296c041058912ee28683330b16152426341d78d26075c04142b186660ac425d452794fa07fc5444521822e2fb2289c7a70066005c090450d8666153c287858a89eb02940c044bf850612fa276c3290089087610c821d04062e921d7c3af0bd113a61948be6899b0fac03e422181ae06aa0cfc24704420bec0cf44cb80e611440b443af8ba605a2110c24704420bec17b84cb099a0e8c1d783bf09cf01c414181df097a016c20c8b0a899f035c14181df097a2e8c2b3856917420b0c5cf44cd85ee0bec1d783a3077e10de03884370979132e110824705ee0bec1d183af00e20efc260c0d70d5212f225fc28d120112f614181df151112ee12e831a896b00c4041447d83ea001a23dca571586039c58640dd94ae292406e8a9888db0a1c14188a688cb306c62c826a886f01740eb442d83be250a20cc5930499104e2c9887287d3003c06a43e780ce2f6c07643e5997e2fb21dfc59312010ee62dc85d8875f164c4a143a38b26229a110c24705f60bdc4a282e312060b5c19f822110ea0db409785e90c520092110c177048e0bec17b88a900e20b5c4818283128a0cfc171833300ca0e8c18d823d04ee183c300822109e225ea1d1c3150566072c5d1869b0ace2e821ccc62f0ba1091e19983468487005405d4241825204b400380c3048609e425f8241048d0e5e347869284eb17ac064861104e90e5609782ce823b128c08e439388f610ca1b6c90310ea01344a2429d853a0afa16bc2d712890da618a82c486ab14042c5431787b6257a068c31b01a2001a16fc8f503be24ea121c24304f10b5e45481df12050b4e44180c9106109361268900844702dc11142d197e617aa149c293117107d606981f485970d0c0ca41af81920d0c0d742a38c12177a14cc0c3000d0a4e0c888068523201c0228934851f1fdc02288f081a303440ed42718aaa0b02129c60b0bb10936064887283eb0344010406583ea2ffc0328006849704cc0b3422f847a0c6a114c31506220afa113c505118d089624884951029088e253818a83e70a7c18d41ef903601144ac41ed898215920e5c333039507a601e8364829b006c0a641d780b6001a0eac05f198d072e13381c985620c6a08ec11d0315071611e82768367158426341738a1205ca0d7c4b103290136064804c835b04e42588192832312546724173814e09620b6c0a719d105961a18b5682bf11942364069895a01a20a8c4b1032105161908caa820705cc081413783660a62095c3250155019e19480668223126432c40ff864e335a066c0431705032e1988cde816312a467040ab892633c204fc48d022e0ca40c1409d891e3392022c493008902361a082ed025e063c2f585e90c2218a45f24089828a001a03ecc2d032501e60ca8a6d01e501de2588131032501b6145864880d310dc5f54067892a0612029c3db01e10136097818e808f144c6144045814a0612017c3b9077e1202013c0f918f90096169830505a1002e24f83a7182900262b3899a800700240058027000600940178cd5132100be017807c804b009c00580250006002402283a51729011600580271326265c4c6852d005e260c0718003007600240ba817b008a04dc4c582710c9a17f41e18617017e09241474045807a000a017c00b004e00bc0338991004a2654031898700ca262c275847d0866011401d8993171e19145418229059230242b4899a805f002c013800302ee3164005802701f2000a013c027005e016c0eb402f804e032c030869e804f072c0048027008e0012013c0270396009401d800908fa018402f807b00b60174219802f005a011e1e18c4e805f05dc3bd876b0f0604c44f089df04e226e2013c1cb01620212012c027004a01841cc802e804f00941c8800b008d0096013800b004a011e0048b950005009e012847f004e00be66c8004804b0e7c012402780b60f3a012c379004a002c01d8009000626344c88027007a)) (q (ReplayFast.packedGroup 6 0x3c6196834705c6092c2508483008e024407888dd0c8a244c48c844b022e06042ef85dd0b92174c0b38129000e030c029892481e30cb41a382e30b3e092c2508047064207bc08a85dd0c0603c447388f5052e0962078c24b09420cb408a804703de0d1c171859f02ee2fd4078833f04820792125c32d02ee17d2120c297067e0c842ec85df0bba16e42e48603059e0ab409485390a86001c2c680c309422564052805283cb0a5c190832d068e0b8c0bb8bf5008e259408a80450bb217742dc860319460ab44ba85390abe162c28784c681e30c841488935128604542ef85dd014a0f6c14385c90ba603c406180070252309c0b384a1089624ea096c6270bb60512015c3a3023a169c0158c2b104d041e24f8cb08137150c4b8402b844200ac04d8903050e25ea04dc02b0122134446e82871249012e19f8ca080570244081804b00ca0cb419082f30a6217642ef85dd0b92180c26887510eaa240c4a28115067e0a5c15582ad037a14ec2a0802b013608f4132402b92ce02940bb816f012204b40158107165609cc029897a825b16c44e8404b8122012c081c577124d012e032832d02ee024419082f3009613443a887551206251408a833f052e090411e8467055a150c29d854112e2026c2e783bf01431114125409b867e05bc015846f0afe26a4501809b01420794096810288cf0c840b7861b0c4200ac2d4846702890eee08a832102de0ef41558467077509064a2829705e609ac132831b037a0ef42478971048200ba285c68b0289134626885930c7d13462ee86030c6d0ef619081150bf60512025c2f306420eb4032817702de0cb412480910132012c2ee85a90c0618dc3a887551206251408a833f052e0aac15681bd09a2150c29d8971077a08f412f830d0afe280c50d85bb0a150ef624f831b04ce0ef412084808c6f164c17983210c6e250a322c801014a244a298c321008a14c44b3463f864214c44bd404b8642012a029c28700a507be190860f03dd18e66058c368c0b046440d46018676011a11ac1b5036e08d2289c2fd068d073e08d8512816b073c05a82688b63009c01c855d000d169e08e858f865a167a117c0310175041e0b78099007205fc08f85d9020e08bc0154531822a2f9a151c13102cd0a662808cdc851f12844b741138226040a13ac3310b19047608e822084b3150c156411d84b21fb404888b303220cc40bb8bf504ea231c06b80bd023a235c1ed8c27022a12840918ace84b30644198817717ea09d408e809105460c7c30082e304b2220c3fb8901051e23c417c828b0bbe177428383db11ce169c3018115052e14c42b382ac84b302440c8833102ee2fd413a811d05461804171831f04fe08fc12c87df104a16c417c8cdb100e181414b833f0c1616e414c82ce84b308fc13f80910662047415180d7017a0962151c801124a23741fa8913064a02ae66d82a30155096608a832502fe2b2c2ef81230c1212842c782588c0306442fbc331068d0eee30183ba8b6314042838c291029167e17c834687eb14042838c2912250efe00589768323064411042798bee1772120c3f507e6013a0c8c1910b622514413859f11b202444938321052e0454174817f0bba180c15581c1055a14ec2a085d90b72182c4bd83bf05161d543a8823f067e09e413b82cf018e079c12045b1904e167c4bd890311b20a2c048892706420454179817f0bbe17742e486090ba6336c29180f10ac6030c003897702520c1622281668323180461585b10322177430185d30bbe18242ec860b01460c9c1df827f047e18e431f853f0ac625d41798115088a0ab40b38305053304a414c82788c031804048864511ba200413f823f014606442ef86090c722492322c649100e0bcc322464985ce1922300c091116622e417486008c9330ac322c601064e028c0c885df0bba182430183bf04fe08fc08a863904b2250c2c18bee8c7f02442bb460181221fb445c88b30642185c08a82970c0118de14b853f022a0ab21d1c3a3115118d619a8975022a051422285268c4713641344617892a0512307c321091e046c0c141ad868206b2300c5dd0c0614fc15645ff910a0b9c445404380862e2a2fdc5dd0c060aaa2d0c13909620b3c66181928aef164c492457185d60bbc48345138d160ab2273c6a50b520512267c011002e020a260c903019221d2236c46d097e220a253c44b02cd05060a0800688f72a642948a9c886f0034090415d818205721c9c4510896253a1aac50912c90cd603888a685bf0dc41c942d3826604bc43642b394da063a149c5d30bd1075626d8516833f2ec45c0825515c9057615e84e302b9062e24f8c14823b07543f680a5118d025604a81da81bb2fd404e40d981ba11ec06c80e115cd03fe225896a813b12a4613409181fe0cdc603819f01ae014404e84a901620aec15980910315027607f8c070aa2035c028833717ea067c17d82f705c606ac04e8065086e09d408e80710fbe16842ff835484eb1294613411d8aee035c05e81d51492047428987df113a045c56541d58146317a08eca4903aa144c5718acb03be0b7c08b8806813b1fdc457888311ea01c408b809d192615c207fc293033a0a4c603819f05f60bdc2bb81d9077e130411f80ff10ea0d0c13a40ff847e067c60382fb0aee0bdc19a82e3064e03fc428888b019201c42d185c30b9e) (q (ReplayFast.packedGroup 6 0x68411e83310ac60b540cb8298847b037412681a1008e08f42b1819705260a640c1819b03222fd461384a102460efc22d84f1164e2d240df88d10872233214cc36f068603c2149c6ef0fb220ec2c981bf10ea13c408a819b0322040c0918b26847b158c085c8310fbe220c45083431062065c19a404781ba093402381a51049011e48080dd049a06844398343114e011c4a1810b05ca0a5c65b86270c5616e42ed861104e6235c196823d0c7d09ce13e8298808f240406e824d034221cc1a188a70ac60bc44ba813100ee0a4c023424d80521b143e5827300521e143e58797050a1e843b283a30f520b9414b833f03be32dc313862b0bb6184413b823f0f1e0cb4362860f0f7e040c12640d182ee034400343a38ac60e8c19680290f0a1e843e584f10f8a1d943628115088a164c3e681910206048c22d8b48874700a43e5878509e21e5c14287a10f1e06fc2c987cd0662066c0c88b86853308fc13b426f837e08fc14b83ba830711e414c803a820712842a3858c81bb09bc0d280dd05e624940c182ed120d037613781a101ba249438b884911ba20041a18183120e04bc0818331184e128448c8117072b112c180c1670b9e17442dc85db059e0c0412341838b3e0cc41c940dd84de068406e83a307d20cc41ca8183068617020c1c1830dc2201c613812f05561284316881b077e175425341838306104e14b82ab0b7208f20c1c3210e42309c08a84830942060c49d81230bba112c2a185a50af214ac2948b30872b1bbc61384a110ce150c1ca43e9875e0fa4413894512060cfc096c2ab025a18b423085ed0a990fa62c980dc825b04b415543af882621d21d1c0dd0b3e0cc416a80f10ac60d0c1b7c593104e25dc19ac115060b111409885f900ed0b562c9887481bb2094439890106860b544a182970556189c2ed861d0c7e0cc406e42d58ac6167c4ba833100ee32b431f426f80521f2c13786c505a909be13787a90f420b9c0ce87a10eca09bc3d482970d8a164c3e68331184e12843df82dd8a86047216ac1ab04e70cbc04e824c84df167c198824d8b261f3211ec5d90c3603761908115028a0ab424185390b19026e2ec867d0a9900ae2c988a8805300a404d802b065e05d45fa809d08da037411e824d0b261302126c59310ea25140468902847b24041268873011a250a113c5710bfd026e015832f02ea2fd404e802908da03742b1834705aa0c6c04d823d0b2621d4260890312ee0d0c3098150832f0bd4179888481370cd448088a710e625d417a81af088a015609883ae8053015401480dd005605d4197834717ea0b8c17d809d032e24044398943124a026c137833f009a0a5c66182cc832f0a1c078c5931205026e480887312f6250c492833f02e215ec191827300990156015804f865e167a014c02b065e05d45fa809d01ba106406e802b065e167c1a382fb044e092417181f702ea035c6318197082e157c16e809b162a14ec64483cd028e03c40278ba317662d8426481d1063601542758b8918860dbc550863d005218e216ec02b065e05d45fa81750946305426383cb162a159c26b8b10832f03740cb422780560cbc0ba8bf5044e02c46128cd2844f00ac197834705f6167c113419785ba164c0cb894485b30d04182422780560cbc1a380dd02ea035c16c82270ab2026c20c8b14844f0374015817508320e8c58a85670ad22c445878c85160e089c58982d389a6145a113c583044e251400582d2874730240ea800b044e2c4a0cbc92712ee065c43a409b8746026c49343a38a7e0e8a1c9c593124d013e17c82fb009d03c607884c68673016c1f4808481a3034418d41478a76051a16ec925128621cc4ba829705ce0ce216cc53b012a315a112c01b0542322a085c901085a229a06ec19d0055034e0ba833d01b9034616e810a8057035c0d5822501a2092c250832d068e00ac0fb809101ae12fc0c885130ac60b6c22d800701a60f3435483a500e20e4c54d422581ae06ac068832d068e00ac0fb809101ae05dc28982d505b6158c18d8007097e034c112825d16f20b6426c84fa85b300ac0388a9f08f625ec2c284d0844b0344196802b03ee02442898347097e0b64112822109750896068832d02ee00ac0fb80910a260d1c16d800701a612fc2b1856117ea035c3d3861504d2131c2888225104e249c4b38115014a2b2a112c2250b26134229dc01b002e035220cc41909810e563ec884910a20e544334531965a2ce40ff8b2289a300ac04882f503ee209431a89248443135c27d4191866213ec26a84d30b15034606882208217042c26840d183220cc4048802b03ee144c0bb80d1068d134629b804e86730d042d040d185aa0b6c06842238672088a233c1ff15690efe08a8604874714f448c419b9932066c2c54395852e04721b6cbf905210d5608c8bec860b17a431482ab852e0b9c1ca42918646161a139c29706d908ee26f823a84b30b9c1564227844e259c46c850712f5089e12c8503044d09661aa88d684832fd419d8752839f13842ad411d8642073c30740f1803a006406a404792ea0454182402b81ae06ac015811d0122092c24184a1008e22743ef88850c1e046c19085dd0c06196c078888b052e0ba412c41ef85ce0b3a078c5631142150c5f640478496128419680470122048c078881b10021fdc08c8815104a0a1c0f2c3db1661) (ReplayFast.packedGroup 6 0x7ec10383a1010d081e1958081037e18720fcca7d0b0a081c5b941bf868a0cbc19581b7036a06fc1778585152a07f45cd41bf836e06d40df85850402086453d41bf803e004c08f81b7037e07e4107835f14bd020630a860d065e0cac26184c5068a155c04042a7892a139c2c3408180de186c30e82a70c6a1b243a9808109121ccc08a8145089a0bcc29346358c3a0a9c2ca8634854f130c0da85fb022a145c1534635892a17fc27382908c3b1aec38e81a90b2a1c5a153cb3b169e0a9c594461b8d5a1b9c0d485950dc118560db81b50c2a183635986fd0ae306a4144c5950df508d60018bf5065e0cac18e8013003e06d400e80d70172183411a811f0512186c19a86cf0df21bf437b8067092a04542f186a7068a15c230dc235036e06d430ac34504650a2600f8013023e06dc0da828906be01c452e81f914bd08d606b80130032020c30a83450469185600980d700322e5a306c60d0986145a306c32b098613141a28bb10aae15ac5e046058026006400e8175017200122ffc7170a7e1d4a2fec20f03f22a4a2fdc013003e069c08f45f980e229aa2fac175067a2fd22f9c7010a7e1c421afc701022a1b4219ac6f701461b3a0f7c29703dd036606c835f066a29640728ac4885b10b43c687910a061e4a00ac015001a02ea2f2c37118d9173613c84e88b8315ec24684308b7f16fc1978725013916fe4a381a70b2a250a2ddc55f098d16c625782ca8b53028c2df8ce68b4f0dc421941938bf2064a268c45709a116961b883ce8aef123c08d85768b4304c4266426184ba098418d418583da13ea076c0ed17b60612104c4af041212da2c8c5f30ac9163601e81e906ca13842c84137845a04da2b7c56f0b1a22c428188b48b1b142428289148adf245c45b85071251060608b8180830f0ca40548186857b0c5418882bc802300442e643638cb6193a10ac1150ae10836192824683f7192c0fd820d042207e45d241fb8ade07ec10a42c980020b241b14589841e07e41088a908b0b2dd45c0820314fd15be5cd81ff175d057e1f5811702be15ba2b0c32b0ac10efe22483be81f303e40024047864a011a2bcc2fb068d0fb6244857887bb0fb41eb83dc8b03091c08b85268af312dc5fd836887270d0c1c943bd85d606fc14b83bc8aef183c65f84008ae32b345658ac9054e093c2c3456185ee0d1a2a3c32b0a8d15565c48b7f04062a1a2a3c29b05ee0b022a0c29b05ee0b821dfc117077d14c60948153000e030c07744f5893a12e2275c21103f22eaa268c49b0971130617d8c06897f13b40528c9c896b177432d83fe894f126c13a44a388b212e2236c45518f503de07b84b4886f2ff425b439b80b60e6a216c42d0f9e14243dd442d8a0e14143de441b822e09e41234419825e153417385f888270e9c60943f589d631221f7c8cf0a12256a1f6c3ed0f6a0f443dd43ed87be0f644a543dd87ba0f8c3d743e9802e10da1e2c89700e61e1a1dfc18117f612da1ddc3310b150ebe24b845317bd0e8e2748cad03250e4e0a28cad00ed0dbe2cc8766828331a40a0436b892613d21b4c32119dd09ae18c80030a020c4c135401b803604821b1ca9903fa2e721b0c4e106c90b2e06482ca86bf036406f80db01c6293219ac0eb01d2290a035c06b06ed0c3600a800d01710b5616a8bb483d30f0c0f442f1842e07f45d4410b82160b540758a5a85ab042c58c414183b205040f8410982120482164c1f9041e2a3a10dc1770be5060e10d8182857f00f41e242b58a02000a0a7cc0f06ba0d7c270814e8533135426c82be852703a4527427189ae0d8a10eca4b152a03a4552421b843a09c4102821b151509c610e8a9104022aa2113c1b5044d09be05287d2849b00dc1b04241890e12242428818847b003c00680d4844f06dc119421f979a2f541c28ab283d313740f4421380660b12104c5e50325078e05380a30fad072615a81c88337066c10481e303fe085c2c442098336087c104858883c729fc1058b748337066c0f181fb042616220f1cba503fa2aa20cdcb8d16fa081c542419789c215520c1c18317362e8410f8a888307060c54e82091529060e1058207175d053626c84d518a609a4133803906d104de26c84fc8217037c0718ab281e30b0429984e304e103765ae8a9b02a62cca055c4ad083501f600a814c808f02a428380aa8057037412681a10056249403e88b3008e0694400407d910a249446e828510920cb41a382fd09e2158c16d891f02622d7c0c88392808f068442488dd0686221438b8325008e241c0ef82730c1a181c2c9892706620fd46138cdb094a02a448940478592158c48f84b1047e0c940b88343110a065c098844500ee01f42f585e90bda11bc1f783ed0c22174c333830d026e09cc0b484230c7a07840f1807506d500ae06e824d034a0374085802b065a144a015c0dd049a06840858047044e00ac0c1833101e20eba0c1c02b05fa089c0ec8293030603c611e80f08307060c0cd819117ea309c2508123077e14c211ec3430b26209c4a2826f11b100ae11388310fbe222c441802b067e0cc4209410b81ba09340d28563008e037412681a1047a0cb40cb810b05aa0a642c081830322090461384a102460efc22d84f1166a2d2414285fc85cb0d0c03b42d582161bbc3ec8841050a13c408a859310ea06440818123166908f602380dd049a))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc24a83a0851304c42a440cb83520a24159849301960d7c2298435069a1b0408b83ff0cc2178c04f82270d950ace14480cb06be114c21a834d03521afc360848f022e0ffc33085e3013e083436586010d6d0a2606581a703521aba065c35f08a610d41d8833d064e032c39b838f0c8e18bc19a840281970c9c19e835f08a610d4065838f0c8e172c1a2834b014a124c1d940cb867a0d7c21a80cb056619740d3833505121ba2159c327067a0d7c21a82b2864f0cf41d8835f08a610d405887290e56032c19387348197122c1af8435069a0d2c06584a70a0214e41b1433d8762035c05884070e520cf4398440787aa0f8439e4327864e069c36c4403834e1b6a1d8c35f08a60ec420182270e8d100e1af84530762164c3a243b186be10d4201832708060cd432e861f06be10d405883b10e6a0e3c1f08756876319842f1865d0c3e100c1af843501621804106870307620e3a19ac48f06be10d419a4403834e0d7c21a80b10db2100c1c786470c5e0a2411386e885130d3414444038162069c36c83e10dc90ec638783e10e0503ce19f812f019203ca1afc4070162089c0d481a706be0cf420185930dd21cd438a80a508a20a1c1d8435f81620d7c36383d50e610d7e11383ad06be1d5c36386e5083b0d2c25f441b88ea12e2203c699044e1cfc2c9873c8807089c2c986ca86bf0d7c37484930e7d096e2a1825a81f3002c0cf80cf819e03e21fec74d08861cd21f9c37718d90ace30f838e81e70acc079431d863a320a1c7c34900e60e3a1d8c073069203d41c786190b8d0d8e1d8836307f90cf61e983db0d79081e2a185768163068c10380b103521ac2193c495069a045c25a809e840f02c410380b106960c9c24a81a3067a12e424c86eb014a13b42ef8625076e140c378433d81620ca421a84590dda0cf41dcccbf048d0cf624a8335869a0cba193c2270162068c37a42078346069c36640b18162126c19e40b1840e02c41938201069a13d41dc87410dbe123419a43b98af60ee436e849507e50ee62588171069a0d2c21d85c10771081e05884b906e211dc10380fb0542135c1d24335822e0cd404f432781620c9c3a684b90032126424e87470e7e1ba420181a90d95100e08b8483069a0dac19ac5dd0cb6112c1ff4327816212e42588483092e1d1c21d8327066a19921f9c171069a0d2c258844508620ee6332832687431abc16586d4840f0dc425c856308ea081a1afc49509221b6a19ec0b109710cbe08b83fe8163089c22b8459065e18bc058843509620cd419e8747092a0d160d386dc867b05c41a6834b0b82123c0d386e8866b12c419386690bde05c418e830900ed02c621a834d0e8202c43a682898a7a12341fe40b1851202c2197c45908ae10d4332832f08c20c9c3a08289891a123c144874c865f116422b832f0962089c3a685930e950cbe332843502e20c9c3a0832f044e1d32144c6df067a0a22058c435069a0ff41ff8539022e02c436f432f869a0d2c2bd853d194a11ca193c34d069204c420e42ef80e20bbc0b5425b8806118c203408789d6021a0e4c25b03910b4605282cb01920a1c16841ef828a0ee40f7431d86960d3421841f989aa14cc0fc855b055712840024165866212941124005800a05920cfc005033d0a8600285ba851300146174103800a040a04ec005013909560028c3a84a3001423e41f5800a07d20d9c0050365093e0028cec847700146754235800a3202113c005186108960028c26837300142634021800a00820dac15702c229ba002c1b9036a001419682670a02000c5fa421988a61a6210ac2a10219083e1f98412840f11dc3218432803b0d0400e4181891e06020c3c493030d080624b84a283f700cc34941f989aa31920f5c5bf101106fe0bc82248377134c11d40a185da02820b9c32702e506de1a082aa833f002c34f817b02f20dd41ad802082eb16643c341658662309a08fc4af02c903f6573852315d902fe2d880c905a1020654681ff1561007e257854c803b04bc266401988a6325a009c44b0835001600981b9003206ec00e801f066217d418d8003000a140461480be803f020400f81b9003206ec1a280fc8103007c08f808106561c4426184c50aae17cc1958701065e165438485fb06be0bcc59e4081803e020408fc1b9003206ec07ec31b02ea03f40024081865e0cac00f808101fa130c26281b50aae047c0db819f049e15ac56e419f8a0206d42b5819e836f06d412a82510ad62e0208fc11f04aa09445c440fd8026007407e80b8823f2b841278aee803f02040f5832b068a089c100801f06560d141138201098613142ab832f036e004c0da801d03f207ec08f80b9035206fc2ff85950e39080626184c50aae06dc0da86f70be607ea0fcc1b7036a095412881f8823f06dc0da811f049e16141008ad8823f06dc0da8ae3149207f456d401f865e0cac18e8013003a1b3c37e8571092a02e43598ce5066a178c35386cf092a1be4009801f036a047c10a41eb8102130c0db81b9098a06ec0da831b068e05dc0ba860503d606a410382f905f6155c10785830bfe1c7439386f3095e15a420c81150dcd083e00f81750026047c0da8a1d13b627fc127835e840f0a2437e408180062fd411a8080840b081454241fb8aaa17f45d181fd1541021e5bd8205173102060db8013003206d404081f7068a) (ReplayFast.packedGroup 6 0x7240588371015a075c22a813c816312cc1ee82c907ce113c2a8845f05a900c6058809d09660cb42bc859f0356001c018818909a60a820c4c12903f2162c120403180620054196859f0312098c1e44031802a08bc01883ab0b4a02120c4c32d0b3e0d1c0c481ab04f70a8403283a0831300c41d8409780fe025c0d540b1813a12cc19685790b3e0d1c06c81ab0456001c13481290482143c150409d833a158c196809d016202fe1f383f704960a0c1a283f281630cb404e82a1068e158c0ce82fb03a202c413d84f717ee0af426980990312000412583ff019202fc58e8b1b160a0a1c2c182a9125109ee0ce8563065a02741a382fb01620a840e882e304960edc04c83ff068616c406480bf01de17ac2f4828700de184431485bf046e077413d830b059903be2d880c901dd0ffe2ca859912090ede15081d109ba09a2058c3e307b2218c2df83b7095e02c21fec5950b3225ca1fbc3e704960fcc1f183450b7e032404643f3895e01e62cc859500f224121b1c0b11251090612085990b2a20a4482894706c624a21f3c5990b2a22aa1b1c33f03dd00fe001802d0a0200fa1abc54310d50b7e24483be84671f840c0889e827b16341194097800e04f419383ab012d0af62698622849f0d8c16f423986e2088611083a4846731ec1ab868118a5085645587e109da2262059c0b5016507360e682bd17e104fe644823280bb00dc042805d00c232ea056c37108ed022604481ab015a062409f8214846708e4127823287932ffc11b43b7922e165c48a426d845609b413443b18456314a1d0c1d1046d051e0a385a683ff112440e4087810e2e145cf81ff17790e3e5598af701ca2ed20ebc3a5006e075a1b0c03706c10d8e01b869286bf0c8c4014357807a0d5c1ac435d811206aa1acc51504d10d2600a8b92840b01c425d8589040a29ea11ecb431566054c5b441258a7608f4092434587c60f644794259852e045412c431b8a1a0a82136c03118a5093e26c84f880b301643b181150f3d050e28881b8812f050c1278c4d012d02ce0fa83f7079210ca056c0ad0165097e2ca85990f9d092e2ca859910ed014e0e08695009a092c25084b30c02116c07f825f0206014c02683310b3e09b45da425f8966013412584a101fe116c08181c1067a05dc30083310aca14cc29b83bb0636097c1a38599127e25844b682dd014a248457482fb04d90cf62cc8820866b166449f43098b32234a0e1c59910dd0706069804c80a7014c184897481ff113c07f40b381660082036c1c1038601b218bc11902cd0c0e28781b884db09b4440828d11f909b614382831145061e107833c80db061c036405387c60c5a026c103009a014c4bc828711fd014e0268103068a21c402982d911fe032404689410d3206cc1b1835908b9014e02689630206014c1a28871066a208c24988ff0686032413f828311aa2294196859f128204bc0c785e70bb60514260892280a701344b182d902060d1443888ff034e208c05280c904da014c4bc426d8192170c2e285a30bb60c0c022406d80da166a0c3c06d04d9013619a82d9030e040c1a481a306be0d74026836386a206ca1afc2d9030e040c1a481a30d3211741ae804d06b206ca026c3a7093207b412a802d0132019c2ec867d0b2623f4026893e86bb164c437434d998a04421a5c30d07e501361a0804c830f040c1a4832905b20d2c27681a30bb2177433e86030b2621bc47e83430192063c097893f0ac2248408a853f05e6061c15688d306160cb42d182830b3e228a1a5c59312c10a46246854505210c7618e81108693164c410434583460b6219ac1a705b103be53680ee855f14e4157431d847a33120f9c1f30b210c261f183d912c10ba6656836885b30a2401481028513165412dc59912f105c6097820880f303241a18071050601e2081c7c70206164c11387c88137026c09541038f8a16643e340b185b21532055c4e106b901b6036859905d2040c058816505421d2c39e81a10d8e12b41ec80aa816302c412d806c8163040c150806d0b321d2c03684af087a05c4244816f069a02c41848288815701b421e80aa8207040c15582e8820701b408184470b321d12174c2e900d9040e036810305d316542cc875682070cc4081806d0b321d1418e871b023708ec26e83ba815705c40368489069a0d2421b80aa80db01b41a2874302361d2421d806d02e20d143a1848f02361d241a6831d0e32045c1ff86570cc60ba42b08722863b05c41a6820685d30d341a484450266108208dc06d0ac61c8c18e875502e20d2c1a28743091e0a8408d8719066e143411d82250e16162c25283250a021cec05483b71612194a08dc171091e0c8414b854305d2046c2d5833485bb0a5c17482dc868b01b418e82ab0ea90cf61ac81b8866b05c41a6811b08090c9e127800682e305c40368327066a034c3aa43358b320c9c3ab80d302e10c9e2ca831d80da164c3a742b3818617920b8c06d02e21b8a12dc5990de105c62cc86e481e7077c01240cb8232096a036c1a7044e068c03686f50b261bc2058c34d06920c72036c227019602c41a6806d0e9a0ff4098854906861c52036c1a9019602c40b8872d0dbe1b0c24a80730e961c4c1f080c9050e03cc20e806d07ce1c7c39c8707013206cc288811082e306a4258857b02e20d341a4834b0262109433286690862)) (q (ReplayFast.packedGroup 6 0x88417b89f684830cb411082f70cd508e603885ae846f04cc098877082bb0cac0a5801105360bdc2cf815c845f176c2ca892906d220a2110c1d3036507fe1f5832e83c3150c1aa41cf862a0c4416041c98266061a0dec43f0545061e03882eb02d105b62cc8862823712140b6410d85ce0c5a07ac4dd09c20eea077c599128d02be2cc895680cb0cfc0ef8272804f019401380978b3223ca013c065090a02bc00282ab0952009c011844f01de025c05880f50b3223da058c5990ff1025e1eb83d90f31009e03280af000a12a42b180b1004e113c04b81a10219025e24284af012e12da013c0af00ca0f441eb802711d904362cc884281630c6c0e740af80ca0ffa04bc6730cea19f42ed854d021901960328483090a121c00281e080cb025c011856300ca02c40fa80050952046c11f827f0136065467280af0bba140430182a1077600fc29c80d102e3166448a411b8b322322058c5990f75019604b80230ac6046c03282ab000a12a405e8171037a029c11f844f0542166440e81eb067e0bb405883bb007e14e44018123030d06f609585db0cea177c31280a707b2113c25b846b0765061e18f8297023226842384171800a12a4155802302db113c08f814d0b321fba0a6c3d9014a03d208fc599119d03d608b82df030211ac23485df0bba189432d817080cb025c08d85630046072c08f824b00ca03d40ce80230a36029c1ec80bd15f204f62838ca681eb09fc053823f07b2011c0958325015e177c28485c90c1205b407a8257054222ac037813d037a13dc11b411b8ac6097c00282ab095205341b780470f561f0416e82a102361e8a0b8c3b5030e10020a6c0230b321e4204bc1c9012e00142b184a90136065419f81710b3205320cac599102d05c625782ab089e16640a4c12f0442256a04dc599126d025e0e480050952026c04b859903421f6a04bc09b0392025c1e883d70342009c42d40978b3205c418d800509520aac0d082a110d220f407b8c33007e025c2ef8501029105c62b182ab034221a442580ad85ba214a04dc1c9000a12a42b182ab0686026c05683d107ae009c40740ad8b3207fc0b881ea81370d0c2578563039208bc1e883d7015a0c6c0ca809b004e23020cac027125902b600285630556073c11c812b0bb219f40ca80c30a9a02b44964239916a233c16e88ba845f08bc1a185630b3212bc22784b7041219d409785db06360402117c5630686166411741cf8abe0aac18181cf077508be257844f04120fb40978908830f14040c3422185da07e608b819283eb16540f0c59912d107260e481d78342092a0e5c5950b32236a0e4c563037706ec19584af0b2a16644a3854d025e0bb42f483470c520bec01281df115506ee25785950b320d8c4a34199864a16020c4c2eb01e5061e29c83ba829b068443141498c4a32a209fc0a704dd04ee17d81ba824b0ca41af410d8fe604ac456410183d604ac45d40fb8ece04ac3c840f7907a04ac3ed40ef81de029405387e481df05243af4027800a02b41b882a10ac632242fb80fb0236009c17e40d186420962065c177030d02fe22580ca80a7008c02940b580b603da057c3250b51025e24280a9077d00fe19b854f0b15008e1968347016a008c01f404985620ae42c5403f8ac60c6c17e402389660cb40578347007e008c0d5825f0542157c196859f0c020c0c024858b09aa09ea01fc0af096600fc05b85e5065a167c15081ab09ee034413d8245045e025a01fc023007e180412f40b7865a15e201fc32d068e12cc01f80af035500fe25983dd05f6008c227832d0b3e0674003803f02520aac12040b58046097a057c02301a6097a01fc45f024601645a1402789ee009a011c0b5016e008c01f80af06a616da05bc0230c0200fc1f383ff050602bc1bc80b5082e12cc1b88c69044211540388a99097a2a2454b83e303c20fd432082c7016e06ac11185bf0ac2049205bc18d033229bc09d810106a6094205ac0230bca02be01f808b015d02ce58780e1153502be01f80230c020f9c1ff8283074e12cc09e898d0316117c2278a9a813b16544a3403f804600fc041c351054100fe01f8023065a167c2598083067204fc17d80510356088c00581248107008c01f84b3074e01440c5845f065a167c32183cd08660a8423a8511016500fe2598023054214440e880b504d202bc05b8327035500c654c8b5b02a62cc2011c031065a008c01f805b01ee020c5bc803304d2099418a85630542144c02bc4db058900fe011803f00620f2c02b832d0966158c1508239068e0bf428684550139015e018802318d20cb42b182a1068e0bf41ee850d03a60b241f340238062008c19682a1068e1374024c05b065a11940ce826c80470cb41a38031065a167c64483cd0046009c27b82a0804f0e942368236804702fc1168031065a167c64481f7079a092420b83dd09f2000426482bd09a6135404c802704ce162c3218315021a008c125813d01de0ffa011c05703ea008c61b85f11872012409ec5990b2a01cc4ab4049955a012454740bf80620cb42cf8c89046e0744150409d88521204255819d017d022619681cb068d00c619684b3013a0d1c018835d05fa022434d814d054102c626e82a0811300c4259809d0112022c0d5824f085e001a044c031096602740d5814109660cb41a380d9007e005404481ab0a26) (q (ReplayFast.packedGroup 6 0x1a40b640238016008c1d680948047008c144816502bd008e0ca8023012e0d0c1958027034a05942b180f907fa11242ca810501de045c257812f1802064a011c023012d066e13f8c6a8047009c0b28023068612bc12f81cb059603240ccc23f04fe184a0cac00b049605760b28026812f002c0ae8095012d059e0f8854082bb05941ff400b833a002c01f8165028316542cc8928827714f43ff40b789c606ca005c1a1001502c61428bbc80fb02c4123400b833a002c01f816504bd002e0ce800b02ee00fc2ca814100fa0914120810f027614e4244816500a602dc5f683fc816f014c21f86610bae16f405b83e680fb05040ce803f02ca014c21f84ad00460cac0bb857907ce159410783fd07d6045c2cc85bd128e173c331807c82930bec1604141833a00fc0b281048277102c209407d8266107a005c19d065605dc60382e305ee0bec03e80270016059412f81cb07fa0f9c2248071033204162cc825080fb05dc03e40ff81a600fa06ecab5043e0e045564087820a3112002c1a10009012606e81b5163e056c53040058056050400281490aa2143419d85f7063604ec0ec84fb0092116c0ae80ff010e20c444e801d1141057622d888b01fe021a0a4c33b0af105062b0802a827711e4112411b822e123c1f24101822a059c080811a800b04ec00288a711ae06944128325005615444b781a105ea21cc009812f02621782002c13b034a2094198859f0bee250c17d892505ba0a3c002413b834204ea080c1010b9d04ee015813b107606943f68551119a045c0a088b9068204bc1768394828315440d2883b066e0bdc2b1859f08b623440ae887b088a04c417a8b628277069409d87d902ca21840238840827700ac0ca819b02ca15440d2833704760a842c5813b02820c940de8047029206ec47a41bd926a25640ddc12f05da004a0a0c8070fee1f7c0978140833705940ca819b005503fe22280fe83370cdc11d858b03da14620cac02b05ee17da0bac131088a046a0b8c1ed04a9053665780f2829322e402388e681370fac21c820680af0d6418a8056807f01a40ca814d087e009c034812b029200fc0028483055605dc19884b30136116c0f68565026614cc29b80f5077605c428c857904c2076427d80870b3222620a6c02700d2057a01fc00509060aac01f815f02e205142ee865b0b3207844ad41498d2a009c09581a100d212cc0ca848902be10fc0b6813102ea052c07a81710aa2116c21f816d0262122407a81710aa212b412c816d091205341a08b5d029214bc1044175804e01a40af812b034205b421f8195091205d42b0817082eb04c412c811a82bf16644b0414d909e23940fc8930828306246578064825701a40fa411f85ce046e0ff814481eb03d40a2410188c616b207dc1330262213a01fc33704360bdc0d9823b007e137c11440f781ee1ff408c881281ef045408b8910816302c42ec40f5822a0bcc13c4069812a06742cc80688163198c6674069804e025405881a100d202f415584b3089e116c07a836f07b2300c57b40f58966116c22780f5095a03dc1ec811b064a084207bc4ad090a1f043c880fb015217642ee89b302bd03d62428103029a25b2034c5990342014c21f84ad05560cc424280f506de20741ec84b70ce619d4331862f00d2078409481331006001c0f5857918d2150207ac1a100a610fc25682ab0662121407a83d9096e02940a683ed0cea19e433b891b0bb617242e9857904660dac298823881eb0aac259845b0342014c19881770f820fac10387a30a1a15e40f984fb02ea08ec0a083bb04ba021a058c095033a166404a8027016203d4256843f090a072c128812b0bb619d425b83d90342097a07ac1a1009902c604a81a1016212cc013809503420b6421f84ad090a12dc33b85d30cea176c2598027012a068416c843f065a05dc117825f0af207cc10a8315039202740a081b3048a088417b82e1053207ec0cd4095812a034c04a824b01ea0f640d2825e81eb009c12781c081630f6412f40958376009c07a80b10b3212143ed886f01ee10fc2ee865b05560252058c599004e03d40de8131087e12bc05882630aa2158412485e70bb60404095801d023d098e133825985c617da108c485096e19d42ed8259048e04ac2a8811e837b009c07a8599095e0cc441088d3089e04ac05483250bb2177c33e860b0c12153449f859f055623f4451896d068608fc13982f504fa16040fe825681eb03d40e18599087e12cc2fb83310fb60014155847908b621a41f582071096143417b82fb009213ec0ec8087106503d62cc84b30bee03d4098843f095e0b8c19880b104ce154428682f705f6116c27d814b0492279c5b785e90092174c5a98b5d037a084408b889e81630aac05882631039099e13385d90bba19f42e98077037a0d0c08a88de84cf04c421f8485028a0aac46f891b04c70d0c2b640f58b3203d200fc2e9003d03d62fb844f104212bc17182ab11fa25b41a18117032604bc19a80f50365096624284b70cea176c1f6812b116909462ca88288493153403b834311d106ee0138289049609441eb82490bce08bc2b081bb07fd0926124807684a3092c127c131087e1214104824986860ffa0ffc11504f107e61a181f8838306940e0415f8cb605bc0af41db8a8a0d5204ac1ff10d101f60f9809503b601f40034245865a) (ReplayFast.packedGroup 6 0x203a06ec56301a306c40688227125d03462c9892c818f002c04840c58b26004a058c1ab00ca031408080c70aa20bec0ca8013020a112c278819102ba116c05881ca818f0404089816d0556065416e809b03ae158c08140c580ca17dc08040658b2602da02bc207000d00a628580d08027004c152802a8027001c06e80c50982042c175810b005202dc0d0816f02ea037406280ff002605c417285e90c520622009c0ff01ba031401480b7034205bc1a081c3034a03bc1948175000a004c03280c7027e157c07986270c5a176c2f684e900ce063c0878099018606e40cf81d300ad01960a6806482eb0374062812f02e9037600580b7000a03720bac1a102dd03762b08007038205d406e80ee82eb0bcc15284950016158c05b81a102e903760d2800b016d00d606e81f9006a07ec55740fb83de03ec499420b8a86207a104c5930fc1081e29f854312e505d60b7800702ea05c20f3c11908760bba0dac1b502c2055c52341b5958e056c522419d889623aa02cc559024601646208b3c82cb035c32180d8814f0294053812882bb00ac1038005041206740b2800b036a079c089815d008e072a104c31b040f00a40d0819b833602da02bc33304d2015c13241ff957e148c55a41fd83fe2e9c0fe8b9083ff085c1058b7683f707e41be8aba800300041788467151d07e606e8035070e0dec558403587160e2401a40dd81ba087c1c68383179d07d61ba837308b907c6213837683df03ec097885e83c7164c07c41b7903a14f441440f981f2068c07c81a7102e089c4b4886303c6001c30b85d90b7206dc49b856312c212c4098806c83c703e40f181a9016d078e479886303c603242b0808d126d078e1958283068e0bec44c41c3800a070205bc0b703ce1dd205bc1e3020604c425880b70386069c3b3806d888a01b20f1c1c303c6158c3d5812f068207c43e780b7092a07ba0f8c227038502de05b800683c7069c3b340b783ce1dd40e181a70ece089c3e7832b0f320d0c0f187ab0ac60a6c17b8103096204c41d1810f016d078e0f38775065604bc0f185e90c5206242bc878683cf068c0e141e3835a040c0e18227034e1f3c3b38329025e0bb400987c10542080424b83f108a6154c3da841508a2043c2e641e189de13c4449414180520504002815c825304a43f782270b261fc20cdc5930201057e2da811082ab2dac5e48155168904f63f58505103104d63f7813d102d049e098813310a504964f6856713d103b600180ed00120f142928a130a3e285a076c127001300244cb407d86320c4c00185010269014e17382970a8a0db2003c15f000e068c425400782be001c0d487a2800f01f4401815f044e24a4092849511be03240cd88b5000e221c141807100a603b448a809909320e9c088865f0a0200ec12a419b81920d0c67282530335001e0af88df01920d0c03e822712520494401832d0b3e0d1c48482e3025e004c0c7891b0bd208042e984cb1219001600380048057001c01541db800e0b5a0ebc0070f51072e00387968393001c48141c3800e1f2a0e0c00712f506f600389668377001c41341b5800e1ee20d8c007125506660038944832b001c3df4193800e219a0b8c00712e905be003887282db001c3d0415f800e24920aec0070f1d050600388d8827f001c46b412b800e22a2094c0070fd9047e003880c8227001c3b2410b800e229a082c0070f09040600387cc81ff001c48040f9800e2592077c0071049031e003896e818b001c4a14097800e21d204ac00712a9024600387b280fb001c0d3892480f307ac03c8593101501e60038227100d01b6179810080d30bfc03e405389260294076404f89a61452025c04b108e14f4426404b8a7e0d5a01fca95175a039c5724029800e024200fc3ef0a0a140c462400b8052001e0058069028201a401f819d020a007c12f83ff009e025400381cb01de014a003c33f052e0c840b78ce7014608fc13f85d90bbe012c305860908de15f42bf819b04ee095c06180c5018e06c40f3800700da04a4089404f807e0674082801f04be158c026812b087e12b41f683df012e0d3c0858104807f00fc069801f0d2900fe00f825f049600fc029812b009e0f7c04b83ff068616841a783fc809f007c12f8053087e04ac25783ed020a088c0878419012a013c03c83e6807f092c0e583ff003e097c2d880c90686066200fc00b003e03e40a0401f81fe057401f80ff03420cc42cf81a5027e057c00f817081ff069408f8105012a0da42ec85b9036e075a01fc03f01f3069407c403f807e0f9c08f8095034a041424483bd0d1a072a01fc2a501fe0bf401f8563032500fe08f8563034a057c01f8369022a180425285dd02da09d430182ae823f158c08f41938b32228a0b8c0ff066905b607f830882bf03fc19e413f81fe070a08fc59501fe096a085c09b07f903fe0d280f90016069408283ff028212241c981d681f3059401f40ef812a0414244843f0266047a067c3db05a102ce2478520815f12340ed409d827e078c41c40978b2a02ba04ac5990139014663d852c806b0dfc5e84027821602cc16a4023806a084a005c2a50ac2008c04b800b00d204ac20b8027068601dc2f48667026210fc2568095093e01441d381ed084609541b380cf0d3d014609584b300a20e9c0b84095868616841fe406982ca03fa013c24b02ca)))) (q (q (ReplayFast.packedGroup 6 0x12ec0c584e482e3045c3ee40ff836a03fc0c48a4e810307f4040415f8156308c04a85730ad6057a040c0811501041608281fc82b30ca42c04127824e24fc097886e81db05641008b6701da2d920b4c47f08f209c415f8c22826f066c091412d82463114195829c802300440d28c3481eb03d40b4410b968a14ac59840f5854a04640b8409583f602545e180ed178902560858105179101d60bf8075168204145a2407582fe079c0768b3e80d71174017c1a50362022c0d1802f03f206ec039807506b600f4008808900d604dc5394075834a06c4045802f03f201cc0cd840d00ea0024049c40903561204666809280eb06940d8808b005e07e4039840d01d6159c035cab5153a03a4528402f836213fc21a81a5081a103c0dd81c3009a068c03a8095081206c404581ab01ea01ac0178991132e03bc4c9402f80ea069420481b1011604b405b8ab503fe00bc04440f5930e29cc53b848101de0f1c53840958336070c11b81310a8e1dac3b787590eee0bd424a80b080eb068c0dd81a5081a070c026840f033606c421a80750eb61e243b58495096204c407a877d0a8e052c3bf854d0bd2199c04a81ef040304140858b6a8283029c0a041fb954a2a8c0778aa883f306c465e4137826e04c409541ef83da13f202bc55900ae29aa0bfc17f14cd079e08580ef14cd07861f8810883bf164c43241dd873631b20c3c1a702f60ea2075c18701d62bec0728ab881d703ac0748a52830f2bbc5dd80e7154100160c3800482c3058400241db89a200120a2c1450009055e0ab800482b7056c00240cb81960012080c10100090766344800481a3034400241d7883600120e9c79d0009072e1a680048033006400241c9840200120e2cc970009070e253800483831a640024111822200120dec227000906ee22980048363116400241af88ae00120d5c4970009068e0d180048353126c00241a7893200120d2c1a90009068625c8004811300940448190833f04c42228b5c833b0e640b5419b834e00120ccc19901be03845984199960a03ac580419596b614a45af406780ce178c3538329092a15ac2c340898112009405b419382f605e401040918122068c3bb41918122089c03287bc82c70fa40b1418f812202dc11385930f2506260a98ad481531ef43b480a90f25061e22b84b880a301441b240258226009407c418598820324025417f94d203bc532413d8416201209ac1350252141c09e4175822e04643ea4171903e04540b4c91d022e2012087c10f00e605a2065c49902ee0e9c24084290a6a15940d98351019611720b7c42903d905b600185250a46284a057c1e7073202ba0b0c41b0865057e5608bd9020a2f4a0aec0751575056e0af839118d9055e2d9831c829b111411c414588ae0dc4344414181160094526413f832604fc113886a827f164c43441398a6606e209bc1e101c6228a096c0dd016d04ae07180dd106500961ea8024823f1144012411387c20092087c4410049042e1c28024820b0dfc01240ef86fa0092076c38b0049038e279802481bb13bc01240d380221572068c2270099004e1a0812c800b0014009407380e60092050c3f9037100fe01f80a10439031e149838e818b298453380e314a9025e11e809702ae0584539409796862c840ad8a6681130f4c0124047808e14ac2948bac808f2f242978bae805714a42978b348017137461e400580560cac2bc800b012200142c981a1012e04ac27881a50ac206ec0cc81c903b607641428047174206f427f818505660232023c047075a00ac062856103b2002c0488561050a0d0c002859309e206640ed812f031228045d0862b009e18440e28088818b164c0a040b1828a045429340a181d60394578407580ea009201ac3a5006a009204ac42308d21082048c19b01a602c2022c2b50b39009604881a30122089c06280c701de009430b88ef018a031c07780250c2e0514249894d0c1e25441798115008a02441a183050432254a012c025121e164c4864025812a024411380a1008a031c07780c501ba13a4087832b004a034414d82f701e100961a080c701de031406e8067013213a4087832b0122027c09782ed0f6213b44a480ed0a9a17a42e98629059e009414a80f105f622440c381df033903b624c84b1009a197c15040dd818a024406380ef0f6e25441238117041a060417f836b118602644a685a112a6157c08940a18ac2031c07780c501ba043c27480d1012215440d481050f6e17a41b585d3129a0864050895281bb0344048804501ba0ebc2a982a081bb06a4113804d035a04e42f4862903520cac2b2854b053e14d416282c1026e0b8c17d8c0f019a0094045810b03ba03b46684045812206a404880c5018e03bc06e885d013e2164033809906521dcc02280a310ae20dc085811382860442085c4970a6a09ac1e040dd818a031c077810b108a154442c8117041a20dc300885706d60372085c0c5018e03bc1908145022a124c0bf88570c0220dc05180dd812a1dca062c091044e03142ec867d020a164c42d85d90cfa03140828593012223b40d480dd016d0416048885d11de06a406e87b6818b068c0484095835202460058091000a031404a40c7834e0694063410182be0d2c32c40dd81920d0c0d7818f009a04bc06e40ff836a2b42079c131025e2222077c0ef1022089c08f40ef8b26) (q (ReplayFast.packedGroup 6 0x6941cb40c9834a090a026c1a50099031e067801c817f069418640bd834a133a05dc0d9003902de276801c816b05cc00e40af838e0072016c02d003902a60d282c2814b06943214085834a0212045c1a50115028e064801c8143036c00e409f814a0072048c3db003902360d280bc80e301c400e408381c20072032c0e7003901660d280d4808f0a2c00e4029851a00760d280290ac6040c222819b037a02dc00e858f00ca1da43c484f1008e1f0c0348090808f06940e4802f1966022c0ae401d834a066c0de80b7031e164c0d2801d017a146c21680b70f36028c1408aec805300a40e48cb3034607140dd80ba805306940de819b016a068c03281a505da1da43e1879b0eee112c19f8028803b00740d280b7037a000402385930f11011e2b1819b037a0be42c781c1008e06c402c832b053603c40df8c44808f069402380b680b306940468058808f32cc044804680cb0694032401d834a02dc0de81a3013e020c0e081b10206164c3bb87ad003a1f0a04fc1a5016e068c0d380dd19660e9c0e0809f020607b40a5823713d2095204fc1a5086a02dc0d1819b037a06ec2c980890eee1eb43e18769068200a60978028812b031c54d405782f20282029c1af0b4d00a608b8300802f0a940918559002e03d401488190152014c4144029805202fc307405387b62d1a014c01712e60a9407a895d0246079414388f8802f0a942ac8123002e014c24a811500ae007c29f8013014a140c56980950052163c49e4095834a227c12185f880af0c8c29f82a680a7005c2c9881c802f014c00b854502320a942ac812300ae2d3c148851b0d42163c2e9820908960bba02bc1a50026151408c82a50ab2048c0298017026a140c2c78209089601c40578b4b00ae01340d7808a80a7069400b8545064602542b1804c802f068c0298017013e02fe2ee865b017d014e246854502320c8c02982e7052e004c08e82ad0a0618843ed85d5025e112c08640178b2607aa001c0170006032a049c32b0291000e1d383cf01260e9c1a881a70a02000c12a40cb88ba070200bc017019a020c0e98003132214040778169132d005e0e0899303a6035c0658631002e326a065c1a50c620e9c1e781c1019614ea06bc99303a6033621481c0817706940a580b7020608dc09d40b996422c7c0748ac680d312c409880690b4102860d380a10781018e0318a8e815707240914039881a02aa00dc039003602e202ac05502a102260d2808d003202342ba857303360b8c05d81af085610bc2148cb301da068c04481d318da0ce44cb40898112057c0b181548177158c0d181d7038202ec0a38144817732cc0448bd4816b01943d6409790aa164c429408d811a06f417a82ed05e6025c2c9890b0982223a04bc0070982223204ac3b9016502360d181a5037a0bcc2b0805b800e164c426805b0f4902060e1804c80c72d640a98b2e8087139432a812c807713740dc4001834e07dc0e0802f000205ec0bc803b0a02196401e802103ea00ac636400183ee07040178063074e0234021845d012a1a6c00584e50002020408280ef150a16240bf4095811a31b4049c1a70125010e0468c6d034e010c049c02b0cb1010e0e0808d012607dc04a80430562033204ac1c103ee1a6c1cf8063011f12ec164852f034a023a049cc6d03ee00bc03180930d36002c0c1409380c6069c0fb8659016a0e740c1408d838207dc01781f5074e069c046408f840a02da046c39103e1018e0fb8cf318d231b201ac035035e025202dc92302620634003804f035606840d88cb301ba044c0398b6b00222ad2027c19b000e048c07a8559034a1e9402789db168e0f6c291852900262d3c5a681d305a614d40a1404f800e06943d2891d11c20a1c0d1884d030a0d0c2d089230ac60234485402b811e06940cd802b007a02ea015c1a3034a3164031805b005607046468633046a0024092815313b6159c4eb402b83a6013c29a802a809f00f40cd81a503ae024c214845c8057074c0d181a50a76069c1a7800507f5005664882688027025c009802b0336035c00a832d068e08c427d8243057900ae02780d7002603e400a832d068e068c072819b0056034406f813105b604ea072c1df01f100ae0d1832d068e03e40d780190ac6075c07282fb01ee048c015810a81cb06bc1cb85a681bf068c05380fb0275005628d80d701f2066c00a80bd051603f42c980a2809f32cc00980d70116009407c819b0692013c196858f068e08ac17d835903da006407b81230215013e659802501f2146c00a828b176e14745dc401581f2164c465401381f2004c0d28191011201cc54c801501fd004e04b80f90312004c00a8a990a46013c54f40158a5e14940278ab68027062406b80f90336013c009852f0a4a039406f8af9002a2c6a009c0710312062c027819b01ae03e40f188190346219400980bd014603f2009c32d0b1e004c1a3418b81f2164c44d4015802a068c62c418981f203fc0c4818b0a4614a40738bbf039207a4575418b81f22edc28e8c911771062629785250a5632445eb40ff88f614bc2958ab4812f06940c840498092025c07480fe818b0664062413785f604da09ec1ab005e068209dc1950a5e14ac5b5401385f624e40098916815304f429f813a814f068c0a540a38152062405380a31031062605480a7119501760dd805c82ff) (ReplayFast.packedGroup 6 0x401a8075003a004617d8010801300340038005069e01cc00c8c090aca002429a8106801b00341a78cb2801b004c0d1813f001700ac00981a3001e066c00280c5022e1f6c2c981bd0fb9001e0058095000d002e00381ab0336068c0d080190362006c005802b0019006e0098073033600140468025013a293200bc013034600140398cbd02562ad200ac089007d001e0d185610026022409f844b001e004400a82f90036123c003807300e220ac2a1809b105e06bc00b8b4a800f003c0028a610162001c2978a668037004c007819b000a1f6c3e880710052298200ac013027e0044007800514c62cdc0328083159a00ac58140118026066c0ba400f8346004c007819b0246001400880d3002a06f40678445003601cc04b8133081e29d200dc00f033602aa00ac00f0336048c0e4800f0336048c0d5800500e602240d0802f08220be4555856719662aa2008c00f03360064091400f8336004400a801b03920fa41a8800f00ae0d4c010401b8656068c0088015098207241f48c6102ce15940f68c090a6e014200acc710029004600d80110ca9006e00880150376006c021401d802620d42c988328037070c008801503760fa4039800505c60bec15b8cbd003a006c560401d80e6047c06e80e30fc222ac0ac889e8037004c65e81bb000a18ec0d1813f0a7a023c41a401580e6047c0028089154e0bec15d8cbd002a2af2008c1c9010e01040f08052800b066c00e801b00220014013807f01820424029401b802200140d78027003a130401b40058026068c013813f0022007403d807f032600140e180810336008c00d832b05f6073c0f940238336009c0118c070245008e0138137003b04f4011401b8096004c2258005038600740d1806f0112164c00d87dc804700440168033073e001401b832b0a8e15940f685370382008c1b240378026066c0d1813f089600140e1804b02ea2d2a019c045002100b605e803303360482002c0050a6600b42a981b8805b00b42998196805b00440ed802c800b00b400b81ab000a0042016c011039230242b08016804f07240084017837a1562008c01700ba00440f68c75006e077412640118346005c02e801101160be4187805f006e021200bc19b037a0224009811f034604fc00e802701ce005c2c987dc802f004c0d1813f0116047c03781170b02005c19483250ba2013c41f85db05f6060404c81cc803b004c0d1806f0fb621dc194801c804f004c07381a3027e022c08f82a505e604642a1855916962cf405482f9169a037405687da801f003c0848186803f046c0c0401d8112160200dc445022e06740594017823e006a00ac5671575004e0cd8013037a00ec00a802d18ba035200ac1bd0336005400b803d004d005e0cd8015037a00ec0e4801d002e007c026813101b2173c33e81ad0ac201e201ec19b037a00ec0e480170982007a01dc1bd0026007402681310336005421a808900d601cc06d80550b9e174406180a30cfa181c03b81ad060e01e42c78129001a1fd43fc87fb008e02d200ec013037600740d38003007a196200ec0130376066c0de8017003e06bc00e82fb011600e200ec1af0376053a001c1bb0005004e0cd8015007607240d081a90026112c40e8593103d004e0cd803b039206840d481c1002e007c0eb8089002a063402c801d00260bec17b80c90196014c026813100aa067c0508ad4802707040d081a9002607240448bc7012206dc1b08bca80b30224038802705f62f1c0418065162e00ac579402784121f8a00ec01d0056009a01dc1c500e6047c0e08025033602240d08bc7156606a4045801705f6007e0278593000d006e039816a802b005400d801e801b069c0688c6d06ee003405f8061039602bc107803a803f007c0be818d0382016c02c842b18d9016e0de81a718ba034202cc1bb01ad007e039811f004a05f404681bd0a3632cc04480130926027c058801f000e15bc06e8afe803f022457882fb01c9006e00a81bd003e069c0be818d008a07040e4804d01aa145c0ea84b10262197c0f6806d0036151c02d401f82fa063428d808d0026027c02281c9009a01a4098844500fa007c56b8afd00ce321457a4015805a06f400a8013037a016403e8045009901f62588069039225cc06388f880b306f405b85930bb219f4022804d00d20b940e488f6808b06bc1b881d90ac602940b04015805a06f40be8c0f0072037c00a403980e6047c0128ab300722ae42b38cb3156900b60c681c1005a04f4022856303660d4422e40458002011403e84fb00b101f60d381ed0cbe144401ec02b007901661508139014e03cc092402d865a07042c78347190a0114016807d045a0744150813902da049c0924045874e069c0e9816f04a9002e02281c0800706bc0058cc50786003c006805900160e9c0d381af084e01cc001405982ee0164057403d874e19646368ce3007a07d40c94045808a044204ac58f0279007604a801c802f005c00e40b981720072040c1a50101006e0d2801a80b7069402d40e7834a058a024c049003901760d2805c81cb00740d2814081c303ac00e40df834a0d22012c0250039036e087801c81b3053400e40d7834a055a06ac1a502b50316062801c81a30694080407380e60072067c1a501a103360b2801c80fb069403e403f807e0072013c0270039027604e801c8197))) (q (ReplayFast.packedGroup 3 0x4cc07080b90a7a05c2006c013034604fc0028001001202ec0058007001e00c400681af019e06f404b8c09191204cc070806314e6080c00e400d8346003c0028073002e004453340098012002e0008007000a0332004c001001e001402440018026068c005813f0356068400981a3001604fc0008005036200e2000c009001a069c04c81a1000206bc00980070346302406781bd029604fc0cd8005012e04cc00d8071003a2dc45b6801f0a521f6a00ec013000e068c2b28537181206f409f800f009614f40498834803729dc2b38a788003004c0d381a10346002409f800d08ba02240d381a10346003c00281bd0856) (q (ReplayFast.packedGroup 1 0x1cc0de8cb3012e3024099801a8007004c0008009034604fc006800f035e00940018110801f004c00280010016068c003800f0336033c0de80971812) (ReplayFast.packedGroup 0 0x2800300020052001c013001600240d18007000a000c00c81b1019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20794 : (runProg 6 (evenMask 217) (s20794,get4 s20794 0) p20794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h12 h60 h64 h76 h80 h88 h96 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u127 (R u119 (R u103 Z2821 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2827 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2833 103) 119) 127)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s20794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5122,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z994,(R Z6402 u88 88),Z994,Z994⟩,Z2159,Z3506⟩,⟨⟨Z186,(R Z5334 u87 87),Z186,Z186⟩,⟨Z1205,Z6797,Z1205,Z1205⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3774⟩,⟨⟨Z406,(R (R Z5577 u87 87) u120 120),Z406,Z406⟩,⟨(R u29 Z1469 29),(R Z7041 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2734,Z4318⟩,⟨⟨(R Z693 u16 16),Z5954,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1826,(R Z7501 u88 88),Z1826,Z1826⟩,Z3158,Z4789⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5179 u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1014,(R Z6502 u104 104),Z1014,Z1014⟩,(R Z2213 u59 59),Z3569⟩,⟨⟨Z258,Z5403,Z258,Z258⟩,⟨(R u93 Z1292 93),(R Z6826 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2361 109),Z3876⟩,⟨⟨(R Z507 u76 76),(R Z5639 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1506 29),(R Z7180 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2853,Z4494⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z6035,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u98 Z1860 98),(R Z7572 u88 88),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3325,Z4833⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5230 u87 87),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u29 Z1056 29),Z6678,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u60 Z2250 60),Z3647⟩,⟨⟨Z299,(R Z5469 u120 120),Z299,Z299⟩,⟨Z1356,Z6871,Z1356,Z1356⟩,(R u113 Z2508 113),Z4023⟩,⟨⟨Z555,Z5696,Z555,Z555⟩,⟨(R u29 Z1565 29),Z7259,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z2961 60),Z4651⟩,⟨⟨Z900,Z6134,Z900,Z900⟩,⟨(R u98 Z1968 98),(R Z7679 u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3388,(R Z4885 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5280,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R Z6752 u88 88),Z1139,Z1139⟩,(R u45 Z2297 45),Z3715⟩,⟨⟨Z360,(R Z5519 u87 87),Z360,Z360⟩,⟨(R Z1407 u95 95),Z6956,(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u113 (R u98 Z2556 98) 113),Z4170⟩,⟨⟨(R u12 Z580 12),(R Z5803 u120 120),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7340 u88 88),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u127 (R u123 Z3038 123) 127),Z4755⟩,⟨⟨Z942,(R Z6246 u88 88),Z942,Z942⟩,Z2049,Z3456,(R Z5084 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5134 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,Z6422,Z998,Z998⟩,(R u98 Z2164 98),Z3531⟩,⟨⟨(R Z192 u76 76),Z5357,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1213,(R Z6806 u88 88),Z1213,Z1213⟩,(R u45 Z2333 45),Z3800⟩,⟨⟨(R u65 Z441 65),(R Z5594 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),(R Z7087 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2754,Z4350⟩,⟨⟨(R u80 Z708 80),Z5974,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1836,(R Z7509 u88 88),Z1836,Z1836⟩,Z3201,Z4797⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5188 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z6574,Z1025,Z1025⟩,(R u123 Z2218 123),Z3575⟩,⟨⟨Z267,Z5410,Z267,Z267⟩,⟨Z1327,Z6833,Z1327,Z1327⟩,(R u109 Z2365 109),Z3881⟩,⟨⟨Z512,(R Z5648 u120 120),Z512,Z512⟩,⟨(R u29 Z1510 29),Z7210,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u64 Z2857 64),Z4555⟩,⟨⟨(R u96 (R u80 Z823 80) 96),(R Z6055 u88 88),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u109 Z1906 109),(R Z7606 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3337,Z4844⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5242,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z6719 u88 88),Z1095,Z1095⟩,(R u12 Z2255 12),Z3654⟩,⟨⟨Z308,(R Z5477 u120 120),Z308,Z308⟩,⟨Z1360,Z6903,Z1360,Z1360⟩,Z2522,Z4042⟩,⟨⟨(R Z560 u76 76),Z5754,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2979,Z4675⟩,⟨⟨Z907,Z6150,Z907,Z907⟩,⟨(R u103 Z2016 103),(R Z7706 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3395,Z4892⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5294 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z6758,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2302 45),Z3724⟩,⟨⟨Z369,(R (R Z5528 u87 87) u120 120),Z369,Z369⟩,⟨(R u60 Z1417 60),(R Z6975 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2579 49),Z4183⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5812 u120 120),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1787 u39 39),(R Z7370 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u64 (R u60 Z3064 60) 64),Z4766⟩,⟨⟨Z957,Z6270,Z957,Z957⟩,Z2056,Z3463,Z5092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5155,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z6458 u88 88),Z1002,Z1002⟩,Z2178,Z3540⟩,⟨⟨(R u65 Z226 65),Z5375,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1226 u32 32),Z6812,(R Z1226 u32 32),(R Z1226 u32 32)⟩,(R u45 Z2337 45),Z3829⟩,⟨⟨(R u12 Z460 12),Z5618,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1486 93),(R Z7112 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2779,Z4362⟩,⟨⟨(R Z746 u16 16),Z5994,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u98 Z1846 98),Z7533,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z3209 u125 125),(R Z4809 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5203,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,(R Z6602 u104 104),Z1035,Z1035⟩,(R u123 Z2235 123),Z3593⟩,⟨⟨Z289,Z5434,Z289,Z289⟩,⟨Z1335,Z6850,Z1335,Z1335⟩,(R u45 Z2395 45),Z3983⟩,⟨⟨(R u12 Z519 12),Z5673,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z7230 u88 88) u104 104),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R Z2863 u55 55),(R Z4575 u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6074,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1945 u34 34),(R Z7638 u88 88),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z3352,Z4861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5253,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,Z6725,Z1111,Z1111⟩,(R u60 (R u12 Z2262 12) 60),Z3675⟩,⟨⟨(R u103 Z341 103),Z5494,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1384 u59 59),Z6910,(R Z1384 u59 59),(R Z1384 u59 59)⟩,(R u49 Z2531 49),Z4130⟩,⟨⟨Z564,Z5772,Z564,Z564⟩,⟨(R u98 Z1750 98),(R Z7312 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2991,Z4701⟩,⟨⟨Z922,(R Z6187 u88 88),Z922,Z922⟩,⟨Z2041,Z7776,Z2041,Z2041⟩,Z3433,Z5057⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5301,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1154,Z6770,Z1154,Z1154⟩,(R u45 Z2308 45),Z3756⟩,⟨⟨(R Z377 u16 16),(R Z5554 u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 Z1428 60),(R Z6984 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u60 Z2646 60),(R Z4239 u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5845,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 Z1796 103),Z7385,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u64 (R u60 Z3069 60) 64),Z4772⟩,⟨⟨(R (R Z985 u87 87) u115 115),(R Z6354 u88 88),(R (R Z985 u87 87) u115 115),(R (R Z985 u87 87) u115 115)⟩,(R u109 Z2110 109),Z3488,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5163,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R Z6474 u88 88),Z1006,Z1006⟩,Z2198,Z3555⟩,⟨⟨Z247,(R Z5386 u120 120),Z247,Z247⟩,⟨Z1278,(R (R Z6821 u88 88) u104 104),Z1278,Z1278⟩,(R u109 Z2357 109),Z3861⟩,⟨⟨(R u12 Z475 12),Z5633,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1496 93),(R Z7145 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2783 u117 117) u120 120),Z4451⟩,⟨⟨(R u80 Z755 80),Z6010,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1853,Z7546,Z1853,Z1853⟩,(R u64 (R u60 Z3281 60) 64),(R (R Z4822 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5213,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),Z6630,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u60 Z2245 60),Z3620⟩,⟨⟨Z294,Z5449,Z294,Z294⟩,⟨Z1348,(R Z6860 u104 104),Z1348,Z1348⟩,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3994 u87 87)⟩,⟨⟨Z531,Z5678,Z531,Z531⟩,⟨(R u93 Z1534 93),Z7242,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2946,Z4599⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6106,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1956 98),(R (R Z7662 u88 88) u104 104),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3373,Z4871⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5270,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R Z6740 u104 104),Z1119,Z1119⟩,Z2279,Z3708⟩,⟨⟨Z354,Z5501,Z354,Z354⟩,⟨(R u123 Z1395 123),Z6946,(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u113 Z2552 113),Z4151⟩,⟨⟨(R u12 Z573 12),Z5797,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u98 Z1755 98),(R Z7324 u104 104),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R Z2995 u124 124),Z4751⟩,⟨⟨Z933,Z6214,Z933,Z933⟩,⟨Z2045,(R Z7805 u104 104),Z2045,Z2045⟩,Z3451,Z5068⟩⟩,⟨⟨⟨Z173,(R Z5313 u87 87),Z173,Z173⟩,⟨(R Z1172 u55 55),Z6776,(R Z1172 u55 55),(R Z1172 u55 55)⟩,(R u109 Z2317 109),Z3761⟩,⟨⟨(R u80 Z381 80),(R Z5570 u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u96 Z1444 96),(R Z7011 u104 104),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R (R Z2675 u115 115) u120 120) u124 124),Z4262⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5858 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,(R Z7493 u104 104),Z1818,Z1818⟩,(R u60 (R Z3076 u59 59) 60),Z4784⟩,⟨⟨Z990,Z6374,Z990,Z990⟩,(R u109 Z2128 109),Z3498,(R (R Z5111 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5123 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z995,(R Z6403 u88 88),Z995,Z995⟩,(R Z2160 u34 34),Z3510⟩,⟨⟨(R Z188 u76 76),(R Z5335 u87 87),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1207,(R Z6798 u104 104),Z1207,Z1207⟩,Z2329,Z3793⟩,⟨⟨Z429,(R Z5579 u87 87),Z429,Z429⟩,⟨(R u29 Z1470 29),Z7042,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2748,Z4331⟩,⟨⟨(R Z694 u16 16),Z5958,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1827,(R (R Z7504 u88 88) u104 104),Z1827,Z1827⟩,(R u64 Z3169 64),Z4793⟩⟩,⟨⟨⟨Z35,Z5181,Z35,Z35⟩,⟨Z1019,Z6510,Z1019,Z1019⟩,(R Z2214 u59 59),Z3570⟩,⟨⟨Z261,(R Z5404 u120 120),Z261,Z261⟩,⟨Z1304,Z6830,Z1304,Z1304⟩,(R u109 Z2362 109),Z3877⟩,⟨⟨(R Z508 u76 76),Z5641,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1507 29),Z7204,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u64 Z2854 64),Z4495⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z6046,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1864,(R Z7575 u88 88),Z1864,Z1864⟩,Z3327,(R Z4834 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5231 u87 87) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u29 Z1057 29),Z6713,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u12 Z2251 12),Z3649⟩,⟨⟨Z300,Z5471,Z300,Z300⟩,⟨Z1357,(R Z6889 u88 88),Z1357,Z1357⟩,(R u113 Z2510 113),Z4027⟩,⟨⟨Z556,(R Z5698 u120 120),Z556,Z556⟩,⟨(R u29 Z1567 29),(R Z7265 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u60 Z2962 60),Z4655⟩,⟨⟨Z901,(R Z6138 u104 104),Z901,Z901⟩,⟨(R u98 Z1969 98),(R Z7697 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3392,Z4887⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5281 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z6753,Z1140,Z1140⟩,(R u45 Z2298 45),Z3716⟩,⟨⟨Z363,(R Z5522 u87 87),Z363,Z363⟩,⟨Z1413,(R Z6959 u88 88),Z1413,Z1413⟩,(R u113 Z2557 113),Z4171⟩,⟨⟨(R u12 Z581 12),Z5805,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7346,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u127 (R u123 Z3044 123) 127),Z4761⟩,⟨⟨Z943,Z6258,Z943,Z943⟩,Z2050,Z3458,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5136,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z6426,Z999,Z999⟩,Z2172,Z3536⟩,⟨⟨(R Z193 u76 76),Z5358,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1217,Z6807,Z1217,Z1217⟩,(R u45 Z2334 45),Z3810⟩,⟨⟨(R u65 Z446 65),Z5596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),(R Z7095 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2759,Z4351⟩,⟨⟨Z722,Z5978,Z722,Z722⟩,⟨Z1837,(R Z7514 u104 104),Z1837,Z1837⟩,(R (R Z3206 u125 125) u128 128),(R Z4799 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5195,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,Z6578,Z1029,Z1029⟩,(R u123 Z2223 123),Z3577⟩,⟨⟨Z270,(R Z5413 u120 120),Z270,Z270⟩,⟨Z1328,Z6836,Z1328,Z1328⟩,Z2381,Z3923⟩,⟨⟨(R u12 Z513 12),Z5667,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z7215 u88 88),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u64 Z2858 64),Z4563⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z6058,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7612,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3339,(R Z4845 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5243 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z6720,Z1101,Z1101⟩,(R u60 (R u12 Z2258 12) 60),Z3656⟩,⟨⟨Z321,Z5479,Z321,Z321⟩,⟨Z1368,(R Z6905 u88 88),Z1368,Z1368⟩,(R u49 Z2524 49),Z4043⟩,⟨⟨(R Z561 u76 76),(R Z5757 u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7275,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2982,(R Z4679 u120 120)⟩,⟨⟨Z908,Z6158,Z908,Z908⟩,⟨(R u119 (R u103 Z2019 103) 119),Z7715,(R u119 (R u103 Z2019 103) 119),(R u119 (R u103 Z2019 103) 119)⟩,Z3401,(R Z4894 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5296,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z6761,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2303 45),Z3733⟩,⟨⟨Z372,(R Z5544 u87 87),Z372,Z372⟩,⟨(R u12 Z1421 12),(R Z6976 u88 88),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u49 Z2591 49),Z4219⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5838,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1788 u39 39),(R Z7371 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u64 (R u60 Z3065 60) 64),Z4768⟩,⟨⟨Z959,Z6274,Z959,Z959⟩,(R u45 Z2084 45),Z3464,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R (R Z6462 u88 88) u104 104),Z1003,Z1003⟩,(R u98 Z2182 98),Z3542⟩,⟨⟨(R u65 Z227 65),Z5376,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1227 u32 32),Z6815,(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u45 Z2338 45),Z3830⟩,⟨⟨Z465,Z5620,Z465,Z465⟩,⟨(R u93 Z1487 93),(R Z7113 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2780,(R Z4399 u87 87)⟩,⟨⟨(R Z747 u16 16),(R Z5998 u104 104),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 Z1847 98),(R Z7539 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u64 (R u60 Z3275 60) 64),Z4811⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5204 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),(R Z6606 u104 104),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2237 u111 111),Z3594⟩,⟨⟨Z290,Z5438,Z290,Z290⟩,⟨Z1337,(R Z6856 u104 104),Z1337,Z1337⟩,Z2435,Z3986⟩,⟨⟨(R u12 Z522 12),Z5674,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1531 93),(R Z7231 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u123 (R u113 Z2921 113) 123),Z4582⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6075,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1946 u34 34),(R Z7657 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z3353,Z4863⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5254 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,Z6728,Z1112,Z1112⟩,Z2269,Z3679⟩,⟨⟨(R u103 Z344 103),(R Z5495 u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1385 u59 59),Z6914,(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u113 Z2549 113),(R Z4134 u87 87)⟩,⟨⟨(R u12 Z567 12),Z5777,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u98 Z1751 98),Z7313,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2992,Z4702⟩,⟨⟨Z927,Z6198,Z927,Z927⟩,⟨Z2042,Z7784,Z2042,Z2042⟩,Z3434,Z5058⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5303 u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1160,(R Z6771 u104 104),Z1160,Z1160⟩,(R u45 Z2312 45),Z3758⟩,⟨⟨(R Z378 u16 16),(R (R Z5555 u87 87) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6985,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u60 Z2648 60),Z4246⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5848 u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u103 Z1798 103),(R Z7489 u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u64 (R u60 Z3070 60) 64),Z4774⟩,⟨⟨(R Z986 u115 115),Z6358,(R Z986 u115 115),(R Z986 u115 115)⟩,(R u109 Z2115 109),Z3489,(R Z5103 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5173,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R Z6475 u88 88),Z1007,Z1007⟩,(R Z2210 u59 59),Z3563⟩,⟨⟨Z249,Z5388,Z249,Z249⟩,⟨(R u93 Z1281 93),(R Z6822 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2358 109),Z3866⟩,⟨⟨Z478,(R Z5634 u120 120),Z478,Z478⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z7147 u104 104),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,(R (R Z2784 u117 117) u120 120),(R Z4455 u120 120)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z6018,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1854,(R Z7567 u88 88),Z1854,Z1854⟩,Z3317,(R Z4824 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5217,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),Z6634,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u12 Z2246 12),Z3642⟩,⟨⟨Z295,(R Z5450 u120 120),Z295,Z295⟩,⟨Z1349,Z6863,Z1349,Z1349⟩,(R u49 Z2490 49),Z3998⟩,⟨⟨Z538,Z5688,Z538,Z538⟩,⟨(R u93 Z1535 93),Z7243,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u60 Z2950 60),Z4603⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6114,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1957 98),(R (R Z7664 u88 88) u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3375,(R Z4872 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5273 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z6741,Z1127,Z1127⟩,(R (R Z2291 u76 76) u124 124),Z3710⟩,⟨⟨Z356,(R Z5504 u120 120),Z356,Z356⟩,⟨(R u123 Z1396 123),(R Z6947 u88 88),(R u123 Z1396 123),(R u123 Z1396 123)⟩,(R u113 Z2553 113),Z4155⟩,⟨⟨(R u12 Z574 12),(R Z5798 u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u98 Z1756 98),(R (R Z7335 u88 88) u104 104),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R Z2996 u124 124),Z4752⟩,⟨⟨Z934,Z6222,Z934,Z934⟩,Z2046,Z3452,(R Z5069 u120 120)⟩⟩,⟨⟨⟨Z177,Z5322,Z177,Z177⟩,⟨(R Z1174 u55 55),Z6793,(R Z1174 u55 55),(R Z1174 u55 55)⟩,(R u109 Z2322 109),Z3763⟩,⟨⟨(R u80 Z384 80),(R Z5572 u87 87),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u96 Z1450 96),(R Z7013 u104 104),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R (R Z2676 u115 115) u120 120) u124 124),Z4294⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5864 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1823,Z7494,Z1823,Z1823⟩,(R u45 (R u29 Z3115 29) 45),(R Z4785 u87 87)⟩,⟨⟨Z991,Z6378,Z991,Z991⟩,(R Z2133 u97 97),Z3500,(R Z5113 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5125,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z996,Z6414,Z996,Z996⟩,(R Z2161 u34 34),Z3527⟩,⟨⟨(R Z189 u76 76),Z5347,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1208,Z6800,Z1208,Z1208⟩,(R u45 Z2331 45),Z3794⟩,⟨⟨(R u65 Z434 65),(R (R Z5582 u87 87) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z7045 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2749,Z4334⟩,⟨⟨(R Z695 u16 16),Z5962,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1828,(R Z7505 u88 88),Z1828,Z1828⟩,(R u64 Z3172 64),Z4794⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5183 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z6514,Z1023,Z1023⟩,(R Z2215 u59 59),Z3572⟩,⟨⟨Z262,Z5406,Z262,Z262⟩,⟨Z1307,(R Z6831 u104 104),Z1307,Z1307⟩,(R u109 Z2363 109),Z3878⟩,⟨⟨(R Z509 u76 76),(R Z5643 u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1508 29),(R Z7207 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u64 Z2855 64),(R Z4498 u120 120)⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z6050,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R Z1869 u104 104),Z7582,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3333,Z4836⟩⟩,⟨⟨⟨Z88,Z5237,Z88,Z88⟩,⟨(R u93 Z1076 93),Z6714,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u60 (R u12 Z2252 12) 60),Z3651⟩,⟨⟨Z303,Z5474,Z303,Z303⟩,⟨Z1358,(R Z6893 u104 104),Z1358,Z1358⟩,(R u113 Z2519 113),Z4030⟩,⟨⟨Z557,Z5700,Z557,Z557⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z7266 u104 104),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,Z2965,(R Z4659 u120 120)⟩,⟨⟨Z904,Z6142,Z904,Z904⟩,⟨(R Z1974 u104 104),Z7699,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3393,Z4889⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5283,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z6755,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2299 45),Z3718⟩,⟨⟨Z365,(R Z5523 u87 87),Z365,Z365⟩,⟨Z1415,(R Z6971 u88 88),Z1415,Z1415⟩,(R u113 (R u98 Z2558 98) 113),(R Z4175 u120 120)⟩,⟨⟨(R u12 Z585 12),(R Z5807 u120 120),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7362 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R (R u123 (R Z3049 u115 115) 123) u124 124),Z4763⟩,⟨⟨Z953,(R Z6262 u104 104),Z953,Z953⟩,(R Z2052 u39 39),Z3460,(R Z5088 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5152,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,Z6430,Z1000,Z1000⟩,(R u98 Z2176 98),Z3538⟩,⟨⟨(R u1 Z195 1),(R Z5359 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1220,Z6809,Z1220,Z1220⟩,(R u45 Z2335 45),Z3813⟩,⟨⟨Z455,(R Z5613 u120 120),Z455,Z455⟩,⟨(R u29 Z1483 29),(R (R Z7110 u88 88) u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2760,(R Z4354 u120 120)⟩,⟨⟨Z724,(R Z5982 u88 88),Z724,Z724⟩,⟨Z1838,Z7516,Z1838,Z1838⟩,(R (R Z3207 u125 125) u128 128),Z4804⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5199,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z6582,Z1030,Z1030⟩,Z2224,Z3578⟩,⟨⟨Z281,(R Z5419 u87 87),Z281,Z281⟩,⟨Z1330,(R Z6848 u104 104),Z1330,Z1330⟩,(R u45 Z2383 45),Z3978⟩,⟨⟨(R u12 Z515 12),(R Z5668 u120 120),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z7216,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,Z2859,Z4567⟩,⟨⟨Z830,Z6066,Z830,Z830⟩,⟨Z1924,(R (R Z7635 u88 88) u104 104),Z1924,Z1924⟩,Z3341,Z4847⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5245,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R Z6723 u104 104),Z1107,Z1107⟩,(R u12 Z2260 12),Z3672⟩,⟨⟨(R Z323 u39 39),Z5489,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1382 u59 59),Z6906,(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R u49 Z2526 49),Z4123⟩,⟨⟨(R Z562 u76 76),Z5759,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2989,Z4687⟩,⟨⟨Z920,Z6178,Z920,Z920⟩,⟨(R u119 (R u103 Z2022 103) 119),(R Z7769 u104 104),(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,Z3427,Z4896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5298,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z6766,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2306 45),Z3735⟩,⟨⟨(R Z374 u16 16),(R (R Z5547 u87 87) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z6977 u88 88),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,Z2628,Z4227⟩,⟨⟨Z618,(R Z5839 u120 120),Z618,Z618⟩,⟨Z1789,(R Z7374 u104 104),Z1789,Z1789⟩,(R u60 Z3066 60),Z4769⟩,⟨⟨Z960,Z6282,Z960,Z960⟩,(R u45 Z2095 45),Z3465,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5160,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R Z6466 u88 88),Z1004,Z1004⟩,Z2185,Z3545⟩,⟨⟨(R u65 Z232 65),Z5377,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z6818 u88 88),Z1254,Z1254⟩,(R u45 Z2339 45),Z3854⟩,⟨⟨(R u12 Z471 12),(R Z5621 u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1493 93),(R Z7115 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2781 u117 117) u120 120),(R Z4415 u87 87)⟩,⟨⟨(R Z748 u16 16),Z6002,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u98 Z1848 98),(R Z7540 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u64 (R u60 Z3276 60) 64),(R Z4816 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z6610 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2242,Z3595⟩,⟨⟨Z292,(R Z5439 u120 120),Z292,Z292⟩,⟨Z1344,(R Z6857 u104 104),Z1344,Z1344⟩,(R u64 Z2452 64),Z3990⟩,⟨⟨Z524,Z5675,Z524,Z524⟩,⟨(R u93 Z1532 93),(R Z7232 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u123 (R u113 Z2933 113) 123),Z4583⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6078,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1948,(R (R Z7660 u88 88) u104 104),Z1948,Z1948⟩,Z3357,(R Z4864 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5256,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,Z6731,Z1114,Z1114⟩,Z2270,Z3691⟩,⟨⟨(R Z347 u87 87),Z5497,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u123 Z1390 123),Z6925,(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u113 Z2550 113),(R Z4135 u87 87)⟩,⟨⟨(R u12 Z568 12),Z5781,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u98 Z1753 98),(R Z7320 u88 88),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2993 u124 124),Z4703⟩,⟨⟨Z931,(R Z6202 u104 104),Z931,Z931⟩,⟨Z2043,(R Z7797 u104 104),Z2043,Z2043⟩,Z3437,Z5060⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5305,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1169,Z6772,Z1169,Z1169⟩,(R u109 Z2314 109),Z3759⟩,⟨⟨(R Z379 u16 16),(R Z5567 u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6987,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,Z2651,Z4247⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5853 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 Z1809 103),Z7490,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u64 (R u60 Z3071 60) 64),(R Z4780 u120 120)⟩,⟨⟨(R (R Z988 u87 87) u115 115),Z6366,(R (R Z988 u87 87) u115 115),(R (R Z988 u87 87) u115 115)⟩,(R u109 Z2116 109),Z3491,(R Z5106 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5174 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R Z6482 u88 88),Z1008,Z1008⟩,Z2211,Z3564⟩,⟨⟨Z255,Z5398,Z255,Z255⟩,⟨(R u93 Z1286 93),(R Z6823 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2359 109),Z3868⟩,⟨⟨Z504,Z5636,Z504,Z504⟩,⟨Z1500,(R Z7149 u104 104),Z1500,Z1500⟩,(R u64 Z2851 64),Z4462⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z6030,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u98 Z1858 98),(R (R Z7570 u88 88) u104 104),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z3319,Z4828⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5218 u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1042,Z6654,Z1042,Z1042⟩,(R u60 Z2248 60),Z3644⟩,⟨⟨Z297,Z5464,Z297,Z297⟩,⟨Z1354,Z6866,Z1354,Z1354⟩,(R u49 Z2497 49),Z4011⟩,⟨⟨Z551,(R Z5689 u120 120),Z551,Z551⟩,⟨(R u93 Z1536 93),Z7245,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u60 Z2958 60),(R Z4607 u120 120)⟩,⟨⟨Z883,Z6118,Z883,Z883⟩,⟨Z1960,(R Z7667 u88 88),Z1960,Z1960⟩,Z3382,Z4874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5275,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z6750,Z1128,Z1128⟩,(R (R Z2292 u76 76) u124 124),Z3712⟩,⟨⟨Z357,(R Z5516 u87 87),Z357,Z357⟩,⟨(R u123 Z1402 123),Z6948,(R u123 Z1402 123),(R u123 Z1402 123)⟩,(R u113 (R u98 Z2554 98) 113),Z4163⟩,⟨⟨(R u12 Z575 12),Z5800,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7336 u88 88),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2998 u124 124),Z4753⟩,⟨⟨Z936,Z6238,Z936,Z936⟩,Z2047,Z3454,Z5071⟩⟩,⟨⟨⟨Z179,(R Z5328 u87 87),Z179,Z179⟩,⟨Z1202,(R Z6794 u88 88),Z1202,Z1202⟩,(R u109 Z2324 109),Z3765⟩,⟨⟨(R u80 Z390 80),(R (R Z5573 u87 87) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z7017,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R (R Z2678 u115 115) u124 124),Z4306⟩,⟨⟨Z671,(R Z5907 u88 88),Z671,Z671⟩,⟨Z1824,Z7495,Z1824,Z1824⟩,(R u45 (R u29 Z3124 29) 45),Z4786⟩,⟨⟨Z992,Z6382,Z992,Z992⟩,(R Z2157 u34 34),Z3501,Z5118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5133,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z997,(R Z6418 u104 104),Z997,Z997⟩,(R Z2162 u34 34),Z3528⟩,⟨⟨(R Z191 u76 76),(R Z5348 u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1211,Z6803,Z1211,Z1211⟩,(R u45 Z2332 45),Z3799⟩,⟨⟨(R u65 Z440 65),Z5593,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),(R Z7056 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2750,Z4347⟩,⟨⟨Z696,Z5966,Z696,Z696⟩,⟨Z1835,(R Z7506 u88 88),Z1835,Z1835⟩,Z3183,(R Z4795 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5185,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,(R Z6570 u104 104),Z1024,Z1024⟩,Z2217,Z3574⟩,⟨⟨Z263,(R Z5408 u120 120),Z263,Z263⟩,⟨Z1322,Z6832,Z1322,Z1322⟩,(R u109 Z2364 109),Z3879⟩,⟨⟨(R Z511 u76 76),Z5645,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1509 29),Z7209,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2856,Z4506⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z6054 u88 88),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7599,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3335,Z4839⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1091 u87 87) u117 117),Z6715,(R (R Z1091 u87 87) u117 117),(R (R Z1091 u87 87) u117 117)⟩,(R u60 Z2254 60),Z3653⟩,⟨⟨Z306,Z5476,Z306,Z306⟩,⟨Z1359,Z6901,Z1359,Z1359⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R Z4035 u120 120)⟩,⟨⟨(R Z559 u76 76),(R Z5703 u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z7269 u104 104),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,Z2978,Z4667⟩,⟨⟨Z906,Z6146,Z906,Z906⟩,⟨(R u119 (R u103 Z2015 103) 119),(R Z7705 u104 104),(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,Z3394,(R Z4890 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5293,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R Z6756 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2300 45),Z3719⟩,⟨⟨Z366,(R Z5527 u87 87),Z366,Z366⟩,⟨(R u12 Z1416 12),(R (R Z6974 u88 88) u104 104),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u49 Z2578 49),Z4182⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5809,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1765,Z7364,Z1765,Z1765⟩,(R u64 (R u60 Z3063 60) 64),(R Z4764 u120 120)⟩,⟨⟨Z954,Z6266,Z954,Z954⟩,(R Z2053 u39 39),Z3462,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5153 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R Z6450 u88 88),Z1001,Z1001⟩,(R u98 Z2177 98),Z3539⟩,⟨⟨(R u65 Z221 65),Z5361,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1224,(R Z6810 u104 104),Z1224,Z1224⟩,(R u45 Z2336 45),Z3823⟩,⟨⟨Z459,Z5615,Z459,Z459⟩,⟨(R u93 Z1485 93),(R Z7111 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2778,(R Z4355 u120 120)⟩,⟨⟨(R Z745 u16 16),Z5986,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1840 u34 34),(R Z7531 u104 104),(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R (R Z3208 u125 125) u128 128),Z4808⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z6590,Z1031,Z1031⟩,(R u123 Z2225 123),Z3589⟩,⟨⟨Z283,(R Z5426 u87 87),Z283,Z283⟩,⟨Z1333,Z6849,Z1333,Z1333⟩,(R u45 Z2386 45),Z3979⟩,⟨⟨(R u12 Z518 12),Z5670,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z7219 u104 104),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u64 Z2860 64),(R Z4574 u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6070 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1940,(R Z7637 u88 88),Z1940,Z1940⟩,Z3351,Z4859⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5249,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z6724,Z1108,Z1108⟩,(R u60 (R u12 Z2261 12) 60),Z3674⟩,⟨⟨(R u103 Z333 103),(R Z5490 u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1383 u59 59),(R Z6909 u104 104),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u49 Z2529 49),Z4126⟩,⟨⟨(R Z563 u76 76),Z5769,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u98 Z1749 98),Z7284,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2990,(R Z4695 u120 120)⟩,⟨⟨Z921,(R Z6186 u88 88),Z921,Z921⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z7770 u104 104),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z3432,(R Z4899 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5299 u120 120),Z141,Z141⟩,⟨Z1149,(R Z6767 u88 88),Z1149,Z1149⟩,(R u45 Z2307 45),Z3737⟩,⟨⟨(R Z375 u16 16),(R Z5549 u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u12 Z1427 12),(R Z6979 u88 88),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u60 Z2645 60),Z4234⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5843 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1791 u39 39),Z7377,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u60 Z3067 60),Z4771⟩,⟨⟨(R (R Z984 u87 87) u115 115),Z6350,(R (R Z984 u87 87) u115 115),(R (R Z984 u87 87) u115 115)⟩,(R u45 Z2096 45),Z3467,(R Z5098 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5161 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z6470 u88 88),Z1005,Z1005⟩,Z2189,Z3547⟩,⟨⟨Z244,(R Z5378 u120 120),Z244,Z244⟩,⟨(R u29 Z1255 29),(R Z6820 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2356 109),Z3860⟩,⟨⟨(R u12 Z472 12),Z5623,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1494 93),Z7121,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2782 u117 117) u120 120),Z4450⟩,⟨⟨Z750,Z6006,Z750,Z750⟩,⟨Z1852,(R Z7543 u104 104),Z1852,Z1852⟩,(R u64 Z3278 64),(R Z4821 u87 87)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5212,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1038 u88 88),(R Z6618 u104 104),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2243,Z3613⟩,⟨⟨Z293,Z5441,Z293,Z293⟩,⟨Z1347,(R Z6858 u104 104),Z1347,Z1347⟩,(R Z2457 u16 16),Z3991⟩,⟨⟨Z528,(R Z5676 u120 120),Z528,Z528⟩,⟨(R u93 Z1533 93),(R Z7240 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u123 (R u113 Z2934 113) 123),Z4595⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6082,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1949 u34 34),(R (R Z7661 u88 88) u104 104),(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z3359,Z4866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5268,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1116,(R Z6736 u88 88),Z1116,Z1116⟩,Z2273,Z3707⟩,⟨⟨Z353,(R Z5499 u120 120),Z353,Z353⟩,⟨Z1394,Z6927,Z1394,Z1394⟩,(R u113 (R u98 Z2551 98) 113),Z4138⟩,⟨⟨(R u12 Z569 12),(R Z5784 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u98 Z1754 98),Z7323,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2994 u124 124),(R Z4715 u120 120)⟩,⟨⟨Z932,Z6210,Z932,Z932⟩,⟨Z2044,(R Z7803 u104 104),Z2044,Z2044⟩,Z3439,Z5064⟩⟩,⟨⟨⟨Z164,(R Z5308 u120 120),Z164,Z164⟩,⟨(R Z1170 u55 55),Z6773,(R Z1170 u55 55),(R Z1170 u55 55)⟩,(R u109 Z2315 109),Z3760⟩,⟨⟨Z380,(R (R Z5568 u87 87) u120 120),Z380,Z380⟩,⟨(R u96 Z1440 96),(R Z7009 u104 104),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2670,Z4254⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5855,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1815 u97 97) u115 115),Z7492,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u60 Z3072 60),Z4782⟩,⟨⟨Z989,(R Z6370 u104 104),Z989,Z989⟩,(R u109 Z2122 109),Z3495,(R Z5110 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z6498,Z1009,Z1009⟩,(R Z2212 u59 59),Z3566⟩,⟨⟨Z256,(R Z5399 u120 120),Z256,Z256⟩,⟨(R u93 Z1287 93),(R Z6824 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2360 109),Z3875⟩,⟨⟨(R Z506 u76 76),Z5638,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1505 29),(R Z7176 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2852,Z4491⟩,⟨⟨(R u80 Z807 80),Z6034,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u98 Z1859 98),(R Z7571 u88 88),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z3320,Z4831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z6662,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u12 Z2249 12),Z3645⟩,⟨⟨Z298,Z5466,Z298,Z298⟩,⟨Z1355,Z6869,Z1355,Z1355⟩,(R u49 Z2505 49),Z4015⟩,⟨⟨Z554,(R Z5694 u120 120),Z554,Z554⟩,⟨(R u29 Z1564 29),(R Z7257 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z2959 60),Z4615⟩,⟨⟨Z894,(R Z6122 u88 88),Z894,Z894⟩,⟨(R u98 Z1967 98),(R Z7673 u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3385,Z4884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5279,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z6751,Z1131,Z1131⟩,(R (R Z2294 u76 76) u124 124),Z3713⟩,⟨⟨Z359,(R (R Z5517 u87 87) u120 120),Z359,Z359⟩,⟨(R u123 Z1406 123),(R Z6951 u104 104),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u113 Z2555 113),Z4167⟩,⟨⟨(R u12 Z579 12),Z5802,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z7337 u88 88),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u127 (R u123 Z3037 123) 127),(R Z4754 u87 87)⟩,⟨⟨Z941,Z6242,Z941,Z941⟩,Z2048,Z3455,Z5083⟩⟩,⟨⟨⟨Z183,(R Z5330 u87 87),Z183,Z183⟩,⟨Z1204,Z6795,Z1204,Z1204⟩,(R u109 Z2326 109),Z3773⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5575 u87 87),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z7022,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2679 u115 115) u120 120) u124 124),(R Z4314 u87 87)⟩,⟨⟨(R Z692 u16 16),Z5935,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1825,Z7498,Z1825,Z1825⟩,(R u45 (R u29 Z3125 29) 45),Z4787⟩,⟨⟨Z993,Z6390,Z993,Z993⟩,(R Z2158 u34 34),Z3505,Z5120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20794 ok20794)
