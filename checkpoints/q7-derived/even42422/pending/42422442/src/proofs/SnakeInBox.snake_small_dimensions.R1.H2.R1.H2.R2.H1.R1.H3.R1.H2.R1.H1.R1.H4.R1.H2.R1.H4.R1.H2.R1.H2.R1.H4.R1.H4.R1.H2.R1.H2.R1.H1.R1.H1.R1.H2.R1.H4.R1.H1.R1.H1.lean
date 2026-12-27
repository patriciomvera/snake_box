import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s27560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 1324087980348203014) (lf 138551351017536) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57730333745161) (lf 1153055653616320539) (lf 57730333745161) (lf 57730333745161)) (lf 16040927463)) (node (node (lf 110511187370119) (lf 94568603549726) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 882790748511567884) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 8707502790911056789516) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 99516071190661) (lf 6346382606463792283672) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 882790749182656534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9076861011850404134926) (lf 53332287348821) (lf 53332287348821)) (lf 70927023841377)) (node (node (lf 5973155865) (lf 139648580960286) (lf 5973155865) (lf 5973155865)) (node (lf 8523358271) (lf 882806692436803640) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 8707755023276515573828) (lf 6510338135) (lf 6510338135)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3162487) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 129752774959212) (lf 11208532105) (lf 11208532105)) (node (lf 128106595131529) (lf 6789068426640514777096) (lf 128106595131529) (lf 128106595131529)) (lf 197919140249672)) (node (node (lf 9887797112474035109892) (lf 1409068) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 1107970729880502284) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 8560027917512914272268) (lf 119311307530389) (lf 119311307530389)) (lf 9298262528114529304756)) (node (node (lf 47830836387863) (lf 98966247473176) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 828752501791981604) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 972859988790083606) (lf 123709622493337) (lf 123709622493337)) (lf 3187075)) (node (node (lf 972878684850651272) (lf 9298023798844391161900) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325151) (lf 1044942876092203076) (lf 17114325151) (lf 17114325151)) (node (lf 8657838175) (lf 8560262136579375169606) (lf 8657838175) (lf 8657838175)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 828747552714588168) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 9076626821371245559816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16980484331)) (node (node (lf 96217938911371) (lf 105565330604086) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 1130531059349127182) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 7231952416195958210572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 118209782161559) (lf 7084261378811794538524) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 882796796832153638) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 8707836070477622345764) (lf 1810587) (lf 1810587)) (lf 3195149)) (node (node (lf 8117414155484147122316) (lf 7896071250339426730030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868503918762827780) (lf 1130537660177088582) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 133056612319460) (lf 9003074076237361938520) (lf 133056612319460) (lf 133056612319460)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 1245208) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 1107970729612066824) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5033746447) (lf 9002983960264349253640) (lf 5033746447) (lf 5033746447)) (lf 140203773452463)) (node (node (lf 1220629) (lf 1638472) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 1130512368053829652) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415303) (lf 8707836057283482812428) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513900345131228)) (node (node (lf 31337759301653) (lf 138548935098396) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 138001863180336) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1107994367903711280) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 6509797401) (lf 9371810780636921724982) (lf 6509797401) (lf 6509797401)) (node (lf 127008023060679) (lf 1130537662458789992) (lf 127008023060679) (lf 127008023060679)) (lf 15906676933) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 138551887888456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 5460866824533992112136) (lf 110514274869385) (lf 110514274869385)) (lf 16577847527)) (node (node (lf 900803497552822404) (lf 116558836432926) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780147877691534) (lf 1130512367516958732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 7305577262904345001996) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 117108525670533) (lf 9371648634557661675544) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 1130522263792844822) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 7969822183543728963604) (lf 53332287348761) (lf 53332287348761)) (lf 17249067261)) (node (node (lf 119307280507029) (lf 7822203208151649861676) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 1130522266074546232) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 8560262135479863541828) (lf 8523604055) (lf 8523604055)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 15637733513) (lf 698136016694919176) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906121) (lf 8707538817509052563464) (lf 128107668906121) (lf 128107668906121)) (lf 7449976939)) (node (node (lf 95118293049477) (lf 105564793733166) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 1130485979371716622) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 7231871351402665394188) (lf 134705007239381) (lf 134705007239381)) (lf 13798732086116386390102)) (node (node (lf 47832447049751) (lf 7822284261949826400280) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 972867689868099620) (lf 12953526425) (lf 12953526425)) (node (lf 1008925627905638552) (lf 8707754997987748134934) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3350935)) (node (node (lf 1286299) (lf 112161729380396) (lf 1286299) (lf 1286299)) (node (lf 8657575993) (lf 1071964473856475204) (lf 8657575993) (lf 8657575993)) (node (lf 15101305049) (lf 9445705852119044259910) (lf 15101305049) (lf 15101305049)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 1053937981860438154) (lf 891797947497889800) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980293) (lf 8560172030501967134728) (lf 13758980293) (lf 13758980293)) (lf 15906676909)) (node (node (lf 95667109314694) (lf 138550679928886) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 1130538755930636302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 9445561705045130936332) (lf 65426915254343) (lf 65426915254343)) (lf 1007723)) (node (node (lf 118208171532423) (lf 7527046286976412385308) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 1130522264866586662) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 8707836071577133973542) (lf 1826971) (lf 1826971)) (lf 3244303)) (node (node (lf 855771350710796430) (lf 109962840309806) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111478853765) (lf 1130531064315183192) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 9076861061328427384936) (lf 7047258181) (lf 7047258181)) (lf 3490125))) (node (node (node (lf 13355901063) (lf 94568469331996) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 698139315498287116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754990112838) (lf 9076842994153359736840) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 1958121)) (node (node (lf 46732801155093) (lf 1671244) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 1130531059751780372) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 9003056020057410568204) (lf 118211661586583) (lf 118211661586583)) (lf 9335178535360133824700)) (node (node (lf 5972893719) (lf 7527046288075924013086) (lf 5972893719) (lf 5972893719)) (node (lf 12953559197) (lf 138003205521456) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 1108015258624950320) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 1315079681447600132) (lf 116560447045686) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1035945575462789254) (lf 1099008061853302892) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15369543845) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 117661971955796) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906183) (lf 7231754255613330292744) (lf 128107668906183) (lf 128107668906183)) (lf 16577781927)) (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1130531059214909452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 7231799293808627335180) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576181)) (node (node (lf 7822230220957885309074) (lf 6420241640352802766872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405154423445291032) (lf 1130534358420930582) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287234073) (lf 8707745989688981749780) (lf 53332287234073) (lf 53332287234073)) (lf 17249067201)) (node (node (lf 101715094446217) (lf 98967589650476) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 1130534360702631992) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 9445705851019532632132) (lf 8523603999) (lf 8523603999)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 15637880969) (lf 698140414741495816) (lf 15637880969) (lf 15637880969)) (node (lf 876619) (lf 891787497708060680) (lf 876619) (lf 876619)) (lf 16040943819)) (node (node (lf 918820095354028164) (lf 1425454) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 29140480991253) (lf 137998239137806) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 828739301008605196) (lf 134704738771093) (lf 134704738771093)) (lf 140204310192311)) (node (node (lf 84023517546408279848181766) (lf 9371810764144247308312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564861) (lf 1062939682415673380) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 8707908120375079010326) (lf 761883) (lf 761883)) (lf 3547567)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1153059506470518852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 9076861042636729712710) (lf 843877) (lf 843877)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 95667712540696) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 1044920334828765192) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738501) (lf 7969885227341442498568) (lf 14832738501) (lf 14832738501)) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 747682760227078164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 8707745985290935238668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056427)) (node (node (lf 7895918115861830975622) (lf 7896026204447548293148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 1130533259983028262) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9076897053841562697766) (lf 2056395) (lf 2056395)) (lf 3277079)) (node (node (lf 8191210140077751713934) (lf 139649654702126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 954875284611965060) (lf 1130534362850115672) (lf 954875284611965060) (lf 954875284611965060)) (lf 7852564549) (lf 3440975))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941189316623) (lf 738675560435449868) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679561) (lf 9076861008551869251592) (lf 1679561) (lf 1679561)) (lf 2105577)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 1130538756333289492) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 9445840928222028414988) (lf 135804116066455) (lf 135804116066455)) (lf 115457138711704186097745982)) (node (node (lf 1677893641) (lf 7896071241543333707806) (lf 1677893641) (lf 1677893641)) (node (lf 16980091061) (lf 138004547862576) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 9445615772429915291704) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 12148121765) (lf 7896161332227578953792) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 1108015258960576620) (lf 57729259987013) (lf 57729259987013)) (lf 7047274567) (lf 3490139)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 139653010145376) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 8707493781512778776584) (lf 15638012101) (lf 15638012101)) (lf 197919140266084)) (node (node (lf 7453250302387237781643) (lf 105564659515436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167130062790702) (lf 1071941932861472780) (lf 167130062790702) (lf 167130062790702)) (node (lf 102762089264516544363790356) (lf 738667307924226060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513980628)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 747687708499165220) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 9002983966861419020308) (lf 123709622509781) (lf 123709622509781)) (lf 141304224555201)) (node (node (lf 828746454143238280) (lf 7379562415175108132908) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 891820488761327684) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 8781713136357328388164) (lf 17114587351) (lf 17114587351)) (lf 3211577))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279761125512) (lf 747682759421771784) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128656552321162) (lf 7305739390291907379208) (lf 128656552321162) (lf 128656552321162)) (lf 1941613)) (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 891797947900542990) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1044912086343614476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050111280234678)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056381) (lf 1153059504323035172) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 972867685371478052) (lf 1827037) (lf 1827037)) (lf 3260681)) (node (node (lf 846763051944411276) (lf 7896026214343152943150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906360) (lf 1062958374113345606) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 9003056061838852423768) (lf 1990885) (lf 1990885)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 112160387203096) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 1071941932593037320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 9076689871766028861448) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791)) (node (node (lf 14161191059) (lf 139650862661696) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1130504671472320532) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 8707754992490189996044) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 7896026205551422750854) (lf 7822320292945868685340) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 1153059504457252902) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1062957271447273520) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 4362330137) (lf 109963242962996) (lf 4362330137) (lf 4362330137)) (node (lf 1630279) (lf 1062977065811017832) (lf 1630279) (lf 1630279)) (lf 16443580645) (lf 3424597))) (node (node (node (lf 9740205143286557491204) (lf 123155772080156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 85221546786828) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 7231763265011608305676) (lf 1728595) (lf 1728595)) (lf 16577896691)) (node (node (lf 117108525670547) (lf 2064508) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 1130494776001740822) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1152999578522746894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099733975230)) (node (node (lf 48929945329673) (lf 112160789856286) (lf 48929945329673) (lf 48929945329673)) (node (lf 9298023808193998979228) (lf 138005084799024) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 9076897063737167347768) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 15369412773) (lf 8265105220901695832128) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 1130538762373087342) (lf 57729259986953) (lf 57729259986953)) (lf 7449927719) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 1324114369164197927) (lf 139650862661696) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 13490512069) (lf 1153059509691744372) (lf 13490512069) (lf 13490512069)) (lf 16577798375)) (node (node (lf 10268778629) (lf 95668115193886) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971407) (lf 882782501033508876) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 9002650696090946486284) (lf 16309215443) (lf 16309215443)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 7084252369413516525592) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 1130511268676403222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 9445804900524521013262) (lf 48934106603593) (lf 48934106603593)) (lf 70927023841345)) (node (node (lf 48932092846089) (lf 6641611587432091074604) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309039) (lf 1130511270958104632) (lf 4228309039) (lf 4228309039)) (node (lf 794719) (lf 9002902928456405270596) (lf 794719) (lf 794719)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 15637733541) (lf 138005084799003) (lf 15637733541) (lf 15637733541)) (node (lf 15638143177) (lf 7969660047360073564168) (lf 15638143177) (lf 15638143177)) (lf 1908967)) (node (node (lf 9887797121270128132100) (lf 138550008840236) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 1130538755796418572) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 8707601870102859120652) (lf 134704470319301) (lf 134704470319301)) (lf 1135041811574325428)) (node (node (lf 47832447000599) (lf 7084369463003828371480) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 882795697320525860) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 1107967979624464406) (lf 119311307448473) (lf 119311307448473)) (lf 3195139)) (node (node (lf 1269787) (lf 7527172396562072010796) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1130531062973005892) (lf 1581121) (lf 1581121)) (node (lf 8657838169) (lf 8707836089169320017990) (lf 8657838169) (lf 8657838169)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1130504670667014152) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 9445561702846107680776) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 15906726061)) (node (node (lf 96217938911367) (lf 112162400469046) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 1062934733740933134) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 7305739392490930634764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1024123)) (node (node (lf 100615985488019) (lf 86871887822876) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 1130511269750145062) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 9076861023945032040484) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 1130538759688732742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 9076861052532334362712) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1130538755527983112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449862215) (lf 9076770936559321677832) (lf 7449862215) (lf 7449862215)) (lf 1144045712696983726)) (node (node (lf 15944596496403) (lf 138551887888456) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 972862741596012564) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 9002983962463372509196) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345131196)) (node (node (lf 48929945346069) (lf 139648446742556) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107741) (lf 108862053597232) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1044953867785797680) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 6510092317) (lf 7896107283534492270646) (lf 6510092317) (lf 6510092317)) (node (lf 126458200129735) (lf 1130538761970434152) (lf 126458200129735) (lf 126458200129735)) (lf 15906676901) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 139651399532616) (lf 12282355879) (lf 12282355879)) (node (lf 14564270279) (lf 6051162634893771505672) (lf 14564270279) (lf 14564270279)) (lf 16040911047)) (node (node (lf 1138699) (lf 117658348077086) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 972862741059141644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 7969660049559096819724) (lf 46734814781461) (lf 46734814781461)) (lf 13724936101522781798484)) (node (node (lf 117110136348821) (lf 6346391613663047041048) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 1044920335768289302) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 8707691946493453205524) (lf 48934106505241) (lf 48934106505241)) (lf 141304359002337)) (node (node (lf 101715094462601) (lf 95669054717996) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 1130531062167699512) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 8707836088069808390212) (lf 6376054815) (lf 6376054815)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 1130481580922486792) (lf 12416491657) (lf 12416491657)) (node (lf 8560262138234951729288) (lf 8707601867903835865096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235)) (node (node (lf 112710479093893) (lf 109962840309806) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 738675560569667598) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 7305658327697637818380) (lf 121510599237781) (lf 121510599237781)) (lf 13798700558169410289718)) (node (node (lf 84022336846697872777953286) (lf 7896071238244798824472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864792845495992472) (lf 1130522264732368932) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 977398781112287384) (lf 8707836062781040951318) (lf 977398781112287384) (lf 977398781112287384)) (lf 3449251)) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 8657575985) (lf 1130534361507938372) (lf 8657575985) (lf 8657575985)) (node (lf 17248821469) (lf 8707908146763358076998) (lf 17248821469) (lf 17248821469)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 85772107743256) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 1130512367248523272) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 8707745983091911983112) (lf 13758980237) (lf 13758980237)) (lf 16980484301)) (node (node (lf 95668115988618) (lf 109964048269376) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 1153059502846640142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 7305793435686459179020) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 118209782210711) (lf 7895981168451274506268) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 1044926383417786406) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 8707908129171172032550) (lf 1728715) (lf 1728715)) (lf 3195157)) (node (node (lf 999886538786652302) (lf 116559910174766) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 1062968269717995608) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 9076870070726705397868) (lf 7047258149) (lf 7047258149)) (lf 3539277))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1130484879725854732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1504253957554880526) (lf 9445777875628221857800) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 2105583)) (node (node (lf 46732801187861) (lf 138552156323916) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1062934734143586324) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 9445777877827245113356) (lf 135804116164759) (lf 135804116164759)) (lf 70927023792239)) (node (node (lf 31337759301641) (lf 8264916051025648255006) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123837) (lf 127553751547952) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1153052355081388080) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 1315106070263595045) (lf 117659958689846) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 126458200121478) (lf 1130537662727225452) (lf 126458200121478) (lf 126458200121478)) (lf 1892455) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 138552693194836) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125705) (lf 7305541231908302716936) (lf 119310502125705) (lf 119310502125705)) (lf 15503777959)) (node (node (lf 13624254603) (lf 139648580960286) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 1062926485121359884) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 7305586270103599759372) (lf 51132995510293) (lf 51132995510293)) (lf 139104664461525)) (node (node (lf 7822230218758660702340) (lf 7084324427007554584600) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937331224) (lf 1130537656955863062) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691760790363645214744) (lf 8560181044298291658772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141304358772929)) (node (node (lf 119307280490633) (lf 9297969755648862617644) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 1130537659237564472) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 8707908145663846449220) (lf 15101321431) (lf 15101321431)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 1130485978969063432) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772262603) (lf 972852292208689160) (lf 15772262603) (lf 15772262603)) (lf 16040943787)) (node (node (lf 918828891447050372) (lf 138550143057966) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 1130504671069667342) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 882782497342357516) (lf 134705007206597) (lf 134705007206597)) (lf 135805189939383)) (node (node (lf 87421443301523) (lf 7822338305145354944536) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 1130533259848810532) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 9076861016248450646038) (lf 778323) (lf 778323)) (lf 3178761)) (node (node (lf 1946329101) (lf 139649520484396) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 1130522267014070342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1594336947366314084) (lf 9445795924111591833670) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 98966247473176) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416781) (lf 1130531058946473992) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 8560181037701221892104) (lf 15906480325) (lf 15906480325)) (lf 1957999)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1130494775867523092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9445615748240659480588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072701)) (node (node (lf 7896026205551489900690) (lf 100066027552796) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 1130534359494672422) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 891820483057057840) (lf 1663131) (lf 1663131)) (lf 3293463)) (node (node (lf 2080612377) (lf 7896026217641687826484) (lf 2080612377) (lf 2080612377)) (node (lf 1026932878649892996) (lf 1130537661385048152) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7852564517) (lf 3457359))) (node (node (node (lf 1188963496369373188) (lf 109961632350236) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060967) (lf 1130493675819008012) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843405) (lf 9445795890026731372552) (lf 1843405) (lf 1843405)) (lf 140753462198504)) (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 1153002877058244628) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 7969669057857863204878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457101795695841518534718)) (node (node (lf 3825410069) (lf 105563719991326) (lf 3825410069) (lf 3825410069)) (node (lf 12684992669) (lf 130852286480432) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 9002902921859335503928) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 11611185285) (lf 8265096213702441074752) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 1130538762238869612) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535) (lf 3539291)))) (node (node (node (node (lf 1409359877) (lf 3195253) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 139654889193596) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495625) (lf 9002641686692668473352) (lf 13490495625) (lf 13490495625)) (lf 1621353597059760200)) (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (node (lf 167130062790700) (lf 1130534357749841932) (lf 167130062790700) (lf 167130062790700)) (node (lf 102762974726248130400632852) (lf 7231862344203410636812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980596)) (node (node (lf 17044108140563) (lf 9371720692151699734552) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107974297) (lf 1130494776941264932) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764553) (lf 8707908119275567382548) (lf 119311441764553) (lf 119311441764553)) (lf 17248821441)) (node (node (lf 972861642219094152) (lf 7527136367765052981292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325175) (lf 1130512371275055172) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 9003074065242245660740) (lf 14967038111) (lf 14967038111)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213000) (lf 1130494775062216712) (lf 127555698213000) (lf 127555698213000)) (node (lf 1679437) (lf 7969822176946659196936) (lf 1679437) (lf 1679437)) (lf 68726792478797)) (node (node (lf 25840603750411) (lf 116560312827956) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 1130512367651176462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 1062926485121531916) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1112522164304265398)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 91269867372582) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 8707745998485074772004) (lf 1810643) (lf 1810643)) (lf 3293449)) (node (node (lf 990878240020267148) (lf 100067235512366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1130533262130511942) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9076843038133824847960) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 1130534357481406472) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9445624753240890982408) (lf 130305886822541) (lf 130305886822541)) (lf 17114718439)) (node (node (lf 12013723795) (lf 112163608428616) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 882790749048438804) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 9002902897670079692812) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792889672121417788)) (node (node (lf 1253401) (lf 7822338307344378200092) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 101165472088112) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 972886377069330480) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 6509813785) (lf 7379562420672666271798) (lf 6509813785) (lf 6509813785)) (node (lf 5839069255) (lf 1130533264412213352) (lf 5839069255) (lf 5839069255)) (lf 15638241477) (lf 3359063))) (node (node (node (lf 1188989885655097350) (lf 1277980) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61026049777679) (lf 137998104920076) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 7305550241306580729868) (lf 5839167571) (lf 5839167571)) (lf 16443662547)) (node (node (lf 86321931657349) (lf 2080894) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 85222217875478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 8707745986390446866446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099197104318)) (node (node (lf 48932092846101) (lf 116558836432926) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 135250333057072) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 9445831945212029468728) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 15369281669) (lf 117660629778496) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745221) (lf 1153059509289091182) (lf 57730333745221) (lf 57730333745221)) (lf 7986798663) (lf 3440993))))) (node (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 1324114368627269638) (lf 116561655005256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119310502125765) (lf 1153059509825962102) (lf 119310502125765) (lf 119310502125765)) (lf 15638257863)) (node (node (lf 13490004101) (lf 98966650126366) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 1130511268005314572) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9445372553860781031436) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 117110136316053) (lf 7526974227183351070744) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 891797948437413910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 9076897040647423164430) (lf 48934106603545) (lf 48934106603545)) (lf 70927023611969)) (node (node (lf 84122774184073) (lf 7084333445201925619756) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 891813891691561016) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 9076689904751377694788) (lf 8523620447) (lf 8523620447)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3277175) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 698134917183275016) (lf 12416508041) (lf 12416508041)) (node (lf 14564270217) (lf 8707529810309797806088) (lf 14564270217) (lf 14564270217)) (lf 1908965)) (node (node (lf 95118293049483) (lf 139649520484396) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 1153059502712422412) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 9445471633052583362572) (lf 117112149942421) (lf 117112149942421)) (lf 2023543)) (node (node (lf 30238650327059) (lf 7896026202248525037592) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 891802896575283236) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 7969822184643240591382) (lf 123709622395033) (lf 123709622395033)) (lf 3219847)) (node (node (lf 237595) (lf 7822320301741961707564) (lf 237595) (lf 237595)) (node (lf 4362543153) (lf 1062957274601717828) (lf 4362543153) (lf 4362543153)) (node (lf 12987084341976450695256) (lf 9002983994349209714758) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 882790748243132424) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 7305793433487435923464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127639757)) (node (node (lf 783713206178758790) (lf 116560447045686) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1071941932995690510) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 8560117989505461846028) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 118208171532435) (lf 9297870667660967264284) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 891803996086911014) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1153012772662280230) (lf 1827019) (lf 1827019)) (lf 3162383)) (node (node (lf 2080563215) (lf 9371810776238875213870) (lf 2080563215) (lf 2080563215)) (node (lf 11953940565910847266820) (lf 1153059506604736582) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315726437) (lf 9076870059731589120088) (lf 7315726437) (lf 7315726437)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 139648178307096) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 1153059502443986952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375923727) (lf 9445705818034183798792) (lf 6375923727) (lf 6375923727)) (lf 17248936173)) (node (node (lf 29139004497941) (lf 139651399532616) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1130522263658627092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 9445705820233207054348) (lf 135804250415255) (lf 135804250415255)) (lf 9445872513900345000124)) (node (node (lf 1677910025) (lf 6420241643651337650206) (lf 1677910025) (lf 1677910025)) (node (lf 12953559221) (lf 138001997414448) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1062968266563715120) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 6510092313) (lf 109963377180726) (lf 6510092313) (lf 6510092313)) (node (lf 117661167575174) (lf 1153059508886437992) (lf 117661167575174) (lf 117661167575174)) (lf 16443547845) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 116561923440716) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 6124949611188743929864) (lf 15638012103) (lf 15638012103)) (lf 16040911015)) (node (node (lf 1006739467) (lf 123155906297886) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1130522263121756172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076869) (lf 8559955859918876213260) (lf 51133264076869) (lf 51133264076869)) (lf 13724904574675183108148)) (node (node (lf 6641530511650192507012) (lf 7084261376612771282968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 1130531059885998102) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 7305793440084505690132) (lf 53332287332377) (lf 53332287332377)) (lf 141304359002305)) (node (node (lf 119307280507017) (lf 7379508371979579588652) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 1062950677531951160) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 9002983993249698086980) (lf 1040479) (lf 1040479)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 15637880997) (lf 698139315229851656) (lf 15637880997) (lf 15637880997)) (node (lf 630859) (lf 8707610875103090622472) (lf 630859) (lf 630859)) (lf 15906726091)) (node (node (lf 112711552966797) (lf 112161863598126) (lf 112711552966797) (lf 112711552966797)) (node (lf 1089971177462849682) (lf 1130494775464869902) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771141) (lf 8560036924712169029644) (lf 134704738771141) (lf 134704738771141)) (lf 140204310421719)) (node (node (lf 84023517438318590189256710) (lf 8265006119719660945432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516123) (lf 1044925283906158628) (lf 516123) (lf 516123)) (node (lf 1008925627905540248) (lf 9076770944255903072278) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3482023)) (node (node (lf 1269907) (lf 117659287601196) (lf 1269907) (lf 1269907)) (node (lf 96718788228421268288241712) (lf 1130537660042870852) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821465) (lf 9076843028238220197958) (lf 17248821465) (lf 17248821465)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (node (lf 26941055131685) (lf 972862740790706184) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9002893888271801679880) (lf 112713566560397) (lf 112713566560397)) (lf 16980484269)) (node (node (lf 95668115988614) (lf 112163071557696) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 1130485979774369812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 7969876222341210996748) (lf 65426915254295) (lf 65426915254295)) (lf 2089211)) (node (node (lf 118209782145159) (lf 8264916049926136627228) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 1130531060959739942) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9076861025044543668262) (lf 2056403) (lf 2056403)) (lf 3277077)) (node (node (lf 999903581552459926) (lf 117659421818926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 1130533263338471512) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9076897092324469669996) (lf 7315693637) (lf 7315693637)) (lf 3359055))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 698140415009931276) (lf 1433647) (lf 1433647)) (node (lf 1504262754990112782) (lf 8781713103371979554824) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1941737)) (node (node (lf 83418980840614172431630340) (lf 139651667968076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 1071941933398343700) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 9076861010750892507148) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711704186634747998)) (node (node (lf 48929945346057) (lf 94568603549726) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 138004279394352) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 8707746009480191049784) (lf 15101305037) (lf 15101305037)) (lf 3260709)) (node (node (lf 1315106069726666756) (lf 9298122883533751631926) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1646665) (lf 1108015258624950299) (lf 1646665) (lf 1646665)) (lf 7449944167) (lf 3440987)))) (node (node (node (node (lf 80273610948740) (lf 3309933) (lf 80273610948740) (lf 80273610948740)) (node (lf 15503515783) (lf 139652204838996) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 7969624018563054534664) (lf 128106595147913) (lf 128106595147913)) (lf 9076870068535266164902)) (node (node (lf 11476787339) (lf 95669054717996) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381430828) (lf 1062934733606715404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 8559964867118130970636) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493)) (node (node (lf 7822230220957683957892) (lf 7527046284777389129752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937314840) (lf 1130538756467507222) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210438467608) (lf 8707754996888236507156) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17249050849)) (node (node (lf 119309428007061) (lf 7084369473998944649260) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 1130538758749208632) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 9076843027138708570180) (lf 17114603743) (lf 17114603743)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 127555698213028) (lf 738675560167014408) (lf 127555698213028) (lf 127555698213028)) (node (lf 13758980235) (lf 1044909887320358920) (lf 13758980235) (lf 13758980235)) (lf 15772246187)) (node (node (lf 918828892453707914) (lf 105565196386356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 882790748645785614) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 891789696731316236) (lf 121510330671253) (lf 121510330671253)) (lf 1144050111280365782)) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 1071946881670430756) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 9076897045045469675542) (lf 680011) (lf 680011)) (lf 3211529)) (node (node (lf 85837127663780156267462668) (lf 7084369475098456277038) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 1044943975603830854) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 9076897071433748742214) (lf 1892581) (lf 1892581)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 100065759117336) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 1062934733338279944) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 8707754990291166740488) (lf 13758931085) (lf 13758931085)) (lf 8523735087)) (node (node (lf 10134659219) (lf 1572928) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 85222083657748) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 7969885229540465754124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 70926889558125)) (node (node (lf 7896026202252887867526) (lf 7379562406379015110684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 1130537658029604902) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 972885277557686320) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326231)) (node (node (lf 4362330141) (lf 100067638165556) (lf 4362330141) (lf 4362330141)) (node (lf 1026937276696404100) (lf 1130538760896692312) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 6778560549) (lf 3375445))) (node (node (node (lf 9740205143286557491204) (lf 112160655638556) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 747682759690207244) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843401) (lf 9445840926023005159432) (lf 1843401) (lf 1843401)) (lf 1990771)) (node (node (lf 117108257235091) (lf 1753174) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 1153059503249293332) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 9002686725987477143566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304358953199)) (node (node (lf 5972893717) (lf 9298023791147809767454) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 138004682096688) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 9445624779629170049080) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 15369347237) (lf 116561118134336) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745223) (lf 1153059509154873452) (lf 57730333745223) (lf 57730333745223)) (lf 7986864231) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 137998641618964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906181) (lf 9445363544462503018504) (lf 128107668906181) (lf 128107668906181)) (lf 1621353597059760200)) (node (node (lf 42334217805837) (lf 112161729380396) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1098963530625744908) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 7305649320498383061004) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513849524)) (node (node (lf 30238247673875) (lf 6715398552731947221016) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 90170355744804) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764505) (lf 9076861015148939018260) (lf 119311441764505) (lf 119311441764505)) (lf 1157564759124213952)) (node (node (lf 972878684850667668) (lf 7822284272944942678060) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 972885282054144068) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 9076861041537218084932) (lf 17114587295) (lf 17114587295)) (lf 3309881))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 127555698196616) (lf 85221278351368) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928551710789) (lf 8707691939896383438856) (lf 59928551710789) (lf 59928551710789)) (lf 68726792233005)) (node (node (lf 3154370575) (lf 1474612) (lf 3154370575) (lf 3154370575)) (node (lf 101716973740181) (lf 1130522263255973902) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1098955282677366796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144050110474928310)) (node (node (lf 100615582834823) (lf 9372080980121890029592) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 137999849750566) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 8560181053094384680996) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 990895282651873428) (lf 9371765740242601426990) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412161093) (lf 1071965573368102982) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9445777919608686968920) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1098963530357309448) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 8560262102494514708488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911023)) (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1130511268542185492) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 9445624755439914237964) (lf 122610110881991) (lf 122610110881991)) (lf 114852565098911132447113276)) (node (node (lf 1677910037) (lf 117658213859356) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 138001057775664) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1044943972181000240) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 6510092319) (lf 7822284278442500816950) (lf 6510092319) (lf 6510092319)) (node (lf 5839052807) (lf 1071984265065775208) (lf 5839052807) (lf 5839052807)) (lf 15638241445) (lf 3408215))) (node (node (node (lf 1188989885655097348) (lf 138548935098396) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 91277957943850287122169870) (lf 828747552983023628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 7969633027961332547596) (lf 14430150867) (lf 14430150867)) (lf 16443662515)) (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 137998776008726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 9002902898769591320590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 3825410057) (lf 117658348077086) (lf 3825410057) (lf 3825410057)) (node (lf 4362592311) (lf 138005219033136) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 7969885260326791331908) (lf 16980353181) (lf 16980353181)) (lf 3326247)) (node (node (lf 1026919682631049348) (lf 9371909865326282195008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 1108019656671526939) (lf 48933166948361) (lf 48933166948361)) (lf 7986798631) (lf 3490145))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3178857) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164140550) (lf 117661166649416) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128106595147973) (lf 5239505895649074839560) (lf 128106595147973) (lf 128106595147973)) (lf 15638257831)) (node (node (lf 13490135177) (lf 105563719991326) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 891797947766325260) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771796639890) (lf 6051198665889813790732) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 68727329415221)) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1130512368188047382) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 8707538824106122330132) (lf 53332287348809) (lf 53332287348809)) (lf 70926889394241)) (node (node (lf 101715094462613) (lf 7527055302971760164908) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 1130512370469748792) (lf 8523341879) (lf 8523341879)) (node (lf 778327) (lf 9445624786226239815748) (lf 778327) (lf 778327)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3342711) (lf 2483200005) (lf 2483200005)) (node (lf 15637880999) (lf 1130480481410842632) (lf 15637880999) (lf 15637880999)) (node (lf 15638012041) (lf 6789077433839769534472) (lf 15638012041) (lf 15638012041)) (lf 1908937)) (node (node (lf 112710479093899) (lf 100067235512366) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 698139315632504846) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 747674507178983436) (lf 121510599237829) (lf 121510599237829)) (lf 69826975031351)) (node (node (lf 47832446984211) (lf 100065759117336) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622745) (lf 1130512369127571492) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638600) (lf 8707745990788493377558) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3293443)) (node (node (lf 253979) (lf 8265060173910305767468) (lf 253979) (lf 253979)) (node (lf 70922862534705) (lf 1130533261996294212) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101321433) (lf 9076770970644182138950) (lf 15101321433) (lf 15101321433)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 1130511267736879112) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 7969876220142187741192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980484325)) (node (node (lf 86871016292486) (lf 1490998) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 1130534357884059662) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 8707691942095406694412) (lf 48934106587207) (lf 48934106587207)) (lf 1007731)) (node (node (lf 100615985488007) (lf 7379472334386467536924) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 1130512369261789222) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 8707745999584586399782) (lf 2056415) (lf 2056415)) (lf 3211535)) (node (node (lf 86441664369572064459407374) (lf 7822320302841473335342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565911115702276) (lf 1044953871208480856) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852597349) (lf 9076897081329353392216) (lf 7852597349) (lf 7852597349)) (lf 3457357))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 698136016963354636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449665551) (lf 8707908112678497615880) (lf 7449665551) (lf 7449665551)) (lf 1958125)) (node (node (lf 46731190542357) (lf 116561923440716) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 1044920335634071572) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 8707908114877520871436) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513899808129212)) (node (node (lf 3825410071) (lf 7084324430306089467934) (lf 3825410071) (lf 3825410071)) (node (lf 12953559213) (lf 118757658394672) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1108004263508508720) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 1351717) (lf 9371846809433940754486) (lf 1351717) (lf 1351717)) (node (lf 126457260597382) (lf 1071986464089030764) (lf 126457260597382) (lf 126457260597382)) (lf 16443547813) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 9298113888429124780108) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 630578717843881992) (lf 13490512009) (lf 13490512009)) (lf 16577781959)) (node (node (lf 9597722763) (lf 1294366) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1044920335097200652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 675616913140924428) (lf 64327403610181) (lf 64327403610181)) (lf 139104664576213)) (node (node (lf 7822122132367603810436) (lf 86871619387416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 1062934734277804054) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 8560172037099036901396) (lf 48933972287513) (lf 48933972287513)) (lf 17249067233)) (node (node (lf 119309428007063) (lf 7527082324569524437036) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 1130533261190987832) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 9076770969544670511172) (lf 778271) (lf 778271)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 1130484879457419272) (lf 15637717129) (lf 15637717129)) (node (lf 5167996939) (lf 882780298319101960) (lf 5167996939) (lf 5167996939)) (lf 15906726059)) (node (node (lf 774704907278172292) (lf 116559910174766) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 85221681004558) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 8707610877302113878028) (lf 119311307415701) (lf 119311307415701)) (lf 140204310323415)) (node (node (lf 84023517546404981246148614) (lf 105563317338136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558540946620442) (lf 1130531060825522212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627771322520) (lf 9445705825730765193238) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3514795)) (node (node (lf 1269899) (lf 123156845821996) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 1130538759554515012) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 9445777909713082318918) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 94568200896536) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 1130522262853320712) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9445615746041636225032) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590605)) (node (node (lf 783713206178758790) (lf 116561118134336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 738675560972320788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8560172032700990390284) (lf 65426780905495) (lf 65426780905495)) (lf 2056435)) (node (node (lf 6715326495144419672198) (lf 94568469331996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 1062940781927301158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 9445804913718660546598) (lf 1728667) (lf 1728667)) (lf 3162391)) (node (node (lf 999903581552459918) (lf 123156980039726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276964864197) (lf 1071975468972752984) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7315693605) (lf 3408207))) (node (node (node (lf 40133852209159) (lf 100066027552796) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026184060971) (lf 1130485979237498892) (lf 61026184060971) (lf 61026184060971)) (node (lf 1504262754990080014) (lf 9003074032256896827400) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 2105581)) (node (node (lf 83418980840616371656237060) (lf 1736788) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802505339063) (lf 1130537656821645332) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 9445795892225754628108) (lf 122609976533143) (lf 122609976533143)) (lf 115457138711704186634616894)) (node (node (lf 48932092846103) (lf 100066161770526) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 129752774836272) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 9002893914660080746552) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 1315106070263537668) (lf 109964048269376) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933166964805) (lf 1108015261108060268) (lf 48933166964805) (lf 48933166964805)) (lf 7986815079) (lf 3473755)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 138553498501216) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270277) (lf 8559919828922833928200) (lf 14564270277) (lf 14564270277)) (lf 1908841)) (node (node (lf 13624270987) (lf 98967589650476) (lf 13624270987) (lf 13624270987)) (node (lf 167129056133164) (lf 1130533258238197772) (lf 167129056133164) (lf 167129056133164)) (node (lf 102762974726248130400632900) (lf 6125057699778824273932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664330421)) (node (node (lf 7822230220957885309060) (lf 8264916047727113371672) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 1153059503383511062) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210304249880) (lf 8707836061681529323540) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249050817)) (node (node (lf 119309428007049) (lf 7896026213243641315372) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 1153059505665212472) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 9445777908613570691140) (lf 15101321375) (lf 15101321375)) (lf 3178809))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 1130493675550572552) (lf 127554490237064) (lf 127554490237064)) (node (lf 15772246155) (lf 1062924286098276360) (lf 15772246155) (lf 15772246155)) (lf 9224444023324234301610)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864341) (lf 1130511268139532302) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 972854491231944716) (lf 134704470204565) (lf 134704470204565)) (lf 1144050111280365750)) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 1130538757407031332) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 891802890870849572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227913)) (node (node (lf 121506572181645) (lf 7379517380278345973806) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922744) (lf 1130531063107223622) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 8707908156658962727000) (lf 1925349) (lf 1925349)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 105563317338136) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1130533257969762312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906480269) (lf 9002902895471056437256) (lf 15906480269) (lf 15906480269)) (lf 17114718443)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 137998641790996) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 8560181039900245147660) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658419804)) (node (node (lf 7896026205551489900678) (lf 105563585773596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 1130538757541249062) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1044942872669356080) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 6509813789) (lf 105565196386356) (lf 6509813789) (lf 6509813789)) (node (lf 1026937276964839556) (lf 1153059507812696152) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906709733) (lf 3391829))) (node (node (node (lf 1188989884648439812) (lf 116558702215196) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 1130494775330652172) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034056904) (lf 6051171644292049518604) (lf 15034056904) (lf 15034056904)) (lf 7986913395)) (node (node (lf 99516339626131) (lf 1835104) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 738675561106538518) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 9445480641351349747726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099734106334)) (node (node (lf 31337759285257) (lf 109961766567966) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 134150821412912) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 9076861034940148318264) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 12148056197) (lf 9371900858127027437632) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 1130537662861443182) (lf 48933166964745) (lf 48933166964745)) (lf 7449927751) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3342709) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 10402881584) (lf 12416508069) (lf 12416508069)) (node (lf 119310502109321) (lf 9002650693891923230728) (lf 119310502109321) (lf 119310502109321)) (lf 197919140266056)) (node (node (lf 9887652997285959254020) (lf 116559775957036) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3691421747) (lf 1130537656284774412) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 7969732107153134878732) (lf 134704738771155) (lf 134704738771155)) (lf 1103514964915290292)) (node (node (lf 30238650343447) (lf 7084333434206809341976) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 137999715532836) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 891795194289455126) (lf 123709622509721) (lf 123709622509721)) (lf 3162371)) (node (node (lf 972878684850667656) (lf 105564659515436) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325167) (lf 1130522266879852612) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 9445795923012080205892) (lf 1843297) (lf 1843297)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 137997836484616) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 9002839845076273135624) (lf 59928551661581) (lf 59928551661581)) (lf 13429720636300764741676)) (node (node (lf 9961448981879698046982) (lf 138550545711156) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447573) (lf 1044920335231418382) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 1152998479011119116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9372058511608756486326)) (node (node (lf 118207768879239) (lf 6346391615862070296604) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 1130504672680280102) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 8707755005684329529380) (lf 2056413) (lf 2056413)) (lf 3178765)) (node (node (lf 990895282651873420) (lf 7379562416274619760686) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565911115726917) (lf 1130534361642156102) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1990891) (lf 8781713147352444665944) (lf 1990891) (lf 1990891)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 1130537656016338952) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 8707836055084459556872) (lf 7449698375) (lf 7449698375)) (lf 17114718383)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 891797948303196180) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 8560262104693537964044) (lf 122610110881943) (lf 122610110881943)) (lf 141304224719085)) (node (node (lf 13745439023113) (lf 9298122869240100470812) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 107762541953072) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1062958370958917680) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 4362313753) (lf 105565330604086) (lf 4362313753) (lf 4362313753)) (node (lf 12027736550504451858438) (lf 1130534363923857512) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443613413) (lf 3424599))) (node (node (node (lf 10268778631) (lf 139648446742556) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943849737030778894) (lf 1130504670935449612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309199059) (lf 8559928838321111941132) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 117108525703317) (lf 5829873772398985314328) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 1130504671606538262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8707836058382994440206) (lf 1777753) (lf 1777753)) (lf 2105473)) (node (node (lf 5972893705) (lf 138549069316126) (lf 5972893705) (lf 5972893705)) (node (lf 4362592303) (lf 140754333728816) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 8560181070686570725444) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1130538762775740532) (lf 57729259970569) (lf 57729259970569)) (lf 6912794663) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3a753c17f00f5209e3d38826900720b440185b2904320ac410407d8bfa3a9a03dc07b000201f2798c01f07893cbe0c38e529e5b0e941894f2b8cf21b7c34c44ef89de1552794c247069d3a5674a87b09e4f007c7424f258bfa0b8c1034f21807a3c82791c5ff040d3c8620e83d49e3f09c41024f1d84da033a78dc7c11e1e08122fdc5fb09920f7a78cc3a10b3a0732408c8110ef93c5e16b82b71cee3b9278ac0090bca12b41ea4f13895e043a788c4b1058a044a787c7f50ef53c362e2861c89bf182435f85bf0cc5136e26f84db0aa93c2e30e8f099d02201a783c27304093a162e8848f078913ee2048e8489f313e42a184fa9e0b01ac7184f038a3a3c0623e84f69dff19e42f285c09dfb12441e24e878bca12b47434003808e04bc00180789df7059403c4ef985c63b92408c7a71022186277bc5fb099e0f7a77aced100963bce40780790e771fd439d43038c1e017c1f4430186020cec1814ef1805a3afa777c04d038a04b2776c699054a1a72411c3951c011dde13882050e9302fc3bb88230e913bae27183e89dd30034004814e9dcf00240a84ee58be6014c1034ee381a6058416b82071dc304bc76fc7790ea3205c3a842d380ca0f9a167c2d306660b3a76ec13b0b3613da76dc0ff0aee12f20abc4e107c5054e0ab801102a51a8e06a810c8d3b1a8c2dc869c9db3004c0538dec9daf0ce4198870b0df53b5641b878190321e02769c1bb01aa37b23c1c7ad0f053b462f8861c9d9f17a40fe44a5894a1552766c6790d353b2e33c82ef8bca1a6a0e7c3370662165c0e742e985de0ba41a74ec987320e7410e4de9872e0bea3e7c7c510661f3a13ec27d0d8a37a2763c7a710213b16011825503d93b0e06a81129d83023c0644ebf811e02ca75ec0d51d77023c00a4eb98d9a1b2c38e46bd8cf21a7a35cc6b90b7a1af26fac1ab1bea155207cc0f91d712126308821c8f4b212419787ad0f49210e17288430f2b20a43ca4eb98aee374275bc5e91ca203e41eb4eb58d6e1ad417c84f49d670bd427a41bf835206fa758c08f01613abe0d781a901613ab623f8682903720b440d4eab811e031a121c24300293aa6426884b03ae217a753c2d9040d3a961c883ae9d470f4c00584389d43015c1ef481d8eda205c40e4e9f8c1a170274ec16505c601cc1038e9b819a1cca74cc22b04c13a5e03b87698ed23a5641687349d27202c3c5c8230f153a4630d82051d1f0334403478790561e1a746c0771d171eec41587329d13090414447d990521f62743c41f1d0b00cc1ea4e838b821b3c33f8554875b0dfc1d64e8190561eea73fc05b01111b5e36186d68cf71b3c33d85549cfb0acc2e58e7b804e07ba73cc5c907f6187273bc3110ee620ac3cb4e7581aa043a05bc59d07421bea05ac0b5001602da400c399100139ce36685990d621be2738c6930d1e170236dc3610c7a1b6a0e6c1ab03991b9e36683950b2a1c4c37c860906d615bc373862b022d39be2ca86cd0e2639b61ca86fa877315e437341178d961b9437386790bbe1702088c111001a045a1dbc3b906620eda735c03d07a11c9639a8723800e1c943914e698c6210e2733c093089602ca731c0691cc5399641e87f69cc713c430783ea9cc3176c1e74e5f8bda187a72ec5cb03d9396e2588528896713841f444a3894612cc2aa4e3b800238ea72cc2a9069d395e30283e88f3339243cc4e559056201a729c0d502a91bf636686fc8f37205c3cd4e51807e0052727c47d0aa9101e2038e408e9720b43a54ac5958e2b142aa4e4d9c922022725c5e9007e0f4a3dbc7f50f6d392641687689c8f19e435d4e4589c6102c1f24e43881a390630283e69c7f138c20583e89c7b03543b8c03b058e044a394c7290ee102660d780989c77172430e8e399c220f123f3c8170fcd38de3058e358c260a2a6f5c72d0ec51f4e6f587d29c671b3410e860d0c221bf2718c61307cd38be06a814e8ebb15c43ae4e2d86e606f2715c10901f20052714c0f5020600520dec5770379389e30983ea9c2f06a470b4e258c260872711c36907691ece3d9874390461d0a710c36b076938560d48e148f9b20fc3e6474d902e1d32409c8231025387e33c86989c3b0dc470dc6cb0dcd386641687b08fb720fc3ed4e0b9c161f6a3acc7590ff11cb639687d28fc71ffc3f1472b8e561f7a706c1a91c19385e2bd8e1586d206fa709c7b70fea1dba6ebc57b1bad38362be8e0c9c231ec441688089c1f06ac0d780c69c1b0ddc0df478f8f1e20a441a4e0b907e1e32704c2410515381e2da86b69c0b182435b4e0386520eba700c3251bb937fe06080d5018600526fec0ab037d37ee12082668eb320cc3ac4df983e20db41304df78186073a6fac0dd039937ce23d84d29be309041b6834e8f5320c43d44def86de03f46e84ded837e06ec1b78112900306ac09c81cc8f5717941ea40cd90561dca065c0cb001e0332398c849075a1cc43d547218e4220042d94de99bd21bc26f5c819108937a6422878590321e126f3c0d5002937960d581ce9bc711f425e4831906620c26f0c8470ecb1ffc3b2483d907e20f26efc3231bbb0d941d74ddb86da098a6ecc5b3100e20ac4004dd7835202b43aec373037d1cbe397875c9bab228404e88e89ba716fc2db83770afa37440de86e901fa1a7a0dec1a901fe06f26e8c1a90379373e31b83490aa9) (q (ReplayFast.packedGroup 6 0x3f846e44fef881e36c27f6c2311aed3fae42888570526213a7f4c33d04cd3f9e7c68cec9fb73f6c7ba805b1a653f967c08dca9ebf3d7c6d84fe39c9207ba7f0ce431b613f6e019808902b63a1c775818d1fb53f7e3a6876c9fbb12c40894fdb9a66347478b8dcc9fb303f41b7857b1ba13f5e01585cb0c36202470c8e49078607b421d824b1de13f562498d1c9d2300ac1e281ef09123a423c9c7350e66392406681ef03da08141038359056208fc1c1832f0f260b927d4c0491ee1049e0668fd31e46004c7d4408b8bfe015c0668e811fa63c8c1ef808b024e001a1e0c02907813f4e2ff80571fa303347e7cf3704093f3647a88f71f97140447744ab850a183410e431382de0c4a250c4ab094120a602a88289f930c7c1d7485d899621727e3ce110c3d3f1625b83d69f8718cc04882489f830da41b286a29f7f0e4c1da47b38b9a0234012825301461ecc1e14fbd8972044a7ddc0d31ddd0f0624883c090bb05bc42e439b87360d3a7dcc56f0dc13ede17381549f6b014c7ba4fb38c160faa7d8c56b097524960b782db099a24927d7c3a11f5b16746f24fab9d02201c7684fa985aa05527d3c5d107893e9625783d49a7b17cc2ff8d3c9f470da46e84fa1872607227cfc2a301bd3e763018f489f3715ec0dd462187a60f442f284bc8c3f18842d8861e9f33165c0e547ab896e1eaa7cbc05f07c93e5602f8e569f2716740e84f91886a02627c2cb25164e155271ccf350b9200a471c4f6f809e3dba7a3c5f304093cd62e4861a9e233c3c7914ef58bc20f4a770c71b076d3b4e2cb8de49d6f15c40dd4eb58c260fa2098c04d02613a763088eb49cef011c74e4dfd80b20f9a3bbc04f0eed37de1fc8ef49bdb06a47694dd3835237b23efc5f30fbd373e0248e76907f015c7704833807e3ada416c6d11b9d20ae3688dd2904b0654788481987ea3da240bc0451edd1ffe0248f1e8ffb015c79a47f580ae3d1a36dc6c30db51b9e3738e6e8fe715ec6fe46dd8d861b720dac1a50369071e0d381c68fdf0e746fb46f38d8a1bca377c6c50ddd1bb636286ec8db31b0c36c46f18d8a1bc23d6c3fb1f091d7e3d6875e8f931ffc3fe47a78ffe1f2239ec7a70e791c9e3fa87268f831fd43e047c790321f1a38fc8330e3d0cbe419832e8f8b20cc3e247a1907e1e823c8c83f0f211fb640b88248e8320b43a040079056001a29bc7f30a6d1fae3f685368fd31fbc29b47a18fd214da38fc7eb0a6d0cbe3d0832e800f1c7c00347278e4e001a7a2c1a91e893e3e30583e29e47015c7914f3387ee3cca756c6cf1d593b162e78ec49daf165476b43b98d960ee2736c6cd1cd939160348e449c7f01a471f475d83521d7206fc1ad01bd1a0e36786828def1b3437b46f98d9a1be237dc6cd0df506e60d481b8837706a40dd41c18352070231bc6d10c6d1b9636586e48dc71b2c37146e18d961b820e5c1ab039507460d581d0839306ac0e446e98d961ba27b0c60f1ec139ce1cd8e72816f1b3405b4e2580d638927c6c45507a53b7e0a5820b01951fc623e84f28f3b04cc00a4753855e1a8a249c3fb092509ae2f98e8f040d04c60e283a502620c4c3ce875284cb099419a826a8f4714dc19787a30fe1058e02981631dbe3b927bdc3fb1ef53e2e30783e69f1313141f24f878e4620227c2c0291ef53e0e02f8f818c160f9a72ac05f1c610c0e20984e106051dce2f887731caa3b4215fc5e1057d1e8e3ff87a29d230abc089477d8f4e1df23ddc53b09e51dce3b987bb104f081c1ef82d5098a0552097c677099e0b8c09747df84e63a423d8c09701911d5631585c0892700a473c8e111ef504be09786ab104e1d52245c0291012201c416882b0f621eec1e183c507be124c2458587085a14dc3ef84d29d1f3a3c30e4f7f801603227bec5c91da13cae1058ec09db315ec76c41578c1e055a765c7f90faf20cc3eb46df8bca3cac36f84891d960abc0764f7b8b923bf2503c4c9140d3de60348e2681bb19ec2aa80dd090d12d606c8554894b12d42524f778b8e18727bac5f308b13dce03382f910913dc600d817900f120a626583de8fbf1f7c41487ec9edf17cc78f4f6d8b923dae2f6861a9ed3171c7684f679c223b42763c73d1d8e186a0b1c0d302c604ba402ce9b00e5139e27684e68b671df42d987a710093d963028f6387da0f9a208c0690821128625085549ec301a427883e89dc7014c7714f5f8c0a3d7602f83e68f3b1fd43ce4e7785b239dc03e474590561d1231fc2530b9a10fc31f4f5b82e201ca7acc04b02be034c7704f578f0e0a5a7aac013019d3b8617184cf1dc23c8a790c5db1e41207e3be868d0f4e207a7a9c77310561e5c796c1671e593d461d282989e4312bc790479f907e1e7c1974f4f84e201ec7a6ce9b04013d2e1ca871107693d2633c86b49e8f0b5c7914eeb832600bc04447e58f7620ac3f2851282573bac09544c38d56209c3be44bf897e14ec2614f3f80ae3cfa7a2c57703753d0e10282990f0f1e1c3b94f41871e0bec19983ae8e9f20ac3a7445985ae081a15fc03908b10af615f82bd069d3cfe2fd8f0f00f918fe314863e9e7b1a041a74f3b898a1ae279cc0d3025d3bae0e18eaa882318142088eea9e6f09b40644f3585c63bdc7918f0f9e1e1f0222cc45b07a5113622c844d0aa9139e27385548967180c20884b29e67012c2fd467d8cfa) (ReplayFast.packedGroup 6 0xc1c7ea8d33060211643ba8e491cf608bc6a14e7b883e37240778fd71b3a3a1c7908dcd1a3a0adc73d4fd7885e353416b80ef1fb634740c98167124d3f5620f8dc91ad210bc6a680ef031a10446d880571faa340478f87751c923f5c6ce822f1a863f6c0158d1d03de00bc06a82af056a044c2588dcc9fb700a415981ee9faf107c6e480ef1d0e3c846e68d1d045e0adc73d8d429fab107c6e480ef082236c4214842f1a9a3f4602b805b01de06346b480890016005c018802d1a8633b412781ed0edb3f443b3445980a6116220fcd69085e353407785f3083e36c402f84131f76186440380cd0eda014c6998fcf89c63e5a7ddc0ef0b92171c46fcd9d1d0e37323b6c5f3040a09cc7f2441f885e35342f980ef00ae1db46ce8e87083e37342e388111fb51db62178d4d00ae17cc07784ff17da2fc42e483f11da209ac16b8d330916063402d877301aa3472217c0ef084a08a46e48fd701de13fc5f68bf10442350c2e5876d056a0acc6e68d1d1d0e00bc0c984b11b3a044c01580d101aa34cc46f85f107e201547688809100e38643918e8107860f1421783df0ac211ec2c3849b0fd71f643f5476d845237241108d430b961db47e78d1c8edb08846a182291b923eec02e8e7d0eda1e6c7ea80889f7700cc0188d9d1f76350a7ebcfd7045237227ebc0ef1fae3a1c6ce82af1f7608846a14fd59ad2056c18ac3a506293eee2e4805d0e9a3eec7ea4fd7855e0c1c6e682211a860b3c2e98fce9fab38c46d84fcf80ba03bc6a182291b923eec775474d80560fc43a681ee9f7703bc1f68413083e36c46ce8ed100563f8c4044f75884a03ba79bc78b1ea13a4e14b8e930c3d3cae29c84f69cab16d41f34ddf826a037a413c3911bbd1e5e72488090c351d3672488091da113be407861e81df370c6b484ef1b623cac6a180ef002e00cc017802d1b3a347467683ef092204ae1278e1281df370c09584ef1b623cac72a8dc91a86016c6b480ef07da0fbc0448d9d030a176c1ea8d1d1f1a33b41328f45049e10860d9886881df370c09584ef1b623cac72a8dc91a86016c6b487970b62170c2ea85d31b3a37342108f750f56022411483d51a3a056c6a68489004e015c41381e90ece1db4066874d1e3e03bc68081b31fa6023c6764827849e3f9a3cbce551b92350c3cb8fcf104e367406a802b1a3a3bf43dc872903de0acc7f647979caa37246a18d69055e3cdc0ad8185031634746bb8027074a1e5c0f74fab80ae17fc7834f3780b6109c044482780b63eec3ba87bd1f9e36740158fab0f721ca40f78f370452353402b85ff104d3cde0c2818b1e6d3f3e2108f75116d3eee02d8e191c923eac6ce84211eea02240f78185004e34727d5c02b078a12242488d1d030a044a7bac05b0842022411881851e6f35dc1598d1c9cab350c02d85f107ea172c79b8f751aee18744048e191c9239f468e818501aa02247488e549e6f35a400b8033005e00b46ce8d1d19da12441278f369eeb062c2e5805b011208946a6805707ea17c402d841b0ee6367406a8fd49e5713bc6d8812b1b8608bc6e48f2b04423532795c03107ea016c02b8f2b1a3a061406a80890ee6106c2e48d9c9e5700c42f883f501c2124c6ce85e908360f547c68ced1e8a06cc4394e5588363672277c12b00b6370c6b484ef002e00cc018802f005a36746a18d1d19da12441278f2b049e395479bc3fb1c253cae1f68e1289df04ac6e1840f00b613bc72ace411b9113be02d80890316061468e8e551a9a2fcc5f786170be608d42498d9d0bd2392c1ea857308923e5c27484ee9cab016c309840f07cd1e5e3cc83148263013c13885f31e8504ae3cb8db100be04ac2f583e70f2e3fba095c7971b6204ac262840f1f2d04ae3cb8db100be34cc0958d01009a3fcc676802d1ad239546a68271040a1de43a8840f0112056c79b815b1ad206446bb82d7026139563cb8db1081e1e5c46fce551b611e5e699812b1a0201347f98ced1b86132c3cb88df1a9a08a46e482210be20fd46a183df0b963eaa46fc4cb009a00b46b482710bfe237c6e48f2b0f861df478f4f379f763472795c4cb07be0fbc78dcd9d0bb63e3246fc5ff07ea3c6c1ef479787da34cc2658d01009a109c6e485f107be1f04407841b1cf23672095cff319da34cc6e1812b1a861e5c1f688df1a9a08a46e485cb081e36c402a84cb0be23eac1ef48df87da3fbc029808f00b2132c2ff83df0f861df47e747979b8634cc7f98ced0256350c02c802d1ad21e5c6bb8225046235346e480530b963cac6d884f907ea132c46f4f2b9e561f7c7f24f2b9fc236747c685b505a51e5e02c802d011234cc0958d43011e3dd43cb879b019a20347fa8f2b1b9208a46a680531e6e0802795c3071a86016430b85cb046a3cac2558fd71b953fd602c82d505ae353411484ab1b92372c2e58fd78bda18627bacf7505aa3f5c16b8dc9045235327ebc30702b6350c02c802d1ad2185c2e582350956372c2f686191012392473e8d1d074a0c5415a8dcd0f5636747f08fd69eeb0c4c6b4412b811e01641158221045e35dc6a68dc902de014c2f98f7505ae1de40668751100e39e46ce8e5101a204aa7f9cd331b8635a47f9822b044208bc6bb8d4d1b92014c7ba82d70ef21e6c189c3a506253fce04d8d691a863fc6132824f1141384e2ea81ed1c260f127f0c3fb07de))) (q (q (ReplayFast.packedGroup 6 0x13766a68e391a0104b626e84d90aa903462038dc901de31c406883ed07f210041ff8db11b86367401c84550916392c1e885c30b6a17946a18489095e38fc6e6801d1a3a34cc15c815f01a603b607681ee81a3372c2038dc90bda03bc63880d11a86172c096861b08c7203c39d807a883f138c7bc412d883e36c40778c7102fe05946e18e451a65034641980ef18e20344680804500ee107c6d88dcb080e37242f6873b101e3cd430d8d9d0b86122a068cf6b1a3a00dc419841f1b62101c6e480ef18e2023c032801501a23aac0e18ff51c4e01e439980cd0e9e118c2628145025a34ca713c0ef18e2011c0248d331a9a05147134ff581de05c46384ff38e76203c72f4f6b81de31c401b841f1b623dac6808065011e005406a8d33008e20cc03b87330e9e033406884071b923aac0648463038609b4262812d1e8e05ac6a68fe7843e35da231c06501920fac136861308c53dae01b88331ad203bc63880451b96101c6e485ed04ea01dc39b873b0f16203c14b8f350c36092c6ce85c71d9e0b1c6e64e3984f63d1a419c41f1b6203bc638801d003e350c6ce85e90917100c7e8441f81de31c40258dcb080e37242f68bed17e2107c00b8039006a367468e85c90c3638e440784910e76122c0af807888c73d1c6a6441f9b96107c6e584071b9217b40778c71011e3f9c231801d003e006c6a18d9d1a3a17a422a8fd11d62105c4198dc300c220a469944639b9603bc638804b080e37242f68fe708c6117c1ef809b17da2fc47b58d1d02e201e439a8e191c923fd46ce84551d623afc12583731cba37446a185770bd20f5a7b5cdcb080e37242f680ef18e2012c7f383df08c6117c047809b17da2fc47b58ff31b863fdc6ce8ff51c32202479a4ff7882e1eaa7fac5c91e353fce6e584071b9217b44148d331bcf01846f34f6b9b9603bc638804b080e37242f68fe708c6117c1ef8dcd0b8e3dac6e1817f1bed3dae2038dc91b9a171c04d8bed17e23dac4048e191e36367422a84171fdf12bc7354f6b880e37246e685c71ed6372a7f3c0ef18e2012c3e187c10e7a203c03b84071b9203bc638801d003e006c6a18d9d1a3a17a422a8fd107ae105c79bc4b71b8620646e648df8bb610647e844079ad2372c0778c71080e36c40258f3711be0fdc1f98ced1b86367400c8f211a3a3f9c39a87331c92033439f8d4d0446350c12781e90566089c6bb4fe79e4234740778c7119da00647ad4f379b96101c6d885f701de31c40258d691e6e36742ed8fe71a9a09cc102877b08321cec7e88fed80ee00646764fe79e6e36742038db101de31c402582230bb610647e88ced1ad203bc6388d43003a01dc39a8e49049e3f540f485d3044e37346bb82b31a3a3f9601e87aa9fa300e47c64f379b96101c6d885f701de31c40258d6917da2fc400f807708be118c39a87331c3239240668e810e7e0f7c6a682231a8617547ea8f1b878a0f0c783c56108f63a3e22287e98f8e1fa2203cf5f080d39fe26283ea8e7f17e478344079ad2372c0778c711a02101c0668fe51a9a119c6d8806b1c85101e2038d771e6e03bc6388d69008a372c399873f00ee01cc78d8ced011a39fc68e8e8f08ce36c273fcf1b19da0fb40778c711fa236741f983fd1cfe36c27e8cf370bb600f411683d31a8610ec12780a29e370fb446f8db11d1e347401a8f1b11be36c40778c7107fa39fe6e184111cfd3cde0778c71003a08b46a1440781de31c46b48dcb1fa233b479b8017003a007c00d8d431b3a34742ee8f211b86060c203873300f60fb47c6440781de31c40668fe508ce35346d8806b080d3f962fc87fe9fbf0ad47ef4f379ad2372c13a80ef18e201147f38f370e6d3f460778c711b9600642338fd11fc93f9e0778c7100ee01cc0c1816b02ee370c6998d1d08223c846d883f31b393f960778c711ad201146e584671fca36c46998e4102d601ac0398d4d0e6617e406687fe9fcb119c6d88fe380d239027f0c5d507853d7e3028f5e9eeb17e400c8f749fbf174c0f74fdb82fe01e2219c4330c6d3f5e15082fe8f331e641884fd1881a36c27ddc0611fa503b67ef80ec9eff05fc6e148df81de31c446f83f3007236727bac27b00ee3a6c1024f5f881a0b4a747c0ef18e2057c0bc8d330822370a73fc1651a65237e0778c7107da0fcc78d441f88ce3402077c8df005a03bc20f8d77032e39fc6d8805f0826022273fc41f1aee39fc2f88e8e9cff107c6bb8e7f1d1f08c46e44e7f91be00b4077841f1aee35a473f800f00ba01646a68d011ede1dd472484250456350c74783f11b3a11541e880b3095e092c68e80271cb93a3e6b48fbb1cfe01746a680591a023a3c7b74e7f91be00b4077841f1aee065c7ba808891bf107c6bb80ef1ad233b446f8d33045608c41128d431b92353412780230be6014c72e8767019a3c7c68080591cfe0fb4209808b1b6139fe20f8d77044a35346b488df1a66014c1188dc90be608ac6a18ced0046093c72e8767019a3c7c6808059040a09b407781971cf73dfc04448df99da107c6bb8d69045608c41128d431b9235342e585f31faa1d9c0668f6f1a0203bc2128fd11c8a36c2217c18d1cfd10a60d98900883f03bc2178d4d083e372421488df0bfe3d7a46fc8df1cf53f56011824f03d9237e0778fd51a86174c2ea88de9fab107c1178dc89cf7107c6e4842f1a9a) (ReplayFast.packedGroup 6 0x13141758d4301de31c474a8eef1a66093410f82de849b03bc6a6823b1e460b54797824c9ddf03bc638816b024635dc791821f1a993a56002806300c2353469981231e4535a6077807718e10bae00280ef03ce0bac031823685d737241758db11d2a33b40778c7100960fe46b4801d1d2e400a74ac0ef03ce0014068808f046e0a1406442eb83ce001406880ef0c1601941f58e9519da023c11e823709560a1477782eb019e166c0e64eef89560a140a580ce8f570344002881701de31c4023807902da1eaa74acdc901a2182c00280651ec603bc638801d03ce35a4801823d046e1dbc255873b05e201dc0238d329a0300d40594bf180ee1e8e39d880f1da112362ff801d009201dc39a87331c3239240668e8107860f140f681ef1e4608141ef842d08f612341ac829f070608fc2c387a297db165437c481780ca3e023d5c40b1b851e3600d8f711d2a3dea3bfc4031f01180624a8fa685bf05f46bb424d9fea3472050c0ef18e21cec3e080791052007c00c8dc31ffa3672002c77f000a03bc6388d01008a02846ce801f00ee1ccc0668fe71a9a09346a1822d0f5509360778c710142367400f80051a02011403b87351c321dfc8078817032a370c7428601030e34cc0ad83071c9203847f38d4d17da2fc40f681ef06b235a41268f4f05ba0b7c3cf878d057520ce2f9861c902f3f9c6a680ef18e2340402280050142367400f80770e660334809877f000a03bc6388d01008a02846ce801f00ee1cd47248e19201e3f9c6a685b10bfe17cc6d88dc9045a350c6b48fd519da00d474880111c851dfe6bb800501de31c468080450142367400f80770e6603347f38d4d1ad209c47b790111b911d061b483ae8c0300140778c711a0201140508d9d003e01dc39980cd1fce35342d89012800b03440778c71014236741ff8dc90c020fcc6d883ed07c613141fe8dc3082234cc7f38d4d1a0201143a087330e8a1d3c0b281c51dde001405f82711ad11d060508d9d01de31c41f98db107fa370c1ff8dc9082234cc00f8d0104ef011441940a1a01e3f9c6a680ef18e234040228bed17e2028467687411b863c842578dc9201a350c00e827700ee0fb413cc4551cd509de2e5801d0be6011439a87331c92033472e81ef102e3d1c103829f06b209dc13c879f0efe095a806d00f0e82370c25780a119da401622a90008e830284676874111be37223a0c0ef18e210043a080ef1d4e31c23a0cfe71a9a03bc6388d010e6603343a087ab9b92205c6b44741a00a0286807803d1fce353468080ef18e240346e485f320321eac6e685c70142370c20084dc814340346e4900f007a40643d58dcd0b8e3f9c6a685f301de31c4680808d095e0f541e885e90876350c0508775202d02860778c7100321d0472480a11fbe07bc0d88d77203b0abc80dc195022140661f68fe71a9a03bc6388d01201a37242f984a70e66033480bc7ff1ad1405600d83fd1df9404e78f8d6883d30acc0f450119fce35340778c711a02011410282010bfe0b5c6d88d33081a3f8a807cd1d201a37248078d689ef317a47bc500f9fce35340778c710036340402280d11ede1dec39d807300ee057c0bc83f91a66370c6d8860b1c7d403633480d0a017174c15c80730ed207ba748c5d51d21401e2cd8de4a00b237c6764fff80720f427d2c4051f493ff66768ff988aa40127f3c0ef18e234040228ff91ffe3ff46d883f91df6350c10f8d771fce03bc63880451df6350c01f85e9200e402620b83d4a00f03bc63884ad095e373468e85c7003605dc6fb5005882e392a7fec0d10c1a01ac7b18fff1ffa10147f3cdc31f1203bc638807700f600740c18fe71a85400e2e58fd4a00317a401f83d69fff03bc6388d9d07fe3fb600f8fec9ffb01ac068860d07cd3fee20583e69ff303443348dc89fef3e2403d4fed80ee3e2639d84ee9df717c41fc801d0b9638e2319c63304913b1e00f80789b97172c2f687971fa9137676384a78032011403b44079eee3732068c0d10e76203c2538dcb080e397c6e440d189ba34cc25380ef18e20344024804b1a9a01ec77d8db09eff138c2028eb49df7184c0778c711c7e3dfa068c4a701de31c40688fec9c4f006403b44dd894e03bc63880d119da00640238efb0e663a040668e271a8603bc6388047094e372c2038dc90bda3fdc6e1882902da36c426e8ff91b3a100c7c44ff98e76203c6e584071b9217b473c4f898e721f9c2f4803f07aa12242538f890a253fde39d880f1c4e350c2538dcb080e37242f6861b1e6a170c2e38d9d1b9a105c2568f79807e0f527b5c04700323a8e407873b00ed38e676380769c4f101c6e485cb01de31c402384a701a233b400c80770e6a39247ea8d68894f101c6e48e271a6638e46a185cb094d38e60778c711c4e34cc02380d119da0fb42038dc907f236c42008dc307fe367400c8bf317de17a4725803f089211441ea812d095e34740af807307ca1ccc06684dc9c4f101c6e480ef18e20fe46d884011c8a370a253c0d119da03bc6388019008e129c419c16500e5129e0778c71080e37241ff8d9d0802370c1fc8db107da0344676801917e62fbc39a87331c9203340f784dd1066129c096844907ce16d42dd8ea2894f114425383cf1cd6179468e82b91b9913762038dc91b9601ac03284dc906703bc63884071b920fe46d883ed07c9)) (q (ReplayFast.packedGroup 6 0xfe42008b99173a389475a86131c7e138417f498f84a606a421f85cd0c7e261c4a4898f102a09cc3db83c3078e03ac5688a2d04460ffc5735063807600c40d781ad1ca2005c5408a2514d2173483a8a7504462a3c2f69062a0eb06bc0d582730bf2012410287750ef6386439d90151516033c5338467036e2a1c0af8e4514d9419683a9065152941d61278253166141ce1398ac4a0e306bc0d580cea0df3a6c03b4f1d840a3c74561506d8b9238e2835c669174141a672488090c31419e0d681af002941961288a70a0c706bc0d68e511502005c018803b144a29a41ff861b101e1cec8308177043e29f2830c1af035606dc0638a66a0bf223c0e9887a8fcb13243f285faa0bb17842ef84b88c2b083c30a505b8c62155282cce0d006a0d4a82bc1e303ca212a82ac1450292005238fc5850d8a06942af871ea0a711f428d84baa0630b1c81844458ab61112828c6470c82170234ac6910d2a17020a5c3990b36052c0e6504f8b7a16d434f504d873204e40e4504b8b3604ec0e550498b3604ec0e650478732051c0e450458156070281bc51d206d410e43881d7110d41063168438a05f0ddc372500f8afa403a1a9c57d205d095e1a9829304ad40c62f381fc852315f4818428d85220cf4146503f81fe3d1241dc36f10751b6e2ad8e8b0db5095e11f8256a07b11ec3d0503b8e1e40d632f9034a07310fc6b8503781fe12ea81ac39f0df540ce2b88deea06303f4817c3771ba1115e1bb8e0d08ae0ee2810c56f204140b61c8828aa0571c6c3f150298722380a813c3691f9120d61b58e1a8de716441c686a70de51f663ec8834a04b16542d75023872a1c341d9483b81fa06e236ec35f18e21a243af883b0db9408638c8e1aa03f19fc243501985e2019c7174de186ca3532379c1290de637840e342b1856206d23dac56b0f69405e105828aa0271c5c1db50118bce178c37446dd8c7a159436e500f86ee386a806c5650db540261bb81bc8f1f1a243c74445885a11123ecc7d9093537a610b8de88c87192432185c09f930e3c7e44ffd86ba1a2436c4e958f56134a1bac3751d293fd60f882c89fcf1cb42364441885a11027eac5711fa93f762ca870b0b5d3f563ae8dd1006a029407880148f1f0d743c786d89d2b15bc74a4fa78bca0f4a240c48101bd3a5638a8e949f2b163c05e81c69eab0e541b3870d07693d3e1b38d4c9e6f11f427a4ef58b26147c2d74eef885a11b276fc06300293a563268e1a9d1720e43e485a49bd737ac2364ddd8b2e20023d2c6c50d4e0a7c3d24dcd8c1e0f8a6e4c58d085a1f4a6e1c67b0d3d36c632a86f09aef35dc234478f8f1e0aea3e9c6f10fa611b26cec33d04c535de3e986f29ad3042c6e847a58f4a1bca6a6c3910769350e1c8828e893f127c2aa45038b1a0f6c353850308f61342699c5711f45347635386ee99db0a7c3cf47b58b261ed2638c3590ac2027407581b497e715ac2d747e386520eda3dfc713072a388a3adc75b03691ed628c85ae8eb71f1c3ad47ab8fc6211a3d3c60f1eb91e663d388388efb10e42aa4771807a3bd23b4c38f062e3772277c4b10d3910562b88e14880f15c40df440580d20f92175c38f063e0eca16fc04907ee17fc03c8e8b07bd0a1e2ea8fd484bb124428b87e700521ed477e425b882a3e52126cfdf056a1e620dbc04500e503be3b4807a81a303540c480351fb9028601a8115035206dc2aa400381a219a400140058bfe0812001c00501a203bc63880030086011c024804b1a6635346d8860d050a389476f83ea8007000c6d88dc901a2182c00280651ec603bc63880a11a3a006c7c48d688143000c6d880d10c1600140328f6301de31c40508ced0032093439d8d68849b37240018db101a2182c00280651ec613ba050c2eb1a8600ec6e480d10c1600140328f63102e03bc638808f002a035469980a11b3a10146e1861f02da118a050c2eb1a8600ec0028065011e005406a8d3301a2182c7b180ef18e2007c05087aa81af035c15640a18e76203c6e480d10c1600140328f630c3d000e1758d431b9203bc63882df003e006c00c8d9d1a3a33b400184072009000e6e485f101de31c41fc82df002e007c6ce801b1a3a0064676825b07be000c1368005011e0bac6a18807101e033412680c900c20284699425b85d6350c2f480ef18e237241fc85f10f861f0439e880f04b60b0412e8407050e4002203c4af1e6d09760778c7102b601ea12dc2eb1a8617a46e4800501a203bc5f98bef1eee373416384b720020a1c11d806304b5000e00280ef18e20b7c00c8ced011e006c68e80171b920fe42f882eb1a86034412e83df0f7e1f0c3a8877d0e7a3d1c6a68063043e12ac00a8d7705aa0354699816b0005097600280ef18e20b7c00c8ced011e0bac6a1801f1b3a17a400d8d1d002e097400a80d51a66132c6e184af20110a1e0fe80ad0221097612e80ef18e20b7c00d8d1d003e36746e483f90be20bac6a180050022018c0308d4d1a663d1c26580cd1b86201c2578771080d09760778c7105be0064676801b1a3a007c6ce80171b920fe42f882eb1a8600140688bf317de056c12d806300c235346998f4701421dea12dc08f0bd2005406b80f303fa097412d834f050e0322255c06309550b7e6e480ef18e20fe46b4873b101e0b7a0acc0611eaa056216fc0ef18e237241fc861e849b) (ReplayFast.packedGroup 6 0x1cd43998e19019a1ecc4098bb90f2e25260d781ab0bfe1ffc78e4813902612cc0018223045a2d3c03e8b8c90272bac5d281a90a82153c5e584bb0782124420689a5013a25623d9c0490f2f088c5a741e983d216c403b8bcb161e012c2088bb88e9f0a1c3b7873b0f2e2f643a78bb900960fcc03b4797850e1dbc39d83ff094e01dc6e58ac300922f9c8388285169d1d3e143876f0e763d942538f5f158502ee00b803f006600f48328b3114aa2bac05d81e9179616c4587874f17b239743b380cd0f2e01ec03983f900922ee47bf8b4e8f2f06b40d5815b02ee3ba40a88b8d05aa138c1788bb91e462d3a3a7c0170b622c3c2088bb900963d6a2d8c04702be01ca0f4c17900f606dc1fb840115862ee47af8bd881772a5439a87330e6e3924066878b03da400c0f485b117b22e341138b4f052e012478f826d20e22b0a04fd067066e0d2413385530a8202ec04f87b3129225a4019845d130e1d3c4098b9d084e103c5d087971731261e2a08033005e154c22e87b304a6266c21f898715c6263c7c08ade933700cc4098b9d1f022e6483587978b9e17c41fa879692d3252483380bb013e1ecc52689691f0229244cd843f1026173c7628e49101219a452885f107ea186a4cdc09f0176419c19b834904ce1ecc4a489691f0229245268253002e06bc0d5898f10263b143b587430146031c51440a3811a028a4c7c5530a820eec1f7845d134525a683380bb013e1ecc2a98541131e0eec21f845d12d1263e1f68813148a173c20c840314a229242f887978f2e3b124b4d0670176027c19b834904ce1ecc129889c9293027c19b834904ce419c05d87b304a6154c2a0898f077610fc22e81ab12d206a44a48337067e075c0ea89a7133616b41da498f866e0d2413390670176027c4c787b304a606a4522803d084228b24c7c7b304a606a4019802f131e108456d498f8a82154c019845d0e9f094c3a7498783522b423d9c017144a00cc018802f150241945388a690f66173472e876f1c921edc4048f7b151610947c08a870f130fc4768409f8176419c00b809f130e2a1c305898f151e171453a87891c920f9c40483ed0c3d29d600b81ad035e394401d8a8114d2182c1f3840b15163dec0bc87b90e7a41824c7c09f130e390c5434987813e02ec833801701c61ece3348a8e8f1341940f68a70813f02ec8338017066e0d2413389870f12027c0718e0f157d038e02585c507f22fc204fc04b04a6005c046898f0f662e8401f803d165a2b9c76287670ed61dbc00387430e76027c07180728f670fcc3d9498f8b8a0fe42f884dc8f13005c4c78253176a29d439a87750f120a5c1368a7d007a2b7c8388ab91ede06dc5a2815f02ee183410e8b0505e22e1253ec5530a8211743a78b9894eb17142a981ad0a9215042a781af1c3239247628f851ca22e6421f83ff0785263e2a985410c160f9c1f6840308ba263c70782530e9e2ad24c7c7b317423e2425349878cd202ea3d9c43f0f65205640a87b7078519d633a8720922b39243c44813902600fc0198a34902729140188b228e9f10fc44e40bb86920cfc05d85f59c1e0a3a1e3c2f1029d02ee83383370692099c4c7906501760f1c2fa8a350e9e41d458c474f931e0f1c2fa8a35066e0d2413390670176419400b874f043a204c1138b21122a1cdc3c583a50535245600b85530a9215042a7891500ee01ec025804703063e1457b84111651245600b85530a9215042a78915036e01cc555804b1ebe3e1248ac177030605ac5678b2915ee00f42088b2307e62c92409c017146a1d3c11e8b2d05e22bdc023881300ee01cc1ff815f164600f456748138bda17142a985490a82153c39b873b0f16203c48a861b15560fb41fc82d31f091d3e2f586130c0e2c94596804b0b8a0fe471c45f58bea0cdc1a4826720ce263c05d90651d8a1dac409878b122a18fc0d781ab130e4194833803d035e06ac06783370692099c0d48421154d17d61e383370692099c833898f017641942a085490aa6153c416801714e228942e781ed0ece03342fa8a7500921cfa2fac62914e2173c00b81ed1c9220243b7873b0ece1d3c5768a8f0c0e089c53e85f50e4219d431285c08beb17d42fb8aa1150e12cc7af8a8b14ce060c0db4aed8bda186c1f683ff07f210045408a87151600f47bf8eb51c4a29a453684c505aa2b16023815f1e710f1e19b834904ce419c4c780bb20ca0f1c53885cf002e07b43b5878b20e2245453343c78a82154c833803308ba0cdc1a48267131e02ec83281af03560f1c762876b10261e2c31f8915130f031455a491584ea0a5a1e3c033035e06ac591843f130e09d40628aaa8177419459a85cf1532005c762876b0ede1d0c39d87b7017600cc01e8a5915da154c2a485410a9e06bc0d58171036e033c56240bb9532005c2a981a90a8206ac22e8ba9087e261c4a4896907860f1c05d8a59005e020c57680e7122902ee2a985490a82153c1f983ff01462ef45ee80bb1ebe2b124c7d067066e0d241338553035a06a42a081af1ca200ec22e898f17522a64576843f04a62b460d98948931f15042a981af035a394422e9067066e0d24133803b006206bc0d68e51002e07dc8318253131e291456d8ad1168241d613985f900920a5c3c3820495a306bc0d68e51043e088c5c08ba102ee17b456884631e192b4619f834507da)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca6394826b149a1d2e20588e08e530f1c52c8a4908ce383c514441f80ae1f7a1e3c667013d09ae03a81ad035e09ac1e38a25148a394451a90031b96392452c8809035e06b47288a350b963b443bf8a48878f01d41e38a810c3e0064404880f1c921cec801807b00ee2c8c0c180491702087c5a043c780ea027c0d681a9035e39441e38a710b96007420f8809101e392439d81ef20c20abc0ad816d02f229b4534803d0d45107e0d781ad1ca229c42e58e5f1da22a643bf8a86878f107c0d781ad1ca20f1c39d880f1cbe199c59a43c7803206b40d5807b00ee056c0c1816d00922c8457b83c71631107e8018e49083d09ae13580748dbf012c1ef426b9f123a9c13546bd835a06a401d810e84d709ac5128a410d7a17ac2f785f314c228e4179821d043e09b451a824f1d251af601285c9035a06a430e8493101228b470c8e49078a3a14143848914ba28d4162803b02291256163811484d709ac20fc8090c3d09ae0d681af1c3239243d6861f101e1cec0a78a25145a0a1c51a803b0029053e0c1807a81df18ac74f4075813e29e433a8b6b01de01d45ad814f147a0064200818300f61cd439d8e191c92203c1358b5f0b923a1473c87b316ee17ac2f68b7b0bbe19e43aa8b7284d706b40d787290029053e042867516d603bc04f88e107f61d2c4ac4085835a06bc042801480eb419c03a80ef09fe19d45b5809f0a92153c4d3814f167609ac5bd841f15f613dc24a83ed07ea3ad45b14495934e12543d9441f96f6056c0c58a3d08021ee403d426b934e005c0ad8225147a100403d86bd0e6a2d7c72485e1134a0f24470414f934e005c0ad8307143e068c2f986df15f6062c0c38a3d15aa1004024807b0f1a1cec5af880f007e1ecc3c98b1c80eb03bc33a8b6b035a06ac03a814f05aa0bc417a8b3b16f6419c3de89a704d61ecc0248809147a386420f407580ea419a4acc3ed07f62d7c2f0896880eb2bec077867516d6027c03a8b3b0dbf1b7c3dec40107f628f43a5c03316bd1b7e2f989a70c3a1256404880f1c321cec20f8a3d02da01ea03ac22500ea2d8c3098b6b134e005c57d84ff0a92153c51e840102da12545af86bd09ee0faa35ec21f00f62c7439a8e191c923a141e281ef16ee122415785df0d7912560b680470802269c00b8549067e00fc01e8b1d15aa034c7b887350e761d2c724880f03de0ae45bb87b316f619e417986df1dfe1adc31586fa80eb005c57d8b6b0be20fd441480550f7a1f0c70c873d083e28f40b68074883f00cc0178b5f0f5a2b52077c67516d6419c4d38495002e2d9c53c809f06920cdc2a0841f07da263c51e83ff07f22d7c5b1803f007a114c1308b1d15aa0f3c256895903de1dbc39d80ef0b76194433786e4931f00cc0178b5f15aa0fc45b181b31c1e2abc04181a903561d3c57d815d038a23fa3a7c1ad0356138c0a8441f96ce263c33a8b6b20ce269c24a801716ce28f420f80770e9e266c5ad49a78b92172c5af803f1639266e39a8e491c32005c3dc8b7b133626945af89a700762b543008b770cf20b0c34f49a7802e06a458e8041203a07ba4d2c017007e00f458e8ad503de0abc15c86bd16ed266e7248e19002e12241e28b5f007e2c744ac81ee8f731cec40787b38bde18723a7c73b101e1cd4724872916be172430e85ed0be22dcc3d98b628e5300fc01e8b1d1cfa2b5220fc04b0092011c5b18b3b083e2bea24ad067002e2d9c33a8b6b013e06bc0d585c30b6a17842f185df16be2c745bb8495147a01041ff899b091238a41e287b90e7a1ca47ef8b5b00ee0124023874e93372dac51e83ff163a06a44cd876f03de3f7c157901b16b5266e39d80770096011c5b18e3f15f512565bb8b1d16be0cdc2a083450a9e00bc56a84c105a2125415c88ba931f109447049878bc2105c4b4c45307a5256625784ad15aa0ae45bb482d8096060c03c47978b7619423a7cafb20322cea33ac66d013d02ee26482de813f419c04f8b6f14f21d3c5af80bb007e00f456a8033002e19d45b58b1d1d8a1dbc39d8a3d0f2e03bc5b1804b07f201da077ce3f01dd1e5e5b58b1d1d8a392440485cf0bd6186233ac03f163a2dbc53c8ec50ede1cec3b380cd007a2b540198a3d002e06ac3cb867516c6181c301804b16762dec7918f5900fa0b5457d8b5b031e3ba233ac5db163a2dbc762876f0e761d9c2e78ad50f2e2d8c3348b6f0aa615242a0854f105a2dcc2e086290bee19d23cbc41101df16c457d40bb806628f45b380ef07da0fdc20080ba81df00cc51e803d15aa2d9c0bc803f163a03bc762474f813e29e45b790670b9a10fc3a78255163a00c401d8a3d15aa1e5c5b383fd02f24054409c7b90e7a01ea3cbc031147a005c3cb83c30f5e1ee4066873d00762b540188a3d035a06ac03d815b02be05dc57d8b5b1dd2054410f82d509c62cec7918b628f2f0fb41ff83f3017702ec5b5474f8a82154c1dd845d013e29e45b7843f066e0d2413389a8817739045b1409fa0ce0cdc1a48267013e2a5405d8a55006241940178aeb035210820f4ce0f158502ee707809f066e0d24133906701762e9400b8a950e9e2cc401d81e917b20ffc2e48aeb15860114253878d0e661cec5e580cd101e3dbc5a787970c351ece2058f808f2f17bc2f88bef177213842058eb483d32e940f483ed07e639045dc41e9974a1d3c5988aeb03d2) (ReplayFast.packedGroup 6 0x2be0108b31007e001c20d8a550032100c5dc804b082e2f2c20c8bd907da06b40d480af00f21cec407881917d212dc24a40af807e001c20d8a55082e2f2c0d681a902b6060c08682c117190086003841b14aa00640108aeb007a001c20d8a5500320084575841917b2172c2018bb9082e2f2c1f681a9015e2fa440c88091ed637dc7248b0f02b61d4c0f740af80422bac003841b14aa10645ec85cb08062ee40d681a9096e043c0ad8df68043001c20d8a5508322f642e584031772105c5e581791bed001e4288009015e2e9447080071586019402c80611772295458783f907ee2f645e588df0bb63c8478a8a9507aa2bac5f4802100321224069815f1662174c15c80ec800f263c5a788e1015e2e94428800906920cdc19f83450172001c587805b00d229545dc83f907ee2f645e588df1e423c545758be900422cc413482d105722dbc144827120ca260a010cf2111be0d2419b8345045a099c1668ece800f02bc5d288510012001c0108a55003a00645988a950bd23e32010c85100be2ee40038119015e2e9400485490a9e222c54a807f004600845988aeb04560b7c5c68bcb09ea2172003c851038a05a403f800714a905a60578ba511162a540d481ab10ce06cc575885100120b7c42681691795001e0578ba511162a5404680b9131e2d3c428804300120d2419b833f16de0a241338271036e22540038b8d20ca1ccc76785b10f71263e47080af174a2144021806b00ba019c5dc8a55161e0fe41fb8bd91796237c7908f15152a2bac5f4801902be088c8058b30931303341024075808617fc03a8b0f00c22b0c4b4d06f0ffd02be47080af14aa0fcc00f83fd17722f2c4288069161e00244028b4f02ae1dde00185fd1ced06de138816b05ae3d340db40af90a2002402c805d00be016c5618b4f177217fc1f88bd9045e2c3c5a78349066e06a40d78777152a098c0574777838a02343bb8b6e90a3214404f47298bca1ca2428c85117b2222c5d29067005a29544acc3ff11c1222e01c84551d5d220e46f8ba50baa007c0d481af015e02d401a843b15d63f8480a83f3179612cc5dc485190a229547218bb9009a237c5d2888187e62382428c349066e06a40d7822f009a098c01680ae900b06b40d7806b00291ef62ea802b1d2e07b23dcc2c115d51d160b5807a824b002404f40078e8a033410080bf024a001a3c9c5250a3e0f8a3bfc88d03a621e23b8c8f70ceb23ec38288d48beb375443d42df835a06a47894297a006245414b428784e63d5c39f41f3838a220a042c4f5038a132c445407582da132c16f404d809a021404f804d00ea0d2419b81a90356419c018802f0106098433381f320e20a1c54c8a6704ea214443581d311050a1e0d481ab050e093c4408675109d0a1e0d48b3515562b3c13a81b310d507ce470809f066e0d2402690670062098433384a700ea0cfc147828b0f2608a411285f5075e1dc40f9824f050e0fc45964771835206ac44c888103aa21a23a7cfeb110219d60e988688beb2a0454783f1150d129e2f08033083625a20f9c1f315010f1e2048816850f154c2a485410a9e2a1c1278f8483e7093c591412b82fa01ea067c049100a1cfa026c04d00ea0f1c33a8a8f17ba2944067812b03e62d2c024873f0eea3924833803d00762e841438b2c83e706b40d78613002a00f401d8ba1165a0a1c3b7873b03e62afc3c983ed081601ec0bf8bc683e73d8c253412b819e013433a8a5100ea2a3c1e38bdd069206b419b833f035e04ac3c9828f157e09d40f98e5104c22cb41e0c24f112907ce03a804d0cea294406783c702561e4c5478abf17ba2b9c5d081f31c622d2a0f9c08d008a00647ba873f07fa1dd45e387231c8a034c585412b95ce15042a7840b080612ec03a8a8f07da100c5d0840b178e12440958b2d02f206a403d87350e6e38643c583c103e6027443b41f3835e06b400a8bdd00ea17d48388abf04ea07cc4c445f580ea09b414b412b803204aa067c04d0cea0f1c1a4833f176a17d40268675078e2f740d781ab08ce033c55f4729882e1d3a392c03b2061031e0258e8d1e65013604f8667018e0fb403a809f009a1ee420083ff07f21c945458a7115022a1c00e85e108a61dc41e7879314d212b45338a9d008a402c0ad815f0e511c9639286170efd1c962a985490a82153c7c2872517791ee60268075144a296451a87258bda172c8349002809b031c1f681ad035e39443928a2514b229142f683f107f629245268793145206bc0d68015007628b40468e51148a00942e48e45146201340698f870c311c960d781ad1ca20fb420083ff07f22e745408b990032005401d8adb0f262ad404680451c8a2c042d880d30e491e4e1a4833f035e06ac0678e3505a51dfe71882368e9f12b41e747298e9e29b2135c01f20d9031e394826b013e199c03a85530a9215042a780c70efe1e4c7c28dcb17791e4e00c804b0eaa01dc7f98b348eff29c4543875580963bea063c09f0cce06b40d78e51018e2a0454c8a87003e3db40258ea2818f06bc0d68e51018e2ea45de85f10ea9031e0d781ad1ca206ac2f687551732119c0638ab48eab00642e48f351012203c70c873b078a01ec03b848902b6012c35e817115bd09ae04f866700ea1ca413581ad035e1d2c5458bcf0bda372c5948e51002a2e7401d8f3515c6203c39d817100f5)) (q (ReplayFast.packedGroup 6 0x2dce2bc864b0dd12c160808b0496df0e4c6f24b6b8c1e1ada5b3c6110d6d1f4e1c98e00849309241a7458d8b1a1f4a09ec13d1bd1045e2d880b70c12045a5b1c3d7200200e41304b5f87260eca5adc59b029207425a7c545014a02625a5c2a105f52d160e680611bc92d061b68107015206e259dc82f166b20f43904b318c461702596c02d01112ca64208720964b180c35b40c580160312591c39507652b0e2ce8ac296431b3c2e04849847a08d402e8848963b14146f94b19903a1a32553c59d07422a9a587c13b03392c2e0fb82c8960b07dc1674661873e1984145861114cd2c0610585528773192c1dc4afb8ca61a945334af78b1a36c2576c05900c2066a575c53b0a961172573c10505462b8a4c7c65f016d1e7609b879c815b02b44c74ae38266120256fc51d08fa3b6a56dc1ad054637c2550c0c315412b56083904483cf079c1644ad19bca023c5384acf8b3a2002561c34f1bca2afe04a8a7095731a641664ab581ee041c00a4aafa0aa0732555c43514e12a9e71980631f592a860608014953b07346fa81548d070a94341498f8af607023f7c57b06de263c3f98dd10fde28e454cc0f700292a566e88d01037d2a1e0df8dd1006a3afa53ec1f1046d29d62dc85b50d75296652c82d094e307346f28a6d80c20322534c01302a919fe33f85c0849302541244a678b3a0e8437e478d8aee1e32530c78104ad29761b7898e94b30d0c1344a5581fa0dbc0e04a4986de3742520c6590cba1702402c7bd100912de1f884b6869317fc1a44a3d8be63c32416c3f71059031e1fb80c69473002c76c46bd8b021af224ac06b092928d62e387b2836f174c0db4a3188fa40da516c4011f5128a60158e12944b036c7db4a21809e3c7a50fc1611e2d1c861c38720935300ac7f0400580ae00124d3c5631ff926961b5902293370ff47934601805218024c7c5771ad126262b78fdc930700f47d2494980aa3bda481c3931da51fce0d487f28fdf06ac3f748ff86d206f212fc5e304bd10362f2840c91170dac81048838afa40ba42ec06b1d69214601f8ece900b167405b85b11002182435d47bd872641223dcc5970a4216ba3d1c1bf20b202ca3c6cdd1037e023c7154753821207023a6c371020a1a5c16647218b12347237ac3731fa91b265468a8b0aa91b1e38b8e208d7b14046f945b18b3a0e8437c4537885a158429b455382720e6417d454f85160a3c0478ede89bb0e847c9425f806e097c0fe44b7803e17246fb85f10b923b4400f8809100e386474083c50a0a1b7a24ac61307d6166c76481cc891b1b1c3648720884f00742e58df6884701247a344199c323924748440d807a3f121e1c05b01aa06140aa434990523c3c22c434582420cfe091896e835f06b40d780ae85bf138435c41e983a6076c43c41b7857207ba0d1c00907cd05e60448197046905a601585d503d904960f181dd11fd03b60eb890281d303a442980e710d903a607580e9109502be01b8014814317241e1409f880602062298e4a80eb05040ce4021835606a47544007800e020452a840f1772109c5ec8021174a01d459885d507da3d9c003808114aa103c5dc842717b210945e58021174a01d459885d500560fb40d681a9078a3bf42448aeb005e0454157874c810302045dc804b00422e9403a8b310056001c1f6807700ea2cc4003809f1796108c5ec8081177200845d285d507da1e8a04fc0811772012c0108ba500ea2cc4015800707da15242a784ff013e2c3c27a816d00f2001c0368081004213fc2158bb9174a01d459885d500560fb419b85410e6a1ccc70c8e811e4e0f14799882917d212245f785f70bb219e47ce8be70d321bd470d409f800e01b4040802109fe10ac5dc804b174a01d459885d500560fb451081a3091a031c03b87bd169e2fbc39a824b00ce3864441804c810300845d28075166200ac00383ed08162f2c04f8fdb01022bac03a8b31000e00845d285d500560fb41a68553035a06a42a4854f0e6a386472483c503de122415781150142049204fc08115d6010c0248b4f100a00d404f4081800e10345ec840b179600845d283ed0f1a010c02281e880eb01d40048037013d01d60108ba5000e0fb40408bd9084e108c2068a5517962ee400f804b045a2e34111818300f22dbc5a7873300ea03344a440818042001c0d685410a9e06bc0578a55084a03b425c81690d7a020400a4169800e02bc52a8425179600845d2840f177217c42e483ed035a06bc57580291dfa1ebc7408829161e016c00a40ed800e02bc52a840f177217c42128bcb00422e94076849315d503b60d681a9058e021c08640af80422e942e4800707da06b40d481af003e02bc5dc840b002a2f2c02180690f1a2c3c575816d00f21cd470c83c51e4e122424a8be8815f17c40108ba50b92001c1f680af09ba17c4561804b00422e9400f800707da03b4399807681db012c0d580cd1c1e032c031826d040a2d3a057c04b00422e9400f800707da06a40d781ab152a02bc56180b11c1e10ec03183c301962d3c3d7826d131102be0108ba5000e0fb451081a30096007c03b87350e6611942308e191d023c6c36f40218042222c54a4021800e106c52a8417179602bc575817900422cc40d781ad1ca200642018bb9009610645ec85f107da01e439980cd1d0220a4587806100ce2b0c5a78f6f16dd) (ReplayFast.packedGroup 6 0x238e1ff840111c616a428c83d1150a2a0409648e38b2633345468a8b11bb0f441e984a5116f17946f148ab99ae331c2008cd48cb3321c0368473016a19a4333866b08ea226c46d887319de18f4471856f1c36222c3708331066a0dc446588b7052622ac11b86590cba0a243928e71102e322407588dc99df33bc6738cd9195e205c6408131875604c2643c473016a19a4333866b08ea3c147bd8c87196a33646638cd50802187c407873b1f0a053c6614f859136087c1288c9c998f336466e847308ea16a41d58f7f07fe332c7258729193a3db466d4cbf8daa228a643c47508e619ac3338669016a3dec6438cbf0eaa087c64c4cbf997e0fe465883b7075227ba643c47508e619ac3338669016a3dec1fc87551136236c663821f1946038c31e801f0036238c64d8c870ade3f943704cc787f201b411e8e4b1dc2232c66380e3003e334c1d38cc0998f33bc1d38cc69ef73c146758ce71972335c7b88f7b043e33141d38f7f9136236c465863d1116238a7bdccb919423dd6128889a9ee3339c67583f307ee333c66f87291c9616a46748ca11edb1b847b5c6d504a2228a7b3c3f911c13d962f98619100e03345108005180e205c6094f6394d229c23c4c5c90f113d6e1b481b89eaf123c2e8868c9bff0e740e68dff1bc93cd62cb839303993bce00f85f11de63cd2276c4ed1b991e1e02b82730e7e1e1c14a4ea180b2022240ac04900ed18fe2ff8ea0887f10fc01288150c7d207640e81ee9e9b0da47494f478b263cda78dc3651e360eca7a0c5430b5d2abe1c98aae8e331c643724de38ad614646f14df7853e37da79cc39d0b3a3ebc794c1cd02662a82793c55f10f53c7632587090dc136c61b587170771191630283e28867191421947d9934e1a243ec4da1871a071a51cc31f1b6120b600e882c92d706a451c435586aa36821c2c38512d52c161938b0496bf0da45af4ae381ea2b8a57bc38b15ed1ee62b587b8836f009c0db477380ae1dca093c061024d1e961c387a4825f015c09749bd870e26d21bfc4e31e390df61c0837f06fa26f26d0c35f1b410a8e07982a29e3f403444c4f1d80d20fa262ec6130b810db61b683d098a335f46238c5118b93c6e19d833105953c5e009800d0165377e06c810e8dd315f43744da186c626820f4c59f03d12ad655a8dd09b1309cc6ef4d7d9afa36241f98da098a30fc46284d7d87f20ffc6be485790ae143446742a3890a0a8a789c55b0ab2239a787ce4b079e39ac2f282ce9dff2ecc5468a4f179a3aa45e447a38afa383404787a29dfb17642ee82ca9df7161436d4ddf8bf23d0a4f8cddf07a1256e35389fa925724ac494850913e124ae2868501125521362af855b0ab2256a1b6c03f06d907a60f4884d1def078443341e983d23ba60eb884a9dbf0dc434a86e89bbf0dbc083803903710a8e1518dde8f2f16d43cb4ec983ae07744ab4ead83c6250a4a0c2c11d9112a619d8eac893f12a424f490d9196078c439412594ce0e847b081cc81db04940768125121a07844a0412583ca0492076c1db01d93b6e2f083ce9db30cec19882d094b310fc4d1439b8d9a0a841cd4871a0ae21c40f0885686db0db401c803d14b124de50889370a0224d276ac5bd090d2d2e030806316953b3e82181e303ba219a44ec8ad05262272764ce4b058612fa75ac59f1f993abe2de85b50d3134e665b82551a713aa600c80e2941f15742ad8559141d2ae655c81db03ca221a55cc84d03ba215a29ac2cd0cf214d455c4a118a1214345084ea78c4e3982534c00f14d13a960088009022925ae2c58129038d245e4b581d3122d3a5e14f8e388d37179c34d4a318aee28c2749c577037d2c8e1b48b22818b016406280888d43179c350411786ee045a17bc0a901f606e206dc2f701b52dee0058b7a9d23062c0e64e5f8b321bea33fc67f0aa9036e06d82ac8d030c9c0fb808304650ab634082ac8f53177c35047318af603ec72f43ad8e621c821abc3570612269c3d483ac9d1b04a44214e83827e01640cf4aaf8b362aba056c37301591d4e2bb837301521d4a6a2c27b1a890aee1a882ba9cef00ec1304e5f815606ea2d9c5b3040539463078e82955715145554e4f8652404a71cc23f06b20cba71ac3771f7d35ee3448d7a9c670da47df4e3183ea0992598c62516613896009801101910b9618582e48d631ac47814147873a06ac0a38b21069d384e009800d0161383e041823c9c070e4c7014df78246210a6fac5f3040d37ce1c98df186ce0ed26f4c0cd0009375630285c09b970ccc17f463387261b1a141c2830c6536c609c8f4090870e1c35388430e4135a6388898e9a3b16d434d4d01802204325f8c5d90d352fbe1c883b097d31c244c74be787221b1a5eec5cb03dd2c061938b0097b30a3c14580631d552f3e007800901652f2e1b886970aea1ba25dec3651d492ee652f86d514ad2ed612280a71f212ea62df85bb0d752e9676a82589733083c14641478da23ca20a1c14702860052580c2a116012e362b98e4e970b0d947a54b8187422b425bdc009019118ce04a863295ab41a40f749ff93fe285a08bc57d201e045c31580b6943315ec1b78ad493ff286438189fe961719e4703869895330dbc0838b0a8faf29741b781a90af63f643f98a391532292229ac2c90bce0b3224bc7c50fae110c29a849696ef08d411e805d0439))) (q (q (ReplayFast.packedGroup 6 0x18fc13682d5098a137c1e18b7515ae19543d68b61083623922e6c0cd0d9a0c0c272818d16ca0014791826d05aa137c5ba8467024e2ac2230c221045e201c2308b6d167a14562f9861d1e1a17245b884a716c1118640387af045608841178341068e187c5c58b4d08c22edc02b85150d4a3cfc3fe82d900fa0bf45e48b0d0ef606343e0863f098a0f0c5748b8b06720d041d783a502e6248a28ac22f044208ac403861f169a1ebc2308bb70bfe015c5f18515040a1dec3e0863f098a173428bc6090a2d17361a58341051616ce5c5833906820ebc1d288a88a2f1b3c36686b48a2b08bc5f18221169a1b44366826d04e62f7c248c6090cc5119636886cf0bd21702230c22f04422d3411586d1069615441a68547068214fc2a68461174611945f18e510606170c2f381f5179212e45f0848f1d0a0efc012843b15223bc42078289158209c44e34465845e08841158b4d17161b4436783410d9a0d1c35285fd05b20bf423285c10b86178c2f38bdb17c219dc2468bdf092212ae136866289232d3416c85fd00be080c3bc87ed1cfe1aaa246c2730c5216ca232cb4d05b20d2c1a0860b05162f7c13989b707c2021c20989b9123a2f24266817b161a0f0c5744461969a2e2c368834b0aa21b3c1a68547068214fc1a385e9081239442e08be305fa182c16c828b17be09cc4db435f9e1a3ddc5f5435b8be217cc5a3429b894e2eea12ec4a7179907b60668f6f16a6119c5a34179976e2e8c1f98a52826317242e38bac81170dac38c401788ea11cc33586670cd202d41af813119d6305c7c18cd7011631fc0bc80b519ce32e465082510b9e33ac0f68cc5074e005c14d8ccf07a60f442f2856b19d21b8436a82b513423c6c4c94017802e1f2a0f6ccb919d607b400b887283db07b41128cac83db32e40ff85ff14421dd472481eb03da05a41578027199e323424681911a0105e663f80511972088465685ff04e20eac7a1408b8cd204c423980b508ea0d7c60b8f8319ae32e43338ce70cd633ac2cf8059095612346568ccf0b9a05e466f83ef01160944650803104560224662815b0692097464a81851919022e1f780b5195a01642308ca100560d6c5148767046a1224248808b1fa6323464a800b032239d2230ccb9045633141d38ee1133105e623a847300b212346678ce711c232e402c8eeb191a32b42ff817904a21184650417980b23bac6468cad00ae17fc0bc8461806208ac2178cc5192a0f6c7714179995a0164650817900160a563b6816882630d7c23980b50cce19ac23a85150262307460c8659052a301c40b8460852b30642e28c1d052a118660983f107ea304460a8e4b0b521ca46058f6d18350a567828c0d04e23d92098c473016a0d7c28a86690cce19ac23a8f8308c204c405a88e100b212342328517052a32ac1f88ca88a2f33741f88cd2852b145c30d8ccb07561d6c14a8cc31f6a324c217803104690a5602c8197011208ac0058c9d019209441368169122a0a523adc5f30eab1714408461b8be617141f888110be60164002826d0192002c044842f032e324422c8cc08a2f145c1f883f51999145e66583fb19a91236725803307a60f443aa80890bca15ac11a81911e8212f2232ccd907e20fd4668875519c104c623084751f0611cc05a835f0a2a19a4333866b0cb21194098803307a6145c2e18cd9195e17c424645179f0604c472585c50a2e325c69e848c8263186c1f88ca90262334a30dccdd026232aa28bc251114112364088f6e88cb31ec6408c8507e20fd463c8c7d1c961ca42d48c770dc23dac641446188ea3e0c23980b506be1454333866b095608843af88db08c2328c46e8ca488c317c405a85cb0c362024403880d1c323924740848d0fce0d6c1288a93190201441ef846108ca145c01583c51e0e26a228bc05d0b3e226c6688ce100660f44044848902b6145a1adc9a3128e07ac0f68169085a159c1ad80270eb6110a46dc22119b23dd464e475f84421d7c1fa83fb19ba336464e8ccb04a200cc1e983d10bca15ac66d86e1197d1d7e110875f07e2226c6708ce5199a00cc1e983d10bca15ac3708ce30daa26c4455c251193d1d7e1108cdd19b2335464e85c50ebe0eac128829b853605a244dc05d0eaa33442e2875f8ebe005c01880331936334c128887387561f2e0f6829b922a0a6a3afc05d0112065c2908221076e0f4464d8cd304a20eac44c45158cd211cc23a8c0f1f0632d428a8ca700ba19641f883f5196632dc3aac033011214841e8465988ea2382255c05d09560a140658ddd1cf514560ff88e11f0632d453c8a7b07e20fd46598cb71c9600cc2d385a902f20f44007849d1cd215521afc473016a19a43338475190e0d7c65c8ca7197614541fc83ff080232d46598cb70c163e041f1851900120f4228aca7914f6167c51e880d0fce196465a860b1f020f8c0078069098a39a46478a81196e05b428a4659809228f4407873b0eaa01dc64c801f1c9632ca1afcc8708e602d433486670cd611d432c88ab11c617c4025806d016a226c46d8873085a0d7c11b8e4b04d6159c2218cd10f96038c3af801b0369238e23a84730cd6199c33480b50cb222ac6738ceb11bb0eac7bf48ab87f23dc232cc473016a19a4333866b08ea1964455860b1f020f8c00780090b2639a44718a91151e2a0466f83fd11ba333a540c5a90259) (ReplayFast.packedGroup 6 0xa2c1f6833907e20fd45a48b8917a22e7c13984a71fa209741d78267151a0e94129898482b30fb45a38bb3177e0fec1398b9b139a0f4c2838473139d051e1f68031085d049e2e285c7026201462538bea805300041158221045e0d2c1a08b8b169a2db40148bb700a2051c16a82d917c6049c304828b02b22f7a093c6cf0d9a119409386be828f2db45c583390682051c0b7c3af074a277a0a3cb4d176e0d2c1a0834705fa051c304828b17be2db40acc2730b65051e36786cd08ca1ad4093cba309ca0fbc5e44051845e08845a68029176e08ac5c58b0d0fea0b5c3bc879b16da3cb45c54029845e2db41108b4d00020fb4115802900a209cc1388bdf102e2b02028cb4d17162c3416b834706820bec1f6834b024e205c1458050824f2d345c58b0d05ae0d1c1a082fb0696051a014c22f04422d341158b8b00020fb41a58341068e3d845f182fd05b200a40938147851201465b68b8b06720d040284127805208bc1108b4d04562e2c00083ed1ec22f8c16c834706820bf45b6834b067214541458051875e0e944da4029845e2db41108b4d04e609c45ef8515158100061178001005201445db4029800208bc23080cd04562e2c1108b4d16da00a45868e810d9a015c2ff80051e4618fc39f8a2104da0b5409384c509be2f7a028c001045e1184066822b171608845a68b6d00522c3436786cd00a22b04138804f1442080403e85eb05aa05645f14051845e0884115800116da11840668b8b169a00a4586803106960d0438c40298da21b34029845905ae1cfc2f5820109562f7a000c4611d02033411582210da20d043668347078e000417d80290be63dbc0a380510d9e151c366854d15fe2aa402c816f162a063458384f500ae1afc39f860916210636307840f05a505be58485470a9a1a9416c8f3f09ee080c58382731f662c420a3cf6f0be6051c57f8aa902de2c5416c8f2304062c1c1398413102e2c420b7c6cd06062c1c02b80050c7e1cfc13684c509be2c420a3c5f30da21b34028c05308b23be4102873f17222e541368490805308841a383410456000417d8461078e3a041a586cf0a8e1b3457c802906b62d1c02a894907be2d5c26286bf0c120a2c0f68aad039a032a014c00104422be41158b3f068e0d0417d84610c3e20343f388210a8e1534014860f16ae01445a484f7099a0b6c492808713c5014620988e08053014402f86d10d9e11942e08b430bce2d540148b5705b619dc35584c5099a0fa42098b4880531b3c36686bf0606131401440518d9e1b342f585ef0d6e2d5a014cb49091e05bc28940018442187c4048e19000217ac2f9805106b50006110822b08c20f1c06686cf0d9a00040148f6f040a081c13682d5024e051c307815989e21afa0a3ce81019a1cfc10382d5040a09b436686b90da21b3426283df0ed9049e16a8461019a1cfc740822b028e2e545598b910a2a2e1c31f85fb098a2e240c68126828f1184066873f1d0208ac19c8547068214fc03e8ac917f214541d78bc3074a18fc26283c302b22bc46e88147010e255456881b31545051e740863f098a049a014c001044208ac23083c70c3e202470c8e8100621b441a5833906821b341a383dd168e0f7c26284090a2e0bf45ab83c3005217ec56984650cc62d245a1818d0c02054c5aa85e7028d102659f805b06960ce42a383410a7e0a2c0f68aad075e0e940658ad10f5e06fc438808908ea234a014c22107862b4c5a3822b167e118430f8809103638647408b570bf62d2421286cb08122d0c2e4860100522d541e284891d5d10267bc8e8709122d542e38677056e1a321eec22104562cfc30f880d0fce202470c803106820d1c30d82fd00a216d41ee8ad30b9a2d0c20484fb0912101426284e3169205ec28945cd892617345a443dd80b60f0c0c283e1011101461a38341044208ac30d82fd00621b44367853f0a9a11942e08b430bce07e45aa860115a60f0c0c280d509c63ef2000c6591cc619640008221045611841e3861f1012386406686d10d9a014402b83dd0ebe09cc3b6c491177d1d7e02b875b06720d0410182d5075e0e943af818102e62ecc57084e507850f761a586cf06821b34136828b0406182416a84650d7e2e6c27285c9078a2ecc24487ad1d0a2b845e081851c790146110822b0eb611841e3861f10161e2c018805104da3d42028c76d168e1d6c19c8341075e014455680cb074a052c1ee88d08edb1d6c19c8341075e0e943b647af810e23823afc9bf010e247a32cc221045611841e380cd006219643ad875f04da1ebc02b820305b22f0a3d7c75f0eb60d1c1a082fd00b60ce42a383af074a1ebc0ad817315a637fc717475f8eb60d1c1a082fd06720ebc1d2875f0edb1db43d7c8e1010e24ba3b6c05b02b606040b98b4915a60f0c71780890a8e0d0429f851b15a237b473a475f80ae2f0c16c89de8eb72e1c02b8b3e8e331454145805b081e032c04490490809196620788e08a2b103c40b441b8c16198a1e3c0cd06820d1c59e8b5d0be63ed457e85151012386420d82fd16fa0b6403e8f230406013c5b28ab1078e17362098fce878f1b345b485cd16c210241e389e70caa2dd22e6c0010062124c71d8e8515ae12245bc82c7030a3b0a20dc0cd16ba14544048e191f6a2bf474085cd16d2106c5b2861b881e3d8220dcb5d1f6a2bf436680051e46)) (q (ReplayFast.packedGroup 6 0xb0e2f486d10d960b0c0f88beb153e116c328420785861a6a100c0490e7e033c7b78465084609b42f98201100e203c39d8e2707e6182c304820715762f0c5448ef9011e29b4583420788ca033c2f98f6f00921cfc1008807101e1cec71383f30c12182c740820705aa026411680010d9a18fc333842909be105c7fc8aa30d4e282a26fcf6f17aa3bfc55e8ef9011e3eec58444298c7e13142f98829145a3ccc58a8af11592018479743f39d0217a45638a9b1ff2122c0478bd1177e3f4c41480611621080630f80cf813208b40008b6d14a62d3406784df085200fc23285eb0c1618245db8be30ffa2c34289877b0ffe2b041f982008a27012439d87c11c4e3ccc5488ff9179110a626f80cf013208b40008a53169a01245b686d106960d043668ba3003e10a41448ac10cc617ac4b44429813208b40008a531746007c26f80cf169a144c100877b0e762052100c0490da21b341008be30bfa0814103826d0cc6182c5db84290f861cf440a44298c7e3ccc5e4818f0851144e26f80cf013208b40008a53169a012458685131522389c39980cd04023c945f142018da21b3c36686091c0a198c16a82008a270264116800114a62e8c00f80cf169a01242a38341039a3aac065807700ca09b43998de9176d0806136820089bf033c04c822d0002294c5a6804916da2f7c39f877b0e76137c5d184fb803e205226fcb4d00922db45ef873f0ef61cec7138a910f8217e42f48ff909162f245db882909be2c32255c2c110a110a626280610d9a0b543538f2f127605c457443f380c2006400d8a911d7a2ba2067c099045a00045298b4d16da0d2c1a083ed019e2e8c0bc83fd17920c641458bdf04e62d341a083471c8a055c586830517c60b8c4dd43198da20d2c1a086cd0c16205c1448662819f0fb404c822d0002294c5b6834b067214fc2f48f790632033c5db83f71792063c2578fd101022ba454881c117b6099c12981710851033e2328099045a2d340008a5316da12ac305885117be0b04574801b02e2033a18cc4650bd202641168b4d0002294c5b686d1069615441a68547068214fc1a38b0d06322edc2558e510c1621441828be305162f7c160832705c609cc574815f12390c661f68f79007e08b40008a5316da0d2c36783390d9a0fdc5e48ff9130e12bc1338ae907e621440af8f590632033c5f18e0517bd13c67fc898704cd137e5a6804916da0d2c1a0828b17be1cfc233877b15821cec0308e271d822a42255c5e90956122c54844ab86960ce404d809f04cd118636786cd0d6a1adc26282d508c107b65db800100ee01cc1f6817907ee05dc7bc81ed17911186788863e8827139435a440f8da21b3c6ea4409830605dc57243f38032006c53543dd895a1a6215bcbb3173e2f44305846484570ffc763422187f20ffc5cd41ed895e2ba20b7c5c50c31049e5e483f9149d0266000823b0c460262056cbb107e6299204cc001047617743688b2080531b3c3668b2480030884115800107da00a404c80ad0f4e049c1a3834105f6151c366854d02c313d435c414797120fd45c3412787da0c0c0a384651ef23a1c2578127170e2d1c2078b06824f0c0c0a384af1d0e049c304835b068e0d0417d86cd0d72131428e8161167a2d7456b8ee315f905861ad881106720d1c16681ed02de2be45698b5502c20adc49041ed967e2e443ad873e82df015c3fa8afd0e7e2c420a3c34706820bec0b783f116062d0c5c182d716c22d0c1a586cf06821b34702828b028e2eaa0b7c35b07b904be2588698815b0264014800107da08ac110816f06b607b4056812f07bb2e1c5a38b0717363ed42e48810825f0fc41ee40ad8a8e153427e803106720d1c2f48f7907a63a1c24484af059a07f4056812f172a2d5c58a8af1143e2ffa097c339068e0b341ad834105f6102459f8aff170e2b645c982e3099e034c09789d301ca2542204c35b08122be45a38ad316aa0b6c26782b713a5102616c840916262b3458385c7056e19dc40f8f2288133ed43bc87ed0812133c207cbc1143e2b82204c2d90d963b8c4f689d30d561a1c57741ed8a8e153427e835b068e0d0417d818d03da2ecc5c38b47160e2f0c16b84cd13d505be04c800107da151c2a6816f07d313dc7cb43dd96062d0c5c18b611f6a0b5c7a9416f80be026400083ed045600c42a38341011207341a0805f06720ebc29f83ed1dd637440b7851f1f2d0f1e46a81d510f505be767888d11a6075443c409980020fb404c816f045f138c202416f80020fb404c8f6100b600a41158221045e05bc5a485f31f020f1a0b7c34706820bf419c83fb175e2d0c5c18b6105b205ba1e3cb4916d22e245ea8bd1173e0b6413985c91022080a117c34101321194305800107da00c42f483d3045608bc19c84a7075e05662398eb90ce5051e13989ba81330d2c1108341006208ac000802902b20f1c23285470a9a051c279860905160fb42f4805b0aa20ce42538fd104ce07f404482a3027600540658098878f0fb4217818c82b30fb40188159085e0d1c1a082fd06b60fb41a58339031a17a40f68b8716ca2d1c5e182d9094e3f441d78bbb04ce2a241d28253132907b61fa8b4917122f5412e80570eaa01f20acc147031a11940ac8b6507ea2da20c6c18d07e20fd45cf418d97660fec5cd415980620d2c1a085b50c120a2c0ac834b0682) (ReplayFast.packedGroup 6 0x172404f85f10bc6179c0fd81f914ae297c1af88091c321804517805507be13140508a331292026453140a19c321804517881b019e062406a8a63022619dc244868b077e18ec40140558be2015471d8a3309120624761403f8102087c19c8347082e00fa04fc0810446000400d8a53043e0ce41a383ed07e20fd45238a4f007f027c7bc401b87b2020410f822300020ce41a3803f00360fb41fb81791ef22f2404fc4ad095e0b34211401b8102088c01f821f1716012c1ec809f08ca18445f1801b0f861cf4050801915223fe45e481830fca1224802401b807e0204111809f08ca18445f18215042617ac5b6821f17161b7c79984c51792006c0be873908461e6c1578314813f0204111803f043e012c1ec8ba3003e027c050c0810446087c0f68b8a813f2db45c587330e6e3a043c5809f17c602845ef80e702623ccc5e4413186720d042d683af1d71039e5b68b8b06720d0436683b117ca0e9c3758a0281431b44366860d0cc609b414c83a70cd62f9204fc6d10d9e1b3430880990d6e131410586df0bee198c5ef403f87f2187c01f8081013e1194308821504260fe42f888071d021b7c262880f0e76053c00dc04b00ee006400d80e7023201ec0ad8155014203547fc840881cf039c551894914dd039e07389491ff22f52073cff9161102865358e5314dd00fe040809f08ca184401f83f9043e2e5430f88071d023ccc5c48ff9130e29fc7548b8e813f0fe42f8804b0102087c04f826b1705027e04f83f90be21b04073801f096e04c4511815902ee02820acc3f900963bca098c04b0d9e1b2c2f38131058e056411587351c321a6424482b682b312dc00f83f90be21b040bb8a1d01431e2440488071c323a0415b80a10dbe158423d849b085a161c3f541318d9e1b2c34d40e7813e2eb4073815b030605dc0b58b9f15ba2c0c2588e3c81cf0fe47fb40cf8d9e1b3430882f90d7d027e1fc85f10102087c04f8f77101e1cec03d817d1705027e1fc804b003e3a8c7b440998d9e1b3430886b48103000404c80cf01ce28ec0408b4307fe027c5a38f7d1012386407380cf000228ec0408b4307fe026404f8b47096e2d241f98b550c022b4c01d82b709120654160811301aa2be4025880f0e760594115409f87fe027c3a58b4881c71b3c3668200813f0ffc3688551069a151c29f809f16ae39442f38b551f8e266a04fc3ff0b92007c36786cb0bde1ecc249880915a6386416082b71d0a12243508b548103039c04c822d06960ce42f4846501022d1c305809f0806122c725826710a20c8c0ac408181ce02640678001147602045a483f908ca17ac1a585470682038c00c801b14ee2b4c22a840d16aa20644038e810dbe3ccc41484c516ae2be430482f5030e0a2c7b1815281c7039c04c80cf000228ec0408b4907f2012c232822d0d9e1b2c03b80e30e762d44407845310321e5c5aa8a7d0d3502062f484171fa2020453b8ea916a1039e00080cf0be604c404c8a3f04be201c06682df05aa3a0440483f314be171c0738a4f031e292c17083ed07f6291c040820685c3297c16a82c314c619dc5278e190da21b3c29f86cb0a9a0b8423285c1148e12e42f1848f14ae200c509863b077d0b8616a82c314c628fc1a583410c160a2c52d842904e60f844e442c38d9e1b345b5418f8d9a015c1fa85fb0c7e3cec53140e7819e0004098809907e6297c2e385f3147e097c40380cd1ede28ac16f88211d02202440d8e190d960b0c5318ef90cee28cc170845b1496015c401873f01ce13141ef86a907da0fc42188a470b1a020421183ab17720c8c50040e7949601840c783f314be19dc2e382d5067214fc3668f2f145e37442558a4709be18fc353893b12c60394073868c89bf0fb472584730a5912ae1f8860088b701842718fb3085328fc1a583410d9a0a2c52d827313a21a9c4e642df84063c8c13682731496106c52d42c385860b5417a8ee514650b0e36786cd05be38145258fab14b5097e09880010132033c2f986190b8e0fcc52f42018c1e138435a413181320fcc0678201019a201c09883f908b6026406782010ef61cec066880702620fe41f980491c4e28f42148819153e0b0c12f8bea8853033c04c8ed10b8e2f4c1618422856f17241ff8f30840f17a41a583390a7e15347bc8fd1097a099c25541318402033440380cf0be602641f98131056e1862098c09907e608040668807019e17cc0988618840301240678099045a08041f6840107fe0fe410384df03ee07c419184f116c22e6c39f842889e3392c4c38ff909e2056418c8bbb1512094c45044f196ca0c640ac44df89be108c5b044df8e7e108c5cd842986322eaa211c851007e0d2c19c84f0856f17142e38beb013e2f02103cb690e7e0ada100c0990d9e1b2c10380cf0402116c407873b09f6012404c80cf040210a4407873b1c4e201c39f8f6f084609b45d58ab7150a023c26f8ef91606018420d8fd31735106e36886cd0835137e5d586d10d9a12445d7445b826220ca214c5f300922d842e483f316f218742e48809101e386439d8f310c0208ac2448ad702b600ec160811301aa059457e43f38d9e1b2c1034201819e026436885510d9e0d342a3853f0d9617a410083f308b639445be8a350851116e1f986cf0d962d947b48429840e2de21f9c80f0e76012403b807b003229ec7fc817f16d1))))) (q (q (q (ReplayFast.packedGroup 6 0x299436886cf0a8e1534002806b00ce2f1458b807d180a13f416d84cf13c6085405683f90b82176c5f2407d8d9e1b345b3400580fa301400282c31789001603e8c0516b22e5c36886cd0bfe05dc3bd800508b209b458b8061159609ec2488bfa82ef2d642ff807d180a2e5c0008b39013e299400e86cf0d9a1cec3db882d17ae05dc6018fdf0ece03340028459162e01842728acb0d7e09ec3048bfa82ef1b2c3668b0b1e2a00a42448bb1056e2f9203ec001013e01f4030806915962f142338bfb0cd208e203ecb9700022ce404f8a65003a2d64021807d0ef61cec58b816b00e5027e5cb834b0a8e0d041a3854d16fe027c02c805d00be016c565828916b22f1458b82fb04e20b5c1018c0509fa133c4dc409f972e027c0bb83b1069208a436783410d9a0d1c17e82fb0c06104a097c0010d9e0ce43658347025d0ec60008b390d9e1b2c15782b517e2300a1a4c177013e000419c86cf0d960d1c1a4812f8bb204bc5f84349805230145cb800106720d1c165822916b20b644ea430380022ce436582af056a0acc60184ef15e905de5f2809f06920c0c5e285f102ed0d265f28c050bde027c0bbcb9700022ce42e5906900022ce473e8eeb15e9027e04f8b591e0a2f5c5e288e10da21b3c1fa83ef17ca2ec4303812b8bb6170204fcbd7172e027c58b812b178a1fd41a487751c920f0a095c341068e07fc17d82c303fe00042a3854d09ee395c11a409f83fe00045cb8b7f013e1de43f6812b1ec230142fe82d9046a1b443678e570c0a13143558677180617642e0412b972e2dfc5eb809f0ef21e6c3ba8e4903fe0ce41a083b106962f14095817717f60a2c13983c3074a26fa1e1c00116720fd41f78be51762237c2538aa51d8a2fd2101c0010d9e1b345928848825707fc5eb8b9700022ce42a38341068e153460282fd09e60b641e18af5056604aa0bbc60908c20fd43348be4813f1b44366809f178a015c002873f00fa09b45fd84911809027e7b08c050bfa0b640bb8203013e2fea245c02f00b60614044445d8c121182134cbb117ea000459c834b0aa20ce429f8aa504d2117412a8a5888c711f428c84b8852f093c14b41af9256118a026c1af009911960068ee688c727cc4fc85051259117e22f893f03c2242a22fc1d703b6240222dc0fd1fe90cb61cc813906363f5a03dc5890d8a11ec2ac85a50fee20f43ed86ef0dda1344196807a887f165437b441b8b3a106a218ccf91a8a35aa214c3911c11108e1b3902888371c34736440d8e024032204ca25069d100e6e58fc887e72fd41288b7e86bf0d2c1af43ed863e3b821f0c33b1c0104be09782c887bf0d947df43c586ce36746f843bf86ce380a1afc00104c50c660908cf2862b0e543868e2086271c5c326883483830ddc0e043118742412217cc325076d0bce73285a485c315242d7417b82f6356a16fc59309e90b1e1c990068533357c69b8255196909ae1c88e8884bf165c115c5710b5d05a6128816884470e7482442218a72374210ec3671e95084e1278ce0840f35f41fb840107fa35fa100c5990aa907ee1f783f5189107e61fd8c5283eb0e740e641ed87421c440c7c365076905ee6b384cf1a4105e6315862f051d05de16c8273040505662e9802b103a3d5a0a7c3691a9904ae0bd831081cf12ec7d384bc819f1d642d240a180560f12045c56f0115027e136841a81333c1418c40819d0a384473c407b88be1e8203bc6cf0d9a184417986b6807f088452583f1148d00960f4877f10bd006e438885f11a6077c43c4001810200941f68f05004a006c04082230002292c5db840107fe2ecc01f8b9a804b006c040821f0446009403b8b8701322eda03bc08100aa07e40fd85e70c2601ec04f8025043e088c05080cf0102088c10f802500aa179c04f807b0c2607ec0fc80a1003e2f84586804700ee1cd470c899b0e962f22067c09915fe011c7f640998132187a050c53f0a9a38fc25c80cf003e2e2c5f08bc90142204c74240cf803e033c5c98b891f8e3a12067cff70143056c761840880f7027c012801b0102087c1118b9b17062e8c309861f101e1cec03d874503062c0c71f8b9e813f009400d8081043e088c2f48055170e2edc01f8bb30c3e060c2314099901e1cec09540558da21b3c62e40258036020410f822300021b443678a531496184c03584650b82170c2f185e703ea07ec52b8ffb1486297c30f880d0f36202470c8a4700d6184c29f854d149e12e42478e85077e009421d8a270132296c2f68054813328fc5218339068219ac1d88a65074e27d202aca3f0ca618a4401867714c6015410e8f7305aa0c4c519405586960d0475f828e8037020410f80010da21b3c19c854706821b342a683d90036290c51f8055149e026452385e908ca3a7c107861114b6298c27984c9075e0e9405040998002006c040822314a617c402a8a4f043e124c517803b07b20eec215809f0c3e201c74088291466019c04c866f14ae293c52985f1147e187c4038e81105228cc2498a2f01aa17243358a5b08ce10fc5158ebb144d02665218a3f06720d041d88a65074e27ba02ac09f0102088c000801b14a617c401f8a470b923c2c02a80010102087c00d8098814327f432a89c0813328fc52186d10d9e0ce41a086cd0b82083c1d783a51d3e296c4e186551405015604082230002006c529803f148e) (q (ReplayFast.packedGroup 6 0x151c2a684f317a606344d6867704ba1a9c246866b17a102b648c80050a8e14fc2a685ad1d7214b44d784fd03c2016c4a78b2d1c29028e0008339068e2c6c5a383f507e22d245a185ad032e14bc02784a7014612bc5a882d116aa2b4c12882b9132102860028077044a3c140568a6311c200fe52585ef000228dc2e5803f07ea293c051866b0cde297c52d80a114ad02b60028f05044a01dc00088e1007e10041fc8bb3164e2f0c05185cb0bde19ac3378bc1177e2eec050c67702de18a46ec4043805600140218b3d0142089451f40a191c20fe47828b64808700040ff82370176010c05088e0808702ec2f980ad032e19ac337861916ea2dc440488071c9203347628a7b165a010c02c820504f62ac2050c5f316d20fd41fd8b6516c2017c01984a716e205bc4048e491d8a29ec22a8b2d0322028205dc001163d02b600085cb163d028e36786cb0bca0f7204fc275013e2ab2050c53f0a9a188204fc5510a8e14fc2a6827120e502060008a3704a2295a033cf05046d011e0008067008e2cca033c251049e2a5a027c00106960ce413082bf06bd012e1a58341102e0a2c3098dfc808f094c539402b8ce200160028be50da21b3c598400580562f142a3854d008e2f5c1fa8067000a01dc5ac802b178a012c5fd804717ae0fd40008b390b96013a025c02b178a011c5eb86cf0a8e1b342a6804b16b23a740158bc5008e2f5c1fa85470a9a019e60284f3140d012e1fa80011672172c02b804b180a1ecc78485fa80970fd422e404780562f142f880011672172c30b80050d9e1b34023807716b2012c532806707e22ec425386731c0a0b544088f2280cf0014023807716b2000459c85cb00562f14230860917f6013e20f8b7e809700ac7b38bc4808f00ac5e2804714ca0fe40008b390b963b441fc804b00022ce400e8ea2808f30140028047044a00ac5e28b5900ae016c002819700022ce42e58b7f009e1f7c5fd8067165a199c134406780b6065c0008b390b963a1c6018a350ee6202406a8e4900ce2bd2027c02b178a0fc45d88033085d011e602802b178a000459c834b0672151c1a083470a9a2c5c27e84cf008e2d6418287fd05c60fc45d884a716fe098c5fa8251132d011e112800480571b44367802b008e2f94302812a808f00ac0008b390b96013c57a80671c9220240238c050bde000459c85cb0c31013e0008b390056013c5eb8983095e16d42f08e6b17ea10ec0408aa50046095476282d30ed62b2c3a180a2810300ac0278bd7095e09e203ec5e500a9019e0008b39004e1b3c36581ef036e0abc1778c02805723845d8804f17ae00140008b3900562f941ff8a6500be065c7c18bfb165a2a947ae861316b22dfc13982968057000459c8bb10056013c5eb8411162e019c5328f5f0cda2b2c5fa8b7f02d21dbc39d827680cf08c4002404f808e30142a38341068e153427f804f1762019c58b84f7099a21745ac830505c6278c1fd83fd17ca096c5324067809e011c60280671fc62f92033c00116722ec42ea802b000a1b3c36585ef07f602042498e7918062bd440482c501aa061c70c8419014200d424487a904d1013e02786050c162f94033840114ca129c3394067808e013c309860500ce2d6404f807d14c9019e6028b5909fe151c1a083470a9a2c5c27b8305099a0b8c4f5404f89fe011c60280011672151c2a6806717ca172c02787b3100e03340568b1709ee3be442e8b58815b011c602806717ca000459c85cb009e1ecc4048e4900fa299400e8e5d013e2d6402a85e107e5027e0008b39180a2f942e587b3003a203c39d80491fb501f6034800500f300cc0c58088809f011c602806717ca17bc002840114ca017c7c084a705a62fec5fa8acb02de08944038b59019a09ec027820480cf1b44367812a808f23840238be501c62f5c3078f8b0da21b3c02f85c114ca176c1fe8bb0808f183c0238f5d14c9011e7b08b17000a038c5eb800116720074023816d080201e439980cd00ee0b0c5ac82d51be90016002809f0053000411e4005972e000459c809f14ca0ce41a3806717ae060c0028c050052300c16582b50cee27646e7815907ee2d645d88bc50bb60152014c005180a027c5328b9700ce2f5c0c180011672007436886cf0bb217042078607178a02ec5ac4005800a00a2033c00500ce00a46024067972e0ec4002809f00021b443678339068e04bc16589d913aa0b6416d8b59162e181c1bf85c1178a176c0564005813e29940028be500ce01f45e2805500022ce45cb801d05aa05341268c030bca25645d8414d80ce01f45e28613013e29945cb816b03062c5c1bf8bd6800b019c03e8bc500aa184c0028b9700022ce404f8a65003a0d041a385d90bb6300c5d88fdf0ede1edc4cd8bd709660dfc17f407d80ce027c5cb800116721b441a586cf06720d1c03e8be50c0e17042ec85db0bae3bf460180ad17ea2dfc13182b504a2263203ec0011672027c5328b9702fa109a033c2d5172e000459c809f14ca00741a086cd068e2d6417e82fb1ec22f1479187750ef6392439d8fdf105a300c5eb830309ca07bc7ce85cb17c900165cb80011672027c532801d06821b341a3800505aa019c03e8b5905f605340348bc51e461dd43bd8e490e763f7c4168c0317ae3e741818bdd17c901f6108800480cf0d041a382fd00ce0bfa002cb97013e) (ReplayFast.packedGroup 6 0x24c2258e6884b70d4c0a684b1131109561bb86e8849b0f4c1ea8451089212742aa4239801a00240aa42158b3208520fdc3f703f508961858df6842b050435840cd8e120332027c519009d03161cf80c4840b15ac23142038bb23b320ffc5911b4100a6227802883e72d1454e41eb9fb21fba0e0c5890f4906de76d836c832f0dbc55a41258b3a04920c9ca5d13e106362cc807d0df1061e1c786c683072b4481f412b8256340c1388d4e83030e7c1a7417786120a7c15d416f890e1df20b6c51f161d05ae380872082d3150417041678b2a40ea0b0c5791e3905662c286f0829b1c2c44141478afa0702098c82f107a1e7c13786f0825f195405e86f28257194c218827504e633da093c12702ea05fc0c08c20824f049c61d81731845049e0be81711a1103be0be81651a49038e08c884281a71a9c06940d5834e163c2168e8e81a70a7c17240cd8c82033437d85390a8a386c19a8636819b0cc419e8e1b0a7a18da063c6af00e5031632f86fc81770a3c0778288816307ec62240ad95420a3a051c6650a9d028600780090161027e150831b059902661ce8ed28113091c21940858bb2387a03cc3690ae2101c03c8dd0810337945a2878c80fb1abc35685c080f33cd402d890280ef165438983950df101ce2cc86f680bb15c4812405b811e00d46f340559bca0cc40df40518ade165c1bb8dd1080e416476981cd011e379a022c06507c90066022801900e5013e2c987f0805318b40498438803b0f9c2dd8438800b001400e81310051012e23d80478ac61f6201fc03307a100ae417883d15ed00a6470804b00520174002801d0052012c02386850002171c0158b2b007e3c145d985f120d22ecc30b812700022cac0f580bb16d100ae02386850002171c20083f51e0a2c9c0158a4b094e2eec3358bbf0bda05bc4048e4903d609445b24047808e2e240a38b9307f601542f28b82808f016c027804707ea0fec03c807700a201f402a829b031901f62f285df174d01460288bac80f30fec1fa807900aa01f42f2809917ed01f604c8baa80f31b44367818d17822efc2f28e9e80ef011c1fa80010bda3c140c68bc1164e3f94570816f1c9a39f2023cbd3008e0176782818c808f000459585cb0da21b3c2f28fe50b822b942f5804680b710041fc83ff17a62ecc03e8b9e809f293c52f83f507f6292c03e8a468097007400080290c2e08d2023d0691cf9010e2a386cd0a9a0b0c0b0402b807e0fd4015403f97120ad45e9402b97820ad45c3402980560074002803f005200041a3833905922db45c58341075e0e9445a40298052000411a8b2f17162db419c8341075e010c0c988e11792011c128866f17b5011e5b683a51132013c0238ba2808700bc02e8088807f00045978b8b005208d402e82b315d200fc5d188e106720d041d7804303262f24023c3ef1e0a2eda021c001165e0acc574802f055e2cb45b683a500022cbc1a583390a7e2a4413081bf049e1a8c4898167161900fe0008b2f056a0acc5f08fe515d10076002802b007e010c5db801d14a6151c366854d16da011c025815b0316065c0c88b0d09ea2ba40698225169a0c8441f86b917c5012e02c8001165e2cb404482251522002c0198b4d049e2e8c2ff80570529011e5608bb7003a294c2a383410a9a011c0c581971d222c340428bc8808f2db4560801d14a60004597834b06720d041128b4d051209c4023805b165a2a4413083c0808f2b042a38341161a07440f94043807e00ac002801d14a6010c04c8bdf06960d045b68f050516027c45840438a8e1534169860f1f2e011c27b81970085011e0c580438096020200ecb6d00022cbc00e804300ee2f8c7828bb7008e2f242d6866f1d722f6c1d182510b9e1f2a023c001165e0074063404380da011a01fc02b0002028401f806d046d00fe01f802b0142010c023c001046d010e00280a10086151c2a687a7008e062c0cb83e8808f0d2c1a080990516017c000834b0672151c1a0853f165a09840df80811bca01e438d866f008e1d3a03cc34b0672000413080790cde011a040c05f1cf501e622f8917129900fe002804311c204bc0508001007e02b41fa866b00f2298c5ab8b3717aa2fe40cb812b00ae0a1a03cc00511c2010c050812f015a0fd433583f100561b3c36680a30d6e1ae42da808109ca049c0c6805b00f102061a583410516151c2a681cd09ea16b43378eb9074602040cb852f01aa03343c380471fa203142338ab6819b0ce429f80cd1685035619c853f175603362578dd10049028e00288e10086028409780ad0cd600ac05185ad063a3ae2040ca3b14b602043c340a386960d0414583f5024e2d2405d8bd104e6028a056c66b019a2d1c1a5834101a9028e2a3834105ea0c7419081cd130a24440ec8964807f001402188e1025e02841a58341007e028c05680cd0cd603561458bbf04e6262a066c001164e09443378bba815b1a9402180050a8e15341fa80ad017616b40cb80e281770004595825101a902b61fa800500860284051812f06b600040568b2b019a172c34280ba815b00140978197015904be19c866f06bd04ae2a3854d04a203542d680e38cde14b402384fd00b62cb206ac25d031903362a883390a8e14fc2a6818d17a617947f28fd11ba22b9421086c8815b1a942a3854d015a13cc1ed89ac81771b344d983f50d4a))) (q (q (ReplayFast.packedGroup 6 0xe2e1c586c51d2d0af67e182bc8b8b1c4473945c391fa403445243e9857a1d021c3c38b07d10a1e1438ef084df0e8413740738e1201ca069c38701a50c8e191869c80f7140403d40d38246034a056c39d015907ae0d481ea8b831c2406683710b661a5429d86e30c8e414403e86828b670dc434a86e48b1b0bcc57b458383b625ca0fec1fd03ca233446b88d91df622620fec86310ca213c77d8858828f07f401d8037028d0136120804c815f021c31380ae8adf15244474535870e14d22a7c655114d152605e88b08a6b0e2c4534461855a1182218c9390e0224ea095c12b0861085e3808216855314d427c421783c22582057c3290475013610b80af009a0d3a057c2a9043202ba100c6cd040115062dc8e068a6b120c35b452f806600bc25d43019e0a1e9c18040138026003471281d08a5b3f8c279451b8726166c0d581cd155e025c26d451791aa1c1c47c4073819a01f42e0865b00e514562cc9034836f0f3c2f281b680d311f427980691e01144e2bc8ede8a1b160c216846a8a0b3de413242db8276166c16d8edc87930f2421540e981d221dc42d80e5117506063668241030113ee2c18eee89ef0dcc6e844f18c6213be04b8438856b13bc15a89de89df0ad4493830f13a9137e4eb8a010d1227d226ec66514cd134632a88b0897b233c46b89a7116912ae2558a30896f14ec79544b391f212c645e89a711dd12b647788f90d1222f2255cfa715bd0f5e2da860307ae10aa253c8ef0a1a2182249c381071626f2054c0a50152415209ac13f026910ce0528432891f10e42df85bb0d6d090e19e8b45048505162cd839d1bca07340a28aa088a7223c086c1d710f5017e24781d710f60434233805f08a60dcc814449183ba2352247c10d111d04d609a801480bf017c2298313043a123647d870111f112164c0870112fd017e086805f08cf223c07dc1db10c1017e229837311fe03ec02f88b108a6119c7aa88fb021a223c6eb82a311d1119e22988ff11de22c4229821d11f622f41f0c8f90056269a151c389017a0fa202fcdef052203f419282a3107614ec29c80a5002a04fc0cc805f09fa0f8429a446184860d3a229c10d08232354098c1dd111d04362cd845306e604341ce82411bca07340609055015239dc0dc410d88a604c42cd8393039a051416387bd021a118420844638d1224d2086c393168a0dcc0648ad1001604347ad44618b360e4c0e68145168a06ac5a0824315a238547ad853f057904c6098845b91aa0cee0f28860858b019400a4131862223ec22983110b3e1dc4824837b067a0cec162814b0b36116c19384610e3a231c34e85850d8a235445888ef117a23e41a8829f06ae1a244d38c010261116e3b8845b08c21c74463869d11aa23bc45e88f9061235ea230cdd706e606ac326857d1c1a09544158263014a179c21c8dc288b70dcc22d445f8f4e3c02229c45308bb235422cc1e310f5114e3de845190f6113e0f08860889700440048112888706247cc4051873a0142219c0a9002910be1cb9016884f160c1384421873a09041b982f704420d24550879d169e3792110c13301e2088220fc3cd097d10661988ad085ef0dcc17b44138e2240d2208c3930e8103ee07d80a91eb5101e3678e5883e307c46ed43f386e60fca135cfff1cd63ada106caa1176903e61b4857701f21d4c6e8810d1542083413541439c2e1fcc07c80a702860d221ffc3a10d9606ac1b5841b0e1a20141418f3d0b610fe61ce8f2901310fce2b884071ba200d4159c3990566023c76943eb8f321112057c643015d0fa632a8dc8862715f418943dd8e2238ca1e1c71b029d0ebe30783ae866f166423e85750d961b8470d869306620cdc0c6905b0df50f062f283ce876315d473886e0875f0fac731806509b9033632b80cc873f299c23e859d09ba0e7c27b437f8726166c1bf82c686971cc405380ab0f3a0d2a0e8c59b20aa0742055c0a701560052162c1bd066241220a4c5770292415471582c4856f137415b8065012e2a84064402d811e066c576802d0029031e32d80c6873f13f428d881686ff016c0e6436d8b061b6a1afc3950e22388a1adc485028a03dc7cf434b95da07221a4c39d154207221a3ce2b1e890c2e1b4839301010c1676585a486071cac3fd85a485ff3c64706835300b63eba14dc29b0e521b8217ec6551aed058e1718162824b3ebc40b812485f738a400a83cd09750bd6002855485df0f8c1f285b500120f4a172c3d304090176387805c85a31c3c1f18dcd05a10b86825813b1e0611f416dc4f50c1e0b4a16ac56f05a90b661e883cf0012395216ac7150b5d0b4632d843e829b1c3c2b881a90b2a1b340a6900f1c1a413c2ef86410cce00a433f843e859b16dc21c42cb80160f4a134c26907a10b262b883730eba016c6e842c58792414a161c71b1be10afe3f4844285771c4c2d742b78b363cda136c9ff056e1c1c13642b793fe28043808a02815f090419982a704c602bc6fd42b5856a0c2c18689d6856b2484184892e8567165c0a181cc8537114c76d429786ee1e8a086c015021a044c0528e92852b0dcc0df4289853e1e3a143c02d00b23ac437a8b2c84fb0ae458c81ee80a7014c79242798cfa1b9213bc38b04f909d6250852a84e70dc434f42718aba3a2c4d3426f8b2e059c538426d8e0a23f2110c221039909a600483e484bb) (ReplayFast.packedGroup 6 0xee40638980837311a41d788b10122078c22d8943061a25e402f836f01fa06e404d830b12d9116e4bf845b1d5911a6048897288b70a4418641ff834e2bdc4208845108e1e143b281fe877325cc383897e875f024455c8fd91d9d0be637f82f887370dc41dc4091812222c21c3c5bd1a39024604888bc83db2dec75041bf875e3ecc5334091837e02440f683a11c0107b61c388d4812302440f681be812306fc2ce83a1035621c47d78f19168a02441b787d71c4a0e6c1868154837f06fc1c387d311a90fa6352832d0a210dfe3538952837f0e1c22788d5037e218218bc37f061906fe1b283930356167c00d88fb10f629746eb87d70af63e8c0df837f126e14a45a288f50a8e0c5c35c865507d211646e243e99f860fa218bc393062e2d2c82344598d4e231a1bfc57b1f460dfc0df4451885a1c7c26384688863199c05b438791620e1c45e4117822e11621c3c38706760a4422c43a3803621821c3c3a30a2e1164218833b1fb220ec6f782f7014a14e43ce8b81039602e4474838711f510c61d1851706763f6441d809b08611106149889e886323e4450830b11d1106e35387210f561af21ffc1e510a50ac62b486c306b202741ff900d105e20e43cf872f056110261c48f9485f715cc17d43ff8c7a02745d2900c875b0ccc06f4381987a05c4685432f86f20d3a13fc03d07a507fe1c686c5047e195405e832f03fe09fa153c71705f103e62c480f880fb0d6411f807c854b147423e8471029103d615380f50901033638480cd0b6202dc30483b0824711ec09141c187fe3eba0c6c64f0a25051e1bb857d2022051a0a4c2db209502ee1a182a5017501f632a81c080e70334384814900e6063403e868f0951031e38480c70b810d16323869e867f0e041d64101853e0c2474640f381e6040400a41498a3a11f40a4408b806a0dd40458f17104a3b8218ac46d0f9e110213ac16704e90c2e31e830b201909de11f82930b2209da185ca61106d0b762c3903c84ef195405e827683ff0b740ff42e78e3637ca141c31d1dc109f619a8245152909b613683e284eb1c3c05b85b1074206ac2ca86cd0ae2097c23a8ad11e323ebc0dd84e509e209d2136c04504d902c66288207016109b63058f05051906060d483730301085e7f387e0830f174c13e41238e42048c2f640ed8f22034a00dc8e903ca03b40c3821700361bfc2d886a5016e194c2ce81ab0d9a0c340f085a10b463ebc78c80b909e204644fd84fb0fa21cac35e84d308f215544ab857713e9085e1ee85cc830f03b42e4835f0b0505461ed89da81f3048c3538b1c81db006c37f80ed01f2054471a867482a30c3400d80ed0dfe03e4441859f03b6168c1a985dd1cb6388c1c781530d720d144be40f9803603b42e481e10c66255a076c6ff0b3e09b40768e33042e1452076c1db0909006e0f2801a812316741d08abf1f5d006e048859f02a203b40c380f905fe006a07cc0ed061a05440c388f50a12160407c418781220f741418509061a02440c381e108610a0e18680910b3a0784141895d06162842141c091061a061c0f083dd08a2257a076c28305ce03b4706809b061a076c4b885090b020244384900f0c72156c2f185a485cf0c340ed8151050625c4284858108b50a0e1868091094e14241af831503b607842eb8944830f16741d08b451e323ebc0d586cd06d6106c4d282830811054646a821d0123079404840f9933e1b6c500409191aa23ec2e680f903b60c4c706857d06d22a540488f17179e0a5c1a986cb061a23d40d4859f0e2e220c72d815107263e845af834f05ce29a20a8c7170a1205440c3833f1a5d03e607c830d11ea14242c2855b0bd216922f6c6a71d2903e62ec8585061a23d4284855b0b4a1fdc41e872101f212ce3b488c681f31fe441885ed01f212ca2f6c7f7107a17ae57b88b08bd31fe441888f9201a22822eac2f30e4114560f089628a23256c4ef434593020d144b786a71a59129e0ed897c80f71a9c03d445186da252a218c94f06da258219bc83d13862bdc501430d805623a20a4c57520ba0cda015c1490dfe00ac28a830d1276052418684310e0a24ba218c30d029200ac5f386ff0a2a10c2186c1490dfe00ac28a867502921bfc015851508ce38cc0f08be70ba9052643081490056079422888d4829307940a441fd861a231a0a4c46700560514005839d0b36073402f85cd20b2129c0fe851110ae052446544a78616129c45085e906da23f22f4c5850db623e2026c4f1009a10e22f3c65d1731178e3fc87c50889178678f88d68437086c146404d848e0a2a000c001009917764c0870512e5116e4ba86db12cd11462cc84128057116c015835f08a117660ed888e8baf08741b6893e805723a401588b08bab21fc380887c8057116c01585cf8c66119a2e6c1e110f500ae22d805f0b9e00ac16380b90b9a10c41c98e230bad173622d802b058e02e42e781e10726388c2e6821712c500ae015893b0056243c0158431054500ae0ed898103b6121402f802a8b9f218422d85cf0dfe017c2ea859b06162dbc25385d911fa0db445245d981720e1a2eac1db00be26040ed86ff005725fc0ed896d005640322e7c6ff00be116c2e785d5058e02e42ebc387123624f4484900d0c7a02741f545d59dd2243a2e7c6ff03c2172416380b90b9b0e1c4b145c983b63bda2e3c23f19d9)) (q (ReplayFast.packedGroup 6 0x11741c988fb0d8e23a404e88f9081a18f41f540ad8a4611da023c02508ba23ec1c98573098a02b439088c70272200407a854315ee011c45840ad9e4e160442387c90b4a11c40fd40478692011c51c8103079a18447a484c08057232401588b28147160422840898a0e079a025c3510159009601280a3062223d42c082ff01f6283c02580dd141a022441c87c91d6a169206ec2ff1425022680689aa8097009405180fb159e0c4404488f51e3204647d780b905fe0f74280858101221564025810d01ba23ac461889d06ad0436459889506da22b2044c0a31e32046418888f50a0216042ac8089031903ee78c81330742167418886cd035615ec0638aab0aaa407c067c5b10cd6299a051c8ef11f6028c04880df004a033c14b904b11ea413405188fb0a0216142ac85a50fee20f4390858d137503c629a87210a9e0562051c0cf044623d4051850101e203ce21388f881e3008444b88b906da22fa051c025044623d423d8501019e23ec2c28559060a028a067c0cf004a031c04880eb91f6037e1f088b0819f009439888fb00420d4c706814706ee03c405380ab0f3a033c47a859b2096052c031805900ca08dc1198b730c4620940ff40cf818e14042c285590b1a22c2063c731018e04cc106879c818f0e741a481cd01e208842a183ac8177111447640a3873a0d4c2be90591c1a0ddc07080f1152a126c12286851106028c12a407b804222f2023c31f0805009603d8025159e011c44f80c7012202ec0d281e311ce231445788cf047e0e0c0e082b111e1031e02380250176078c6b488ce817721dc023c0251e3204647d780b9062201ec42680bb012221ec0f180eb11ea1604280847b008e012c0e080dd11d502ee0128f1902323ebc05c831100f6213443d81e311ea35a4025c58101ba2332012c8ef10f601ec42680cf01760084012804b018d009603d884d10f60094067c0bb03c6008414e8899116a23342c280cf18e10376280842d0b4a1fdc3e687db08da2bec35e40ad86120cfa03dc8ef10f602b418888f50b023c640998119159e3ebc2ce81e3034a0084280847b00f60374209871101222dec2d880eb022a1a940238af309a6228c46488b30fba0a7c1c18e3881bb22d446b80eb008d02b643d80ad11de02ee0f181a50042140447a814b0f7a088c460829d113222d4454838b10822bda056c8ef10f6008405680bb018f1ef447a847b117a03ac02388f88177078c0d28021053a12f444c88b506aa235c362882f01d6011c23d88f50296088c46084930b8e22a2056c1e31b622352012c7bd004a23d2044c6a506061af203dc3a11e32167436681ab0af22fa40b08aab01b9012e1b58fc88083140402540318a0209c2015c38b16510086010855f0ab2156c018802b0036241452e8932805700c401582af021900c601085571bde3c9a010c0fb00420e8c015c87114ba0abc0638ab90b3e07ac0cb81b9143215fc2ce80110186411c47a8349023200ac0d7803111b2230409188ce806324c4491807b125100ae0f2885b00562192010c0311bde14e47ec883b14ba0a44157802101220e746f28ebf064e2a64582828f0c4a3bb2018c0fb055e3b3c048839d209200c432f8f39159e299c5828681041e391a018c2af01f63b3c048839d2092010440082a1209a0cb418d813d0272150c060855301e6086414082850061010607d859f00821c7414e82af1d9e02441ce904911ea1ae410380890a0e243423880b50bea33c2044c0fb055e3b3c048839d209223d407d829d0b02175446081e310dd010607d82af1d9e02441ce904916020c9c35c8089016a0104573869717961d345828647154202ea020c2af01220e74824808906e2167c0ce8137026601046f285e7015a14e470d81790b65010619380c1154203cc0fb8083051e3a9c02040ad855e02441ce8de50bce14e4123403181be06647a480ad00620b3a14ec87f03c62362103c3e903c60dfa0cec327073a41240e480c1018603cc14e819c81f70abc07d810d904e031a07dc7d300410096463807b11f5008644781dd11aa2e1424880fb021a070c23382af0b3e081c01088b11fb20c941b28025204e04bc463402583ae00944764207864a081c1db41298252106a07dc0fb03ba076c1518291125d0a8e76480fb854e03ea14ec527010e0662147c1f71c1d096601c8fa6840f2ef438e41fb8a0e23820fcc6610d7506362ce80c481130dc41cd8b73031a192c3488a4108e219c4044826d0c2a144a0c6c5b50b6e06320cbc57b12d6065a058cc510162081c0fd81f8848f19bc3358edf048e0a3a10dc65d043507fe15484f483a31d2410441b9873a0d6c50c8aa1176a0742063c09108cd00ae20d8854804323d406388b100420a7421d802b104606e42468365087600ac192882303ae017c0dc82a3004b0e240d3887f114a03f441d823f013600920dcc1d7087600ac148887a804b23f42e186c306c218f40dc4021818e22c414e802111d20be40eb8db11fb2208c1b2805f10fe21a443e836103fe3f244374021853a0c340638365116202442cf805f1b62076c0128e170042213c431857b06c2374412c88650e0207fc3b48854853b0244447425986ca1b341ca87110b3239b415e83b283cf16142c641b9905e20dc3cf8781053a079c12c40c7818e02440dc81dd12f906e64fd80c78922024423481b90e0a) (ReplayFast.packedGroup 6 0x6a406180310e2a0dd48048e0d1106403c04d80290bbe18e434f867b0afe23ec47488ef11421b1423d82570f06223c0d3853680372354727902b0035004e00988f680631c5422b402188f6158406a401b942e004e009833b0035004e00d81e310f6045c009803108420082018c01b03c621ec04081170bd6045c009805f1c5a3ad46eb8f1311ea160417940218262006e00d844f022e004c010842311a9008608b801300620efc01040318036045c009805f11ea157c0d8807b053a22a4018847101122432018c117003601ec0d8829d0026017c47a85810abe028c4664021815a006e43d803101e6045c04f88d510c2006c6eb8021117a218400d857b1f4603840ed81170bb2024447a80410102089406d88c6813f00c407988d510c2119c04888f50a120204458855d022e079a018c87b022e004c716803101e6017c47a85810aba3f2c2d287f7107a045c009805f11ea01ec057816b11f500c60798957022e004c716809f0842233c02f88f500f6236444381a7025200c4460409f822e004c716805f11ea16042ae807b11b2233c45485010b1900c608b801300be23d471688cf08f614046eb88cd06e616042ae86c30062169445a87f70ff203f441d87a11062027c04d8685092e10f436b40f381e62584079810d1b621c5c00d87e3109504364ab80f391f2045c46a83131b62004c1d140db911e23bc1b48142800309041cb84071c120864000864304c502463de80da810323ec03dc081022e008436680f3074201ec0488adb02b23ebc5508b4108b903ce0ac8410810301ec0ac811701e60204086801307fe01ec0ac88b4821b01ec0488dd708420e8a079c86d03c622d2040c07b02b222d40ee88848063160408b803080f705e403d815905fe104203dc15900f6079446a407b82b2045c0b088f90aba0d74079810d06e6375c1868ab911ea16741d08581010201ea086c159021903ce0b0811700be05e41b981bd1d6a03cc477417982b2117205dc0bb04cd058608b801310c105661af815910f61c4422781171be6004a0acc1e9022e0874009411782b2045c33a4159822e05642e7848c82b3045c727848c829b382c281414788b223ea09ec1ab06e62d1417b822108c1045e09e811707ba1bfc43d81e10fc6218209ec88f03ae076c08b86ff10c221ec1948b22822f235428b86ff022e04c209cc6c50d86286a091c00b07a1038e0718a0282331e740e5410d821a241a03dc93708c601ea086c1e3125d028e32a858d15ee2104422872d0145040e24989c50706278207dc3bb097503d678280b081e3158c14440e3898a1442062c59b0189036e1b483168037056c00d40cf8a360b1a066c4170535031e30783d6818b147417040c384b60532060c6cf04f1011e20b824c8057009c0c340138056075c023801311fe21ea009c013114102ae19a8d42802723bc02380ab018a03040108013117a030c1ac888f034e269c41786c3018e22c411f83890f3e0a7c46385c501d5031e1b49028818b030447a85010b02008447c82711179030e47c80c19c9e011a057d027118d02b60eb888e8157004c2294095812a34e412988aa812b35041098d6480f73a2c36c404791aa0774015c013111d009608a81ad0969004e015801300f62b3c55380470b3e02bc23b401380560e842ce802500f6060c03d80ab00560e842ce86cd004a06ac01080ad1f5e04ec10a847d09ea004c5bd839f00ca0adc15680c9040202542ba832e815b00ac060802106f201ec0568e25159e0e8436681ab01e2033a060c02b004a1c2421880cc80f700ac188802b0b3a031405680c3004a030471480c7004202ac03d80db018606fc060898f0b3a031433883c90f3a005457180f505560d0c0fc40db959e3ce453a80331d9a12fa063cbe9005502b67d7802a80f7011c03d40ab804a011c056407b8b3e11da023c02b008e3c64099859d07422d1401286cd035601ec055847f0e22201203dc02b008e00942b983a10b3a1b340d5807b15562b442aa847f093a20143378aea80f700ac6b48047804a00ac2ce83a1018e01ec0238fae818f40fc0638ad0817713742d8407b81c600ac05d802100f60de406d8f1881e32ea4156824881b70e8436681ab01b62b0a071c02b0176008403d8379004a0e8436680e31e3206ac09c813701b629d41a78ecd048a38a420f879c81c7008401588f500f602ec7938581004a13fc7d785a50182030c3fb8e290fb63c643528573023204e43ce84d314ea0f3423c8ecd098102ee067802a80f700ac78c802b00f6009409c8ba914ea2fa42b983a10b3a1b340d58aab0cfe182438480b680f701ec01540ab8ae6155421a82fa80f71c242d8402b80f6009401588f50b3604ec78186a50a3a11f427a83d911f6161482580b92092088c1bd86ef108a1cb423786550a1a22b203dc02500560a9447a40478a3a11f423882da805702ac0158025008e06f41998ae3066203fc81f88ff201201ec07180f1023204e405d88c7053e0c2442140f1805a0722071c025005602b62cf80ac81bb073414f830901c502ee46685e116762302055c02b008e009481f809b2012229447685c311fa20dc31e87c7017500ae0128047037a0ccc571903f066203fc8048731018e029c055834b0f3a024427f81c900b222840cc88fb0642160407888470f921694298855d0055011e450804710f6)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec25b87a705bd06762ca870f0b5d053e0a78888833300cc1e880e78ad6039a080c53d0201065e04980fc832b355c6ae81791ac506366aa817d1aa5024e049801280e301c4470418987fa23820c3c3fb11c101be03788e08307142c470418187ee23820bec3f511c105ee1f888e082f30fbc47041778802238207dc5f301f5031e20580c68183163c0604173848209f20a1c41d028505be52a805081633ffc058410386fa040a045cdb10115013604b804c82d71c3c21f41619e0211f429641598a1e23820a8ce1b04e61b820a7c87703aa233a0a6c17b09961324691414390c2148473040f99a3e05ec2668d6081af164c06b40d381a61efc47d40d391ea0e143b0872b0f2a218406980f91a6622f408588ee827b29f4195413991aa0c3c45e41278342049c4304137a09e0f9a088d00f022104d61ed88e081e30e7471b80f104da0b4c5ad4133828e23d2098c299026232741288cd88263093c1298d3e81ab0354430412f877a2382094c4d70a66135208cc0970589044670e81108083010413a411787c616f42dd810d87ca003c008816e820315142d74001a066000206dc0db10f503fe1e988b707a103f61e3888e81f720447da40598ae23adc6e88b2d00b2073a07ac51f033503ce04b84a081e338dc1f340eb9a0e059461240e3822212845f940df81be0b92070c8cf03be21da06fc205007a378a06ec09d113d036e0ef88d481af1eec2d740d583fa2352063c5ad02ae10fa061c1571f1e10fa060c0bd1bd6102205dc595057502ce275848f0aa902c676d8504815f1c6c6a6407980f2004a053c38102fa05cc61240a58c9238c2051c8d503b2223a049c5711bde0142040c3311fd101f62b88a4880a3000400d88f5002615c4028904b00fa4122028c0130ae2006c47a851f00a20224239808108fa14bc25540818026006c47a851f0b2615c42d7866f08e60224040800104d601ae34e88f9095a238445088ef11d20ef431e8d9a80a3004c00d88f50a3e164c2b885af00020144044806b08e619c43358a8701960cc419a828b1e0a09ac048c0b111c1014600984730026006c47a851f0b2615c42d786710102004c00d88f50a3e164c2b885af0dfe0224035826b0e1e19ac02888e101ea0a32044c4750025020600d88f50026164c28f82d480d703fc56f903f0a3a28c412c873103363e6c053813480bf024c059405d88aa3ffa000c373003623d40d480130a3e164c2b886f5037a375c17b85af1ba204fc37f80e100ba0904000806500b23a0c27c84f5060e153424182e901ae06040ff85b50c06031c5b180b10e2a017a000c05d0026006c47a85930ae2147c2d786f5027e059c335821b00020a3403581fe80bf27944ec8a0901e2281202ec04b06e6004c0de801b11ea164c2b8851f0b5e1bfc02e8051917a03ac477404b86ea004a00dc01b005340cc009401b803622f2010c59707f1006e00d80290dfe053c014805f00f6004c01486ff00be012c23a801b00a240241a98e0d1106403c22b80e101361a1431c88d511f600844b7897b12ee05340bb40218d8a23bc01088e88097006c009802900be1bfc025807b91f2028c46a405f8026059c00d404b872e15c40d483772012220c80785df0d3e101c120845704f900a6014801b00630f0c00940298026006c0b3803111aa00a446388fb111e165c1ce80dc8053006c0b380288063004c6ee888f0b16069c009801b072e00c447c8167027215c402580ff0a4238b481f84731142026c474900d0aca18f4216882f106e1e843e3847901f6111a025c01b00260e5c01888f90b16069c0b3813911de12c423d8563105e1e84216847311d100060d483730eba029400040318ae206a41bb900906ea00c438a827d0182220c1a2900e8053231c08088fa8037004c81988bd0052012c009801b013e03fc4e5402980f600a402580130ae2006c6ee85970082027c057805e80fb0cc42398a8680f7122402580130ae2006c03c8ddd0b2e00a436982af06e61bd417b807b1ba2003c09b811900c60194040805f0e06274202fc9a7105e274459a89ba8097022403e805f003600a400980411bba024404f80ff0882012a048c6ff0f720242044c07d003600a400980410111028e38188fa80fb131400d8029002601046ee807900be1b4c15786b901c6028c04f80ff0d3a137c4fb89dd133a2ff403e40a38036004c03c80290082017c2b88597013e028c057c6ff04be062423980ad9f3207341988a868147269c19b882e813f15c42cb8eb70832374202fc01b0052004c020857100f237742cb86d3055e0dcc37a8e2d05ee374400781370232018c032805f010102463818a14809727a40258a1481131b4c47d870301bd020626286b90d3a137c0718d511a6a36d42658dc70a4a06540a882d71af101ee78c8133026e0e842ce86cd06e60bdc09e8243086602ea020cf191f5e01741378189011e3ada014c01b0026165c2b888f906ee0d4c018837505aa2a1c221401b911e0104014801b11f622c4381807b1c5a09dc450407b803600a4020805f91f61c0c36980df11dd0106447801300361b4c15784c500ba11d429080cb05a21a74477854911c21a241ed8cfc8053223c00d88d511fe004c3df83690e360bac26286b9055e1b4c34e8147005223cc457812f118900a606586890a92341200dc8b111f2004c2b8801b055e) (ReplayFast.packedGroup 6 0x4a061c0c300250a1e77a801280fb01f4009409f813e004a010c021002509ae1358012850b0b9c00942838586004a140c2b3002509fe143801284fb0b5400942798592004a137c26f002505b60b68012809f013c00940998132004a12fc25f0025005e00b801284ef34cc00942759e6a004a139c903002509c63dc801284db1e4c00942679116004a131ced3002509866ee801284b73e6400942599dc2004a12bceb70025095676b801284a339bc009422b8b26004a10ec5a70025084628c80128417148400941fd8a3e004a0fdc56b002507de38a801283cf1c3c00941e18b2e004a0eec71b0025074e2d78012838f16b400941c38b56004a0dcc5a9002506d62b88012836315b400941a1834235544ac8c32834305dc0c38c2e832b16d41ea417580261bfc5f6807a82d305d40b88c5e82a7054c0ad842503d9054e18e80a68283004c2a6853f0a8e0d342a880ef0b5e022411040ef8112004c00283410b5a1b2c36683b500f50246215809081db079c07681951aa503b60f38195031230c205ec23d046e0cac10582111d8102ee0bf80ee80eb399c26d4051802603b437f80050282164c28f85ab01760c8418080751e6e0b7c01780bd0a96014401240bb8a3e05040cf831b063e014405d40ed81da04863da801281db050407680130a3e06fc77a81ad01ea067c0fe81a10d663a941f340ed8282022e045801281cb36346d2817b1b71034e67181e11835032e0bb81891b2d03060ee8c64817b0fb481980bb9bba03f204ec0b911d223ec0d880131cde087400b809d114102e601880b900263b84192871b0362223c45e82e70f7206e205cc0af06c621840e980130e3623a42b381b1111e231c1c982e7031e17d445e80e5037206d43da875701da23d2057c283002502ae47a81470b62054a045c51f034d01de1ba85f48063004c0e180770062022c1e1856e811701dc01880b90026059c43081d301821c6c05e886b1e9e02bc00b80aa80ef004c0b388610e36070c1c783b506d2417a018c16710c2074c43d8077002611cc0b388610e36070c0448369082a34cc1e18031076a00d404580cb06f602ec3da84ad0d3a112c7618cf5165a059460f40bb90c223d42c58121038e034c3b188c3114e1cb405d40778026059c43081d30e36070c04481d900ee0f0c11580cb0b2623d40a9831880ef0224009871b08e6059c43081d303b204040b480c100ee21fc43a886f0b220e34216811f038e1d8c396846b08da04d432a88f510d6164c3da8f4f015e378407480b50672038c64541d98306056447a85930f6a08ac43b40c18026026c20a847302ce218438d807703b20d9c0fb81d3076a21fc43a886b071e10b432a80c110dd07de1b380130e36070c5f78dfb0cce07da0ecc01308e6026c20a85f482cf40ac009407780ee04a60b380128177162c05e842d03f501de00984730e1e02240ec82511cde1b9c03b821d0ca61a9412a856b0f6a093405d88f510c213fc0e9812110ea21ac05e812884ab11cc044825503a640ac430425590ea21ac05e887d129e21dc09785610b1e10b431e831484a307641e3424d8ad614840ce40a3814621820ecc0130e1e06fc43081d900261efc46a42498cd219b46cc40c1823e030210bcf051c960242100cd75040235c2094c587026a04a42168216808311cc02040318966004c8198861049a047c12488e9085a00c406088b0849b01e444742498062004c3df84d111f505360ec88d481f3053407c410d821a16f41f14247826a30e211fce610d3a12b411f40ad8ae2165c056422981060082102c229051507e612381f9040a05f46c042479b1636dc0bd8da2847f35cc61f88811add08ce11f8232848b09140c081891b0d091662d8179189d08fe11f8c4d02f2315a120c8811b5108fe0c081891b0508ce6c68da5110231820e4c5fd039108962fe86770391079e0f38d5a8447139c6e642218dfe16ac17a421f84fe12940aec5b502ba003c1f3421b9a5230a44408d2684333a6c00c4215842a08640be8f6718bd086662a81771b4508566338db7030236aa109cc731b6622046cf420f841a317c625818718cd08361068d8b02ee364a106c959031236da103c20718aa317c0bc8c4a840f081c6c581811b01081e0c488811b4508160fc8d9282bb16dc1e5843881d703ac0b8815d18510686009851f02820c6c0d0819e83fb14e429d81fc8403220462141fd9d6613ca0fdc13508d507e60c381791b5507de1c8824106ce10a45ec821f04c107ae04a8181026107a6667817919bd079e61988811aa906560c08179185d06360ca818d02f6061c6ad41e59ebe19a4146419b82b2066a0f1c11919ad07860c48177199d07766358187189d066e0978c4682330464666817b19a904660be81871995006e00d88f4822b00e422a8eb0805b00b40be81791b2900b66dd817b1b1d00562cb81ab0a3e412409d904b16f63894198833d068200541938119022a066c0168e98823315ac23e8f370232155200ad04906820cf4825813b0a3e165c741816d033e00540478087012e37e40d080c50049023e0478eab028a03220edc5931719075e2da8f5c83ab032c06480611e69073e23980128393014c17184c28383169c24f41bf8ae2006c77a88f4837b23a4450863d11f106e647c88e910f623bc36e88a0835f19ac2d741ad896e3bd20d3cef50343)) (q (ReplayFast.packedGroup 6 0x9440188047009209d41c9827300c2089c1da8335205a2dec0648fc102a629a2024c893112202e4433404781de071c10e8f4d04ee00d4250822d078a399a015c0a3042219a407781b9038e087400380b700f6188c70d829107620cc419a81c11e9210dc53881cd085e02ac0014023839e008a013c1eb1141008e01180110032237c72581eb04ca2282011c02702b6008a013c0ef1e4208742ed8007008e003400481cf0286398407580a7030a08440aa822708ca0bb4131804d16f5008e0e781428033073c0088019042a081c46f8c191c9630ac7f88c3680330064633802b004e31b40e38c73186e0eac0088c55044e008c616402b838e31cc61e83a904b22352013c0190cd2319a011c0571b11007e01e80d91ba6377a00cc0110c2e05b462a85f1039e392c7f787291856309463785cb004e0ae456a4011800e00641dd8023041e071c00f8a5718e608bc0ab8003005621840758011018e31b437588fa802306e47c08f8f00220024108812d021e09746e9402b804600641dd820f003e071c0038a57037208741368287041616ec0e7810c803f08bc4ac8d31003e3c140ab87771a95008e3388645045618141698fe30032001c12d81210046074c0da81b111d204bc0a740238c8a04847f1860505a6096c720800f04563c140ab81b909b203ec0e78669087223a40b581e50b7e16dc09788af02a225ec095803100f500660e780190056008c0038f05003a364c6a38e41009209243388d591b3e41d46c4824b074e2f3c6b68cd1045a093c69d401d85de08ac0af80ff001600241f3801d0b6a0f3c25180de80572f6c5d385db081d008e00c8c4b18ce176c302802303460f4a011c5db14ae001c3228e4100120f5422481da8033001c00c8c4b14ae008c62f802b18de3f946128071036211240378f05000630b402984c5045615542748163185101c62f283c107a6002c00482ef003a0a62015ca57000e00ac00184ed00de183c6e6815f07ce002407f406f83621124111402b8046317c52b80070cee00ac0d884491e0a30b402984c50456155427482251851014e47a8405099a30a2015ca57000e392c61582d9091200ac61282ef0456057a011c07109c6008c7f780eb02f9008e03882111ef230ac2e584e31852138400184d90456131452b8007089a30647828023185a014c3ba8e4903de0abc1128c6f1e2a04da00cc0c300de0064038c2ef000e05ea00cc019000e138c0bd8fef01d501be0618177003201bc038808d04562f340038f051a9202fc0ae815f843e39aa05fc22b098a05dc5e68007036211242aa84e709d2000c69581c902be19dc68b8fe51b81023642e8d490be6101417780451f1e34ac22a8cff1b7e338413d808d017d05760b48d16803305dc0c0801910ba35242028dcd05de0114695800308aa33fc029821919c100660bb8181179a001c115801903f611f42aa844902ba0f4c00580090039006616c8f051a920174670822b098a2f3400381b10892155427384e9000634ac17180530ef21dec3a8873b158a006468b8cff007a06541694181800e05ec0bec861041607f4134417b83720874224818501f613641f283e300223b52061c617041a05ec11788611a4e185c10681c71b3e06e410e8ba703fa01140ab80651f1e030c67d80031b320714375889282f708bc0be416d82da364c6258f671b0105b60b6895902f631520becd2702ca312a08fc02d1b4d047608e8c5902fa31a208ec18102ee36b208dc1fb03623ffa05fc0bf023604740e840bf8e4e1c8c3bd87470412047c05f418583f6087424e80fa82db36ac4408c6681db022c1d580ec819708ac0fd847d01f5030606080cb1b7a25646c840f381e636bc6c3895918b503ce079817b1ece313a07dc2210aaa074c077c33901dd03ce63588811b2d022e1228d9104823192043c01b054604ca041c25701e60d1a032c1ab04b607340328045073a1ec4096407f98c636ec7b38da680ef06846ab8d63031230d2035c22901f900560e78015010e020c0fe83d307a2075c03b40158116021c0f187a7039e07f403f816701f6062c0d683270456024c1458087010609f433780fd028a005403540fb812605b407e407f82ce06140c8807f0106024c0cb81452096125400a808f046a1c940e785f501f62284458829311a90a2e04381fd045611f4145818508bd078e0f1813b0541078e0fe822b051a14ec0e9808b03fa021c0c6807f0106059c3378093032e07e40a2904b002a023c450825303c50a860b381968117021c0b3867101260a8404542a584b203f2151c26101f9053e4bd8031029d05e61518179030e344a151cd0f02fa3432150c13b01f90a7e23e828a81f732cc65c8cb1194e32f464785d101f50a761888325053700a407e42998456128a073c3ab074a40e46644077851e11f40c280e6802701dc00941d983b2004a126c24d0025000600080128443088400940ad815a004a020c041002508a6114801285233ee400940f581ea004a0e0c1c1002506be0d78012837f06fc00941a7834e004a147cf47002506b60d68012833b0674009428d85be004a073c0e7002506660cc801285173ec400941db83b6004a00ac015002507560ea801285130fcc00941438286004a080c1010025035e06b801282d705ac00940ff81fe004a06fc0df0025038e071801280b3016400940c7818e) (ReplayFast.packedGroup 6 0x140008089003e07c43368a7c806306d4030805b010637b2017c00101120014006801f00f206d40f0809904b60154131809f073200d4014822f005a23d4295810b06560ad4123402d803606d40d580a900e900a600282630732026404f80010112007c03c81cf04be19c401080258656064c16080670121008611e82170475007e02c802f09163a8412d4011800a07840e78089000202447258011022a384c0508039050205540e5401b86720502007c005029607840d581cf011207ec065804f1e6e06742a8800e803300140448fe31ebe096a006c00d002f000406d8860802b152c0f08001012e13bc278826f208216fc2dd867305a600540648a7103da018419883991c361adc03d84fd026631d200ac4ef0c6a16ec2db85bf012e4104278839d009a10bc102822701aa1adc6208c4302ea04cc1088150801b00140f081cf011207741db827307260ed419a8339001a002404b84f114e24104009d02d044e19ca006c8e9072607741da8339066a063c14280b50c6609cc1db81e10356000443081d3020214ec0fd80e301d2004c5bd80f1001a06641188323095a05e4072400d984630240ac800c802723a44308ea107a2308c604819b001b03740ec4009800a0e4c13a81e1035600040dc84db015e07ca003c1cf011209ac077821d1fde12740064005800221844478031029900060448001039e006c00284ff0416071c0dc88f511d221ec47781a50ace161c216847b025e001c02580cd002602d454182be800f23a4477812f08f610b42c3887b0ace069447c86c305ba0afc3ea81b30931001600088f5000a073c004866d1c96237c0008645026a001a008c2650029002600280110252002400086450ce2235400b80ec801319b4000801b039e002200bc001003601aa008c001000a19a4338801b039e059c07e8261016e040c099801911d100261338010800b00040028045080a006c12d8008800b000447a8005054100260b380fc800b00140e78009002e093401f818c802f002413080010d7206340048261000a073c0198e4b07a600842da80f903162dda004c261000a073c00088e900121ae40a38017006600fc010827103ba040c00cc8fb1162161c09a842d05f9005e016811f1b0a061c6d64009839e23a400281e71e3202dc7d7824d0316199c13f803f04b207e407388d4800b073c00080910542098447a800504de093409140058d72051c08e807e8003073c0028089001206a40da816f000209ac00f8e670195005604a88a08013001404480150012077406280fc802b00fc1e08fff079e3b6c0018015052202940de40159db600fc00181f7016206f2007c541059602ca004c121000a022472581fd007e39841e08e6b1ffe3b6c1488009016217d400780151db212b200ac0b1002e397a007cc1b19c605dc6744009811200141e785b507a200241f3808900a200141e7854103fa035a002c1fd045609f400780051d5e1a74044805103fa08ac00a813b20960c4416981fe802b0a6c1928258800b010c0fe8089002a01dc0448015000a000c33786670112010c0fe80c1037e02440e7800f050e14ec0a480191ec205ac07e8031009100660fe81bf035a03d40cf860f07ce3a94192829d00f5001604481fd008600540488f050032073c007822b0c7200a440b82d30ce616ec37f81c309de0014049822109d203d40cf803b064e009201dc03b046d00ae01a808e805318e400a8029008607f4044904b012602440e780a11f02014a014c02b0c720054021800f03fa0224069904b095a011c014801700a703f40ee86728057005431c82530056026c82588a1008f0004040828301f900ae04d8089008607f404888170ce6070c0ee816f1142020482480fc802b010c0e781fd011208ac00a804703ba19bc04980fd0276412c13f802b039a02042fa402b87b200aa023c1fd011206fc0234043811207f433881bf0086011e0d3813b03160a92021c1fd011219c4021808b0cda000c0df800f045609f414380ed01ae14ec042814904661b540b383c712e9010e0fe80890ce206fc0078e431fc603d40cf83271d49003e0fe829f020a07ec23e84b901120144115800f02c2080c33c860300e61ada007c1fd011208ac021827d001d010e14f828f09160242007c1fd053e04140fd847d09720e1c044805104563d741f38019001e04fc03481cf00863b3416684e6807b280431e8898805704640f440239872133c620401f807200f412b40198032007c5e381891741007e0bb8959173900665288a4d030e2912008c8fb10f602e447c400d83f606a47a284f70aaa00e402f400784ca04c445040038022001c00c8003042a05b400f800d10c1007e0dc821d000e056c0b880231fde12bc22a8449003e03ea006c1cf037208740fe820b079e0f442dc85b70016003421c848701f5008e68d8f671a29000e00c80110046081c0e381b9042600ac0fe820b11ea073c33480470756014c70d829104ce09547ce80870005014e47481bf026a360409788cf11e2027443b40479ab222046af402b8046004410381c704260064430817102ca014c01581cf11d2218433481b9038e001c023852b09ca05ac03d900f022203840978d1080a7004410d4047839e03bc0dc8259006214ac44780cf04ea0e4c1398b7b09b6089c026402b839e218433481c7000e0844015826704b2))) (q (q (ReplayFast.packedGroup 4 0x54002801b008201e40da80890002073c430800d00da071c0038139004a007c0118335150d009603c81b503c2026412d805504c6027c11780d10732220c195807b0401008e00a800500f2022400081cf10c2003409c8007038e006c020806d003e02b414b822f00f6008c10080f316f60cac334842e804700140e78089001a01b40008861003600540e3800700f204e400f80ad03c206ac75f803104ad007e0208079036a0784000804b04f20a2403d80650656080200ac005036a07840e780890002297403e80f7020e374c00a852b028a00b4568825b015a0cf40158063006500561b7800500fa041c07b81b503c2073c12f80290cde2a1c12181f0801b00140f081cf0112000400681b500f2007c00a825f035e19c40108023004a00be01081e10732052c0e6840505e202447258236804701e40da809f00fa05cc217832a802b00bc0008089000a003400f8079036a07840e78015013e13dc0dd835300fa07d40b98ebf045e00dc05e8669085e08e419582b5042208fa00ac1c7005e00040448005001a006c03c81b503c206ac0e7802302122dec29581f5002a136a011c02f00020224002800d003e006c0208079036a07840d581cf006201940fa81cd015a389419e8399052a10cc03180330656044c15a8211184e23d435c80228067) (ReplayFast.packedGroup 3 0x19bc00181c30016078413e88e9022e052c43d813d03be00f200ec1e104fa01b40e9801d01220304092807a803b07ec0d58e4b003a046c0db8edb004d006604481cf000a00340f0827d00da19a43388019016e074c03d81fb1cc2022a005c089039e00140068007002a078413e800110c201b412c80bb024e007c0e981fb1e1e39d4005826f00f6030400c808a803f003403681cf011219c40104015800a078413e801b000e0004430800d035600540e9810101c607ec34e80e9095a05fc68c4015800a022400081cf001a01b40ee801e800f00340368005039e02240008079002a001c12f801f8ce20084017832a800f)) (q (ReplayFast.packedGroup 2 0x604481cf000a003400a801b00da006400e866f000602447258001001e01740db80268003000c04481cf000a003400d8015000e006400e866f00da000443088f503060042001c089039e003400a8019001601b47828003128208da001c001039e2184006801900da0224002801b002a001c00e81ab1e0a) (ReplayFast.packedGroup 1 0x8007002d000600081c7003600140e783b704e60e4c00483b509e213bc04b83350c5a004c0ea4001800a005400081dd07bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27560 : (runProg 6 (evenMask 217) (s27560,get4 s27560 0) p27560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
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
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h72 h80 h88 h103 h104 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u84 := (R (R (R (R (R Z4796 u8 8) u20 20) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s27560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5750 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1838,Z6705,Z1838,Z1838⟩,(R u113 Z2602 113)⟩,⟨⟨Z176,(R (R Z4769 u8 8) u72 72),Z176,Z176⟩,⟨Z1186,Z6062,Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6896,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z499,Z4906,Z499,Z499⟩,⟨Z1410,Z6254,Z1410,Z1410⟩,⟨Z2243,Z7165,Z2243,Z2243⟩,Z3267⟩,⟨⟨(R u16 Z584 16),(R (R Z5311 u60 60) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1557 29),Z6494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z7736,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3850,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1018 84),Z5935,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1860,Z6753,Z1860,Z1860⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z269 u8 8),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),Z6094,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6953,Z2166,Z2166⟩,Z2997⟩,⟨⟨Z519,(R (R Z4988 u60 60) u124 124),Z519,Z519⟩,⟨(R u84 Z1447 84),Z6358,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2281,(R Z7336 u88 88),Z2281,Z2281⟩,Z3318⟩,⟨⟨(R Z617 u80 80),Z5462,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1595 93),Z6546,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u16 Z2445 16),Z7776,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨(R u93 Z1070 93),Z5986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),Z6837,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u120 Z2762 120)⟩,⟨⟨Z340,(R (R Z4838 u8 8) u72 72),Z340,Z340⟩,⟨Z1347,Z6148,Z1347,Z1347⟩,⟨Z2187,Z6982,Z2187,Z2187⟩,Z3105⟩,⟨⟨Z548,Z5062,Z548,Z548⟩,⟨(R u93 Z1492 93),Z6410,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z7547,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩,⟨⟨Z722,Z5536,Z722,Z722⟩,⟨(R Z1734 u33 33),Z6592,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7824,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z6022,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1990 39),Z6866,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2831⟩,⟨⟨Z459,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z459,Z459⟩,⟨Z1378,Z6200,Z1378,Z1378⟩,⟨Z2223,Z7017,Z2223,Z2223⟩,Z3205⟩,⟨⟨Z568,(R (R Z5190 u60 60) u124 124),Z568,Z568⟩,⟨(R u29 Z1509 29),(R Z6456 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z7658 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩,⟨⟨(R u16 Z790 16),Z5662,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1799,Z6664,Z1799,Z1799⟩,(R u113 Z2554 113),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z962 u17 17),(R (R Z5786 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1848,Z6714,Z1848,Z1848⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z189 u72 72),(R (R Z4777 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1195 u88 88),Z6068,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z6908,Z2136,Z2136⟩,Z2965⟩,⟨⟨Z503,Z4920,Z503,Z503⟩,⟨Z1414,Z6268,Z1414,Z1414⟩,⟨Z2249,Z7241,Z2249,Z2249⟩,(R u120 Z3292 120)⟩,⟨⟨Z595,Z5424,Z595,Z595⟩,⟨(R u29 Z1567 29),Z6508,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z7748,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1025 84),Z5958,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1864,Z6774,Z1864,Z1864⟩,(R u49 Z2682 49)⟩,⟨⟨Z290,(R (R Z4815 u8 8) u72 72),Z290,Z290⟩,⟨(R u93 Z1293 93),Z6108,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,Z6961,Z2174,Z2174⟩,(R Z3020 u60 60)⟩,⟨⟨Z531,Z5005,Z531,Z531⟩,⟨(R u84 Z1456 84),Z6374,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2291 u124 124),Z7365,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5478 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u16 Z1625 16),Z6554,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u104 Z2472 104),Z7781,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u81 81),Z5994,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1951 104),Z6842,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u120 Z2773 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4847 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,Z6164,Z1354,Z1354⟩,⟨Z2197,Z6991,Z2197,Z2197⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z556,Z5093,Z556,Z556⟩,⟨(R u93 Z1496 93),Z6424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z7613,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3385⟩,⟨⟨(R Z771 u80 80),(R (R Z5548 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1753,Z6632,Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z7835,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4753 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z6034,Z1146,Z1146⟩,⟨(R (R u39 Z1998 39) u40 40),Z6872,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨Z475,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z475,Z475⟩,⟨Z1390,Z6212,Z1390,Z1390⟩,⟨Z2230,Z7024,Z2230,Z2230⟩,Z3209⟩,⟨⟨(R u16 Z572 16),Z5213,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1529 93),(R Z6468 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),(R Z7680 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3489⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5690 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),Z6678,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2558 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),(R (R Z5840 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1852,Z6721,Z1852,Z1852⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4782 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z6080,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z6922,Z2151,Z2151⟩,Z2979⟩,⟨⟨Z508,Z4952,Z508,Z508⟩,⟨(R (R Z1437 u20 20) u60 60),Z6280,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2260,Z7252,Z2260,Z2260⟩,(R u120 Z3299 120)⟩,⟨⟨Z605,(R (R Z5440 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1581 93),Z6520,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),Z7753,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1035 84),Z5966,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6820 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z295 u72 72),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1315,(R Z6124 u88 88),Z1315,Z1315⟩,⟨Z2178,(R Z6971 u88 88),Z2178,Z2178⟩,Z3044⟩,⟨⟨Z537,Z5011,Z537,Z537⟩,⟨(R u93 Z1484 93),Z6382,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z7383,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3339⟩,⟨⟨Z671,(R (R Z5506 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1654 u88 88),Z6568,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),Z7789,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4737 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z6006,Z1108,Z1108⟩,⟨(R u104 Z1961 104),Z6849,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2785⟩,⟨⟨Z406,(R (R Z4853 u8 8) u72 72),Z406,Z406⟩,⟨Z1358,Z6182,Z1358,Z1358⟩,⟨Z2210,Z6996,Z2210,Z2210⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z560,Z5132,Z560,Z560⟩,⟨(R u29 Z1501 29),Z6432,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z7630,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3427⟩,⟨⟨Z776,(R (R Z5585 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1760 u97 97),Z6640,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2530 49),Z3683⟩⟩,⟨⟨⟨Z156,(R (R Z4757 u8 8) u72 72),Z156,Z156⟩,⟨Z1154,Z6046,Z1154,Z1154⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6876,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u120 (R u104 Z2883 104) 120)⟩,⟨⟨Z486,(R (R Z4887 u8 8) u72 72),Z486,Z486⟩,⟨Z1394,Z6228,Z1394,Z1394⟩,⟨Z2235,Z7036,Z2235,Z2235⟩,Z3235⟩,⟨⟨(R u16 Z576 16),Z5262,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1533 93),(R Z6476 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z7696,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩,⟨⟨(R u84 Z920 84),Z5732,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1821,Z6683,Z1821,Z1821⟩,(R u49 Z2578 49),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R Z5867 u60 60) u124 124),Z980,Z980⟩,⟨(R u104 Z1856 104),Z6726,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z244,(R (R Z4802 u8 8) u72 72),Z244,Z244⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z6086,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2158,(R Z6947 u88 88),Z2158,Z2158⟩,(R Z2993 u124 124)⟩,⟨⟨Z512,(R (R Z4963 u60 60) u124 124),Z512,Z512⟩,⟨(R u84 Z1441 84),Z6350,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2269,Z7275,Z2269,Z2269⟩,Z3306⟩,⟨⟨(R Z612 u80 80),Z5454,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1591 93),Z6534,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z7759,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1039 84),Z5978,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6830,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2734⟩,⟨⟨Z300,(R (R Z4829 u8 8) u72 72),Z300,Z300⟩,⟨Z1327,Z6134,Z1327,Z1327⟩,⟨Z2183,(R Z6976 u88 88),Z2183,Z2183⟩,(R Z3048 u124 124)⟩,⟨⟨Z544,(R (R Z5054 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 Z1488 93),Z6400,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z7505 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3355⟩,⟨⟨(R Z718 u80 80),Z5526,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6582,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z7820,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4742 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,Z6014,Z1120,Z1120⟩,⟨Z1968,Z6854,Z1968,Z1968⟩,(R u120 Z2817 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z4858 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6192,Z1369,Z1369⟩,⟨Z2217,Z7004,Z2217,Z2217⟩,Z3181⟩,⟨⟨Z564,Z5150,Z564,Z564⟩,⟨(R u29 Z1505 29),Z6448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z7647 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩,⟨⟨(R u16 Z783 16),(R (R Z5614 u60 60) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,(R u113 Z2550 113),Z3710⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4763 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1165,(R Z6054 u88 88),Z1165,Z1165⟩,⟨Z2083,Z6891,Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨Z492,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z492,Z492⟩,⟨Z1406,Z6244,Z1406,Z1406⟩,⟨Z2239,(R Z7117 u88 88),Z2239,Z2239⟩,Z3260⟩,⟨⟨Z580,(R (R Z5282 u60 60) u124 124),Z580,Z580⟩,⟨Z1552,(R Z6484 u88 88),Z1552,Z1552⟩,⟨(R u109 Z2363 109),Z7730,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3503⟩,⟨⟨(R u84 Z924 84),Z5738,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1828,Z6696,Z1828,Z1828⟩,(R u49 Z2588 49),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5751 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u104 Z1845 104),Z6708,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u84 Z181 84),(R (R Z4770 u8 8) u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1190,Z6063,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6898,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2942⟩,⟨⟨Z500,Z4910,Z500,Z500⟩,⟨Z1411,Z6256,Z1411,Z1411⟩,⟨Z2244,Z7169,Z2244,Z2244⟩,Z3268⟩,⟨⟨Z585,Z5418,Z585,Z585⟩,⟨(R u29 Z1564 29),Z6496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7738,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1019 84),Z5942,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 Z1861 104),Z6757,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u120 (R u84 Z2661 84) 120)⟩,⟨⟨(R Z270 u8 8),(R (R Z4811 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z6096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z6954,Z2170,Z2170⟩,(R Z2998 u124 124)⟩,⟨⟨Z522,Z4991,Z522,Z522⟩,⟨(R u84 Z1450 84),Z6362,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2283,(R Z7341 u88 88),Z2283,Z2283⟩,Z3319⟩,⟨⟨Z618,Z5464,Z618,Z618⟩,⟨Z1606,Z6548,Z1606,Z1606⟩,⟨(R u16 Z2454 16),Z7777,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u93 Z1076 93),Z5988,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),Z6838,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u120 Z2764 120)⟩,⟨⟨Z343,(R (R Z4840 u8 8) u72 72),Z343,Z343⟩,⟨Z1348,Z6150,Z1348,Z1348⟩,⟨Z2188,Z6983,Z2188,Z2188⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z550,(R (R Z5070 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1493 93),Z6412,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z7559,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375⟩,⟨⟨Z724,(R (R Z5539 u60 60) u124 124),Z724,Z724⟩,⟨(R Z1735 u33 33),Z6596,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2522,Z7825,Z2522,Z2522⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4749 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z6024,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1994 39),Z6867,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R Z2839 u103 103)⟩,⟨⟨Z460,(R (R Z4866 u8 8) u72 72),Z460,Z460⟩,⟨Z1380,Z6206,Z1380,Z1380⟩,⟨Z2224,Z7019,Z2224,Z2224⟩,Z3206⟩,⟨⟨Z569,(R (R Z5191 u60 60) u124 124),Z569,Z569⟩,⟨(R u29 Z1510 29),(R Z6458 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R Z7667 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464⟩,⟨⟨(R u16 Z793 16),Z5666,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6668,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2555 113),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R (R Z5787 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u104 Z1849 104),Z6717,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u113 Z2613 113)⟩,⟨⟨Z194,(R (R Z4778 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1196 u88 88),Z6074,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,Z6910,Z2145,Z2145⟩,(R Z2967 u60 60)⟩,⟨⟨Z504,Z4922,Z504,Z504⟩,⟨Z1416,Z6270,Z1416,Z1416⟩,⟨Z2251,Z7243,Z2251,Z2251⟩,Z3293⟩,⟨⟨Z599,(R (R Z5428 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1568 29),Z6512,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z7749,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1029 84),Z5960,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1868,Z6801,Z1868,Z1868⟩,(R u113 Z2708 113)⟩,⟨⟨Z291,(R (R Z4816 u8 8) u72 72),Z291,Z291⟩,⟨(R u93 Z1299 93),Z6114,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,Z6962,Z2175,Z2175⟩,(R Z3023 u60 60)⟩,⟨⟨Z533,Z5006,Z533,Z533⟩,⟨(R Z1462 u124 124),Z6376,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2292 u124 124),Z7378,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5491 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1626 16),Z6556,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u104 Z2475 104),Z7782,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4733 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z5996,Z1095,Z1095⟩,⟨(R u104 Z1954 104),Z6843,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u120 Z2774 120)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4849 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1355,Z6168,Z1355,Z1355⟩,⟨Z2198,Z6992,Z2198,Z2198⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z557,Z5096,Z557,Z557⟩,⟨(R u93 Z1497 93),Z6426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z7618,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3413⟩,⟨⟨(R Z772 u80 80),(R (R Z5569 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,Z6634,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z7844,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4754 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z6036,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 Z1999 39) u40 40),Z6873,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u120 (R u104 Z2874 104) 120)⟩,⟨⟨Z478,(R (R Z4874 u8 8) u72 72),Z478,Z478⟩,⟨Z1391,Z6214,Z1391,Z1391⟩,⟨Z2231,Z7026,Z2231,Z2231⟩,Z3216⟩,⟨⟨Z573,Z5217,Z573,Z573⟩,⟨(R u93 Z1530 93),(R Z6470 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),(R Z7684 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5695 u60 60) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6680,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2575,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z971 84),(R (R Z5850 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1853,Z6722,Z1853,Z1853⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4783 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z6081,Z1203,Z1203⟩,⟨Z2154,Z6923,Z2154,Z2154⟩,Z2989⟩,⟨⟨Z509,Z4955,Z509,Z509⟩,⟨(R (R Z1438 u20 20) u60 60),Z6284,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),Z7259,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3300⟩,⟨⟨Z606,Z5441,Z606,Z606⟩,⟨(R u93 Z1582 93),Z6524,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z7754,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5968,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1905 109),(R Z6822 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z296 u72 72),(R (R Z4824 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,Z6128,Z1321,Z1321⟩,⟨Z2179,(R Z6972 u88 88),Z2179,Z2179⟩,Z3045⟩,⟨⟨Z539,Z5022,Z539,Z539⟩,⟨(R u93 Z1485 93),Z6384,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z7390,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3351⟩,⟨⟨(R u16 Z682 16),(R (R Z5507 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1655 u80 80),Z6576,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7790,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4738 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z6008,Z1111,Z1111⟩,⟨(R u104 Z1962 104),Z6850,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2787⟩,⟨⟨(R u1 Z408 1),(R (R Z4854 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6184,Z1359,Z1359⟩,⟨Z2212,Z7000,Z2212,Z2212⟩,Z3158⟩,⟨⟨Z561,(R (R Z5135 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1502 29),Z6436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z7643 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3428⟩,⟨⟨(R u16 Z778 16),Z5592,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1761 u97 97),Z6644,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2531 49),Z3684⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4758 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1155,Z6048,Z1155,Z1155⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6877,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z488,(R (R Z4888 u8 8) u72 72),Z488,Z488⟩,⟨Z1395,Z6231,Z1395,Z1395⟩,⟨Z2236,Z7061,Z2236,Z2236⟩,Z3237⟩,⟨⟨(R u16 Z577 16),(R (R Z5265 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1534 93),(R Z6478 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z7702,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3498⟩,⟨⟨(R u84 Z921 84),Z5733,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1822,Z6684,Z1822,Z1822⟩,(R u49 Z2579 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,(R (R Z5872 u60 60) u124 124),Z981,Z981⟩,⟨(R u104 Z1857 104),Z6728,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z247,(R (R Z4803 u8 8) u72 72),Z247,Z247⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z6088,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2159,Z6949,Z2159,Z2159⟩,(R Z2994 u124 124)⟩,⟨⟨Z513,Z4965,Z513,Z513⟩,⟨Z1442,Z6352,Z1442,Z1442⟩,⟨Z2270,Z7278,Z2270,Z2270⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z613 u80 80),Z5455,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1592 93),Z6536,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z7760,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5980,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1924,Z6832,Z1924,Z1924⟩,Z2742⟩,⟨⟨Z314,(R (R Z4831 u8 8) u72 72),Z314,Z314⟩,⟨Z1330,Z6136,Z1330,Z1330⟩,⟨Z2184,(R Z6977 u88 88),Z2184,Z2184⟩,(R Z3049 u124 124)⟩,⟨⟨Z545,(R (R Z5055 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1489 93),(R Z6402 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z7526,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩,⟨⟨(R Z719 u80 80),(R (R Z5529 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,Z6584,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7821,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4744 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z6016,Z1127,Z1127⟩,⟨Z1969,Z6855,Z1969,Z1969⟩,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z446 65),(R (R Z4859 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z6194,Z1370,Z1370⟩,⟨Z2219,Z7006,Z2219,Z2219⟩,Z3182⟩,⟨⟨Z565,Z5158,Z565,Z565⟩,⟨(R u29 Z1506 29),(R Z6450 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z7653 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩,⟨⟨(R u16 Z784 16),Z5653,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u39 Z1770 39),Z6656,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2551 113),Z3716⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1167,(R Z6056 u88 88),Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z6892,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113)⟩,⟨⟨Z496,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z496,Z496⟩,⟨Z1407,(R Z6246 u88 88),Z1407,Z1407⟩,⟨Z2240,Z7132,Z2240,Z2240⟩,Z3261⟩,⟨⟨Z581,(R (R Z5295 u60 60) u124 124),Z581,Z581⟩,⟨Z1553,(R Z6486 u88 88),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z7731,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3505⟩,⟨⟨(R u84 Z925 84),(R (R Z5740 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1832,Z6700,Z1832,Z1832⟩,(R u49 Z2589 49),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5771 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1846,Z6712,Z1846,Z1846⟩,(R u113 Z2604 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4771 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1193,Z6064,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z6900,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946⟩,⟨⟨Z501,Z4912,Z501,Z501⟩,⟨Z1412,Z6258,Z1412,Z1412⟩,⟨Z2246,Z7170,Z2246,Z2246⟩,Z3274⟩,⟨⟨Z593,Z5420,Z593,Z593⟩,⟨(R u29 Z1565 29),Z6498,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z7739,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3855,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1023 84),Z5954,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u104 Z1862 104),Z6759,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u120 (R u84 Z2667 84) 120)⟩,⟨⟨Z281,(R (R Z4812 u8 8) u72 72),Z281,Z281⟩,⟨(R u93 Z1287 93),Z6100,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6958,Z2171,Z2171⟩,Z2999⟩,⟨⟨Z524,Z4996,Z524,Z524⟩,⟨Z1451,Z6366,Z1451,Z1451⟩,⟨Z2286,Z7346,Z2286,Z2286⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5466,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u16 Z1623 16),Z6550,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2456 u40 40),Z7779,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5990,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),Z6839,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2768⟩,⟨⟨(R Z347 u72 72),(R (R Z4842 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,Z6154,Z1349,Z1349⟩,⟨Z2189,Z6986,Z2189,Z2189⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z551,Z5071,Z551,Z551⟩,⟨(R u93 Z1494 93),Z6414,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z7577 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3382⟩,⟨⟨(R u16 Z729 16),Z5541,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1736 u33 33),Z6600,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2523 49),Z7828,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4750 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z6028,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1995 39),Z6868,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u120 Z2868 120)⟩,⟨⟨Z471,(R (R Z4867 u8 8) u72 72),Z471,Z471⟩,⟨Z1383,Z6208,Z1383,Z1383⟩,⟨Z2225,Z7021,Z2225,Z2225⟩,Z3207⟩,⟨⟨(R u16 Z570 16),Z5208,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1527 93),(R Z6460 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R Z7668 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨(R u16 Z796 16),(R (R Z5669 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6672,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2556 113),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),(R (R Z5799 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u104 Z1850 104),Z6718,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4779 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z6076,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2147,Z6911,Z2147,Z2147⟩,(R Z2970 u60 60)⟩,⟨⟨Z506,Z4926,Z506,Z506⟩,⟨Z1419,Z6272,Z1419,Z1419⟩,⟨Z2255,Z7248,Z2255,Z2255⟩,Z3294⟩,⟨⟨Z600,Z5433,Z600,Z600⟩,⟨(R u29 Z1569 29),Z6514,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7751,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1030 84),Z5962,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6813,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2713 113)⟩,⟨⟨Z293,(R (R Z4817 u8 8) u72 72),Z293,Z293⟩,⟨(R Z1304 u81 81),Z6120,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2176,Z6965,Z2176,Z2176⟩,Z3037⟩,⟨⟨Z534,Z5007,Z534,Z534⟩,⟨(R u29 Z1475 29),Z6378,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2293 u124 124),Z7381,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5496 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1628,Z6560,Z1628,Z1628⟩,⟨(R u104 Z2478 104),Z7785,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4734 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1096,Z6002,Z1096,Z1096⟩,⟨Z1957,Z6845,Z1957,Z1957⟩,(R u120 Z2775 120)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4850 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1356,Z6172,Z1356,Z1356⟩,⟨Z2199,Z6994,Z2199,Z2199⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z558,Z5097,Z558,Z558⟩,⟨(R u93 Z1498 93),Z6428,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z7625,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3417⟩,⟨⟨(R Z773 u80 80),(R (R Z5574 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,Z6636,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7846,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R (R Z4755 u8 8) u72 72),Z141,Z141⟩,⟨Z1148,Z6038,Z1148,Z1148⟩,⟨(R (R u39 Z2001 39) u40 40),Z6874,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨Z483,(R (R Z4875 u8 8) u72 72),Z483,Z483⟩,⟨Z1392,Z6218,Z1392,Z1392⟩,⟨Z2232,Z7029,Z2232,Z2232⟩,Z3232⟩,⟨⟨Z574,(R (R Z5219 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1531 93),(R Z6472 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z7692,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3493⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5696,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1818,Z6681,Z1818,Z1818⟩,(R u49 Z2576 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3816,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z972 84),(R (R Z5851 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1854,Z6724,Z1854,Z1854⟩,Z2626⟩,⟨⟨(R u65 Z232 65),(R (R Z4799 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6082,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2156,Z6926,Z2156,Z2156⟩,Z2990⟩,⟨⟨Z510,Z4957,Z510,Z510⟩,⟨(R (R Z1439 u20 20) u60 60),Z6288,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),Z7260,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u120 Z3304 120)⟩,⟨⟨Z607,Z5443,Z607,Z607⟩,⟨(R u93 Z1583 93),Z6528,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z7757,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5974,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z6823 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z297 u72 72),(R (R Z4827 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,Z6130,Z1322,Z1322⟩,⟨Z2180,(R Z6973 u88 88),Z2180,Z2180⟩,(R Z3046 u124 124)⟩,⟨⟨Z542,(R (R Z5039 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1486 93),Z6386,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z7395,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩,⟨⟨Z696,Z5521,Z696,Z696⟩,⟨(R (R Z1656 u80 80) u88 88),Z6578,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z7794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4739 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z6010,Z1114,Z1114⟩,⟨(R u104 Z1963 104),Z6851,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z6186 u88 88),Z1360,Z1360⟩,⟨Z2213,Z7002,Z2213,Z2213⟩,Z3169⟩,⟨⟨Z562,Z5138,Z562,Z562⟩,⟨(R u29 Z1503 29),Z6440,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R Z7645 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3430⟩,⟨⟨(R u16 Z780 16),(R (R Z5595 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1762 u97 97),Z6648,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2532 49),Z3707⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4759 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,Z6050,Z1158,Z1158⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6883,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z2893⟩,⟨⟨Z489,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z489,Z489⟩,⟨Z1396,Z6232,Z1396,Z1396⟩,⟨Z2237,Z7065,Z2237,Z2237⟩,Z3242⟩,⟨⟨(R u16 Z578 16),Z5266,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1535 93),(R Z6480 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z7704,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3500⟩,⟨⟨(R u84 Z922 84),(R (R Z5735 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1826,Z6688,Z1826,Z1826⟩,(R u49 Z2586 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u81 81),Z5886,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1858,Z6730,Z1858,Z1858⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z267,(R (R Z4804 u8 8) u72 72),Z267,Z267⟩,⟨Z1254,Z6090,Z1254,Z1254⟩,⟨Z2164,Z6950,Z2164,Z2164⟩,(R Z2995 u124 124)⟩,⟨⟨Z515,Z4967,Z515,Z515⟩,⟨(R u84 Z1444 84),(R Z6354 u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2272,Z7285,Z2272,Z2272⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z614 u80 80),Z5457,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),Z6542,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z7761,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5982 u88 88),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1930,Z6834,Z1930,Z1930⟩,Z2754⟩,⟨⟨(R u39 Z320 39),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1336,Z6144,Z1336,Z1336⟩,⟨Z2185,(R Z6979 u88 88),Z2185,Z2185⟩,(R Z3050 u124 124)⟩,⟨⟨Z546,Z5056,Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z6404 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z7533,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨(R Z720 u80 80),Z5531,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1723,Z6586,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z7822,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4745 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z6018,Z1138,Z1138⟩,⟨Z1975,Z6863,Z1975,Z1975⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z4861 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z6196,Z1374,Z1374⟩,⟨Z2220,Z7008,Z2220,Z2220⟩,Z3183⟩,⟨⟨(R u16 Z566 16),(R (R Z5180 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R Z6452 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z7654 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨(R u16 Z787 16),Z5656,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u39 Z1783 39),Z6658,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2552 113),Z3718⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4766 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1172,Z6058,Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z6894,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z497,(R (R Z4903 u8 8) u72 72),Z497,Z497⟩,⟨Z1408,(R Z6248 u88 88),Z1408,Z1408⟩,⟨Z2241,Z7142,Z2241,Z2241⟩,Z3263⟩,⟨⟨(R u16 Z582 16),(R (R Z5300 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1554 29),(R Z6488 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z7734,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3506⟩,⟨⟨(R Z934 u81 81),Z5742,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1833,Z6701,Z1833,Z1833⟩,(R u49 Z2590 49),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3793,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5776 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1847,Z6713,Z1847,Z1847⟩,(R u113 Z2605 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z4773 u8 8) u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1194,Z6066,Z1194,Z1194⟩,⟨(R Z2133 u97 97),Z6903,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2953⟩,⟨⟨Z502,(R (R Z4918 u60 60) u124 124),Z502,Z502⟩,⟨Z1413,Z6260,Z1413,Z1413⟩,⟨Z2247,Z7183,Z2247,Z2247⟩,Z3280⟩,⟨⟨Z594,Z5422,Z594,Z594⟩,⟨(R u29 Z1566 29),Z6500,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7740,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3857,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1024 84),Z5956,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u104 Z1863 104),Z6768,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u120 (R u84 Z2673 84) 120)⟩,⟨⟨Z282,(R (R Z4814 u8 8) u72 72),Z282,Z282⟩,⟨(R u93 Z1292 93),Z6102,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2173,(R Z6959 u88 88),Z2173,Z2173⟩,Z3018⟩,⟨⟨Z528,(R (R Z4999 u60 60) u124 124),Z528,Z528⟩,⟨(R u84 Z1453 84),Z6368,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2289 u124 124),Z7357,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5476,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1624,Z6552,Z1624,Z1624⟩,⟨(R u104 Z2466 104),Z7780,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5992,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z6841,Z1949,Z1949⟩,(R u120 Z2771 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,Z6156,Z1353,Z1353⟩,⟨Z2191,Z6987,Z2191,Z2191⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z555,Z5092,Z555,Z555⟩,⟨(R u93 Z1495 93),Z6416,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z7592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3384⟩,⟨⟨Z750,Z5544,Z750,Z750⟩,⟨(R Z1737 u33 33),Z6630,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2524 49),Z7830,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4751 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z6030,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1996 39),Z6869,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨Z472,(R (R Z4869 u8 8) u72 72),Z472,Z472⟩,⟨Z1389,Z6210,Z1389,Z1389⟩,⟨Z2229,Z7022,Z2229,Z2229⟩,Z3208⟩,⟨⟨(R u16 Z571 16),Z5211,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1528 93),(R Z6466 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z7671 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3488⟩,⟨⟨Z883,Z5671,Z883,Z883⟩,⟨(R (R Z1814 u97 97) u103 103),Z6674,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2557 113),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z969 84),Z5800,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u104 Z1851 104),(R Z6719 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z6078,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R Z6920 u88 88),Z2150,Z2150⟩,Z2978⟩,⟨⟨Z507,(R (R Z4934 u60 60) u124 124),Z507,Z507⟩,⟨Z1425,Z6274,Z1425,Z1425⟩,⟨Z2257,Z7251,Z2257,Z2257⟩,(R u120 Z3298 120)⟩,⟨⟨Z601,Z5434,Z601,Z601⟩,⟨(R u93 Z1580 93),Z6516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7752,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1031 84),Z5964,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1880 45),(R Z6819 u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z294 u72 72),(R (R Z4819 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R Z6122 u88 88),Z1307,Z1307⟩,⟨Z2177,Z6966,Z2177,Z2177⟩,Z3042⟩,⟨⟨Z536,(R (R Z5009 u60 60) u124 124),Z536,Z536⟩,⟨(R u29 Z1483 29),Z6380,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2294 u124 124),Z7382,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5500 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6564,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z7786,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4736 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,Z6004,Z1107,Z1107⟩,⟨Z1960,Z6847,Z1960,Z1960⟩,Z2777⟩,⟨⟨(R Z352 u103 103),(R (R Z4852 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,Z6178,Z1357,Z1357⟩,⟨Z2209,Z6995,Z2209,Z2209⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z559,(R (R Z5099 u60 60) u124 124),Z559,Z559⟩,⟨(R u93 Z1499 93),Z6430,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z7629,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3422⟩,⟨⟨(R Z774 u80 80),(R (R Z5578 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1759 u97 97),Z6638,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2529 49),Z3682⟩⟩,⟨⟨⟨Z150,(R (R Z4756 u8 8) u72 72),Z150,Z150⟩,⟨Z1152,Z6040,Z1152,Z1152⟩,⟨(R (R u39 Z2002 39) u40 40),Z6875,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u120 (R u104 Z2880 104) 120)⟩,⟨⟨Z485,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z485,Z485⟩,⟨Z1393,Z6224,Z1393,Z1393⟩,⟨Z2233,Z7030,Z2233,Z2233⟩,Z3234⟩,⟨⟨Z575,(R (R Z5255 u60 60) u124 124),Z575,Z575⟩,⟨(R u93 Z1532 93),(R Z6474 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z7694,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5714 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1820,Z6682,Z1820,Z1820⟩,(R u49 Z2577 49),Z3738⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z979,(R (R Z5866 u60 60) u124 124),Z979,Z979⟩,⟨(R u104 Z1855 104),Z6725,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2628⟩,⟨⟨(R u65 Z233 65),(R (R Z4800 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6084,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2157,Z6946,Z2157,Z2157⟩,Z2991⟩,⟨⟨Z511,Z4961,Z511,Z511⟩,⟨Z1440,Z6292,Z1440,Z1440⟩,⟨(R Z2268 u60 60),Z7273,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u120 Z3305 120)⟩,⟨⟨Z611,Z5448,Z611,Z611⟩,⟨(R u93 Z1590 93),Z6532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z7758,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5976,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1917 109),(R Z6824 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2731⟩,⟨⟨(R Z299 u72 72),(R (R Z4828 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1323,Z6132,Z1323,Z1323⟩,⟨Z2182,(R Z6975 u88 88),Z2182,Z2182⟩,(R Z3047 u124 124)⟩,⟨⟨Z543,(R (R Z5044 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1487 93),Z6396,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R Z7503 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3353⟩,⟨⟨Z715,Z5522,Z715,Z715⟩,⟨(R (R Z1657 u80 80) u88 88),Z6580,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z7818,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4740 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,Z6012,Z1119,Z1119⟩,⟨(R u104 Z1966 104),Z6853,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4857 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R Z6188 u88 88),Z1368,Z1368⟩,⟨Z2214,Z7003,Z2214,Z2214⟩,Z3179⟩,⟨⟨Z563,(R (R Z5145 u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1504 29),Z6444,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,(R Z7646 u88 88),Z2329,Z2329⟩,Z3451⟩,⟨⟨(R u16 Z781 16),(R (R Z5605 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1763 u97 97),Z6652,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2549 113),Z3708⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4761 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1160,Z6052,Z1160,Z1160⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6887,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z491,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z491,Z491⟩,⟨Z1402,Z6238,Z1402,Z1402⟩,⟨Z2238,Z7106,Z2238,Z2238⟩,Z3258⟩,⟨⟨Z579,(R (R Z5274 u60 60) u124 124),Z579,Z579⟩,⟨(R u93 Z1536 93),(R Z6482 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z7725,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3501⟩,⟨⟨(R u84 Z923 84),Z5737,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1827,Z6692,Z1827,Z1827⟩,(R u49 Z2587 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),(R Z5907 u88 88),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1859,Z6745,Z1859,Z1859⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z268 u8 8),(R (R Z4806 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1255 29),Z6092,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z6952,Z2165,Z2165⟩,(R Z2996 u124 124)⟩,⟨⟨Z518,Z4968,Z518,Z518⟩,⟨Z1445,(R Z6356 u88 88),Z1445,Z1445⟩,⟨Z2275,(R Z7334 u88 88),Z2275,Z2275⟩,Z3317⟩,⟨⟨(R Z616 u80 80),(R (R Z5461 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1594 93),Z6544,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z7762,Z2435,Z2435⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R Z5984 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6836,Z1943,Z1943⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z321 u8 8),(R (R Z4836 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1345,Z6146,Z1345,Z1345⟩,⟨Z2186,(R Z6981 u88 88),Z2186,Z2186⟩,Z3051⟩,⟨⟨Z547,Z5058,Z547,Z547⟩,⟨(R u93 Z1491 93),Z6408,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z7534,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩,⟨⟨(R Z721 u80 80),Z5532,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1733 u33 33),Z6588,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2515 113),Z7823,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4746 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z6020,Z1140,Z1140⟩,⟨(R u39 Z1989 39),Z6864,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u120 Z2822 120)⟩,⟨⟨Z455,(R (R Z4862 u8 8) u72 72),Z455,Z455⟩,⟨Z1377,Z6198,Z1377,Z1377⟩,⟨Z2222,Z7016,Z2222,Z2222⟩,Z3195⟩,⟨⟨Z567,Z5181,Z567,Z567⟩,⟨(R u29 Z1508 29),(R Z6454 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z7655 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨(R u16 Z789 16),(R (R Z5660 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1789 u33 33),Z6660,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2553 113),Z3719⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4767 u8 8) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1174,Z6060,Z1174,Z1174⟩,⟨(R u109 Z2115 109),Z6895,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z498,Z4904,Z498,Z498⟩,⟨Z1409,Z6252,Z1409,Z1409⟩,⟨Z2242,Z7153,Z2242,Z2242⟩,Z3264⟩,⟨⟨(R u16 Z583 16),(R (R Z5310 u60 60) u124 124),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1555 29),(R Z6492 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z7735,Z2382,Z2382⟩,Z3527⟩,⟨⟨Z936,(R (R Z5744 u60 60) u124 124),Z936,Z936⟩,⟨Z1834,Z6704,Z1834,Z1834⟩,(R u49 Z2591 49),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27560 ok27560)
