import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662549) (lf 135251742343216) (lf 57349)) (node (lf 119309428007049) (lf 900815593925050414) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642742935) (lf 954857690277511212) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 828753601303609382) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7305658333200028598407) (lf 3195149) (lf 8707836070477622345764) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 7379409277394614468624) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548469) (lf 1008900880974053420) (lf 1548469) (lf 1548469)) (node (lf 1810645) (lf 936831194992132104) (lf 1810645) (lf 1810645))) (node (node (lf 96216999387275) (lf 3547567) (lf 7969885253729721565240) (lf 96216999387275)) (node (lf 97318390243469) (lf 11275534360) (lf 97318390243469) (lf 97318390243469)) (node (lf 118210990497927) (lf 8265105220901695832128) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 130851279847436) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670533) (lf 3309943) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766673) (lf 12215091254) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966907023) (lf 792718756098211854) (lf 14966907023) (lf 14966907023)) (node (lf 15906726061) (lf 9002983966861419020308) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1335435) (lf 16577781975) (lf 134153572876356) (lf 1335435)) (node (lf 990895282651873428) (lf 1080971125838446656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107974313) (lf 12080971828) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332377) (lf 882806692436803640) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110512261111943) (lf 3490073) (lf 882796795020214310) (lf 110512261111943)) (node (lf 97318121824393) (lf 8855211853688846254096) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 8855337970971087274030) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922204) (lf 7305649318299359805448) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1187857) (lf 3457357) (lf 9002902928456405270596) (lf 1187857)) (node (lf 25841409253391) (lf 864774696439644184) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101460469257547055112) (lf 16107044940) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798631) (lf 8707836057283482812428) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 107212853936152) (lf 47832447049751) (lf 47832447049751)) (node (lf 16308936883) (lf 1008922875233304660) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898621072) (lf 891797948303196180) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1080995317913796782) (lf 936839992024809494) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 9463472261) (lf 135256306679992) (lf 1704064) (lf 9463472261)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 12953526441) (lf 117659019165772) (lf 12953526441) (lf 12953526441)) (node (lf 123709622395033) (lf 1098987171132375110) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1006739467) (lf 3309863) (lf 7969822198936891752496) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 7896107262643771342864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115624272048) (lf 105565196386356) (lf 106115624272048) (lf 106115624272048)) (node (lf 843843) (lf 936856483759947784) (lf 843843) (lf 843843))) (node (node (lf 114910844559497) (lf 3440993) (lf 972891882009591878) (lf 114910844559497)) (node (lf 7010555477762724118670) (lf 774706007795662878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 882790748243132424) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 129751902421006) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782210711) (lf 1278019) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593222676) (lf 8855211861385427648542) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 1071941933532561430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 1062963871335940118) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1543626759) (lf 3195139) (lf 8707610890496253411364) (lf 1543626759)) (node (lf 125906229502117) (lf 7379382255796850196496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564851) (lf 7379508371979579588652) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1108016360619688046) (lf 1810635) (lf 1810635))) (node (node (lf 95117487743109) (lf 3359031) (lf 114361021497392) (lf 95117487743109)) (node (lf 1417261) (lf 954848893110747160) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 8855337975369133785142) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851))) (node (node (lf 46732801155093) (lf 3342701) (lf 1099008065410072684) (lf 46732801155093)) (node (lf 62126769446929) (lf 94568469594156) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928551661581) (lf 828747552983023628) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 972855593428254734) (lf 1925227) (lf 1925227))) (node (node (lf 48929945329673) (lf 105564391891008) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424645268) (lf 105563719991326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 16510050422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 286739) (lf 2007221) (lf 13960151096) (lf 286739)) (node (lf 972878684850667656) (lf 13087653934) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 864786797241565230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 972868789379727398) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133852274697) (lf 3211535) (lf 1062939680603734052) (lf 40133852274697)) (node (lf 127005338427527) (lf 783718703803252752) (lf 127005338427527) (lf 127005338427527)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 101164197019656) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731956871) (lf 3260741) (lf 1062963873617641528) (lf 9731956871)) (node (lf 130303739076749) (lf 6641611576436974796824) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 131954281152576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 7231916387398939181068) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607913) (lf 1008911880117026880) (lf 132504104607913) (lf 132504104607913)) (node (lf 1071971074081079438) (lf 114359612325902) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906676909) (lf 96767089967126) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7158066364012550996100) (lf 1112522164304265398) (lf 118760544075846) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 1080973874818842696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 12215189558) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210438467608) (lf 1071957876786708536) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110512261111941) (lf 3473695) (lf 114360350408742) (lf 110512261111941)) (node (lf 128104447402121) (lf 7379481334988652527632) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806208975238779568176) (lf 11677564974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890961617) (lf 738665114269679624) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 26939175837705) (lf 3424597) (lf 1062963874422947908) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 105563317338136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 6493920524759159963662) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 10201096216) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 15033663584) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1071941933398343700) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 9002803823975835500566) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 10000375941) (lf 134155989614776) (lf 130857453863016) (lf 10000375941)) (node (lf 1466531) (lf 14362001475) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 14228455508) (lf 516157) (lf 516157)) (node (lf 778333) (lf 127557308735592) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3391789) (lf 9076626843361478115376) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 9664299024) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581699) (lf 12080218164) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 882780302345797640) (lf 1892581) (lf 1892581))) (node (node (lf 936845489248256136) (lf 3539297) (lf 9002983994349209714758) (lf 936845489248256136)) (node (lf 8781505959783715618958) (lf 86871888199710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 1071941932593037320) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145191) (lf 6493992582353198022670) (lf 16175145191) (lf 16175145191))) (node (node (lf 7896026205551489900690) (lf 783715955963707422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 95668115193886) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 11141341222) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057856721) (lf 114359276666902) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4764917767) (lf 3293443) (lf 8707655926492527198244) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 711654512695427088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 7969624018563054534664) (lf 1826971) (lf 1826971))) (node (node (lf 702640716170477700) (lf 3211577) (lf 9002983982254581809200) (lf 702640716170477700)) (node (lf 59926672416781) (lf 7895918115857467949080) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 116560447045686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1098953084459974664) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657363) (lf 3342703) (lf 8707908156658962727000) (lf 86321931657363)) (node (lf 106114751783085) (lf 11544002604) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249124504285601153036) (lf 114359612309516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726091) (lf 936831195797438484) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988180) (lf 131954482937968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 65424767508503) (lf 1080950779504328734) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 792723704772952100) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 11006902308) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204357) (lf 16443547861) (lf 130854232637496) (lf 1204357)) (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 1008901985317683246) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1107976778201088038) (lf 1777753) (lf 1777753))) (node (node (lf 9740205143286557491204) (lf 3457297) (lf 8707655927592038826022) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 963862688898400272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 118756383326216) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 3211591) (lf 8781623057767711047736) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 95667712540696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 936849886958518284) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 774708755769425936) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 963880281889751112) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101206729) (lf 85221681659918) (lf 15101206729) (lf 15101206729)) (node (lf 13503521126143666995246) (lf 13959872534) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 2483101701) (lf 16577798361) (lf 135253218738246) (lf 2483101701)) (node (lf 105014031999119) (lf 116553870311491) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416639129) (lf 12886278208) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1044942876092203076) (lf 14564384969) (lf 14564384969))) (node (node (lf 110512261243017) (lf 3227941) (lf 972868787567788070) (lf 110512261243017)) (node (lf 101716168319113) (lf 95667175669776) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806492703664705568816) (lf 117659421818926) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123709958095056) (lf 792708309798223880) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 97316511015053) (lf 3424599) (lf 8781623064364780814404) (lf 97316511015053)) (node (lf 105015240155303) (lf 109961363914776) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 698134917183275016) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 94568940011564) (lf 100615582834823) (lf 100615582834823)) (node (lf 64324987412501) (lf 819747501761806366) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 738675561106538518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186217) (lf 828744803398647830) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13221666949) (lf 16376496348) (lf 135255768875116) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 15033983072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1007677) (lf 15033761888) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 13959913600) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3522861) (lf 8707746005082144538672) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 131951059927056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 891787501600555016) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 3211625) (lf 1071965571556163654) (lf 12013707411)) (node (lf 26941189365777) (lf 109962438344776) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262138234951729288) (lf 698136016963354636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 6789194530728616263694) (lf 16175145189) (lf 16175145189))) (node (node (lf 1253401) (lf 1080953531370700830) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 13288824902) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 972859991474765846) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 7969876235535350530084) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 810733704497758224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 999920077649821850) (lf 6789068426640514777096) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 774704907479523460) (lf 3522875) (lf 1107982273947287600) (lf 774704907479523460)) (node (lf 90673421238059478307651596) (lf 810740302104395800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736550504451858498) (lf 8855337980866691924032) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 91268860657676) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525670547) (lf 3178869) (lf 9003083083436616695896) (lf 117108525670547)) (node (lf 97318524493969) (lf 11678220334) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027415695) (lf 1098963530625744908) (lf 14027415695) (lf 14027415695)) (node (lf 1941613) (lf 13959856148) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462613) (lf 878307491996762156) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 972867689868099620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675403390463279156) (lf 118758396592166) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1204359) (lf 1684411689229664310) (lf 13960249412) (lf 1204359)) (node (lf 103914386137229) (lf 954868685058244672) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542169) (lf 900818892795478068) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 114361021718576) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 92918464454791) (lf 3211543) (lf 936856485773213734) (lf 92918464454791)) (node (lf 101716168335525) (lf 6641602564839673528336) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575599) (lf 100067235512366) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 134149546344456) (lf 1843297) (lf 1843297))) (node (node (lf 10671480967) (lf 3342663) (lf 1071957874974769208) (lf 10671480967)) (node (lf 26941189349391) (lf 7896017195049270280216) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745221) (lf 14227767372) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 7969885229540465754124) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836387863) (lf 1080953530431176720) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 116558702215244) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 747682760227078164) (lf 15101206673) (lf 15101206673)) (node (lf 132507192058031) (lf 10067378198) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630618117) (lf 16443580601) (lf 15839395948) (lf 4630618117)) (node (lf 999903581552459918) (lf 1597516) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101716973658265) (lf 1008916278968844360) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622493337) (lf 114362498113606) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7379454317793297612932) (lf 3162407) (lf 1071947979370119206) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 7379562399781945344016) (lf 128105521225897) (lf 128105521225897)) (node (lf 869299194305118384) (lf 7379517383576880857140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 7969822176946659196936) (lf 876645) (lf 876645))) (node (node (lf 114910844559503) (lf 3391835) (lf 1062957272789778500) (lf 114910844559503)) (node (lf 131404458762415) (lf 116558433779736) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035269) (lf 10402988040) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 108861181181966) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532435) (lf 109964250284104) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864341) (lf 963862689837924382) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 891797948437413910) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323242032) (lf 936857584211116054) (lf 13577380161132323242032) (lf 13577380161132323242032)))) (node (node (node (lf 1006706695) (lf 134156258083004) (lf 135256305746036) (lf 1006706695)) (node (lf 95119098552453) (lf 756688309945827344) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 1071984265065775208) (lf 1007691) (lf 1007691))) (node (node (lf 86321394720907) (lf 3244337) (lf 7969885249331675054128) (lf 86321394720907)) (node (lf 11745452171) (lf 810733705034629144) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 7822284278442500816950) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 114358337142792) (lf 1892515) (lf 1892515))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 1071975472529522776) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 783720903631814700) (lf 62125695688721) (lf 62125695688721)) (node (lf 5167996939) (lf 738675560435449868) (lf 5167996939) (lf 5167996939)) (node (lf 16175145129) (lf 7969822180245194080270) (lf 16175145129) (lf 16175145129))) (node (node (lf 31337759301641) (lf 107213927809068) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 15570526312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 1071939183277096982) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 13355835527) (lf 3227913) (lf 7969885242734605287460) (lf 13355835527)) (node (lf 100617059377319) (lf 10470162448) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559197) (lf 8855337969871575646252) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 8559955857719852957704) (lf 6241820749) (lf 6241820749))) (node (node (lf 25840603766799) (lf 3440961) (lf 8707746009480191049784) (lf 25840603766799)) (node (lf 130304007577771) (lf 954855490180513816) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430052551) (lf 12885524544) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 13959790604) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190661) (lf 3211639) (lf 1099008060041363564) (lf 99516071190661)) (node (lf 132503030849681) (lf 1080962877085319220) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040845521) (lf 698140415144149006) (lf 16040845521) (lf 16040845521)) (node (lf 110016382146554406048989228) (lf 9933160468) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007063) (lf 1080971124496269356) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 810742502201393196) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1107975678689460260) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675403389523623988) (lf 108863462883376) (lf 1675403389523623988) (lf 1675403389523623988)))))) (node (node (node (node (node (lf 90117) (lf 16443662517) (lf 11812208688) (lf 90117)) (node (lf 972861642219094152) (lf 900815587818102830) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135801968320663) (lf 963864889532268588) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1122313) (lf 3244301) (lf 8781623046772594769956) (lf 1122313)) (node (lf 127004935774343) (lf 8855148803294062952464) (lf 127004935774343) (lf 127004935774343)) (node (lf 12684992669) (lf 11543347244) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 675614719486377992) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731956875) (lf 3178821) (lf 8707755016679445807160) (lf 9731956875)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503909063) (lf 8855401031261475225664) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 135249326424076) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136348821) (lf 3342711) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 900825489059938368) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040648847) (lf 828747553117241358) (lf 16040648847) (lf 16040648847)) (node (lf 16175177957) (lf 972858891963138068) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1597579) (lf 16577781943) (lf 135253084520516) (lf 1597579)) (node (lf 990895282651873420) (lf 12886237248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717107974297) (lf 864791195288076342) (lf 101717107974297) (lf 101717107974297)) (node (lf 48933972287513) (lf 891813891691561016) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 84122371432581) (lf 3359007) (lf 891803994274971686) (lf 84122371432581)) (node (lf 128104984289447) (lf 94567664025616) (lf 128104984289447) (lf 128104984289447)) (node (lf 864796144030826654) (lf 109962840309806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585337444088922200) (lf 7969732104954111623176) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 9346855575561) (lf 3490125) (lf 891820486949388356) (lf 9346855575561)) (node (lf 34637770711055) (lf 7822284261949826400280) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614661) (lf 117661971955796) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 972854493916626956) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546404981246148614) (lf 734173610880778264) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 1080980469271363668) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 114359612375060) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 6789194535126662774806) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10000343173) (lf 135256306548920) (lf 127557845188696) (lf 10000343173)) (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 12953526425) (lf 1376332) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 1107994370387132486) (lf 15101272217) (lf 15101272217))) (node (node (lf 2885804043) (lf 3326247) (lf 8707691961886615994416) (lf 2885804043)) (node (lf 8560081976655523119240) (lf 8855337954478412857360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115490054320) (lf 8855337974269622157364) (lf 106115490054320) (lf 106115490054320)) (node (lf 843811) (lf 7969876220142187741192) (lf 843811) (lf 843811))) (node (node (lf 792713258540826760) (lf 3473761) (lf 1044949476047650886) (lf 792713258540826760)) (node (lf 8781505959783715651750) (lf 783713207050420254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 891797947497889800) (lf 128107668971721) (lf 128107668971721)) (node (lf 1621353597059760200) (lf 130851414065166) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782145159) (lf 1597596) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 1098963531296833558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 1071971070590697494) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 7231916400593078714404) (lf 2617368583)) (node (lf 125906229436549) (lf 7822104113566684741648) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564843) (lf 810742496027377708) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 130852286627950) (lf 1810587) (lf 1810587))) (node (node (lf 95118293082253) (lf 3408183) (lf 8560262124484747264048) (lf 95118293082253)) (node (lf 59926403964965) (lf 1008892088639291416) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026937276696404162) (lf 109963377180726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8929278100447367282850) (lf 1062924287440945160) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801122309) (lf 3162479) (lf 130855843397742) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 954857689472204844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12249124504285601153092) (lf 828739305504964620) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449976939) (lf 8781713106670514438158) (lf 7449976939) (lf 7449976939))) (node (node (lf 48932092846101) (lf 107215269986368) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 16509788278) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 13959987236) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443547861) (lf 118759604551736) (lf 77978150488493595035746308)) (node (lf 972878684850651272) (lf 954862087988478004) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 900815594260594734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1044926383417786406) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9739988966106397196292) (lf 3244303) (lf 1071946879858491428) (lf 9739988966106397196292)) (node (lf 127005875298439) (lf 864783497096069136) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 107761266884616) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938927759) (lf 3293509) (lf 1098992670636671032) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 6715398552731947221016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 13422395464) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 936845488911941644) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030800529) (lf 1080969474155085888) (lf 132503030800529) (lf 132503030800529)) (node (lf 1071978771065159822) (lf 972862741193359374) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1080994218402152620) (lf 101165136543766) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1089541) (lf 16577896681) (lf 127556637229126) (lf 1089541)) (node (lf 10551960965571011592206) (lf 13422362659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526455) (lf 900825489865244736) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 891820488761327684) (lf 14564384981) (lf 14564384981))) (node (node (lf 92919001391241) (lf 3522847) (lf 8707836071577133973542) (lf 92919001391241)) (node (lf 101716705222821) (lf 7895990169053459496976) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241712) (lf 7896161322331974303790) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1013431976714764496) (lf 747672313524437000) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225005488064806924) (lf 3539285) (lf 1098992671441977412) (lf 1225005488064806924)) (node (lf 97318524510375) (lf 7822320290746845429784) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013063) (lf 131955757547606) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 82472901722126) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 13087473688) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579237) (lf 16107405424) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 85222084313108) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 792716006379618326) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11074117765) (lf 1007731) (lf 134155988795496) (lf 11074117765)) (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 1008923975550238806) (lf 499763) (lf 499763)) (node (lf 761939) (lf 130855843618926) (lf 761939) (lf 761939))) (node (node (lf 11476787339) (lf 3440941) (lf 828759097049808944) (lf 11476787339)) (node (lf 1400875) (lf 116557896908816) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 936857583271591944) (lf 1925349) (lf 1925349))) (node (node (lf 936845489248239752) (lf 3162467) (lf 972886379753832518) (lf 936845489248239752)) (node (lf 8781505959233624260750) (lf 10604478494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769540) (lf 1098963530357309448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 7969732108252646506510) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026202252887867526) (lf 810737553727979550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 11812429872) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057856689) (lf 8707836062781040951318) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 792723702961012772) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 92369446895632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1400987) (lf 819749695282135084) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 639585922467348488) (lf 1728715) (lf 1728715))) (node (node (lf 774698310208405636) (lf 3277113) (lf 972874285125926960) (lf 774698310208405636)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276495052932) (lf 117659958689846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190675) (lf 3457393) (lf 8781713147352444665944) (lf 99516071190675)) (node (lf 97318524526737) (lf 864786796436258862) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124504285601103884) (lf 972862741059141644) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 101165002326036) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988168) (lf 1376419) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 30239992635415) (lf 10603823134) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 828752501791981604) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1335429) (lf 16443547829) (lf 135252279214136) (lf 1335429)) (node (lf 1302683) (lf 13087719478) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 11678318638) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 91269868027942) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9740205143287027277830) (lf 3522833) (lf 8781442903887011250214) (lf 9740205143287027277830)) (node (lf 8486322021408760414342) (lf 1080956279210246160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 7822239238048180518958) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 127552476479496) (lf 1827031) (lf 1827031))) (node (node (lf 10671480971) (lf 3227975) (lf 972878683172438072) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 6715425574329711493144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 131954818023496) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 7305793435686459179020) (lf 7986815079) (lf 7986815079))) (node (node (lf 17044108140563) (lf 774698305241579536) (lf 17044108140563) (lf 17044108140563)) (node (lf 8855301943827497320592) (lf 1008916278163537992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948553) (lf 698140415546802196) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 118757322850326) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630585349) (lf 16577798329) (lf 13288603718) (lf 4630585349)) (node (lf 855771350710796430) (lf 116561319460940) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703145) (lf 109962437689416) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 1071964473856475204) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 6198790635083801870468) (lf 3260709) (lf 8781713119864653971494) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 8855247882485865283600) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806492703664571351088) (lf 123156980039726) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 123709958062288) (lf 7231952413996934955016) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 114908697059469) (lf 3211609) (lf 9002983993249698086980) (lf 114908697059469)) (node (lf 97318524477583) (lf 954846689524023320) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 698136016694919176) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 91268994875406) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879239) (lf 107214061928494) (lf 118207768879239) (lf 118207768879239)) (node (lf 33538930286629) (lf 864783498035593246) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 747682760361295894) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 936856484699471894) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221798021) (lf 16376496316) (lf 15838740588) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 16107462768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 516139) (lf 16107503728) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1044953871208480856) (lf 1007711) (lf 1007711))) (node (node (lf 42334217707533) (lf 3359023) (lf 8781532981377116962864) (lf 42334217707533)) (node (lf 11745468587) (lf 711654513232298008) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 131953475846196) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 972891877848842248) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3228009) (lf 1098987169320435782) (lf 14161191059)) (node (lf 62125695688749) (lf 116559508111444) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443769480) (lf 698139315498287116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 9076590795872761413646) (lf 15638241481) (lf 15638241481))) (node (node (lf 13745439023113) (lf 10940039198) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 98966650126366) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 1704091) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587504) (lf 8781713111068560949270) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 8707745998485074772004) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 819740903752515600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 7231790284410349322248) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3350935) (lf 7305793459875714990136) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 864783497632940056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12027664485213765386246) (lf 109964048269376) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 96766418878476) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657349) (lf 3195253) (lf 9076870059731589120088) (lf 86321931657349)) (node (lf 132503030849705) (lf 900818891990171700) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966988999) (lf 1107970729880502284) (lf 14966988999) (lf 14966988999)) (node (lf 59930564993069) (lf 127553281785876) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119307280507029) (lf 900814488306286627) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 1044925283906158628) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675403390463148084) (lf 135251071254566) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 1335431) (lf 13798700558169410289718) (lf 118760409858116) (lf 1335431)) (node (lf 121506572181645) (lf 954870336271843392) (lf 121506572181645) (lf 121506572181645)) (node (lf 1405154423445291032) (lf 954862088324022324) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348761) (lf 972874286937866288) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110510650499207) (lf 3326231) (lf 7969876236634862157862) (lf 110510650499207)) (node (lf 92919941079177) (lf 7084324422609508073488) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575583) (lf 7896071250339426730030) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695256) (lf 135249057988616) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745222791) (lf 3457353) (lf 936857587298123844) (lf 11745222791)) (node (lf 26941189316623) (lf 98966247473176) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166948361) (lf 1080981565829988428) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 891789700623810572) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447000599) (lf 10939924496) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 117658213859404) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 792718756500865044) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 6493992586751244533782) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2483200005) (lf 16443449529) (lf 15973613678) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 963886879429279828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416622761) (lf 1080973873006903368) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 972886381565771846) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793767399558) (lf 3211559) (lf 7231952435987167510576) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 8855301925681393827856) (lf 128104984289417) (lf 128104984289417)) (node (lf 869299194305118384) (lf 100067638165556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942181) (lf 8707691939896383438856) (lf 942181) (lf 942181))) (node (node (lf 97316510998665) (lf 3318163) (lf 9003083072441500418116) (lf 97316510998665)) (node (lf 96218744414351) (lf 117657945423896) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 738675560167014408) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 13959806990) (lf 1908841) (lf 1908841))) (node (node (lf 118209782145171) (lf 10940022860) (lf 118209782145171) (lf 118209782145171)) (node (lf 64324987297813) (lf 11275583518) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 114359612391446) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132188991536) (lf 891795198181949462) (lf 13577380161132188991536) (lf 13577380161132188991536)))) (node (node (node (lf 1543577607) (lf 70926084087873) (lf 16375611508) (lf 1543577607)) (node (lf 99517145063557) (lf 6346364587667236257808) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548467) (lf 8855220876281263800364) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 1099005862830047336) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3391797) (lf 9002902917461288992816) (lf 95117487743115)) (node (lf 15772016811) (lf 864776900563173400) (lf 15772016811) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 7896071254737473241142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 8707836055084459556872) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 3195245) (lf 1098997070293794904) (lf 1220629)) (node (lf 35737416605713) (lf 810742501396086828) (lf 35737416605713) (lf 35737416605713)) (node (lf 1925323) (lf 747682759690207244) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 882783600880680974) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 48929945346057) (lf 95668787241006) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 7379562407478526738462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 15838961772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 1098960781041369110) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208417415) (lf 3260681) (lf 8707755005684329529380) (lf 11208417415)) (node (lf 96218610196615) (lf 756691608480759824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581245) (lf 109962706092076) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 9002677715489687502856) (lf 15101305045) (lf 15101305045))) (node (node (lf 81604190059559036492267526) (lf 3473729) (lf 8781532985775163473976) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 963862689435271192) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503794375) (lf 7896161332227578953792) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 118756651761676) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235077) (lf 3228023) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766697) (lf 12080873524) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966988943) (lf 10403037198) (lf 14966988943) (lf 14966988943)) (node (lf 13429720636300764741676) (lf 936845489448812564) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094446217) (lf 11544059948) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 864785697729937452) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 90170356400164) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007283) (lf 13960085552) (lf 2007283) (lf 2007283)))))) (node (node (node (node (node (lf 286727) (lf 2007269) (lf 107764488110136) (lf 286727)) (node (lf 972878684850667668) (lf 900827139535339566) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010591510958326464662) (lf 11544100908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 891803996086911014) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13745036271623) (lf 3293453) (lf 972867688056160292) (lf 13745036271623)) (node (lf 100617059360903) (lf 86871082516496) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548461) (lf 116559775957036) (lf 1548461) (lf 1548461)) (node (lf 1810589) (lf 90169080578056) (lf 1810589) (lf 1810589))) (node (node (lf 87420906365063) (lf 3195205) (lf 891813889879621688) (lf 87420906365063)) (node (lf 103915728511117) (lf 7822194189957278826520) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036103) (lf 117660629778496) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 9396289548) (lf 15906676901) (lf 15906676901))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 105563585871936) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978771065159878) (lf 882790748645785614) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057823917) (lf 1098959681529741332) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1335443) (lf 16577650871) (lf 13154385988) (lf 1335443)) (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 900819992307105846) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 114361558589496) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92918464454789) (lf 3408159) (lf 972891879862108198) (lf 92918464454789)) (node (lf 101716168335497) (lf 6715398548333900709904) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581121) (lf 954858784151928878) (lf 1581121) (lf 1581121)) (node (lf 1585337444088905816) (lf 8707601867903835865096) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 26939175854093) (lf 3539277) (lf 972891881875374148) (lf 26939175854093)) (node (lf 61027123585063) (lf 7896071238244798824472) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502125765) (lf 123159530176596) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 8781713105571002810380) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 954852741401444376) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308953267) (lf 14228357204) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 972862741596012564) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 7231916392896497319958) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074084997) (lf 1108019664322756792) (lf 135254426697816) (lf 11074084997)) (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 12416524441) (lf 963886879764824148) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 108862054072390) (lf 14564270233) (lf 14564270233))) (node (node (lf 9597722763) (lf 3309867) (lf 8781478938181588418608) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 109960827043856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1597507) (lf 109963242962996) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 8707745983091911983112) (lf 942187) (lf 942187))) (node (node (lf 7674638247921714299016) (lf 3490145) (lf 114362497892422) (lf 7674638247921714299016)) (node (lf 8781442908838841073806) (lf 819742004069449758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013001) (lf 114359612276744) (lf 119311039013001) (lf 119311039013001)) (node (lf 1621357445551800392) (lf 135249460641806) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 6715326495144419672198) (lf 92369916772382) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 7895990176750040891422) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 85222218530838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074417) (lf 1098992668354969622) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 7305703376888051138596) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 7895891089861657165840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564827) (lf 7822230229749414133804) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 134150821511284) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3424567) (lf 8707836077074692112432) (lf 95118293049477)) (node (lf 26941055082509) (lf 10470227992) (lf 26941055082509) (lf 26941055082509)) (node (lf 954873085387358340) (lf 1008906378532192310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 9003083039456151584776) (lf 1876069) (lf 1876069))) (node (node (lf 10182836929063844724740) (lf 3244399) (lf 134154378281076) (lf 10182836929063844724740)) (node (lf 11216124835161333678096) (lf 963864888726962220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12249052438445024641036) (lf 882790748511567884) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7181262891) (lf 1098956382994857998) (lf 7181262891) (lf 7181262891))) (node (node (lf 48932092846089) (lf 109962437656643) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772698647) (lf 109961766567966) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1269888) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1106053) (lf 16443547829) (lf 127555697705016) (lf 1106053)) (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 954858789789138990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1071947981182058534) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 79791760533807327459983364) (lf 3375377) (lf 6789194543922755797030) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 900812294115098640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 108860778528776) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671497359) (lf 3342661) (lf 114361558368312) (lf 10671497359)) (node (lf 8707709976289488486564) (lf 7084333434206809341976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964805) (lf 116561655005256) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 7969786150348663422988) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 12886179904) (lf 132504104607889) (lf 132504104607889)) (node (lf 1071978771065127054) (lf 1044920335231418382) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 107762206408726) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 16577896665) (lf 129755660517446) (lf 872488965)) (node (lf 10551960982613777399830) (lf 13422362691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107875993) (lf 954868685393788992) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441764505) (lf 114362363895876) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110511187435657) (lf 3178789) (lf 8781623047872106397734) (lf 110511187435657)) (node (lf 97318121808009) (lf 8264925050528321617936) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806492703664705601592) (lf 116559910174766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714764496) (lf 936845488643506184) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225005488064790536) (lf 3359063) (lf 114362363674692) (lf 1225005488064790536)) (node (lf 97318524510351) (lf 7896107267041817853976) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 131956428636256) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 6493929531958414721038) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985504407) (lf 11275624604) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 774711505488019486) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 10403102742) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 936849887629606934) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221601413) (lf 16443613373) (lf 135255500439656) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 15033720928) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 499755) (lf 1080981569588297814) (lf 499755) (lf 499755)) (node (lf 761931) (lf 134154378502260) (lf 761931) (lf 761931))) (node (node (lf 13624270987) (lf 3457325) (lf 936856486444302384) (lf 13624270987)) (node (lf 3154485291) (lf 117657408552976) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 8855401024664405458996) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3195235) (lf 9003074066341757288518) (lf 1543675923)) (node (lf 1450033) (lf 94569275555884) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 1107970729612066824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 738668412804562958) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551489900678) (lf 819744752982736926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 12349300792) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057660081) (lf 8781623039076013375510) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 7969822192339821985828) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 774704907478728720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295240175770) (lf 7822239236948668891180) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 81372987424776) (lf 1728667) (lf 1728667))) (node (node (lf 774704907479523466) (lf 3359035) (lf 9003074054247129382960) (lf 774704907479523466)) (node (lf 90673421238059478307651620) (lf 774711505085366296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 82472767504396) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235091) (lf 3482023) (lf 9003074076237361938520) (lf 117108257235091)) (node (lf 132503030849709) (lf 95667981221934) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027415751) (lf 1044920335097200652) (lf 14027415751) (lf 14027415751)) (node (lf 16040943819) (lf 107762072190996) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560971784) (lf 1597608) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424633159703) (lf 116558836432926) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 882795697320525860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019665060905138) (lf 108862791794726) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1597573) (lf 16443416757) (lf 12349079608) (lf 1597573)) (node (lf 1269907) (lf 900827140743299136) (lf 1269907) (lf 1269907)) (node (lf 31339772813337) (lf 819754099502661684) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 882802294390292528) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 9740205143287027277828) (lf 3277077) (lf 792724802472640550) (lf 9740205143287027277828)) (node (lf 8486322024707295297670) (lf 11275468816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 8264961095818015064110) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 129751499767816) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745222795) (lf 3260743) (lf 8781713129760258621496) (lf 11745222795)) (node (lf 8707709976289488437388) (lf 7379508360984463310872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166964745) (lf 963886874261880908) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 7969876222341210996748) (lf 7047274567) (lf 7047274567))) (node (node (lf 17044108140551) (lf 864780748316999696) (lf 17044108140551) (lf 17044108140551)) (node (lf 8855301943827497287824) (lf 1080973872201597000) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14027399313) (lf 10403086356) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090799) (lf 127553416003606) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1409392645) (lf 16577667257) (lf 14497218648) (lf 1409392645)) (node (lf 999886538786652302) (lf 123151745384515) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288703129) (lf 954873083440300104) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384921) (lf 1098986071620747332) (lf 14564384921) (lf 14564384921))) (node (node (lf 7379382255801213173892) (lf 3309861) (lf 9003074048749571244070) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691389105) (lf 131953073193006) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844560) (lf 7305739390291907379208) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 97316511015049) (lf 3277145) (lf 972885280242204740) (lf 97316511015049)) (node (lf 131403519221927) (lf 963853888912982040) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 698139315229851656) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 96766553096206) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 98966986522676) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 900812295054622750) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 792718756635082774) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186161) (lf 8707745990788493377558) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 7231862348606289805445) (lf 16376365244) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 16107724912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 417835) (lf 7084333445201925619756) (lf 417835) (lf 417835)) (node (lf 778267) (lf 1071975468972752984) (lf 778267) (lf 778267))) (node (node (lf 9887652990688889487364) (lf 3178801) (lf 9002893910262034235440) (lf 9887652990688889487364)) (node (lf 11611234443) (lf 774704908015599640) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1044949471886901256) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3260777) (lf 1044953874765250648) (lf 12013723795)) (node (lf 35737416622097) (lf 131952670900336) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262142083443753096) (lf 698140415009931276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 792711608333107214) (lf 15638241449) (lf 15638241449))) (node (node (lf 31337759301653) (lf 13087522846) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702322458773) (lf 7084369466302363254814) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1704059) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 9003074039953478221846) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 8781532974780047196196) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 954848892573876240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 7305577260705321746440) (lf 6510321749) (lf 6510321749))) (node (node (lf 17043571204107) (lf 3375425) (lf 936856486981173304) (lf 17043571204107)) (node (lf 90673421238059478307602444) (lf 900812294651969560) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736542807803314182) (lf 954868679756578880) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 101164465455116) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339658901) (lf 3277173) (lf 1071975467160813656) (lf 99516339658901)) (node (lf 106114751783057) (lf 98966516105268) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730823) (lf 85221547442188) (lf 16040730823) (lf 16040730823)) (node (lf 62129722466349) (lf 134150351650836) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094462601) (lf 107213927055404) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 131951999451166) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1071946881670430756) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 11141120038) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597575) (lf 16577880279) (lf 127556503011396) (lf 1597575)) (node (lf 846763051944411276) (lf 1008913531800387648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1405158271937331224) (lf 963869287578779700) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106505241) (lf 1044931880975925296) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92919001325703) (lf 3408153) (lf 8707745999584586399782) (lf 92919001325703)) (node (lf 128104447402149) (lf 7379472327789397770256) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292335) (lf 8855301942174068244526) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 9127854088) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745353871) (lf 3391821) (lf 7969885260326791331908) (lf 11745353871)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 14362001484) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 972891878117277708) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650327059) (lf 13087408144) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282405043) (lf 123155772080204) (lf 12282405043) (lf 12282405043)) (node (lf 132505178546321) (lf 828747553519894548) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040943791) (lf 8707601875600417259542) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630683653) (lf 15638143161) (lf 16376266868) (lf 4630683653)) (node (lf 303139) (lf 963886881576763476) (lf 303139) (lf 303139)) (node (lf 12416622745) (lf 13423149128) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1044943975603830854) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793767399556) (lf 3227943) (lf 7305739412282139934768) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 105562780467216) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115624304824) (lf 864790089602433076) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 8781478916191355863048) (lf 827427) (lf 827427))) (node (node (lf 114908697043081) (lf 3375457) (lf 1071964472044535876) (lf 114908697043081)) (node (lf 105015105872015) (lf 123155503644696) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 747682759421771784) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 118756785979406) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985488007) (lf 116561320050772) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 774706002426953758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 972862741730230294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 972891878788366358) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 16509829238) (lf 2617319431)) (node (lf 125906229469349) (lf 6420151563962208682000) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1108013062084804712) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 3473717) (lf 891809491833110576) (lf 95118293049483)) (node (lf 15771984011) (lf 900805697582202904) (lf 15771984011) (lf 15771984011)) (node (lf 97926681115941660810297348) (lf 105565330604086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 9002983960264349253640) (lf 1925315) (lf 1925315))) (node (node (lf 46730922074131) (lf 3244397) (lf 118761215492184) (lf 46730922074131)) (node (lf 62126769446957) (lf 819749700650844204) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663115) (lf 792718755963994124) (lf 1663115) (lf 1663115)) (node (lf 15638012073) (lf 8707836058382994440206) (lf 15638012073) (lf 15638012073))) (node (node (lf 48932092846103) (lf 107214062026798) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002839869819446395028) (lf 7822284265248361283614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 15973179502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 96768029491236) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 891802894763343908) (lf 13355901063)) (node (lf 127005338443943) (lf 6346391609265000529936) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058221) (lf 954857684640301100) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 666607520231620616) (lf 1843421) (lf 1843421))) (node (node (lf 9961448974183116652550) (lf 3506497) (lf 882806690624864312) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 1008898685709058072) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512007) (lf 8265096213702441074752) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318390276241) (lf 864791194482769974) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040730767) (lf 738675560569667598) (lf 16040730767) (lf 16040730767)) (node (lf 16175177963) (lf 936849887495389204) (lf 16175177963) (lf 16175177963))) (node (node (lf 119307280490633) (lf 13087637548) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 900814494748966956) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 90168544419876) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 118759067680816) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 548871) (lf 2007253) (lf 108863999754296) (lf 548871)) (node (lf 7969822186296669536392) (lf 11678277678) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 819750800967778350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 114360350629926) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 40133315338247) (lf 3162383) (lf 8781713118765142343716) (lf 40133315338247)) (node (lf 127005875364007) (lf 774711504548495376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548445) (lf 8855401020266358947884) (lf 1548445) (lf 1548445)) (node (lf 6510338135) (lf 91268592222216) (lf 6510338135) (lf 6510338135))) (node (node (lf 96216999387271) (lf 3227973) (lf 972891881070067768) (lf 96216999387271)) (node (lf 130304007577741) (lf 94568200896536) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503777927) (lf 123158187999296) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 936838891842076684) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751733905) (lf 954868684588482624) (lf 106114751733905) (lf 106114751733905)) (node (lf 999913480043151502) (lf 891797947900542990) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175177901) (lf 91269531746326) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1597587) (lf 135805189939383) (lf 13960265798) (lf 1597587)) (node (lf 1302559) (lf 954873083104755784) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 963870387090407478) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691760790363645214744) (lf 972878684984377400) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187370117) (lf 3440927) (lf 1098992669428711462) (lf 110511187370117)) (node (lf 128105521160359) (lf 7084333429808762830864) (lf 128105521160359) (lf 128105521160359)) (node (lf 70922862534705) (lf 963865983540887598) (lf 70922862534705) (lf 70922862534705)) (node (lf 123710025179345) (lf 8781388844198808289288) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 26939175854089) (lf 3391829) (lf 1044949475913433156) (lf 26939175854089)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 131955623329876) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 10939990040) (lf 100615582834835) (lf 100615582834835)) (node (lf 8929043885775664726162) (lf 14362574934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1044920335634071572) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 8707655918795945803798) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 13221568645) (lf 135255501242552) (lf 14496563288) (lf 13221568645)) (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 7084382990303170461848) (lf 1008922876038611028) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8265118743802991411352) (lf 118761215713368) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 11476770955) (lf 3375405) (lf 9002839867066505691184) (lf 11476770955)) (node (lf 8560118009301034123400) (lf 954842291477512208) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 1008905279020564532) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936845489248256140) (lf 3514795) (lf 8707836089169320017990) (lf 936845489248256140)) (node (lf 8781505959783715651726) (lf 900806797362266142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 972862740790706184) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551784008) (lf 9530507278) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7895918115861830975622) (lf 774708756708950046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322573477) (lf 8264925058224903012382) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 11007123492) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 1107999867609726998) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 7969786163542802956324) (lf 2617434119)) (node (lf 8412526040113757855906) (lf 83572547584016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 135250333139062) (lf 1827019) (lf 1827019))) (node (node (lf 6346382602072256233604) (lf 3178809) (lf 8781623053369664536624) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 6641539518842936737816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026930679425286276) (lf 12214435894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 1071931486695702536) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 135253889908854) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 1008900885000749100) (lf 97318524526761) (lf 97318524526761)) (node (lf 12249124496039062568972) (lf 891797947766325260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040960235) (lf 82473304375316) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573011789929414664) (lf 123156577935456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424767508519) (lf 954849988058906654) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 747687708499165220) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 135250937036836) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1138821) (lf 16443416757) (lf 129754720993336) (lf 1138821)) (node (lf 253979) (lf 13087703092) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 963865989043896366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1098969578946330662) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9740205138888510980100) (lf 3408145) (lf 936845490656772134) (lf 9740205138888510980100)) (node (lf 8486322024707362447522) (lf 954855489643642896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 7896017207143898185774) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 13959757832) (lf 1843423) (lf 1843423))) (node (node (lf 11745239183) (lf 3162439) (lf 8707836081472738623544) (lf 11745239183)) (node (lf 8707655931444491223180) (lf 8855220865286147522584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 792710508821479436) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 107212853870608) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7084346957107568115856) (lf 954873082634993736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1071978770662473870) (lf 1071941932995690510) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1648379043718709350) (lf 108861718052886) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 1409359877) (lf 16577896633) (lf 134153707094086) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12416639145) (lf 963875884648546368) (lf 12416639145) (lf 12416639145)) (node (lf 15101272279) (lf 972885282054144068) (lf 15101272279) (lf 15101272279))) (node (node (lf 110512261177481) (lf 3195173) (lf 9002983976757023670310) (lf 110512261177481)) (node (lf 128104984289445) (lf 8855220860888101011472) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806492703664705601584) (lf 8855401021365870575662) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709958095064) (lf 7969786148149640167432) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 79724190736521) (lf 3408215) (lf 8707836088069808390212) (lf 79724190736521)) (node (lf 131403519221931) (lf 8855337958876459368472) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 107762542403652) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 675618018021261326) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171548823) (lf 13087604892) (lf 118208171548823) (lf 118208171548823)) (node (lf 64324987412517) (lf 783718704742776862) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 10067337238) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202545) (lf 8707691947592964833302) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 11074183301) (lf 15906611389) (lf 15570305128) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 15033172035) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 499739) (lf 14362673238) (lf 499739) (lf 499739)) (node (lf 778323) (lf 135253890130038) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3506477) (lf 7969876242132420296752) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 123154966773776) (lf 3020251147) (lf 3020251147)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 9002902895471056437256) (lf 1876163) (lf 1876163))) (node (node (lf 10134659219) (lf 3178857) (lf 1062958372301406278) (lf 10134659219)) (node (lf 35737416622125) (lf 98967322066996) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 85221279006728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 6494001589552452780046) (lf 15638257833) (lf 15638257833))) (node (node (lf 7896026205551422750854) (lf 954852741804097566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 7822230222052832739358) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 13154607172) (lf 134704738771141) (lf 134704738771141)) (node (lf 132506789224625) (lf 9002983967960930648086) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 7305793448880598712356) (lf 10134560903)) (node (lf 1368103) (lf 783712106733486096) (lf 1368103) (lf 1368103)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 6051198663690790535176) (lf 1663131) (lf 1663131))) (node (node (lf 774704907278172292) (lf 3391803) (lf 1098975074692530224) (lf 774704907278172292)) (node (lf 90673421184014633310388236) (lf 783718704340123672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47833655336967) (lf 131953610063926) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693637) (lf 90169349013516) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626131) (lf 3539315) (lf 1062968267906056280) (lf 99516339626131)) (node (lf 106114751783081) (lf 1080959578550435886) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040730827) (lf 1071941932861472780) (lf 16040730827) (lf 16040730827)) (node (lf 1071986469458493610) (lf 108861583835156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84122774184073) (lf 864785697394393132) (lf 84122774184073) (lf 84122774184073)) (node (lf 93694038668630720082395158) (lf 8855401012569777553438) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 891802896575283236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 13960003622) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 108864805060676) (lf 1138823)) (node (lf 1269899) (lf 107215269232704) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 864790095776448564) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 891809493645049904) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 84122371432583) (lf 3162391) (lf 7969822193439333613606) (lf 84122371432583)) (node (lf 97318121824421) (lf 6420241635954756255760) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575607) (lf 8855256906177794457646) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 130851011411976) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911367) (lf 3293511) (lf 1062950675720011832) (lf 96217938911367)) (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 1080980466318344268) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 8707745985290935238668) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650343447) (lf 954852740864573456) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827363070096) (lf 13423050824) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16175079633) (lf 738675560972320788) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 135249997512726) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2483134469) (lf 16443580633) (lf 15570960488) (lf 2483134469)) (node (lf 999903581552459926) (lf 622659) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526453) (lf 963880282695057480) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 107762542444612) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454313395251101828) (lf 3326245) (lf 1062940780115361830) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 100065222246416) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171377) (lf 7084369478396991160372) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 936849886690082824) (lf 843877) (lf 843877))) (node (node (lf 114908697059465) (lf 3293529) (lf 9003074065242245660740) (lf 114908697059465)) (node (lf 105015240155279) (lf 10201169944) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013061) (lf 698140414741495816) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 107761669537806) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 109962102800456) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325255864357) (lf 954855490583167006) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 882790749182656534) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084153393) (lf 882787998927192086) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1105927) (lf 15839494332) (lf 15972958318) (lf 1105927)) (node (lf 99517413531813) (lf 702645114417381392) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558540946620442) (lf 7822203208151649861676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 118757658722392) (lf 680011) (lf 680011))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 882802292578353200) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 783712107270357016) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 864791189114060854) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1098992667415445512) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3309929) (lf 1062968273274765400) (lf 14161207443)) (node (lf 62126769446959) (lf 1376412) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663051) (lf 10403020812) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 936849887092736014) (lf 16175145161) (lf 16175145161))) (node (node (lf 48929945346069) (lf 94569275613228) (lf 48929945346069) (lf 48929945346069)) (node (lf 6936804533563976614036) (lf 7379517371482252951582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 14496784472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 1062931984022339606) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 882795695508586532) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 1008892088102420496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 936830095480487944) (lf 6510321741) (lf 6510321741))) (node (node (lf 17043571204103) (lf 3408193) (lf 7969876246530466807864) (lf 17043571204103)) (node (lf 97318390292645) (lf 92369177903128) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 1008911876090331200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525703317) (lf 3342709) (lf 1098997064925085784) (lf 117108525703317)) (node (lf 132504104607919) (lf 1008905283047260212) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027382927) (lf 698139315632504846) (lf 14027382927) (lf 14027382927)) (node (lf 13429734148749317144620) (lf 135249863294996) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 119307280507017) (lf 1080958479508570156) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 783720904437121068) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1098968479434702884) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 107763951239216) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1204363) (lf 16577880247) (lf 129755526299716) (lf 1204363)) (node (lf 990878240020267148) (lf 1080969474624847936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1405158271937314840) (lf 1080962877890625588) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332425) (lf 1071953478740197424) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187370119) (lf 3424537) (lf 8781532975879558823974) (lf 110511187370119)) (node (lf 101716705222823) (lf 7822194185559232315408) (lf 101716705222823) (lf 101716705222823)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976450695256) (lf 7231862342004387381256) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 6420178585566483398790) (lf 3440973) (lf 8707755023276515573828) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 7379562404179991855128) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 15033172044) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 114358605578252) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836371475) (lf 89620667891736) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 1278028) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 882790749048438804) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 738672810851074070) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630814725) (lf 135256306680024) (lf 16510484598) (lf 4630814725)) (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 106115288604825) (lf 116559507521612) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 1071965573368102982) (lf 15101272265) (lf 15101272265))) (node (node (lf 1138699) (lf 3260711) (lf 936849889374437424) (lf 1138699)) (node (lf 6789194545579406164104) (lf 7822320286348798918672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115624304816) (lf 7896071253637961613364) (lf 106115624304816) (lf 106115624304816)) (node (lf 942183) (lf 828737106817253384) (lf 942183) (lf 942183))) (node (node (lf 114910844559501) (lf 3408225) (lf 1098986069808808004) (lf 114910844559501)) (node (lf 131403384938639) (lf 131951596797976) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 828747552714588168) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551800420) (lf 127552879132686) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118208171532423) (lf 1335452) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 7822194193255813709854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1044920335768289302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 1044949472826425366) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 7969741127546529169444) (lf 4764803079)) (node (lf 99517413499013) (lf 7084234350616960499728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1099009161364930670) (lf 1810643) (lf 1810643))) (node (node (lf 86321394720901) (lf 3522869) (lf 972891880533196848) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 85772108136472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 7896107283534492270646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 972852294893371400) (lf 1925283) (lf 1925283))) (node (node (lf 46732801122323) (lf 3309933) (lf 127557308514408) (lf 46732801122323)) (node (lf 62125695672337) (lf 864785696924631084) (lf 62125695672337) (lf 62125695672337)) (node (lf 15772246155) (lf 828739301008433164) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 9076770939857856561166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 31337759285257) (lf 100066832859171) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 7896071241543333707806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 16509747227) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 107763145932836) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 8560262117887677497380) (lf 13356032135)) (node (lf 100616656707719) (lf 6420178585559972954128) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058205) (lf 963864884029259820) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 82472499068936) (lf 15101304989) (lf 15101304989))) (node (node (lf 87420906365067) (lf 3522881) (lf 936857586492817464) (lf 87420906365067)) (node (lf 103915728511141) (lf 1080956279747117080) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 116561118134336) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 129751768203276) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3277175) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833321) (lf 100066027733046) (lf 132503030833321) (lf 132503030833321)) (node (lf 13624729743) (lf 747682759824424974) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873069) (lf 114359142449172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 119309428007061) (lf 900815587817930787) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418967) (lf 94569274900524) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 792724804284579878) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 129754184122416) (lf 16443662517) (lf 16443662517)))))))
set_option maxRecDepth 524288 in
private def p36218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4291ac08f115f22bc919c98910ed254e4a988d992fa2362918c741245f09cc916d18b129d23564c388d4a457132427a9229811e489e487898710e948961698340925326144945223899e14fc02384e8a443002c456898710b9487e11e91c104a9487624684aa89b7131c26d520d899213c2904c8ad23e7261c48751d7847a09428ddc06f016946d603680730b0d464e169846ca0770be423646ad8d1e1ab23f1c7e30ce140b61da86ed0076094a7f6c6eb0a321d0a7c8c41b1172261c4734f3f902a2152078c14f030d03b6076800f01e13cee24f91928be317c434f4f39841e124c0cb822c90df204440086e28c9b1a842f8c4af0ad725144a388fc846f084c11b45678ace19342b544c38d02201c42c44c18be221bc453418f90aa215c3f087010dc506260c48011031d02f62618459098102ee05e800d01753cde03780ba9e6b0144272486390ee2186005886310c13cc606480ea91d70da48da489f930a227a433c6fd09c517fe37f829d0ebd021612283f9054e0a4a003c7ad0e221d12002c05b00ba017c02c8121010e021409485ff000e409c79c8f8f1ff23fb402b8333243240ac12288eb0e1e219c14683f908020ff480380050b2630f2002cdd1000a00041ca8391094a0b8423b841d08da23a417b88631fc222bc793c6ed04a1219e02b9219205600140008297053e3f8480386ed10cd23ae02b92192056091400280011e4e0a4414a9007052e100c7f090310dda1c4c433c74312a225544318867115e23ac128841d05c20bac252902d0f9a0e4a003c05b00b2001c7c885771e553c9e1228f36916f13448f9400780be016400388b71e76475c81d48b7800e01642bb85751e85001e094808700ba016402b80050002001c7fd8f3b1fde0ccc12287372432474c148903707f2100c14b871120123f8c37688b70e8640644a88863115e094c1d483b5076e3dc481e814f00a217540c581f3108d001e042808700ba016402b920d000e3cd479392190aee3cfa793c2450e6e0ccc79f852d05463c9c90a4007a41a021c02e80591e623cd439d84d100ae1cdc8e983f9080615dc00385090bf6211a798d20d010e017402c8f3500ae091439b8f311e6f0a7c1fc82929e630ccc39b873b09a2015c00385090bf6180c4234f27a4120a4a003c2450a56148c79e8f37116e46ec0038f310ac23c9c14b8f41009e0c0c3828268a43717e42845219848a1cac15182908677032c19d811ea42f0e94236521589a214b43948508a42701440c55211a3ee23a249ac867126a189a907c14f039548260da8af49fd7259c47545ff8252016c02e805900ae0f8c7f585ff1e563e1c7c4833323a53fae1f18129010e017402f805900ae001400090271e723fe47f68333048a0a5414686c90da61c3c395829720563f84376874312a2218c457825105c20bac904902c8bff017402c85ff1fde3cd62bb8f328bff0f8c094805900ae474c2ff8ffb06663cea2ffc05707c6474c122873705261344094812100ba017c02c920f1fd6148c28486930bfe3cd42b6857706e635ec338867d0b41483e1f18057048a1cdc14991d3010e0164906833506660a8c14b8f431e7e22dc798520d8252017c02c8f34a417133c1218053005148263e6878aa40f16cc31352058e06138a901d1fb0e8548064a78963930e258a8ffc56d0ae617fc33851fd9b1e19c28fdd1f712a147e6385805309cd242e49d890aa3231f3c8c851f7931222ba8fac3730b4147ce2fd852b0a112cae2db8b2aa3e3054423651ef809e0f540c548b78e221bac002800123761d0c069895904a221b643688b6819f085c06740078b6e001a195c331065611b2003c00700021bac3888743237213728f0c967126922ae2bb8575068d21ce45586a110e62522451d1e111453fae79b8ff706663faa8f6c735052547ae1228294a3d305540e251e7829e07128bfc67f22fd479608e8346a3c7120c11051e1931a24f28efc18102e200a28eec16d02f600a28edce190aee385a8ecc11d05a60d1a110c6830441475e2be8583204d3cd67fd8f350aee3fe28eac6970426047411c51d3848a1cdc14a51d188f212fa483c907110725f444151cf88f612fa8ddc7112375473632286a2a38b08448e251cb82ce242444ac967112925764be895c91bf21cc46f51c9931224128e3c737052524b64c6892c926324fc464c98b119121be4378930a36f08448db51c588f2088a8e1c36f09754706485893b116946fe23b91aca36f1a148db51bd88821d7442351bb800e000437584db0e8646e6482898912a146de243822292d70b4c1a1487190e225aa8dac477097146ce21f84b8a363119c1a551af848e092423651ad85a60c428cec0f306952b0e8ce8ac306b631e28cbc48b232d46ae12b847d061546a60ab8236a34f23dc46dc98b11b5469626984d50ce1468e2d285f0a3430e748cfc2d308fa11b28cec35d06c22a728cdc47f02ea12ca8ccc223043e11fc0c5519787360fc28cac17d0415464e10981ad046d464615c8394a31f1c1c274518d915a462e4c388b891ff21cc47f494b90be252c36348d3931a234a8c4c14f0051461e1098238a30b169c2ed518391ea46064c688a2a2ff120c1114221842205dc11044b384220882258c4b3089212c2352c20f0d12123c11646a38162082a324c6a50c921a8a8bec417091612c28bdc55b0b09) (ReplayFast.packedGroup 6 0x91c065521980ee48628e9c07f23a547e626791f8a69b119c231840689e31c5426492af09e14d2e0d28028a667146499953498e762112199c2a5238d09d638b823f23da09d218ac071048a0a841998290861f0c3c22e8314a68f19842c55345808e134438384e6a6870adc09a80b2a543146495046b98d721cfa9a0c13525754cfe01e92a0881b14cc26885f908194cf632e86610b0d4cee38192eea34312748d053398752062a461c8f311850fce1f9846ca45f08fc003831d245d48c611f831d0f5a48c299bc0470a7e4a5299ac71510bd4cce01e8fed23724a828f6d22d0e85100e122840323d94cc64308910a65f19ac3074293848a0a4c14883f306554b6e12292daa65b16f4995c93f124f262c49352a1898e1bac9505329853e471a993c05d0e864c3498d531789924c5a992c7e30ce2055c2d844dd898e1372991c23f04e9032e3b580caa6431c54487531f8246023a14ac07b048a100c14a531d8e2a13d28e3c245238d4c6e01781e101214c6608a8028a62f179c27b53158f6e1d12954c23f2551471e1fc91c6a6271c5c96353118dd61c443d68740a61f1ba493b52db8e6a4b6a937c87f24de1d02986d26f10fd4c163d98740a51f48cc048498383f64c124bcd2390115253603e928e8b93172433845818b0219c2301c4d100fa180c284489b8576256a363c4a70839002638c8763103625e44c1898911e6253444d86c70012068a4adc7c50ebd16364c4895a8b131624333858ca617011c37e92230c7a02e24bec6f30b761fd2443c987110d25964be89648ef30ba437785610ef14c2645c8362a6071c8c035823f063a4c0a1b2c23f06c94c1e0fe9305808602e2981c76304e61e444b4c8c311e625a2964c6fd0ba24b22476c98d11da115a963c23f258d4c06489832ca56b179c95a52ff8df21d9c3de878a89e7132427952b589924ad297ec5bb18354ad639192b525f70f949664905898e078c48252f983fa010c05a52c380d64b0c9664981848a471a49bd29101f924ce412840a8bc307bc05c45dd8bba197c2f049058b6e00f43138933126e262449d89051302137435d881aa5874b0c46152f7904a182a274c4cf09d14ad695a84f6a5eb13d4489c0fd1116244a46ac683043d0d9613983651173235445c52f3807a16dc0a684dd0346240c44bc987112d1af635e86b707ca09d2978c66b0c094bbe267804d09cd4bb602f92c5a58a024204ac23f01291de63b18778a5d70f440c452e9829a068a947c72909a214c4947521986664862973c6d70db200a2972c4c907da4a6c96692b5a56a245a971c4d10df2013429384e6a4371344393853124350cb638d84f481970cb417c80cb05bd0f8633e83e0a5c3017c27a52bf80be4afa96fc6b7245540ee293875e909b1e2c426903aa5bb0914149524da5a61b8a04ac7212499024e3b3878a8003024c0008094a5b70fec14952d9898e00cc26e520f83e2483a964c4cf25914b5e391922aa5ab0b6c23652d38ab61dba919d23312094b4610c818ca59f00cc30652c980a24b22966c23f0e4609d2042c72b01094b2e2538364a59314f4274523b847e07641f2923b01254b1e18d8272a58b21fc961c8f312324922960c04901e14afe264871f0bca13da95ec33524314aee10082b701754a264ab874292b325644614f9187ca0ee47c89288a573003400e87070b9e13a2958c71707ca4a2491692b0a56f17440c352b592762302956c917255a1cf2959c6db0f414ac63738742a55f4aac3a152ad9276255a955d1f3129d4aa618e82728c1b131c37985b509b9182e30586650c194a9e31692a58b4e1822951c7e10e0e1b8a950c5b709b94a7e38385cf2445463e267918ea53b0fb4944495991e6256439f4f07806200b47834b2d83b6179c596529b8e3e17ac27b5299a4ee017c4ab9297812221f649d887ca52b07dc03780b8881b1ccc03985088817102c230840ca52701040979262a05b08f48165289847e4a22948c8bd111725f444546e18dc21b54947c5fb0a114a36008800d03894a2e00681c6a5131c5c0338274a50f0af42a480ba87c3166435643dd87c2116c1ee52858d2613e430251c780fe471a941c1af0d2a1822940c1770d06176a93fc597039b1a3c35841c9839a00640e4527d9cda3a641dd8e84a4f7123c34485f0a4f3053c0c248cd92da2332066c58d0b0a033408f48d19202234293bc7150e8549d63b387a08473117c22c8691047149ce0898028880b12742025271829e071a8acd15922aa1e948ab526f91e62562936c71700d61d0c42fc85f129d094611e803705d60942935c14f031549a634b8670a4cf031408f52658d2619c2931c0c501d546a610991a90ce1496e0b8925aa4c3091414ac7350529497e32e86610b0926161bd86b5888202f2359c6b50cba1aca478c457120223c2472c98511c94976267870709d61a0c2ea84b2a4b71a0c25951d589424752111c2110445496622084b8a4af03140745255842e084407452538b521fb24b9c98912e5494612382d5005148ae02f922aa49f0c6c07e524d87ce09d2925c4990971243e43a885f90be243c27a52498e4613d626484f4a48f132403584f68fef1fdc922c8b312eb259c4ba5243873a11b279bc1f71e6d490622f846b061548fe0288186a47b091439886e2a47709d491cd18b10e917d60ab85f50b6148de152873100e2)) (q (ReplayFast.packedGroup 6 0x50de0198090a86b19c40a985b0a8671bb438887ad27b64fd298fc02d00b24c7aa18c299238d50be2fd8525256950b615583cf04d550ae02984e8a4df49bc04745f78bee17cc33853b1a762094a944c87d251150a629192eea84f174479a457b8b96171c2b8857b0ce1509637e853925dd508e02993caa6c701449b15403806648aa9e5c29d2795160637e94028aff15fc2c052a98e3a4aa2a10c2b30dfe507e1e6826aa83b1c744b35419876e5062a0dc6f709b5501e38e802d0246501aa0cc6f504a5505e1da8c18a82b1f3c29c875ea8271ca43af5411873a1022908d21108354ec69d88166a81f16dc9e6540d829e08daa05c71d04e5309620583e51849502603f8292a80f0c9c047923904e5501609f87cf072d0f2e060832701f90cae17f82930d9209ac13483c305ee0cac23683f705190bfe17f83cb04c9500e29384e6a8031cdc14853ff85ee11b28c8c337096a46429fec02d02464fee02c832d244e02329fcc071017146ee0fb91baa55b4ab427a473d8e7a136a9fbc06327d94fd601b82e523ad4fce01e83b504a54fc62a48045056a4a529f7c06707ca4c8a9f6c0c1024a4c3a9f5c70904d54ede9db8950a71b4e3405b53e9873a1274204495386c6254c3a253e782fa46129f2c1a902b14f8e18d8c0aa7c301bc0fa80b8a7bf0ad4022807127954f7637f8268a7b747dc4a88740a7b3255c3a252658b4e49929ebc03f0dee4f4c1da93d5921a21b412953d38b6e13729e8d37b11594f3e28c93cd8dee475c8e084dca7971cac37f93c9a5ba0a4413591a104d1064e0c9885c95032b04530819915014f1e3e7875ea78b1c2c13453c3860209a20ebc1d7126b4c5c2f3893512294cc60a680c1006a4cc29e0c06f03ea02ca998c4c926624c5a9dfc04504c94ef638b93bba05a1bb490153b98d2618129dbd1f704a54ed60398535016d4ece34b8236a763225445953af808e150405b53ad8ba6062a9d5c2e125254ea63768742a6ef1c5c9bb5339807e137412985b326714e9e02e931a99c31c8c035831d19c14e9639b810f05214e8e19f92fb8e6247aa2e6c33f25f517262e685c8a62f01a498b53a18fb6183440d888112114e7e21484b8a73b11b49cdc2fd27131dac9c4465b8d3e196c49f539980ca0cb418f8912a427053c9094791873a0f5a3b0c7610f214e5e1d29252a72b0b6c37153938cca19ac2c553918cd219bc2c3538f863e1e429c6c64501654e2e2ea84eaa713031c16f473da3721cf29c3c49b097d4e1640785d6920f1bbc060803905d2035c48384daa70719f4428538188ba088a9bfc3f503954df64a7937ba3e649229bcc71509ea1bac95753778dd61d0a4a3c767128d337e374874297c71bcc26e4bd797ae2f8c0cb8cde97af066c0cc8bd6a6eb2bd461b819917694dce3758f268017002c07e5371808e1bf4273536f873a0f62987c31b261d4db623c84b2a6d7126c1195369893e08ca961c3e525854d9e1cf815891170aa403880b686cb129c1b2400b9116002a3a3c2a100e24c123a2c7470d6e1d129b2c69104694d8e2ea918ea6c3201c2ed535f80e64a8a9aecdef0ce14d6e34b8234a6b300449abc06f25e54d569a886eb007a25448e484dca627018c98953538e2e09ca9a8c6eb0e811cbe3978508a61721243f0884699c34c2c9244cc38e06139a597cce1165e1054661534f829e4bca9a2c755106220dc3f686e2a68719943358586a67f036401453258d22461a98ac67f043d4c3e07e929104e54c2e48c88c304e54c1619a92fb8e620a42979c1c70396127c972c697230d4ad639b8508a5471ca4284484d8e02213294dc1d725e54a668d29324a46314a49a24293853e0a4a8ccc5172531465e10891989e4f1c5c9184b2d8dce4c124c6c7172629262e29e930a93131454596498780d64ad24bfc06d268525be289930e92db0164989489b8e4a226a3bcc7a90ef1259e02e92c68d7b019c35e4947899e4a8a4a2c06b25c924ee264929a927301ac97d4923847a3c9a114c20f045108be107822e849f08f41274255847a0952126c23d0499094e11e825289bf131c26f49218826465a116c20f045908ae107822a84ef08fc13b4271847e09c227bc4c909ed09ce11f82729203146499f48939202224a48ec947128923ce4a389229143251c450486b91e621aa43fc8f310fd21a649d8868922f24ec48b48859276221248dc96d124123be4b6891a912325b4448465b9316196a22bc98b08ad23864c5891c918b2634470488192ce25fa432c989110121764c3885c8fbf25bc3ef465b9272196a22bc8ef08ad0b4646282d080172194005485d90ba002a434c869001521ae435800a91ab084446a432d80ca0cb2370c07d0dc14a1e1009286a59b01ac96652bf8a2a4afa91bc245246d094637882508beb13542fa524980d6492279ac4cf1e6923ae24c88eaa40b133c9024867899e219a45bc07d116d17fe39585fe867701dc19d517f842245fa0acc21502b10b7e12382de85230914148428f848a0a3a10ec2110439087e108821e844b0844112426d848609b2135c24304d5099e121826684d3090c134428d848a0a32272c4cf09c913ae26784ea8a13134428443a784920e9a2d8c4d50b6109961218264846b084c11a423b842608ea119c2130465139e26784e689c7133c271440380f6100a301c7330c05021603d80848197) (q (ReplayFast.packedGroup 6 0x11a433687bd0ece4d143af55e988be198c41b8854abcf1e9439f55e5915e022aaeed5dd04a1578e02d81d30115035e060812501ad57866e8850f1bb149be02f87b30dce145c38a926eabbf0fe471155dd916a21f400255db9c72145472355d9894e31d2483c561120d136e4af890b09b5575e0228dc6abab47dc46b55d387f24a32ae8c5771c95573e10a821303a2077c0e98deb1b6257361fc81c4ab971a2422655c9a61a023aae3c05d25514ba62f183e300b6074c97455b1842e084cad855c5863e04941b155c38e560a42ae0c46508d2142c28b851f1c5638b471791d3256a1cdc45b95bf8bf21022adec45f0cc6215aaddd5bb063e0c6c70655bb8cde19a4331866d1afe0c748fe55b5842a085cada55b98afa35a2adbd239011d56d613482430d9e00a2ad9c48f095956c609b811eab5f1c5491553dba7b6248aad6d1f712a21cfaad5c0912906017c6a885771acd56a60cc822a9e7f1a042408f3ea7931cdc03f93c8ab4f0f3c13355a584f210b416355a382fa10e410355a18e061c042eb5573890e1a14ab988570ff6566a472c8e511f11db63b68670ab3f091c1228340ab3b46dc024955c837f06e40df8028ab371e0c3be86e29007200c40986e2ab33127c34a81c1046d565e3438d04ab2b127c0d68232ab271a540d78234ab231a540d78236ab1f127c0de8232ab1b04ac449c8931291562e33586670c11113611782f591461a7a177c2f5089a0bbaac2c3732b0955863169560ab1303cc2c7532f8d264cbc2c751438d122f82893d1271daa14448a140938f7e024aac3c683100e55caac2c2790689560e08485050b11560604c8371029155fe2d286170b81544e055838b2a255576342955caafb09e415f557b888a0dc4ab6557982ea0f72abbc65d0cc25452ab2c471069e5592abac6852ae7121c42a551b8d0a546aab8c70904d955be342919aaadb09ec15f556b885a09fc15f55698fde17021a4c6930a0a163a1a2c34908c60d12ab3c17711a954fe23f953eaacb0b34178556384f2102aab0c1770bb1557e24e837104f24d341a1555d890e12ca93fc67d24fd556e21f9526aab316bc0ac555789320e42aaac4430979554e32186aeaaa311eca4a554f888654a2aa6c67d2a9711ec42b55498cfa1abaaa3c9810b11551630192b5080d550e2ae80ceaa8312641ba84b8aa7f05d410e553d8e0a09a2a9dc5f70b1d4ace36a92b2aa731f9c2d851e787f201ec8f3553790120f62a9ac67f29bd54ce21b84bcaa63112c1f754ab888252aaa97c70504cd54b623c94c4aa5715a4328869aaa5311e425e5527871202f2a92c7090e0a2162a91c36f097d548641d94d2aa3f201c42a551d859a0d4c178551b890e215a22ac8c911b61152a8cc4870441545e06891b6aa2b166c3cd810f0b15544e22295118eb20b22a87c1090f2e141c2c4445585e211541df550d90122152a85c7010125542632785c0a9fb1574a7e4785850a10123bfc7850efe1b8aa83c38129c14e7e24b939eaa0b109c25c550388ee53a4a70550188ee53a2a7fc0e129fd0f8632183e0a9ff036c01454fd8206033aa7dc37d04ae0afaa7cc70309d153de24294f58cfa2152a79c67f29a553c60be85daa9df239445354ed8e0e139aa52c483294953ae2d58158a94b19fca5254e9a36e1a141838856a9cf095c1ec54b388ee0da4a5954e581c646daa71c5030dc5538622180bca9bf16640e654dd8cfa534aa6dc17d07b553662d8947ea9af19fca6ac64329a71a3c35754d18d1e1664a67c67d0d61533633f927ea9971e1c42b54a9856252a2a64c4370179531624b94c4a98f125c23d94c5885612f2a61c47b29695306233830ca97f118c18654bd8ee2158aa5dc6510ad152e60c184b2a96f1a3431786aea96b0dd4a59c499097d52c633f936ca95f18dc33d86aea95b10fca55c387017952a602280b8a94f1c2413354a581c6088aa51c5db2943175ca4fc0511985527613c8340a9371bfc13354998cfe4712a4bc67f0445525624b84290979524e06980f906a25246117948f82562244454548d893a0fcc1a5548b80ba14543918091244e13daa44c6f727e949c60f79270a90f1bfc0228268a6bf14d49af503b8dfa40eaa42d419076e4842a41c059024e022aa40c1df27e622bc00053ad829e07cc02493aca38300fca0c91c10c1951fe024818d0422086c338518980ea4622a3ec72304e551ee9fa8129246951e60a883a6a8ef01dc9d15475806204a491a9442a8e70794002c091000a0002a38c4a7017a30aaa37c7250dfe51b63e1875ea51f4a3c306546b805e4c6c91992a097c716ec5f154698e1614dc97745cd80ee1732a33c87d12ae519638b8742a8c71c5c7f652d180924b440c691af267d5186060827101f6067443043218dda00c438b805910ee21d48fb918b1246094c4b6935326460e6c2398321064623b446382f0a8bf00bc28d93d2a8bb0ed4126542b8e1650aaa2dc6f50776022c4578252a843013ca1053398dee4ce2a2cc695230d515e8f984f2a8ab0a741355453829203b23f2c7e5074d5146253841ea89f21ec7f5841aa5a3012496853c98e16014c9e4544d80f60fe496e544b809e1c241ea826aa89301342725447824e48aaa22c02f03be4662a21c6ed27e95106385805309d54f6643e93d8a87f1c5428b8031287b1bb4937543b805a48aaa1cc2df08d9) (ReplayFast.packedGroup 6 0xa4027812908d611942bb88ab000a21d443e918b112e255c9ec852b28ee363c02c896d1c1a1cdc95a88b70bc651caa3bc7ad2622328418f8d84a8e7363c6d48dc112da05340e98e0d03460f8c8f553d99caa4c4471752eb80b2016c6c588b71af100160168005263e023c0e88d8b00b657d46bc4e63825200b410b82152416084c71f8e2b26221bac4a88957239221f426e8005011e16cc0e8805d00b6398c7028db91b4207140ef95de9ccf34e46e583d51ba62e542fc8129005a56f438280070ece399c2be85751b0e030498f887710ca1e2c17080d49ccf34e46e583d51ba62e542fc812928ed17e610b82152416372c6b58d650bf2399c6b745f9842e08549058d6500661bac6e587ad0e224c442fc894f1ace47cc9704e6780664baa5cacdd31b9634e45ca87ad1cce35646b7803125d715d46b392eb2b5d4e8e6b293518e06024a975d5b924f1399e6e58b950f5a374c69c802d025257f42ba8ddc972b374c0038dcb1a720f54733802d02524bac9d18b9527b237c25cac2110a562e52975c71500be50fc0478df110fa255c3a093510dca1ba46f68df7255b14dc2e784e29ccf35ac6ac86ed006217e46b3871500be4ab22fccdcb0aea35bc2fc871102421d049868e668e2757d46db40079b9634e41ea95bd0f464bac97a8713005a001ca3995fdab5e4e8e39d866f0cd2198c336935d28ea50cc02e805900b638fc7028d871b7217349d183f9059157e6715943f1bd951ce01692f5042a085c90594732b5e38aaa39c02d1c721c5402f95c8800f0f5497580071c8d4f66a3a943300b239542c18d8a800f56f46e583d51a724bac38995f91b8e4bacade8dcb1a720f5438993d925ea134410a82170486482c014804f28e638cc6cf8007005a255c43e95fea8e71344016947312ae21f4afe95ff800a578c0e895f51b7551ce9888e4aa7b31e8c97a93d928e557f610a8217048600a40278da2a8e700b4002931f011e074402d95f528e557e6016944328ea50cc45a805900b621f400281d12bea3704a39c5831af11c4e97a87a31ad651cc3898d590062399c43e89570f461d12733ce67011e074402d95cc8e2751cc2688215042e090c382920b00523594015804f1aa61c4c73395e303a25736afa8d548e2721dc43e91c912ae2f8c98893511ae235bc38987170ece35cc6ad87e1247951ce10a82171ace51cc38a805f2416359401995c9ab924d4297ac1291ad14bae69c8dcb25d64bd4ad5c1291aad4bd6ade87bf0f46372c33786690cc619b497a947328ee4d74a198e3ea8ef00b4ad754739ab2359ca1fc05f287d4bd6ade87bf1b96085410b920b25ea35946b78d6700664c4402f95c8a5eb085c10a920b0f4651cc7198e3f0e2a4bd2a39c02d042e085490587a30e224bd49158e2aa5eb00b49a8895710fa023c02f8dd0a5d734e41ea8dd72b7a1efc2cd85f98aee14ac6e5846b08be1194234834724f22a3455495bb0e6e47ac95a88b70bf2102414c842706162ae41a78a9ca4f3049c0948d509cbf19bc33485849c8b01ac7934e43818204949cc4d9980ca4bd21eacdcb042a085c1ea8d991a6235049058d3b288650cc8fb8d4912a2085c10a920b1a761bb493b8e5e9b3336646e74dc38aea38aa6cccdcb2b7a11ac10a845f0422085c905830b1b32356437680311b8625444ab91f710fa094c73383a903a2076c0f08d551aa6383e02892789b87085c10a920b1ab21bb400392771ade359c2ba8d689b331c0c6cc8129042e085490587031b8621f44ab80071bea024c7f14dc3805a08541098005011e07440f281db00ba37ac6d895cd1bcd3666a219475286622d48fb805f10fa25443a287a30f16383c3b38e3e92a700146b443d59b960f54ade43fb80be13da1eac3d510ee21f48e489570e8a39147f643d592a60f543758d99239225449888fed2be249dc38b8dc31c1e359c71f8e431c0a4c7c1fd94771b0d383e7078d691c964c7c2c18d889c1f15d42bb8d6f263e363a6e1ce291c4615d47124d9980661bac26b890109ba18342d98dcd2bf204a4002808f03a2370c02e82111c1e4bac6cc4dc3abf204a4047805f000a076c0e88215042e0914a3982991b86368402a95aa9b8708441098dc2abf308446a98d7107a206240e881f10122016c6aa54738422084c0948005011e07440ed805f28e6370e8f3818907a2370aa39cda1238e364a731c2150422013c0c3495387aa34c469f8e630e1e1c4438987171a92353469e83fb25b647aca3b8299062e34cc69d812505ca510c4a988b512163912731c0390dd6085410887432666254469a91c923ee137430694890b66352c69d83d1009e06321eac6eb042a08447318743266625444ab91c923ee21f4a398d311a6a00e4a4484dd0c1a34ec2d98d4b009e0f540c64e638e221c54afc88771cc651cc72f55f98e2e1c5410a8217239247dc4808e450e8a255c43e94731a62350c69e8d352912091469d804f2b5713440145473806607940028e67ab5635a2731cd491ade00cca394e458e2e1c5438987110f6e57e47228d491cbf350c2ba8d449c8b4b3c7228e631cbe15d47264e639cce1c043f08e631c2657ee3b3923cabf3134472255f7888a4b6aafac215042617ec0e355f38dd61bb470a80531bd157c63898742abdf1c0c29b84e6abdb017caf5c1e501214b9e10a821725cd4d1600980150df2)))) (q (q (ReplayFast.packedGroup 6 0x16c0e9945b106e393255dc46508d2486c4a68408829701540a58d4495430c2c3c549938df211a433687670dc620e441987ec8bf3023c91c92a88297052c02a8d68829717e426889930e52142c02a866f08d619a4232821704262a841a1814b0b1525e602e897925512a86ade86f908d6085422f82170ece1ef43c5875f0616096412180288bf3372c02a92f513261ca4ade86f909a211ac22f86630bf21d9c3de878b0616090c37189058ff621522fcc02d1c0e0174047887523164aa4725440385ca31ea0ffc1431511051610a8211009e0f340ff818480ab00146ec81451b9656f4235845f08ca1be43e4805506162a846988d4919562aec6a18403053a0acc69e83431e0d100e6a4871b042e08549058d41007211ac22f84650ebe142c2a18e431a8e34cc2fc834325ba0f8c4828d4d080620cc4128d371a9e12ec69f85e70f5e129c68149058ebe142c2f293a11a9620e4a258d3f120a34d2655cd49042e0854905846b08ca1cac394872725ce34f41a1804f063a32ac41e8e66995734d46a68d431a8219a4331866d1a8e18142ec85b70bca32aa550caa1028a19bc3348d3b0e52163a69dcaa108d6051422f8055061656f43e486f915762622638cd5b1c1a38147218d7e9577090c10a821709a214b401482590ebd2a8610b821508be11ac02a830b241615dc5b78aa0957300b40198d64954315dc10b821508be11ac02a830b241605146e58dcf1ba2355c019805f025248a46ee85771ba21c6c9704a9b9b9e14446e849898cde19a42c7436586ca21e454d8353157521e61a7835715410d9654b8365155d015622f866300aa21521b2c35d154d015610b82152b7a1f2437c878b0dba1b7c014802b257e34ec0a28dcb08d6119402a850b0a8614b41b285f9062e0d0c7318839131231c4ad58879157131c66ac8df51bde04a4561c71b24552ae6047800100be079471d487990f2236455c8d6f1aea1ebc9654ab990f2236443b91f705ca52241b18e330f5e38da4c4cd611c4638846f5805f0dee51ea2fcc2170426165408f436580aa14b433481450cde163a02ad5bd0f92085c10a86f90f161b7436f802900561b4c95f8d3b028a372c337846b08be0844334846508d220dc4158809100e20e425d83651cc601540c485f9068e47ac20481b52546163a2fcc57714fa17e45618c7119e20d7c55c45f9824237846e885f91bad0d96ade92bf1a761f240a28dcb08d60854334846508d219b41098343080e0d942bb8605039e08246d68dd11312375a1b2d2792b760d947308e0d1b1e1c846b54365a4f2513438e8d6b00ba360c6c887af06c935ae02c896726c22304060887d1ad6359428d808ea89b38247018e130a361ebc650536180b24c3a95fc6f90cc619b429c949f09c657a49b04d3b828a34c4ade8dcb1a82352437c846b08ca198c3368d3b1cc634f41a1831d257e0accad394211a9634d42ef85bb18194afe3e48e631a7a3c1e18e8e679a7e117c2328d4f09761ebc2538c9c9cc7117c234872b053a526cada92dd1012013c6a9c42507b534ee6a48e630f9234ec6a982e51cce34fc22f84651a9e12ec3d795d89ccf19a433682a725b6513441e8d4d1a6e18246a385e91805398e69d82e51a9211ac10884651a7a0d0c18e8b589aa734ec387872b0e5234f46a1831d00d652248c68272972b20e442a4145ab7a05144c986f901252dbeaf48a7d94fa14542888e2e94fb38ac28d8e3a94df00c40168d58800f1c940034993800a37620a2c005028a37622fcc05f24524afa1fdc5e307f5051639295bd0ece1efc22f846b06161c141218663000e21543fd88090dc60054a2a400788d611943d0857d06810016ade846b042a117c10b8005000e05140c9920b06164d420c9c5750326147428b8dc28327350c2878d40828b351422f846b042e085400288b724160c2c003850b1b96084c28f851725ea391c6b48f071fc638e411e82e52886160c39788ad116a05146c485fb10fa264c53e80c100b236ec0c99482800f001410a8217000e17e490588b79a8a147471645f9800e00146e585f91a89052e0a5811e8bf3085410b851f0a3a145c97a8e2d1c8e35a47838e4b1fc638e426787ad05ca510c45888b511b221f41b1831d1c0e0914a1780291b760144af18da2800f00142858dcb2b7a001c2fc851f0a3a145c45b8d6b1ab235946b380310e06527c27185771aa6173c93c8d511ae20164a2d81d103a6573245bc3d51bba15dc3d68b6f116e37c45378d8a96df1eb46f68a6f1b0922de3d685772bde014445b8d971aee29be17294432baa571245bc7ad08d611942bb83470252084445b82e51afa235e18f8a6f0b362dba45bc7ad025200b445b886523ee510c6be80c101a922de094802d10ee235caf195c506c635e4a1795ba87ab19bc33486630cda4d741ea8e3e8bf3001c6e58d311a9234ec1eac7ad0e221bb4ad69442800f00146e5846b042a119410b920b000e34c46a48d410f5a143c6a185771a660d1c092831f04222dbc108859b14dd001e10b82152416372c23584650a3a145c6b28e331c5604a43d687110aee0d1c6c280070182016418f859b261e2a2470182992b81001e719846b042211941a38d85063e2dba002cdcb07aa34e46e98b950bf200b40948e67000a56bc73140059cce34e46e583d51ba62e542fc8217042a482c121800709a2) (ReplayFast.packedGroup 6 0x369a97ac05700fe398603e80791b1236ec6b48e071aae00b4060831b1cc1355e98f8d56a5c34b8470e8e191aba001403c8d8100fe37fc02b92f5280e15d470f52f58a1614748fc8e14a5c3001403c807f25c256ec2ba92e79c0e0c6c6c452e188ca001403c846b00fe0d04052808303fd31c66388dfea5bf13f42a652b780964ada58bc5b907722c5a96dc04f24514b2e18380eca40f1c0c2678df10a3e091433782150cd2198c336821700a23534014935d00f61c546d881db0bce4c5c48a91e1240e13aa502c05114094afe0f780b2a56f1c141848268a54304bc09a8004a4f31f2c37c878aa46b1f2c37c9412a46701b49c851b58cde19a48da8004a4530c0ca9e51c7a4664c6a783c7092859399e0f091989cc71bd41dd93b09cc3067443a4e5187ca5212726c31b03b20f94a41923904e138de37f87cf055e1d7a6f5c8af2059367602692549b2311ac22f8211042e03a4076804b061935d628884f49ad7084410b80ee9acb04f46a7c041016d353610a8217048a01fc01446c18dee00fc91a91d6833b08fc443918b04e609c407d86c1033a21726a4c6e70e81351e45b95c91c59351670c8e4b2552381a6a1d18309592cb670e85171c2d2c0e28e851f1c5d2a8603f9400942b233447d461d8c3a06646de4a05842a084495b49f1a8860d8eaea836293674c3459649ad863a4c24954498f8ac2035a25cc6f90ebd02a60ed85e7291502960028dcb1aae04940948d7b00da34e2002d5bd1b9600146e989af135a029428585470a5e02a425c829b1aae373c6ec8dd11b9204943758e451af615f46ee44b9815200146e980a50a8e142c6e58d5713e204942be8d7a815356f40028dd3135e26b405280af0152372c235821508be085c25c802904860c2c58189908973374c00280a52b7a26bc4d680af0422263a052cdd32b7a117c23580050972011418589b3012626bc4d68dcb08ca355c6ee80a5068e0d0c2bb82a91a9627c2052c0451b8e0b94ad88d7b024a0c7c05249f19bb2355c6e394331bb926ceade870108be198c42a48b9936622e428785191c7526ce7158e310a2638ba45ccd491c7912e610a821709721b3c3688028897356f40028dd3135e26b4235821508be085c6a280290dba12e43e482b5154112e66ab8217042a351401484d12b7a00146e989af135a372c22f84650972024c45c82a5053612ec4d984031a760b946f98deb1bf6143c2538a14936734f44f848b988d6084423283432b6256ec4d944b99aae085c10a8d4500521344ade80051ba626bc4d68dcb0cde11ac22f866908ca0b84185829b056222e425c8e2b1c061c540358d43135e380c2be93ed1b0922e62688e0b1c7a1c8c03588b90afa4fb46c648b989a219bc235866908ca350a25cc4d108d6119425c83432b6256ec502850f1c0a361c71f93130f5a22e4ae244b989a211ac23287bf0afa0d0425c850f1c0a361c38b93f69453018c98744b988be11945148a0506ae12e450a4d45ab7a00146e98dcb08d6117c2328243048a0c2c04983432b6256ec50349af8e06011c29d84e6935b26bc10889ac935f117c2358005135e011418580430056351c6a28dd31b96575c6ab8dcf1b2a0b94a2188b1116a236448592a11bae15145fe95e10aea15dc6ee8d7b0f5a57124d7c215042e26bc0144d4babc2373a4d7c211135d35262868e529a8f37646a2cdd3000a56f4337846b0cd2119437c87c90a8e1d7c392872b0e52350e1a195b10b1d350601484d10b0d34fe6b682e51be5100e2018d649a7b37942538dcc96072c0c6ab4d3b8cde19a4331866d1ace0b949ae4d379b1a0c6c7054d339bce0c6c6be4a979bce4c4c6f940a5952e02945fb4d318f7a1e82581c2e51b8d100e1728dec829711ac23282170426047c2c1834280ab5794a2e400580aa35140a58e3900be34cc6e592f51ad20014724866f0cd216142c38b0325ae381c69884031fc52c0e02a814b1a8a00145818e489a67085410b8a6f24162ae2698c29d0b992e2e22f86630ebe2e5415f4b03abd2576a532cdf51c5250846d44403a5be51ea0a5c0051bb2052cade846b08be1be420187670f7a299414e8aa094cb1be42688767247a11a43368981103e264e3fd87ec8a4f09144c94403829601546e5846b0cd211943368403054e471ca008981107a4b6c1a38609274a351497a8e471b76393c2f481db08622992201c14b0a4e100c02a8dcb08be119425d8d450cd219bc2c5873725ea254c55d91eb021e389472884a71579254e723851b1c59100e20187571b96015422f8465097638941088e4b1ca21ebc2538b8a880701546a280550cd219bc2c5814b1b964bd4201829d1605100e6e5805502964ad42938217042a13441228029005611ac22f830b1a6225346ab8953080634ca69ace2103ca38ba699cdeb03ca37c24a9c95310ee47dc6e794891b8d34c697a86690cde162c6998d311aad34ce2328469153a043c8e98825081134c61728fe2995736940f28d9c962b0ed458a4b03a802043c5464a998cd219b415391c710661822293cdcb00aa052c22f846b042e0854905830b1a8a4bd46b486690cde149c2c592b5042e0854268824500520144905802b08be11a47f18da305ca32ac72381e11a6202141eb8e25076a2a64581810f036a474a698ccab1c8e0784334866d1b76182402d945b10563932655c94d1b76)) (q (ReplayFast.packedGroup 6 0x3ee0408ddb01f605140ff802b006600c4017885d1bb6084410b840301de0c247f18ded1b2e1c0c27595ef0baa37c49038df7152e48b44b741ff8422085c0ff885f024203a242fc1ff2b5e376c10882171c72495409980ef1b0e0b8418480591bde023c457892283ff376c3b381ff0096003417080e110be47dc4918dc690bf17e4488931d1ba117e610b821300be017402c8e051b0e0cfc08f41ff809601240268211042603b409081ff10ee023c000805f00ba016c0e88e2b1b4237bc7028db90dd65204ae98e2283ff376c8fb81ff1b3e57e46f687a30dda094c3c583bb0e0238d20ffd1c90dd656bc6d08def29022f8c4808e231c8220ec71d41459bb6084410b8e1700be07fc0a2808f10ee21f48fb89570bf203bcaf992768bf3376c1708309124637a20a2c211042e05120ffc05f0422085c09081ff005603a20ffc1210422085c07481210bf103ee04080fb024207fc70b805f24aa00ac2fcc7150422012c6f480ed05c2217a0ffc121042207fc02f87150bf24954076802b00960b846fa885f9246482427a45f98e2a08443d685f924aa03b4015804d00960b846f686ed27b517e638a805f10be4c420ffc2111c7e49546ce80ed0056012c71582e11bde4c448fd892281f7020410a8211042603ec12281ff0bf256bc71f87110f5a251498886eb12a2255c8e4887d09ba023c00085b300ae016c0e88db9038a0fe471181df258236824a2cddb042a085c71584cf009a00a442e8057287924ee17080ee8807084410b840301d203bc099890f86123f8a2fcc2451bb6085410882170056000c01980310bf21eb442e9399080601dc01484cf07aa57e242ec66f042219a4331866d042e0f549ae45f98422085c1ea8df48807084410b83d51af907fe0408ddb0422085c2018145805617e207dc0811bb6084410b80fb0e2e051470b81ff245617e60188de907ab0c240774145828a03ea0ffc02b245505166ee871700ba48ba07dc0811bb6084410b8dff1c0a38343d6943f1bce0c2402580ee8103376c00280a5001a015c0a2808100ee01d40ff83d50bf203ec6ff8d5b1c0a36cc0168715011e381c43a887d23e6255c98b8d372bde382207dc005010201dc0ff8ddb028a0f542fc807500ae029438b885d005a35746b38d5501f635bc722923b0dd235844178d7090bb1c5c0028057014a023c43a918b26a6217418e922b1c2d217638b80a5245638fa2fcc00500ae029470e8d6d1c16396401685f887ab001400683d510ba262471e485d8a2e21720ffc0810afa00140408077028a02940ff890f1c7a35b4705802d25ad243e0a2808103fe376c3b3800500ea01dc00d801d014a117c331890f0e2a48ac01680fb0e5a063a487c1451c7107fe72485171c7103ee6b68d551ab635cc28b8944810305140028057003a02946ed866f0cd203ec38280811c7a385c6c38d670182217498f88752316221c9898e0501fa0c5c18f8e3f0ece48f40ff92b290bb142c28e91f91c5502060028057014a020428b871528761c5428b8d51121e355a040c00500ae00340528ddb1c3a35b46c6802d1312023c43a918b010236fc03d8e0b0e46259a040cddb1c3a36346b68005001a26247218e590ece029402b802d011e21d48f9814500360074041845f0cc6064449d80811cba1cc40c741ff8f7e161a07dc145000a015c0528ddb08d61194109924114de0f54047887710ea47dc8f98947099207fc18b8341050a0d1c03d827b01f638746f98d6d1b1a36fc11e947b05ca030443086b7175a067c27b40fb89920294002805714de023c43a888723e6490438a84f7165a35f46ac8db1018203ec0cf81a113be2172596c0a5000a015c047887523e61c5427b84c9110e21dc11e8b2d1b0235746da80c110c2067c07d4b2d8e2a376ca3a9403274635a24a3ce3d1c2e34ec4918dee83ff07fc0528a6f1bb605141ea95af000a020c161828300f6029402b8a6f1bb605141ea808f10ea47cc43b91f7003638746f98d6d1b1a36fca44947b1c8624ec71886f51cb239744a38e5a87ab4904002800d165a0f5428b8989931239221eace3d1ace147471c8e2b26a20f524c4c5170a2a144472995ef1c6107fe0a281ff131134fe6be832d1be9100e5968e171c3a387c388922a83ff051453780a503fe2cb470b95af1c3907fe04181452722376c3df80a503fe490405280830286100a0a2c1451ba5100e543835315250516041800500fe0514161846500f211ac1a08057001a376c2ba92f50806382c6f38dff1ab634fc70152f58a46330a201c00500ae100c70f8e591bea35bc7198d3f8a3a51d2201ca6f2482001402b80a51b4e230443e808f25ea0c9c5fb92e10806147469f52e19c3a147470a4da78e3a4aa4139819d864e36020a2c00500f201fc03e8057014a020c97082c7033a15d458181451c3e38546ff8d811c3a357428e9406828b05146d38d8f1b1a35fc9b98d849b4f355c43a887d2316255c69b896d283a396269bce0b1c1a4c447014b038a4647e20a2c50b23f22ae497a8d370a3a2c0c7018db7028a25b46cf88c110fa578a69bd2f5157235b46df8e0b1a6e38c4060851b1b4d4bd66c6851d1b090676002807f00f201f402b800d014a386497a8d890a16020c6ed8e49116e147c6dd8d691c0e53e4723802d01820c6c2e8819d1b4621d4af14da7833a394c43a81452bc6) (q (ReplayFast.packedGroup 6 0x85c10987c90266150c25c88370b42047c41e83df0c8609e46f28dcd1bba1ebc59740fb801a00140268b6e81c30204003872b010e0034002804d1bb619bc334819d067e161c1e68a7d1bb60204003872b0cd219bc0068005033a0cfc04380150df2161c1e6809301c217e4170852700960124026802b115621dc8fb80fb1b3e37b4a2e8e2081f7376c04080070e5619a4337800d000a067419f8087002a1be42c383cd012603842fc82e10f1a012c024804d005603ec0938967128d03ee07d86c11bdd0f362a1934481f7376c047922b10ee1adc38f91c923ee475c6f683cd1b2d001e2ea80871bb6020407d80071c0d03ee0068005009a380c70285110056383407d871b288e35fa2eac087001a001402680811bb609bc02e885f14fa175400380fb2b7622ac43a918b255209cc3918e3e9157003400280490056023c0488127128e07846c540078f921d9c00345d5801a0014026808710be29f4137804b1bb6020437c80830baa15343de87251715217eaf480808bab09bc015800d01f617546c38ce11b1d175602e8127011e21d48c591f32552492471f40fb88d611941a18005042e084c72f8133023d021e04080831bb6021c13780fb1ba506763b38d30810f0204394800d000a012c024804d1bb611ac22f866908ca198c234866d010e37240ce87c90a5a48542bb88ab0972474c153882507ae2aec30485d9036a175442f8ded1c4234d458a485f8642217c0938d8a86430784595419d9b92021c040800d000a012c024804d0cc619b40ce85d91c5a368c72383210b6e0a9c624485f9c5e37c4713885d8dee52023f0c6f727e51c4e538816114ad1756006800500923652190ce2d1b463f8c71293d71c8d0676006845f08d2486c4a68531107a0f5c55d8da31fc6393c6dd8e25076a0fa465c40fb8e520034002804b042a19a433682130f9214b490a84b9057e1114419842f107a0714304408781021ca400680050096012402680831bb6142c07d851b010e06747038e090f9212e4106c83d057d067628d8081001a142c9518729000a012c024804d0056376c235845f08ca11a40ce87c90aea15dc45584b923a60a9c41283d7157610246c58df11b4a395471381b5063e0ed40ef8b08833b254c6d18fe3129a20f437b8dbb1c4a578c45793f2810f146c28592a31bb60484093819d010e368a0cec7c90aee16843178d8a810f021c044850b2546178c4a98fe32436253437b8e4f1b76053441e8e2527e60fa40c9c8ad112e068a07dc00d000a01240268d9f1c06064c07d8127064238b20c9c1e1033a38ba07dc00d000a012c0268ded0092367c040850b254600ac235846501f6254c54c8577115638846c291d3076a520c1f1944e81f725346db805b28b620dc71a40818106376c235821108ca020407d850b26764b846ec85170a3a22dc71581931c6615dc1a387ad1b0a049c46b419d83a2074c38941458486012c01440fb9bb202040418ddb0422085c07d84d1033a00ac0198031005e35340a280ef0806243a0cec0fb01020674106896d09a213b46a6804d1b8638b2106c08101f60674268820d1a9a0134024804b1c5a385471987ad0baa049c190c5771b09083604080fb033a08346ed8215042e0c8490584031fc6392c70c8e070dda217a190ce151c061f8402e8e151b0a049c190808e88071c0ca1443219c2a56ec4a2420d9bb603441068211042e003402b807f00f203bc92a885d0612048497a8ded011e34bc70183211b09067607d80811bb6084410b84d708060674006805700f221742ba925501de04841708309011e1b046f48d331289217670c885d1c0d067620180fb033a25b62ba8e0700ba26242ba858310bb362409395b712d9067620186eb09ae03ec2688081010611ac232834310ba37fc70c8e1f00ba2a5c024804b1b360b0ca358e1b0a5615dc0ce8c0a952f0854108821724aa00a4077812104860b843608de890bb1f84add885d00b22514537c127011d251643a887d2316255c9a98d3690bb35fc42e885f80ba3c9a3f0c08301e6052c42e812102661c443d68e0700ba351a201c0fb09a202046a680490fc2372c09384031b4615dc6bb440394de04842688d4d00961cdc03f86eb0422049c42e89450e221eb44a8895726aa47dc43e85b708060244076885f05c215dc4918fe294df160c2ba8e1913bf049c6c449679afa503c6c549479b36049c6bb47e1810203ec2688d4d0096012437587e1128e366c6d193110aea36a24a3c0fb09a23534040804900961bac3f080830422251c43b8875239247dc8c5889709ba24044b385830aea3f8c49182e128a526262ba8e1892cf01fc2688d4d00961bac2018049010611ac108846512ce0d1c55091d3059210b41fc89891c32386c2958adc93131cdc42f807f09ae4c449ec8e4b28e614ac2f192b492cf13b4079885d2622476a4a3c4d11a9a012402586eb0fc21cdc047800100b2078442f8583128b21749888dca90bf01649758d8890bb19bc33486630cda57448fe47e1801a084c4a88957239247dc43e84dd011e000402d81d10806364cae995f51955100e20195ce8bab084c6f68d9f0dda38cc388874112a2255c8fb887d205a0004af18e2103a2574c6db43cd97c60f32201c16104a50f366fa8df91bee1d9c3f08701247907fe02e8dc8828b37b46cf8705256e0c2413683cd058d) (ReplayFast.packedGroup 6 0x2961f2827481031bac28c8f26800f001c0408d38814310fc15f40818142020403692a08103052c6ed80a50a16103c03980e109ae020445c40e19bb6052c20780730cde19a40708e2f135e161a070cddb02960284052840f00e20264037807301f626bc07040fb8cd219b40a5860708ca11ac1a08e39041a36ec2f38c0e81c3373c6eb850d1ba1029605083d5029619bc10a8669042e029400280fb01c235046e58d7b08ca0914acf8a0106363722070c3d50cde08543348217015e350423282452b3e276c6e48d7b0636372a052c46b0cd21194336821300e6026c038806f0132025c1a0860718164dd407040a187aa028492a8004814302941ea814b0cd219b403980710142027c036806f0c0e0674232846b0682084c5448a5914f62a440cc80e18d8636d2052c14b1bb611ac33484650cda0cfc00280a500e601c4036806f0682181c07085f910be385c6da8e1b0c3a179c560485f82960cfc00280a508ca01c4235806d068217e407080730cd219b403786071bb6084c30e86c3151a027454046c39b660c6c6bc461d917226bc10645f980e619a4336806f0c0e084c5548a89155629fc04e861d14b9038619f800500e6376c040c0e100e6020219fc3d524a907fe37b803f067d052e0a581ff00e6103e1ea800501f6374a159c0b5016e080416041ff800e34e41ea81ff0566103c002866f0cd2161c0879254881f084c3378669042e161c950811e856748cc0ffc3d5056657a46ed846b08ca26bc07d81ff000a01c403683410bf2103c6e545f980da35ea207c0711a9637249f1831b01322aa2159c14b0a8a0acc1eac00d00820012159d1b524aa19bc33482b2867f2f8c1dd93d4856704bc2c3420da5ce38620a5c0071a7103ee09e9254810f00fc37b91d6810319bc334806d0b1d001e6ed8081000e03ec0a595e914fa021caed41ff8242067692a80a48297001c0408ddb0cde11ac334846509a235340a5800500f20d0445b858b09a2001c6a6814b000a01e46e58ddb010211942358341116e56ec03e80fb08d2021c0ce8e031b66146c7048831107a103c7088e0107d232620cec0811b9603ec26880071a9a052c052800500fa01e46ed846508d60d0445b80870bf21be4394850b0f9206743af95bb00ae020c0ff820d05662e2a106c20d0a3638cc69a8978841b36f47268e2683ff0294041845f08ca20f425d81431a7a2a9a0cecd851afe363c6bc851b12f207646c5883d1b05052e26880071a9a06740a5805d00b2381c2bb8d7e833b048492a414b81f6142c6ed933b09a2001c6a680811b96020c235821508ca085c0a5857700f2160c70389531c9600a41a1831d048608344ed414b9bb613440038d4d01021ca423584650682067433786690b1603ec2858ddb267613440038d4d01021ca46e586f90106084410b87c90ebe03bc1708309057e20f46e7851b1c1239544d68e550f5e395a07dcdcb000e376c040846b042a0844232821702961f2404385f901f613446a6852d0aee0d042ba95bb14023284014805700fa07fc92a80ef02420b84184833e83ff119423583412b7627fc50180a5011e21dc43a918b110e07fc6d387af1c2507fe33786690cc619b46b78e0d23fa51846e0414b829603ee07d8dd082970f546e580070102376c2688d4d25c6235c455814b024207fc6e784d11a9a085c10a802904861b0c019808f10ea462c954858310bd1b0e3618e02915713440038d4d1156017402c8d7e9157119426880071a9a11ac1a08dcb13be085c10a88d700520f540408ddb25c622ac3de893b1b0a380c18d890f140124ee00384d11a9a02046ed824308ca11ac1a087291b961be40418211042e03bc1708b8b0d8234cc487c75d13b51b0e10882170d86379a46bc3d50102376c97184d1000e35346e5846b08ca015c03c8341115622de394819c9157277c7168d45006656da42fc211042e37d471986c392761b021eac0071b9603ec00280a500ae007471c8d4d1cc103ee04083d501f600b46ed80070bf235a21eac0fb0062371c6ed80070422085c1ea45f9806200cc1088217010e2ae41ea8dec879b0a7495b433f9b9e1b046e340fb800e03ec92a805f0242023c43b91f71bb648ac35b8d6b05c20c248eb8dc681f7376c04080fb000a006c37c8725003a1d9c37184690cda264c00d8725003a1d9c22f8663031d03ee02f80a5011e21ec7f5887523e6462c43b80050992372c0038ddb01021be4337846b0cd21194331866d01f60d1c19f872b00f648ac35b86c30e3635bc8fe8dc128f6030469f8861053a51540a6828f075229941f181d9083503ee052800500ee03ea19fc4ed18e256eca3e40fba5ae48ac38d8e0c81c31be423584650ece1ef4392875f0f4203842be827b0681038633786690f42046c2c340878a72330a003cdcb001a00140258049009a00ac040846b08ca021c003872b01c203ec19f834705220a9c1e6805f0bf2217c0ef88ab0122149c43a91f31a7d22ae7198d85024e4fea42fc00d000a01240158da9128e2b0a2fcce291b06175638d94468a4f1f840ef929711690f367158da11bde361c71186f7024e520219fc211001a00140268049010e038404080fb067e0f3407682e1009600ac6eb8d951b8e503c6e743cd8cde19a40998584867f376c0408087000e038407d800d000a012c024866f0cd21614395845f08d2))))) (q (q (q (ReplayFast.packedGroup 6 0x551c1a2417f82fe098c1ee524d85b2550a920c5af038948ee13e83448fff0e7440687ff1ae939663ce879f0dc5377622b8ddc837b06f40db80289adb35b403d83409adb39641a343d187a255d23adc75b1ad948ce2d786709bdf11fc0bf8dee9c0f1a5c8d28e06a45f11c4257522d914e227c0f4522981a604aa90dc7ef02b655fa90ac58b0b12156ca714e17893e385a384c3d70e120f6a704c6971c1135f61ce8d7ca41738445d4520783d247f60ad955ca3cf0f64236824b05960bb26d1c3d90e0a368a311c62309b216f48f2c6570ac5476e9c4846ca36b03e448751a380ea07128c2c62b230908ee34a823a9eab19143ab88488b47168c7aa519f892233b2194c32919d9218e43180909bf3164c6fc503b832207a26dec0dd060e36f40144f9199c2400a7aac9270b810f461e8955c9e4f238444885690256155cac44ecb8b424102260c68b098139864c0858e9cbf06ac9ad4e5d8d0a46dc18388589cb70a241a54e598f3e4b741a0478583621e121e3c467078e0c3217dc46d05f60f6272ad4bf0975394e24d84bc902711f4409878910a5393e33380dd019d39363cd83449c97374c9ad4e4989f61622723c749108d39162d6881d0ffe1fb2721c77f249939067fa83e7202938fe31a860a9c7b143c7654e3b81d20c2a71cc23700ea461a71ac47d02fe039410e4e338cba19842c745858d261612718c041016936763498d9c816701b40598e2f801e047a716d28d00de02ca1e2c3c508d937d634b82371bea461a715c635041138a63ae82c49c4f01bc0e54e2580f64c12711c9271139388603892dc9c3f01c497d4e1d8c4607b2705c36d05a612847054e1b81ca0c2a70cc6172345385e41281c1081138569a186069c27122c20b84ac9c232024aba4e0d89025432705c79b23c93826230839f1c0f374c8c34e058f0e251a701cf0f02463d52700c693152d37fe407817d07b937e63ab85529bef55bc5d44df5834a374a6f9c77105e137c616d92d29b3b3674303490f8cf2243a50aca65142a5592194d18101f20ca4329822e9bdf096c1eb4ded80da01d410141f983f208da6f4c4f90b1114060d985010c15379e26c85669bbb229411443eb84920faa469c2d708d9098623e8261101a0f62194c20f2302234c19488ec9bb706ac9a54dd980da02da6ebc1a529d5374e08c92729ba31d641bf82570581373e31685a72501372e24a822e9b93046c98c4dc3842a0e7c8cf4da9822e36a26e0c25f02f20f726dfd0a91f920f948864dbd858201c41644dbba4ce00349314db980f60a426dbc16f02fe00a20d6c1ad115536d68c184ae9b031d6c1b98d809acf18c46b34db388ce11742358d969b63119c22e83d89b5304440144da782d600a26d2c2372352072a3f6c3a10fd9368e1ec83db009e09a26d0c1e91143228447e418388fa060c341822506120f721f5c39f00510ca619483eb0451367e06882249b3b19ac2c24d9b85b20d2a6cbd1af272a11b26c9c04b27b9363e03b92dc9b1b088c259804924c535c61d0846c87bf35c41ef4d8b9a863ce24b1c94f12c61e3a6c4d18309510f0e23e83c327fd361e02684ea9b0b0e4c8014d83a31a093a53fc68314fd360613c80b1058d35fe47a84a89afb127c2364d7b80964f0a55dc47f157535e60d0868b045935de0be85dc9aeb1b8c4118287080d35ce1ce8cb89ae3119c1894823903e208c3714d6f810604b23c9c7930f2e1b8a6b6c5930fad35ae349858a9ad30b4c18647d18b261f426b3c4f90c151e563ca87990dc5358624a94929abb00eca2d432b85320caa0b3c03b02cd0c8628d83209ab701747264d498e2e35226acc05d2bd5355e28a95ec9aab00dcaee4d538a3251aa6a8c03f279d353639b94089a9701949804d4780c6501a6a2c50f26f129c64078a709a831c1c271498b8936262a69fc6e92be103ee37a80fa90f30d5443c4d3d80be35d269dc47b2aa934de04e956a9a6b169cab04d33820e5602698c68b2b5134be01795e2920f04944834ce1890a53a265cc47d29cd32ae28f93a6994300eca2e4c718dfa5052605c03f27992f8e01e93d2909705549bf47df80c64b1a168c84b0fbd090612082d0975b07547c849478902251a30ec0730c392e2e09f92ca96df00fca0d4b2f80d651f2596c07d2be92cae394903a962b146c9674b09807a2f8a561c1f123cd2b06037927095771a0ca5c42ff85560bfa55cc07d285d2aae24d9324940711e411048ab8d2e280a337c70511550f261e4866e881f1c1c2074aa980a64f12553c2b5290d2a662a09370952f01fc95a4a9189365642546c6770d412a06111959d01d529fe2598223018a477a53ec181044929c61ce81831aa5101613c840494cb11c41ad84a89407128408e823a9403065c35249ff83824da2260c4c10459277e3458199045926b630d864893170e0425f49898d2e25b6086918692cf1274a4e4953901e53c24a3c80910a5251623d849b2aa924ee23e94c107b1243e095888d111e460447094bb045d235e3ac87d2917301c415080b6916f011415692289157012c184826c90bf1c04afd46c380621bb48cc41678b720eec0b3466f82a21f92334c05d26a518762978d648bf347248fb9338881f01449c5433f80e20aa44c5420d8a6a4dc20cec03f0dee13720a5c06f029e07bc0e54145842a085c0a240fb8776094a070c7032559) (ReplayFast.packedGroup 6 0x275e4eb835b13c1538e23f83eb07b60f641218db6a9730a5430253e5848652e2115c68910e608aa1cfc39f27c95306007800d023d52fe49385bc9b4f01246d354b9848a0afa6c3c7031b0d529e6c88004a8fb01cc02280b69813228c11642f58d120bd41164b4981a62d22052c06701490f7e23e804d00a20f7a5fbc5090daa16c25d7c0790e66001428485fd0afd2a1e5438bae9767460479c4baf981251f45fd4a8797ee2a1a53dca7b17660d545d7549fa1ca3c341759066a93b1a24247949b8d42228c1175493892a572aa45c8f50ca619544765487825225e2a40d0c1212e0c74888547d86a22a2aa3bc225005251ce32f8158889b1a24247844c951319ac2c74a87950e2a225fbc35b06aa2fda55fc621157d17b634385ec950f0d3c543546b821a564aa30c019001a06329b9c68126e5517624f8988a8b7123c5f95455aaea542ca8d54538e021e2aa23d44718a1513e31e91dd04155136281860ea88f1104a23496d8d2e126c4b65447817a0ca41c38acea87b05dc1124d358d0634d2293c0330a4d50ee34182229c5f01b471780b4a85f10bc13c934d12cd468e3a788469c3750a48d1425984b2386aa04c0e502e608721ffc3ff2811239624588e4a7d74fac135870510a550a600f8019023d50761d3846ca8371e244028852a81305549d9c7e9074d4c261cd849326114e8608d834485170a2c2055229aaba05a49149594a6ff1a042eb4329865231429b8d1d5196529f6341848301ca29f297dcce1281d4b2e24d93b2a36b1a549524df5aaae12f26b7d4a72a5e214a487c47b118f125c9d0442788f64e621dfc46f077d0ca619484a51752482c6688a51149a109c208937f082633b4aba951b100a1fec46387810dc6208c3a782812812102a463c48727323494a8d87711a5a0d845268a51094a322c4638cb326e2347c06991b517e6127cace8df4918f322c24393991a4a546c3b89575100a34b41b08a4d14a2084413c849d0f16347c3b382db25aa034c1a583a301e648a45f9848f121d109e1948d2d06c2482c668846f149a29445d48121090e55d4a8d87ef100a1fec463941d1966109c16987810dc61d3c13e941b271633b425492fb11f6092c448830b058603446b74427aa3655d43f78361241633442378a5125961fec4028426a83b231ca8d95750ff620143f78d2d06c2482c668846f149a2944252812126e212a447b88c911b650a43c086e328365074676541b8e9e10bc4118281058e42fca0d8846a853546c3b88c8b2a3a034c68f48c7aaea1fbc69683612416334423788c725974e2ca148ceca33b03cc96348c78242231c8ce848f25962fca8cec121241634b41b088c7093a09e41b38c8b2aea1fec402951b19a211bc5268a51095223ec448878b1a3e39648ce52cb86ce121c9cc951b2aea1fec4028685149a084496548c7894a231aa0ec39b283950b61d1919e884f127413c842f084e4d2c6d992ff068548a6ace8da8a33b467491452cb82424b2aa14c39b095223dc46d941da3fa0efaa0dc5450b41505640e85ad0c09397e6e98e5f00510ca619486b51a0d504e0b0957e88af0b342398456a81f11e49c351db8a8a4be2194d1db0652341a8cec2db2339502642381f32ab9467e2178404918f33841c9432997522614a8d8771090e482c9bc84412a5a467c8db80bd01a20d346458cd11a5a32cc5f98473059a547419488c6a58f1a4c9638d6aa80f003c00f818aa80718c48de540183be55fa9ffd55d2b3a062a9f9c6310b41476e5d483af1a0d109e217874f05020b1c160804504d90ebea8d9575090e084424d8e53236e557425f842707920dbc1bd91da85db232422b83af05d924162428904a7db104c6c453e3890a11b2472c41311c94f6e2228759058d4f66010801b023d0fc620a83f0a7ab1fac2d783a6a7a71e1c9758852880f0e9420353478cba4d1a9e7c36704f212744b553cd8a5e02d278fd0e11e3e04a476c53c586ce0b4c08e8966a7870d6409553b189b217129d3c7d90afa1f4a97dc39b08264bea5d0c16117414e96121824505814e8e31a8825108d4e8621584baa7331a04a8f51b3893646ca9cac80723094e2e2458ceca71306640f4534b85824d2c163537f9a0e106459e530f900e4c3a6f9c8c91be54de624c9522a6eb125ca8243bd8fde0ef29aec80726b94dce4038850a6e31234683519fa33e32ca35ac3890d694da63ae82c6a6c3259c2338404a6bb18f44245355891629929a9c42701794d2e0229570a68b0e8c23653398dfe09aa1dec24b07794c9641281b512662a8471f4921836a1a4c95348e5924223942545319891612b26bcc4931af14c3e31e8842a613068434583f129de08b2980c37724954bee25491a707794bae188830d00964faa973c021002603a2971c4d5099e175a970c49906ee473a3fcc4812a651fce3fc86bb0fe53d5e24c8d3a9e233c4475b81231ead4b3e23882eca59704744558697234a39643c587690b164a64963c58f09f21682960c47105e14ade3b4858e830f00340c352b58902368c42c48038902005440192b387b6013c1ec52ad802e003407552a19b46214a12ec3d904ba1e2a94bc481102a1a0442c4e4981e63922939c04111711d2e2c9874b09f6153a2aac6450aa949c60798e619cc20d2a933c0eb0449495637f86fb07b9385627c86931c29393608e8e4c84c7)) (q (ReplayFast.packedGroup 6 0x2ec0e89485083e0f8c1ab8e21165e42c24c7c13d026e3c8c4c78f60927742048b7910f22da455c87283b7094e305c20f893b03a22fec05d82e5027a3c8274fc831105620cc37286ff0ea21be437e87551d6a2d543658d8317fa3a7c750cea12102443c8b68ea5807e5062750cea11d47419c3da90849d4300fc04382e71cc250648744e9f8d961be437f88311d3e050409d8fe322ae094478e4e9f8ea21d5475a8e69a4e60e5a6c1d0f7226a41c489791330f4e1ed41db9131219e44942ba8141223a0e541cb8ea305c2360a365cbfd16aa1bf437c87510dfe1b2c419882b0e4e20c474f8ea11cd23b0c89a9071225e44cc3d387b5006244c48679125283215d4456911d23161e84751c317066a2cbc84d4e69906220cc3a986f90dfa2d545fe8e9f1d421d5437f86e510563a8c734915b1da63f8cae683b70a2250648a088ad1166180c8c589751f7a1fc40ec86bf290a4fbc1f1898121493a8e8408edb22da00c428891470c063f2c0ec948507c60f944c090aa9cd320c441986f90dfa2d545fe8e9f1d423ad43aa86ff0dca20ac7528edd1d463b7c1db803f0f6a094c75788b1116625744ba87f30fe21364362877b05c20baca028e689d4b20c441987530df21bf45aa8bfd1d3e3a8475a87550dfe1b94415851100663a948a5907922921ed41db941921b222c4459895d12ea1fcc3f884d90d8a1dec17082eb280a3c62752c0330a22180c2ba95fd1d4a1e9caf49177290a0f8c75e4ea59f9a45c40ec948507c60f944c090ac9d43443c87b91131d721e9c2889111220e15d48804e9f97fa2d5475a87550dfa1be43a886ff0ea61b94419882b1d4a3aec74f850d1d8e3a847598ea69d433f8c7508ea89d8f3ba476b8ecf0f4e15d47724eb3807e16d41db95d928313a7e41588330dca1d4c37f87510dfa1d5475a8b5517fa1be47528ebb1d663a7c7638ec5876e251c6104ebb8a2a146c7628ee11d7643d487e87a721e615d487d4ebb83ca3aea770d13f224244ac3d3857522753b167f1907720de1e9c2ba90749d7700c41db8253290a22b445988b507c6462c4ba887d0fe21afc80b860313023aec9f7805d1f6e022c13987b502420c5c1ca8fa49d77428484c87a70aea427a752cea50a2a146c88f90f920e644dc30181e500623ed4a4283e307ca260484e4ea59d763b847528ec50b6a0edc01f87f3248a094a75fc4d90b7d398686590bb2182430c85f87a70a1a43142ba90bc98730b4c3aa86f90dfe18742ba8e61062530d601f82549867442c2da90f497fb3ad43aa875318562d543aa86fd0df21d4c415883126e649cc4288c3517fa30cc33e87751872216c6a74b558eaa1be43a88b549d7b452c30189811fa20f948584b55aa362d5275ac6f910565752753cebf1d6e3aec75a87a70aea3af2750cea10f4e15d47534eb59d66143475a55fda10242143d39082abf31ed48ae4ea19d3e1434750543b88f250eaaf0c66b0cc2175a6a7d5e122f1039e0738d4eabeb11d4ab084baabe7242c26f521fa43e137a886cfe322ca0edc88655f1828202f2af6ca97104a26020c3c019030d576eaed8c3a9cab11dc72a55ebabd6079428d90fcabd73b2475f850d03ba3b443018e82abd314440ec914b0c063f42af2d179222e422489c83b7007e47042869419229e22cc3018feb1fae578e0ee841eabc345bc2da9138abbf136461c55dd88ea558425e55db95fe022454955d9a48a1fcaaebd07d0a1a41da730c45d08b21d543a9856d0aee15cc730834b104a2a5aaeac47b10a5574e33a86872afe4cac34e55d1832e124c17a55cf8c861aca356c5910d5956261ae922ea9b70e7421194daa8372024ac444ab86ba12aa55fcabf0b1139762428e5c9ba310ec6e84d81885a36026abc0311aad49ce242941aa49b04ec9394dd788f2394a0b6c16d1bad29c623f8a7081f700ec07d498b88ee262a6f8c11524991e763ce8df088d711ac003877108be0c42ae6c0311fc511562398454a6630194998529b898e4a6aaa2c07d2a89572e246848b19315726ae486250c4230d2ae4caf90c3e2bd2ae0c3d926c60f5a97bc1b525ed56f63448bbaab77191431a85089bff10f46ff4a3d8c32187c51e439f82d60e7aadcc6890d0e2fc2adbc70709d5524e07c9492ab6b1a2454255b1891e277a6e5c0f91b9556be251846cab571a4c3034a898cca2a22073c017001a039a6b5cc090d412afe6b5850894c7298c55f4c3f8cee19d461f42dd85ba1dba900d2010e7d56a6ad48c350c2630daad4c61f0c3231121efc3df09c9390e37182d71c85569e33586610bb556262408858ab030d4463b556b86aa0d6c62e556188c211641ec52f1a5e2163aaabc6490ad612c2aaac01f002203aaa3bc24328ed551e3428858aa7b19142a9524b88ea492aa99d1d3058d54be27d87389afb084c6be55238f0e4a5a55fcabf14c1547e1849578aa1736dc2595477848e0c3267ac6770cea33d2652c6770cea3292531c6250c3e298a5b5c05f1a890fae23f8db707d651da1cfc5af073d2d7e5b58b5f06aa2d625b5c35b06a22daa563c6770cea2b1a79ad1f909c63cd438383dcaa0b1a146c6425b84b601441ee54f1974a18845724b25964a2c8c30d8cfa964b18843098b24a9df188467f54e995462ac41a78abc973319dc33a8b9887bf014c1ef4a33892a32621e3c47d078d278633b86751465) (q (ReplayFast.packedGroup 6 0x1f3c3728bfb0f4625a660b8c330aee308caf6860300b225a461cc51b006642c48758d5b1fa125a689c913d2142435c3b189689867448c28d914a98473d8428d8f5a982f039c393875f0f861f3c3d18ed11dc63ac477386030aee1d8c7418e6b00c225a4af68eaa92d30c7c38e827312d24e3a5feced922ba146c8964bfb8a16139c5d7cbaf1dbe144489a4baf8a1a1454764484f90622a2c427904716ab14348124883a2ba13b4441489babae4212427c84f20661874820484f9516039c393850b0ebe20ac418884f2246452c8a98f1b0de616d401c88830d961f243e190dd229e45443bc85612be6257a427d3b501ce1c9c285875f00e6166c05c935f28d6209440e84d1106620ac44d800516aa043c2c180bd09461f54acd8baf109e46ba5aac89b0e4e142c3af859b028d226e393850b0ebe166c91a889b026a4d1c4284a8b81ce257628584e686030abc180493b8062023a443c1db0bce189a3bdc05d011d0c061808d928eab178c3a846cb8a8e1b2a3a8c723248d1b96419901489b7158401c84db0ef11b2e15d93c681cf24ec37280e70ef61b2c5fe8eb50eaa1bf43a88833110e43fc28690f4927720ac37f87510dfa1d5475a86cb01ce1b945fe877b127649cc1cb8141203124ee286902f1d663f8c443c1411cd1220e896850d22891b963bd86cb0eaa1bf437f8753106620ac393860326be1b944128e2111063f8c4438c291d663f141f290a6910f1dec41986f90dfa1d54372882b1866546c9b98b5291073ecc84c8c2907ca43d23d4c3e31c411b9607386cb1d6a1d543a88141072a30e41cb40e78dfa1be437f88331056220c47491f70f52039c88b908922723a948bc40e78f521c9c3aa86cb106220ac41986e50ea61bfc37c86fd1d6a2d545fe877b110623a48fb80e726be209471086031852308c3aa8eb516aa1b2c418882b10661b943a986ff0df21bf45fe877b110623a48fb80e726be209461487a90e4e3884301893b12ba1ebc44391090aea4452443c3e520c23a9485a47a98e4e1d543658831105620cc37287530dfe1be437e8eb516aa2ff43bd888311d247dc073935f104a388430187a91b06305a3d4c7a9110e41da073ca8b01ce575c443850d007e4414a0c9152910f43f489f90d7076e0b9c12740e78f6a398444390d520c643341db80e695173a7c545850d220641ec752914c951743e48689073226e129c9fa83b722523c5c127813d06be2a2a441c77b17fa1bf437c86ff106620ac4418bfb203e1434881907b1d66453274fd1390a1a453a5fdc8830ef62ff437e86ff106620ac5fd95d7204a14348828eb322a52fee441877b17fa2d543aa86fd0df21bfc419882b10621ed4730888720c63b1486a40e7a0c609441278f0905c2039a443c50d20ca3acc86d48838ef61b2c5fe8b550eaa1bf437c86ff0ea61b94419882b0e4e20c4301935f104a38845fd888712ee21b44414bfb8c062fec6148c17184743e47da83e521392fee87e913f20ee3edc5fd90a0982f1e9c3da90cd0aea434a443c7270eaa1b2c9af88251c421d4c301877b17fa2d5437e86f90dfe1b94419882b1062221c45688839276220c3d48c290f4e1ed473083e5182d1ea66118fe320d615d43d4908a984700fc043825104a60b9c787861d2219220e5fe877b0e4e1d54365935f104a38843a9860316aa1bf437c86ff0dca20cc415883112ba220c84495e506ba021a441c6030f5e220c30e85751e4a4fd4843493b984624ec7d78fd51d4a3e72611cfdb1f623a947cf493b8f6a308c730488797fa1dec39387550d964d7c4128e210ea6180c5aa86fd0df21bfc419882b1062462c443893b1b071e9c3da8e611852305c1f28c239f523acc7cd4c17a12615d4847493b8e4e1d54365935f104a38843a986030ef62ff45aa8eb50dfa1be437f8833105620c449d90951f56398483590ef17f707741f283b7083524ee30187a917f624ec7ec85751f912fee8548575217124ee301806712760f946df8575223124ee611835704e1221e443918b17fa1dec39387550d964d7c4128e210ea6180c5aa86fd0df21bfc3728833105620c44ae893b222e42246a790b722f23f5c1db898f8fea1afc9f7495d9cc241a48768fa7212200fc0ee8e5092771c9c3aa86cb26be209471087530c061dec5aa86f90dfe20cc41587af110618742ba857721663f4c7928f6300ce0304092924e91073f8c88491611f820edc25395e28ef71b2c5fe8b551d6a1d5437e86f90ea21bfc3a986e5106620ac4188d830ef6220c75088b31fd624ec4ae8575131e43ac3d49174931f1e9c3da90e692bb57e486f488390621b2c5fd87270eaa1b2c3bd935f104a38843a986031d6a1d4437f8833105620c405d8395072e4ed40e88c390056441c7f1915b1f7a3944852477b8ef620c43a886f90eaa3ad45aa86cb228e452c3da90d917f639a23bdc8310e4e20ac41986e50ea61bfc37c86fd0eaa3ad45aa8bfd0d961d446c18e9f115a462c458895d110622cc7f589750ef6263c5fdc1412069263e41886ff0ea21be43aa8eb516aa1b2c5fe8727105620cc37287530dfa360c74f88ad231622c44ae888311663fac4ba8e690ef724ec4c78bfb0ef63a8a5fdd1130f6a39824c7d1770f6a43a23bdc3b7131e437c3f987f109b21b143bd82e105d63c34073c13d2a36039a4c7c3b7007e0b9c3da915d131e) (ReplayFast.packedGroup 6 0x5374268850d0a323b3441588071d8628f2762c371021e50ba523cebd1482291426c8a389483133c26a937e947b28f4523861514813b0e26884d527713af62678e8a9d77133c268851b202d3ae626884cf203640a42888e909d6b134426787570c8a02b42a84d6b8d12124c6b54e418eae152a26fd2c320251316250918687d31a3c338400989a240cc26f850b0dae1b3c262801d002a14442869041208e3a740158837107a417482d90150de61f6c7208c97192602dc05c929520ae414c09b81d11f323d1c03083e90bd60022720d015056a0aa47f48ff51c8200fc966918d283138f628e8e3c913711d444d4ea99d524102759c75d01621542758c4cf20313abe26884d30d2e04342c34eab88ea12fa754cde50d4e1aa48d244df899e40921fbc5bb09bd0fce1fb83f29d4f1b24369878a96a705845a94ea380e2260a750c12301153a0e02d8e829d3f1bb43a04e83806207640484e7d8182048c6a54e6b8b762c241dc91ca9cd31a4435745e9902a536a2f3c5e71f1e17a481845e78bce17947cb45b98b723db42da8f748b7316e42db90209ccb053491046f18de2263a730c63d0bb9395e01f84dc951719f45454e51840202e2701c06f257d183630691b91fd937ee297814128f924d60ee89349b8b0f8c2f1814a9b7f253c8f98d3d8e2a34f26d5c05f005e077c0484d93809e507a6c1c54503fa353e0a080ba992f1c94a364c938f921d7a61cc959262509de461827698672604adf8a969847016c0ec8bfa98374cd44b74c178dd6147496c43cb80ba048c1e54c158262498a5fec6e723312fee28e9436975f4aac4414b17a3e64c72585c6e72bcd2bb64108604954b1c8c3ef918d010d2a2e23d8854931f0b9c8eb497392e6143c2898f1492e73c4c28c8f1892d301c4022829b016d239e35485f6913710dc98048838dd6143c93b481b8bca1c7c40d42678dfe0abc1818266909f11dc1c184be8feb123c344864c8d7f120433e950c8bfb1a4424d82368bc3065c79c84152459096e37b921e84ab00ec37a825482cb07540a6803d02c9081e03780430bc100ae015825b040e0aa47fa4207840e142c3728833106217f4af591352bd23b7a2fec831040e1fd45fe8baf04b600ac3ac850b0dca20ac2fe86bf054642c428d8eaa8feb2ebc6198ed08d7f00ac41586e50a161d64103825b10622ebc5fe85fd0aee3a7428580330a36308c8bb90b121d6520c2ff8877210a1af68fb94188bfb44fc8508ec9224617fc151857720ee435c7ad80312906106e457941884b7081c812883110561b9401582070836142c286825b0c0640ca12dc83110561b9401582070836146c2fe825b056a3a722fec83110561b940158759040e106c286851b04de454c8b28fdb1dd215dc1f2806703ba0aec9af8f6521de15d4412831b068a09c464b8b0b117e02ac7f58aa506c2107212dc83110561b940158207083614342da85fd11363eec1db825a8bfb20c441586e50056081c20d85b50de6146c2fe803f076e506412d88ad11663f24741918b12ea15dc15d87f51e5e3eac35f87de8bfb20c441586e500561d64103841b04de3e7c6fd8fe31d520f940ee85770ae60aec9af8f4d20d615d441285fd063615b41a28c930ce22c2c33d80ab258d106e137850b0e4e44d48bb915d08362ebc76f914b006657a430185771fa2308c1f28c39290a38dc842441b856a0aec84290eb007e5064456918b0836180c8a5872300d61f7c954884e88375064456918b1fa224e41f28067229652141388577063625a2103c2072081096e0ee83e50836239c12d918b0d79096e47488e712e6462c4c742079106142c301802b0dca20cc41588311516160472b8dc503ba3994331866d04b6014402382071b56176c58b4a8b8a16220c2b987271516003428485fd0ada19c434088669517039c27348839532220a4b4cf6103ba3cba441ce9d1062411c28a9032909f3d8416dc57d22e900ae28580e710561c9c418875f109e0054006801311060144023802b2bda0a4496e8bfb10461f243e182db0ede569c433402b90621b94427888300a2011c545882b1066014c1ee804d0056039c393850b0ebe305463887c90f860c3c5768969182e3ba47718eb1076e0b9c5fc4c17982e145402f917721d63e0c79181291ab9305e86e90a31e36521c8a84aed81ce1c9c3af87c30f9220c43728a8b106613b43018577182e081c1a2859b15da2bbc52c83511c05305654583dd0a162fec3018207221a2bc25fdced922ba14548a24a8b95163b7c0f18e7c951707940ef8f8292d33aa4842851520f9220e427850b106620ac418896917fa010c022888326be57b4412850b1106180c1ee910d1b7e3052441c883228925a642780e70e4e142c3af86e5106620ac41887c90f9e25a40218041008a17741ee830f151657b45fd4a8b909e25a402080e70e4e142c3af87cf0f920114187882b1066010c1ee88310bba00ac00980150dca2a2c5fdc89b17f6306c1da83b71f09306e60d8bf905ce353a5fdd0eb21ba143486b4a8b81ce1c9c3af87c30f9e1f24372883310564d7c3018577103a0d142cd856d0dc602ec3b781d108c6117425d8a8721de42548358e511f5525a607387270a161d7c3e187cf0f921e8c3728831175e25a2427c0e70e4e142c3af8831109e2a2c5fe87c901ce1c9c285875f1062213c5458bfd0f86)))) (q (q (ReplayFast.packedGroup 6 0x133c00490249d63145c76045df890e3b6c75844d5804e005426784d50d02201c2ef491b9236250a771c61b114656c2770c0f3293915ae2b584ac95372a6c69c4edfa30235e26bbd58d0d3917860b085e09147228c34e43d19306546c36e86cf0f163384a7089832a361b74367878b19c2121c01380bd07a24e649ff4983aaea546c3c38685090e008c540838d017a20ec0158a2f09a2133c4c1480f901e18f46bb4a3da9ca28f276ec69713e93b6e3c3951a9d8f1a142438ec69daf115447b45df9e7e06142ef4ed1890a1e1c4294ecf890a532a766d1a709513b1ea8d8ec38f0e2a0275dc4871d631a140118a80944302bc5104ea58f16552a72ac4d9203139063c3954a9ad31e1c6b44b5589361fe2523c15b26d928f63c5951a944316742a74a1d89020f6a50dc5111d25285e41882c493f3133c26a86810bb127d61088685234927762cd904093b31d5c3ec400989a240cc004850f209d26e621d825707b9263e34489d4930716747204973810615422c6c5930a95107e3478777083e00ac4dc441f8cfa1ab216dc2b504d5093e1b491be825f275407c8a088057133c015841f0a1a144c80e812f002a142c00e8a4705b602d40a0824f0b1a02f216dc24f025e291c36b86cf05b61b2ca7042db80560b6c20f496189365162127d4dd049e00ac4b08a1c883f107c4c7824f142e3af44fa441f883e291c097858d0d9e1b5c365850b003a0054af894e10169107e20f898e92c3187c75e8a1a91d310d492548bf8932489220fc02b0a32107a2cfc38d29c1163652382bd0b3d093e0158a470a16134400e8015099e04bc12780b7028216342cf88bf1066143480384a71ff120ce80284a71fed167e2858a47003a260c00a93e1016e00ac36b86cf09a2133c3af88391066167c2ee860b1479107e268902a849f00ac52384d1049e0af4474850d083d23a626884cf203a144c80b424f849e22fe01584d1099e2d5481947b58d221dde33f86ae849f04bc0158a4709a2093c80384cf0a1a4012127c4a7049e163616d84d1131e107e28c902a85b7133c28685132039093e36b86cf099e1b2c127850d1fed093e2688ff8825f00ac75884d10a1a409a015d03512e604bc52384cf13ba276415a82a9057a3b3401590f7212e443c8368ec91d8601ac4568f5923164aa4474402b9d9a04bc52389d9057a0ad415d89dd12e6093c0159081210a1ed425382db0f864c0c84142db817a2882015c973049e01ac76689dd099e00ac89a916f1d923b0c4568f6123164aa416d402b9d9a04bc52389d9057a0ad415d89dd094e00ac17387b50eb2288472a89f880573b342538973049e01ac0158a4713b22774285801d002a133c897882b20a202541f388bb117e47dc7f59489083a3c840e88eba849f3b34523812f13b20aa44ee90ab21621ed425382bd057602f43ac8a2080573b340978a4713b20af415482b513ba133c015909b212e417c85590af21621bbc1db824f0f6a22cc4b089750d8a1fc2015cecd025e291c4ec82bd05520aec4ee897300d61c8c20f88bb0fbe00ac763441f857a0ad426791f7049e421420f858c849f3b5c3bb86f505ce3b2412783b721ed1636840906d0f6a129caea8a20883f47dc26787a30f86107c2c69303210116368fb8ed70b1a1dde8978ea5221d16368fb8ed70dea163417387630eed107e89890831d9245aa015c9730e4604bc76687df00d64aa452389d9057a1d64015841f1eb223a62be9110883f25cc391812f1d9a1f7c03592a9148e276415e82b513ba142c00e8015099e129c49c8ecf016a107c7a5857d2105107e0e88ed1083e23a48fb8ed70dea5064127803f05ce44ba76bd1331d9245b2768c3b5076e3e040f78fce9d9f04dcaf88f5d0f6a2882766c12f148e276415d8ffc9d930b9c0434ec7a55209cc7638095290215f47ac4ec7a2e615f47af4ec385ce2a9275dc13d016927d626c8a1a93d3197425949dd92e6133c4f489dd0f9227d24f4c50b13b21f244f449dd92e604bc52384cf13ba406c7f2850f056a410a4eeca4702823ff44b984cf13ba291c36e86cf0f1604dc09782e112e6133c821901b1e7a0aa45528ff093d353742d049e38e222c2a097c50b0dae1b3c00a812f04d609a44ec8e050ebd2766267901b12e6143c821497389a240a2097c4d12052005400e850b148e02dc267812f12e6278c0a090e30a1e433a4b9c12f002a00742858a47016e1b5c36784d30ebe27644b9850b0d9e1b5c00a801d148e02dc2678d650282324c1878f0d219e27a487249d98a161b3c36b875f025e005400e8a47016e27646b281411926527a4ecca470a161b5c00e84d312e7437c09a87c5157d04be00a801d148e142c05b86d70d9e134c4b98ebb0ebe324c3de878713b23f8c1728f1d025e2afa75dc4cf13eb410c4eec50f203525ce1a6801d148e142c26789dd13c6359418789d909a2133c4fa850f12e60ba489749f5a0fe0b9c8b449dd93ba142c3678c97206927a62b089f493c74494287915493bb291c28586d70d9e3aec3af89e922b20d3400a801d017202dc36b8d65026e0c3c4ec835d06a6278c4ee8499068a0d1c96e845d273d3aee1a687d5002a0074523850b0b3602da75cca5510b62892523ceb9148e145475d498f89a2133c80b49618dde00fc173877712c221b44c74ebd900e290212dc03f04b5291e75c8a471d7a) (q (ReplayFast.packedGroup 6 0x184c2d2869d265617020a2c2d302893c961698f2506d605161a091ad028a0c2a08ac2d301ba0454aa14f61887a0812707c5db1c1e175a7afc4d90ac53d76342951b2aea1cb4a2948a7891e48b411647e99252229a393c7270fd21b8a504c3b51411027e053809f00513d6e9a192849eb320940da8e3e9e9b00e426e4f4b8dd60174a338bfa8013031402480089e8f461c22c82229e7b120440492a09aeb1b4c212839d0daa1b246ba472d890a241493988570f021b8a0c7c72d10ae1d9c0c748019002217a72bc6f70b6e395a537c05914dd3cbe33a869e9e131d643eb4ee98b4a1a1c2f74c098d12302434e4d3f81224c3469f4c938df2324a1f9c731066a0fcc147473d8dd61c443d285610e793b9e09992629dc301346c384eb0e0e2162004c00923113b76004950a9d770024a714e438012390a1f5c00907d53ae6004944e9b4f00246d34db7801236da0dec0090379397e0048e5e9bb700246ed4e4b8012392a75ac00924511ffe00487fe9cb3002472c4ea9801248523c9c0090f2536f60048dbc9c1300247044dc9801237226e9c0091ba536a60048da89b2f00246cb4db3801236ca53fc00914fd217e004885e8eff00243bf4d75801235d23cac0090f29208e0048822837f00240df4e5380124772728c0092ae538c6004959a9bf700248ef4dd980124b426ccc00929fd352e00492509a03002491e486f801221ba0c7c009031d1b8e00486e2805300240144cfd8e2e0174376803119fa4c8c6808091082a4edca324d018dda4a2267ec7170dda47b25a9c37906892c9e09b8dd89617011c29484e695fb013c9e54afb852e4f2257cc2ad1bf50b6e02282da9537471ca2f4a558ba207cc9094a5180e20a849834a4b808e1392522c03100b60242520c14f03de010c2fc4a398e2247ec5854a2fa3f640b2512c2eb17f1284e2099318941f01c41549306941307545898ae703422c624fec2a127f124ee02e893a93f304ec95d49f188ae23da4f0c2a51ca1275638a8e9e9387049c17386c0937b0adc6a749ab827a38c2367c1250d9d26860a991a908b212ca4cec4191dcd263e1b0864c923f140c99747c188ce11741eb46cf85ca27c2320c0c11a95177e00480df267d16467c58e8903a63daa2bccb53169d134e2698579188e186c62245798c42185c62544d395f22bf43098afa87a32c941e8414580121c14afd40058012051400240039b32000c91544d180224a2a267c7c910a50f4667e8d010c2e2c9a097cc850c422c1a015c42327d1008e4049578803b07d4423401586b648ba004c9c3003a29441e880091d7255d476d8a39002a28bc0158ebb106e166c2674015802a3ad401140098012142c504859113aa123c00e8a510af213442ef899d0c82291433a84d31496270c309821105ea113432481a101e604bc4a48a130b1223fc7848a5506c227d425789fd08de468450744d3803a2944504857909a2134c3498ee10b1d190672980088bbf00242c8801d131e29422c8cedd138513560859594883f24a448f4023802a008c5288641083d008e1e885df1d7100763e08015802a007452883d11d72008c26a8a24803b1a3c33e841f13c24694358801d153616445174015802a2944754841e802b26ac3088015134218844fc89bc802b26ac30880151dd23cba013c3610f7500564048027002a1b3c0c5955c8d9f1b3c4d549ed86c2555a4d5ca0913c226744d589c304221a14243802314aa0d84324893f1292232447f917d0962284c2088419141e27b4404941b073a1dc465c89fd08e2562424491e68047278401149f9804e00544fc8a41102a0612797c9ab0c422912792c2d306d60d1a791c46f083212b24f0c9c313c2009c3de4ebd8d2a1312512c0270f7a270a4f0c9e10056174c4e14a0987a228924f0ca2f1ca615e426880270b2a497c70693ff1385263e26885790b2a162408780f31ca627844c786a1127a460450489d49ca718ec75e4a09845e125450441f983f2394a1e8c3d113853c8624c836912d53c767f99055064e3d1278dc0e306153a962ce8ea49e33065c6b54f1787124dd2449c8930d393c561ba890e9e270e2422095109e1f212c236401d803a00542a280b49e1b1d5c4234df59bea02f2760c47b24b13abe08783449d4b1d5c3eb49838932470a26dc6ef09b515e62bc8a51138619fc10891a50af21a3c52847c18c86107a011c027002a008c24386851c223b6c9cc818b24cd1ef670893fe8d9f184475e4429885223aa2bccea50f821b3c51c85790f7a260c267ceaf144a19dc760868909a2133c2a586450c6226ac7718a4a9e173624ad849838d9e260c4e147c18d9e28e433b85791d4a1f043de8f0b094a1344013801d099e270c7868479281e1a2446394e1142607144d581971e723ee47d98fbf2302143c49e8a2f0d3a18442a54f0b9472267400a8023144a1e1c4fe80eb06b6034c7854eaf9d5e2752760cec1145d3c3651289c3281e2752784c593145d3a96a8d89c2898b042c26249f5891e56222e9d5750ba6557236ec48d095d1b5e229844905e109de13b89188d9f1b5c36e87a113ea19743478a510d9e15e482046cf8dba1b3c75c94b31d492a6e26884cf153515e62bc89f593ea270a004c009145d22fe1b488be9dd31a0c9714ee7ab62460cad94ee5885e558a760c4d1099e4064813850f206d130632584c08013) (ReplayFast.packedGroup 6 0x145c28785131d36408c822803700820acc07492ad28921a0c24185d1096538ee01886ed10ea22b44a7808f23ae0d7c3a04aa58dda49b209bd3131e8900de391813d026e3c0c7a282e5006e1f7c55288bb204647dc54c8923209938e66e28f7703fe4f5c82c883720893716391806b148222ec48893231b8a1d4226fd03109be0af494390451c13182c2f38c3689bf137c7cb4e078aee0d12701c93b2472571a6eecee7026656740764dbd8bf641126dac071008a0caa052c0a51b671c544419333129e3ddc8f98a0d1b5f4c5c7cb40a58dd60adc15682a120263f9c7f980a527ae518c7cb8da59eee29044a84d6980ea01e42f34d6183c2076c7bb80091f2d33c6809900120ba02f42538cf09aa31a0440393730f061df442a883f08b61d2492986e2986b0db48d64af1890e551a2e3c5c70ce1294e019851b251d29361dc81df15e128f6008800d0395256e02293f887971c9437f82af12b50c9e19383cb25222cba511c49d06d6567c5114a3b891e3c8a513c1bd1155288e24e82d306820a142428a231b3208549a24a23890a1274169846b143f485c79247ff884a1ffa50cc6131dd120563168814933b11bc4ce43f7807a0fda393c6891ac109261248726942310c47dd4a0f8d024e52506c0431c05282e34a8f84940f00447c149fb8a92283a2f4c4810bd127be1528ea293cf1bdc61a4255877609524edc4631b650b6e37f82da85db11cc17649d781ca36f24e9ce391b4927461098e068fff12743ff49cf8d263aa21efd20507bd271e23f8edc91cb1e4c721480388de2392009c0131005271601b947a92a718f44a949bb871249624d2c4312745267e1248e08933719dc62146df900e373a00ac48f00291b666ff8aa9101d15ae2b5869e8da311644c441c789063c6a033c0672552415494e90488143123c9f68d788043006c36f86d11479006e4cd80210242071c05089bf236e006c4e789c7090e1a14761401b8142006c51143bf88260e6c1df401b8db20d84529834d137e121c050899f0036275a4cfc78728ed1b664df8f91137e121c01081210d0a2a0218ec4851ad102860e381210042269418e92e10db2267c05089bb069a0e244f389db132e271236cc47b0d0a3904540431d937e3edc24c8a07038e26944df8fb7149a048424c93d90dbe1b643d091b701a209144e989b701f222a47998f4311220c7409549cfaa364b9a4e6c67708de263a4e5c355132d271e4e38328939311c46da49c794a6216c51149b589f23d6a4d8c5c70be9269e77d8ef70a323bf21c9c34b07251efe3df87cd0689071e35f81c6934746dc0688996933311bc7d44997936e03e4a4748a788624c92123c61305e9006e050801b088a229c9d28759048e400a00dc01b0026090c0108fe9200626c417280ef1e09006e009801b0042265c21d88091d75265e4cb957485d30ba477782e71de5265e012880727fd26561728d5093230d3c254443f8c423cba1f6c685043d091e123899713220d744cc4247932a287c1af89ee8143091c05084590492090c21b95368143091c24d80a1138a1104123849b014212644e489c7136a272c24b89c5004a006ca7081c513460fb41a9952713a10fb624d8497139a10541228441211a4e947d190c707da20ac86440a1848e126424b849b048a006c1218021141a27ec5088a07134e27ac050843f139e047c4cd80f906a23d247a78f5107ca3cb41da81ef1e51269e1238499140e27ec1668a0d08e6125c508839b041e126c244801b004a07144d38197141628640798daf1bb9286624c8a07092e28444d38197004a006c24d81c5048a3e1c18d8f2a9417125c50889a7032e009400d849b038a3e224fbcf4f1ea60fb479649cf815602824dbc6891b9526d63f79575137d091e123824908f611b433180070ee2552a050c245048602824d2c21309363ed24cfc4770026091c1218021070638ea4cbc35b06c227da453c0ab27c90b0e05a82c2838f53440e342278d16066445341c7a9ba18dc31f80250c864ffc4db94dd0c86009431b93ff0c7e004c00d80b5038e1b6431785090da213a40c5899f048626d40b082271ede14447b642279cea39cc737850f1cf220f441b8e71076e39ea0e3d4dd0c6e009431780130c86062c31f867d0036090c4d28a0b144e071c4e785fd14321064a6f80b5132e022493e883b1d11071e51d89a50036009433e82270332071ca6f8a27134a004c00d80b5132e022473f4e1d811238724ddc9b101a626ea7dec75927493eee0da89329ad30db46b44fb9876a40b40f192109f6f09241238211090e11b27dac47b235d38a60588e2885d30bac1748fdc87e30e6c1f84f6988264c223b7c6610edd051624e82d3068e0844241846d07460e940a280dd01ca00a240ac81527cd3c3e0698b689d6f01d403e933c95572aac7408fad03be3da2555caab1cee07647be4aab83aa074c75b40e9802e003407445fd89361a4471c85fd1556084c23d954d239e12f40658f0e9a87350c1164fb1853638827d7c5651f57195c2df4db5891e0d546da8dca830720540c192969f5319dc3fa4fa78332186c17a4fa5821a4d6a7cfc4a1021608ca311c6790c453e761a7921c9eeb11e433f94971eea12ca7cdc6871e5d3e162d781b90c113e0e00f80191d753e06713801123753dd62fe800915551fa6abf87e913bd3d9627c95aa9ec7))) (q (ReplayFast.packedGroup 6 0x3f2092c9af207d0206a21892327563c0a001c08100063a6c074c53b207d000e040850b00063f9c01b8ff3006241347bb803b00b2049c5379475024a21dc43e8f0320a247dc4ab8d8701f6416440090550e221eb474f408180063f9c01b8ff3006241347bb803b01020c5c18f905501d241443d986f123ee25441068e9b024e0492106cf77007600c482692371c3e404c1f18291206208349188f9720b20754a4242918dda1c5439f420da02600c48268f7715723ee48224125806241340018fe71eee00ec37888b510fa1ecc01b8ff314de34bca1f851f1f2e40c455c904481d3000c7f380371fe600c48268f770076020418f90550e620c5c1a6870326763c0c0929443116a21f4273800d008e0a448f58e9b059234bc1fc8f968103020474d8059024e03a4828933b1e061b3ca3a87ad0a2e40fc82a8575206103a63d986f105ce0d8a040c04701023c0c99d80e920a240c437891f712a240fc2ba80fd93c64152040c6cf0f660202074c7150dda4cec82887b32b5a1bc2001cf770e16000c01a802f1e063a6c81f853b25dd000e0018e9b207e14ec8fc40558e162c2a001c70b00a600c48268f77024e01540ef81d320263e5c0018ff32626230443e895d0ef5000e1fc8299286201ec14692dd20620c5c3878517000501568fc805520620356291903e80ab47e4285948310ea47cc02c931c80633ddc0188f4501d2400402a903101aa3fcc01b88bb1fcd03561068e9b024e00bc02c8581117601347f38f0305ca030406a80fd062e2a841539013057e3284457948281ab0304017888910ca035202ac0e920021bf47bb903f284a14e478183271fe62a6427391f91d3600347f380550af64112193c539006e0abe8fc8fe6849b4fec82a40e981d23ddc018903f0a7a3d14a12883d1e06404c01a85151d360afc19382af05463f9c1da824c864f509478187cf0dfa31c464b8b2b0e56415481883271fe5145629e86fd0576488c31e8d4e81d303a454c8e9a81d341140188f77005e078407482b9055e0a8c8098fe7076a40fc126cff31e8a0164a128f031d4221dc43a91f723160934129825105c21adc828827326a23c72074cf450dfa40fc3e794250a72325c5958f0320aa40c428a93fc80633ddc074800d00ea01b403c80771f2e3a6c8188ff303a600bc0188fe70a82400415793dd267228a48228d690a2a22f491387508a8300bc02b80a9208a14f495c905918f200bc1dc8979207d03a60748fe70a824114514c53d23f125e615f94251e0604a4045887b1fd6514482e454181d23f9c45d8541206122f602e8de11ab2023480981210786464481f48bb80a616022a0c0e91fce150474d8de128463fcc7bb81e1005e017428a92c48a83014c15a8541164e40fa074cf7701d23fcc90c9001207e50942bb85391e0640c402a90450af63a6c1548047164d15ee172803b0252078402f8d5d0116416443b91f719420cfe41c901280ab0b9401d833f1d3604a402f857b054e404c15f80548af70cfc74d872b25ba20dc41e83e320b2404c15f948481d339c401b900101d23a6c01d8de1207e22ec9768515208a14e42bd88669177077c0f087619c72404a018c037200203a474d80310dfa003403a80791f2e40c405490450a7a4b2495c84e91eee41642d981d3029a398a15fc1e503be41149648f7681d301b409a82bb275d02066619050806f40fc0748e9b006e40c40409023041a413438b86ed0aea41543d682bf18723d12040c081207d0c6e2c19030810302047a282bf806e0ace2bb9030810300fc01b903101d23a6c039834d049609bc18d8063057e3c0c0208979024240fc297857520aa1c7495488bb117a47dc4b286f1010e4144170835f0ec24134159808120891d8637c87c90ec21e2a4bcd03f01d23a6c15f8f030082018c01b90310aea04f482a871d255222ec8fb808705c203ac05f8a28857f018c01b903112f25222074c0e9204600c401b90311cde049c15f40e980ba00dc81880e9209a1c5c71d92a9262641542c18f449c7700c445d918b23ee38eca2186f10a163c0c99d90509ce3380c8184e6f9e8a380e2bb903e81d303a481f4c79907a404a15fc31b006e40c463c86f1010e41441708e03209a0afc81f4e0380ba1c5c28e8669231638ea15fc083006e40c41a6824b04de1ca497f87c90a5a415425c8e03057e390e28d8e39907a411263cc05d12f322b48c592a909bf4154187c575207d03a601b90310aee3d14a128f0301d20af62ba905481d31c749fb4037849603a415e850b006e3a6c01885110a2a40fc8119045284a1bf49648f031eee04a441e8e9b069a09bc80982bf03be325c4bc9054806f0af4074872300d60c3c811803f0a1a40fc8228037250e404c26f88bb154b47dc3efd4190f8720dc82c44dfa5521f7c82a857d1e890c3e54c80e885d315f482a42bd81d21c8c035834d04962a9474d903f006e151c15e9023135e5094828830f1e060ba41288a9d115a462c954827320aa0d643e18c78857b03a45528e9b207e151c01b84ed09be38e480982bd03ea02ea552c031207e2a94781812925ad2a9601880e9284a408c37b937b10ea22b453791d71e8a0b846ee40e9a09a2a948268723069a092c137850b0a2e143c2898e9b207e408c822803701d2011c159944300da22b47a2918b0fbd03a6826834d049609bc7818aa50a16) (q (ReplayFast.packedGroup 6 0x411402a9013053e0cac7f381351e06064c7cb81db262e489c5224193848a000c028814f15860fe414683171b5239f47a2413581f64114018850b0006103c82c896f0d86253c6b091f3065a3d1207dc03101ab14dc81f4055800607943618fe70e160a5c6bd92db1e0641440168bfc80a70354018403580123c0a018c00326c61cec41f94270007014c818813501f63e5c0c980352026000c8008031209a3ddc02a9059288a2eb474d8ff3008e038445c4055826a014c818803520260154018904d1eee4a7c2e78e9b2856145c6d58deb1fcd04d60299031006a404c02a8031209a3ddc285853f1d36017c09a40fb81f6064e02a8031209a1bb43748fe7041a416207dc035202600c48268f7700a640c402a80032002511474d804701f5014e02a8525055e015429280352026000c8008031209a3ddc01d80531d36011c94f905901f63e5c5d681d51fe6521439b82a10f5103ee8dd80e1828240fa029c053006a404c018904d01f63fcc0708cfc81f700d48098f7703be00c4826902d116a21f4456889700aa149400190011bc22ae454b8f970bc6016c0a68d2f0346048481f83e30ada239c4c091f523a5014e01a901300aa000c8008031209a3ddc6f087150e2e1c448188ff320aa149457d8ab9152e1d1c19a8fe71f2e178c74d91d3205a016c0e9814d07c6064a01ac003200200c482680350e2a0b9c818403580aa000c8008031209a3ddc6f080351fe60a7c1188e9b01f600bc7f380530e160bfc57d832b1af609a4818807700f63c0c17b85171e8a3e5c1f9812303a60932118c0470a7e08049fc40fb80aa03ec41d905881f7000c80080351fe60a7c02a8031209a3ddc07d88ad112e094413582311d3509ae285829f0a2e40c49948981152e4ba47cb42519eee03ec8fb895100624ea482640359eee08fc01a8fe704a209ac74d8275009a3c0c148905901f622b445a887d263e40fc7a2937b05650a4641d805484eb00d47f38031209a09443768f7704ea416490180fa84eb015438385cf09d509ae7bb803b00aa000c80080470a7e4a7c15b934104024cdc05c89f913ca41647a28f9700ae3c0c07d80c11cc9094601a8fe700aa000c80080e11d360adc11840e18a1600c4826826f00ba145c818903f04ea01342ba8f0301c222b48c5826b04e5038602a8f7701f6094482c80e120a109d602a80032002378497a905104ea0b841758f0325de04fc3649449255a3cc42e585f70a1109d6018904d1eee00ec1378923115a462c139857504d715dc78e4035806a142c8fc42318a1608c201ac0032002014c38582ab04d2378413583c31af63c0c783905900aa00c48268f77006a3a6c29f8231840202066a7903e806b1ba402e80350e8609d44a7895707c6462c43e82730122023c98f831703a2074c0908f451f2e08c470d405580064004018904d1eee378482280551d36147c04090310522404c17382e91fce014c7838afb20b23fcc374932685d300c4826800320020204818829120260b9c82280551d36147c7bb86ed05d24c9c7f942e98062413402a8e9b0006400404090310522404c7bb904503c2147c994829f0406035457a42e78e2e1c447f9905500fe0afe14f9304852302048188031209a411402a8e9b0a3e000c8008f7705223f9c67e93bb1f723fcc38883e320aa0cd48e94291810240c4581903e81033ddc82280551d3600c4826851f00be02048098135a64236aa040c031209a3ddc82280551d3607840178003200202047f380531e0e41643749198810307843614055a08a01547f38135206200c4826871501021bb400190011eee0a449dd9013255e00c48268715008e4c5c7cb80e927c10a4615b8124826b411402a8fe70102000c8008031209a3ddc09a82a1056e3fcc9de9012826b411402a8fe71eee00c482680032002011c0408529026a404c1da8c19108a2034585413580e602dc09d8f03026a3d1406080b90dda00ec11e93e11f2e053403089e5086221844c0895128ca3fca092d3bb202502060238003200200c48268f770a16144c818903f00e626bc0a0857520a202dc82a82b7202628e48164055a08a000c8008031209a0154289903115f240fa02ad045010201548184081a07e00c482687150e16000c80082ad1af63c0c0238f770a7605045938969016e3d147f9806f047e4cc47cb4003800603a404040fda4923fca040c081055d000e0018f451ce23a6c81f8031209a145c07e8ff300ba3ddc01780811fce049414890510f663524937895702520afa148cf77005e014c018904d2bde399c8224125806241347bb80fd1fe61ba4373905920a203848228cab10fa41744ab898c81fb00c48268f77005e02047f380fd20a21b9c3d9812520aa1c4414890310a2e49bc02f87410252255c81f82bf9e0621f4a34931b20890a460018e6e824b03f48288031209a02047f380031e8a3ddc2e6829920260c6c28b8715136636aa07ec0031e8a03f482a857d207d03f6018904d01023f9c3d680fd10fa255c092420d8b9e50aa092d1f90a161d1207ec0811fce014c7bb903f160647e4af790310a16411402f931a8103000c7a28031209a3ddc01d808101fa25448fb944312463c0c170804d1dce40fa07ece9b209a380c81880fd207e1eb417440fd8a2e2752040d04d010247dc4a8812520a21ecc07e8291206103f6828904d0b06) (ReplayFast.packedGroup 6 0xaa474d82a720260a8c8008245011640c402f89c51e0600b443b91f7011a40fa016c001204600cc5378e8300590236000902300620a747f386f7054640041548e9b011640c402f89c51e0600cc378808720a20b8497f8ddd20aa17547a2408b8002408c01882a91d3600cc15382a320020a747f3808b10ee47dc378808720a20b8497f905d20aa1ebc81f852d01f633c2045c001204600c41548e9b00660a8c8008a6f1cdd0216000902300620aa474d8033054e404c1519001053a3f9c0ef87e1116a21f4a418f451ce201de2888daa80631cac000902300623ddc06a8e9b207e01dc7f3808b200248643e78f4500b2021480985270a16144428d875f2062411437d925500fe4164add8a4c810b01dc7f380d701aa3a6c0188f77010a02fc41e88391f2e24248229059029a22540b3408b80ee3f9c045903f01aa3a6c000902300623ddc0938f450aee40c4288805f0a4e07fc032901280ef022c06a8e9b1bc202348008129024e3c0c7a2804b00ee4f2a046c08b01aa3a6c90c83011e8a048c781408ba07e035c06a8e9b0002408c0188f77007a1cac04692191e8a0164045887710f647248fb91e1017e404c3f08fe71c6e142c2a1852d208a40c42db888727f63e5c7129054811b035c06a8e9b0002408c0188f77007a40040468f45026a243443f9482826b4004046903f01ae035474d80311eee1cac0009023026a414464980bf0a16150c809820b10ba29647f383cd028504d606a8e9b011a3d1402c80d700623ddc00090231bc21bbca2f9045106e41641fb8b091aba15842888fe71e0640c4025807f2795023681f80d701aa3a6c000902300623ddc01e872b1b1e15dc1f190310a22017c046887710f647247f580d701aa3a6c05f90130d8e417206bc0d51d3600c47bb81df03a6404c0428f9681ab00c47bb872b1bc24f7c7108fe701aa3c0c09a8f45207e0004811803d0a8e324c828856105d6083480080d703262214818895f0aea1de482a420d8a8e00048118d4f0d9610c437d901320b20ed42dd825a83270bac00090230ac200f448380d70a1a221482288b5106e095482c413581aa3c0c00090231bc24f7c7f386f70e5600c47bb92190b9a400482a903f0a8e15dc649903120a2158426d87790a1a257c822890b106e0fdc82c40e98b76398a06ac071207e00d62a38d64806340fc018872b0002408c09a8e9b006600d428585430a5a411481885e700be021403d901325ba07941f1809110ea21ec8f98feb083a4174253900124324af47a2832d20a900d609a8e9b0062178c3958001204637846498a9720a240c42888035208a20dc82c80e91f2e064c7f38e3715fa400403b80d51e89064e0009023006631e420d8e8281d31cac01a9045106e416409a8e9b0002408c01885e3152e40c42888c931bc2021403d901315fa3f9c1db8947183100d609a8e9b0002408c01885e3152e40c4288872b192641441228de10bce021403d8db920262bf407481e51fce3d146aa8034826b00c42f189fb0a8e4d7c82282070bcd00c6018903f026a3a6c2a389ee826b000481180851f2e02fc48491e1107a20e482290590a36076c2da862681f7000481187cf0f9240047649050817f0004811883d1072411458a905880cb20e482c4031a07e02fc7a2806500623a6c809872b01d22a846dc828f20623e5c0ec80012046144461b88a715e903a63958c9320a2404c00090231bc203a4818807f1c022a5c4c0857515fa15b424e90551fce03ec28d9045129a30cc41b85f30b924fa422d846707464164a3f83b71e060c4c51240fb9926414402c8001204603ec4e1900081f7324c82887cf18761e9c82e40e98e56324c8288001204600cc28880d520020cd43e78e3720aa1d7c7f3832d0df6244435e905881ab00048118511006629bc43b887523ee47cc764832d1fce51bc82a40bf80ca00c474d872b0002408c6f080772432173457e900120aa3f9c81f8577192640c4828851100be1c6c764920909ed019603290310a5a40fa032d03f00623a6c02f850b202600048118543208a13cc4888919239221fc58a8d5720b2512c7f34031848a01c402195c3062e00c4103814f141a142c29a80290242040481880bf1e8a019448984f2806301c4ae1872b1c4212749f48409006201562a3903e8063010c12280710e5638841d1802908ce570c24e8de113f641140009023111602e4018903126be24846ec94fc806313b4286860b186d00060008e9b00622a64826405385760ad480080371fcd00c60008e9b01d200c2001d277206100060018001209a1bf402884e70a7240fa000c0030062142c02a8ff300a640c438a840f20b240fc29b904500023f9c361896f03ca076c4a790131f2e47cc03d83f907f6483a000c003006240fc29b904500aa3fcc02990310e2a142c385800101aa510403d90130b6624d47cb405580ba00c42858003207e14dc29190452062103c60d9058805b3e5c0048f4480030154800805320621c5412280310a16000c38580d520260004781802d025248aa000d0310e2a00c428580011f2e03ec82289350b665102000c00300123d140938001208a1744a204001a0621c54018850b00060794000887d081e255c66f905881ab0a646c9405580a640c4018813520aa0afc809805501aa411209ac05320621c5412280310a16000c0288de101f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5c3048f4500c216bc94d80291eee37646f8403d805a413400090230082010c0228f031eee3f9c2db8994806f00d47f98a970bc61cdc7008071048a0004811802d209a1bac150924d062a26045508f4507c637c40059045006e3ddc480890d10da00f40228fe7205a404c1998f9700c24a6a01ec071048a27f401481b50746556201bc043040e00a40a98608801749341508aa11be20cc418b898107c61cdc18a8f45152e178c0388245005a413452885fb1eee3e5c0a680610016404c61981d50746068c0148899008a47dc8168fe68017493478180c10002408c01c84c71bc236d495d8fe7024208f40054035806a40c401b894f231640fc13785750aee3d14031808a806f00b4826800126ee408a01ac001204600b48268baf005a4134035931c806307dc7c0402d805a3fcc0188e9b00a600d47f38037200200f47bb806503f601540404065807a3ddc01a8fe700ea00c474d802d1fe60004811901300ee411403285352062261c6e28f9680cb00b47f99013007a3ddc03a805300623a6c103806480ef00b47f9901300623a6c01e8f77008601d40298549252a01966128f96807b00b47f980351fce01d402980311d360004811803d20261f849eb88ad208a47cc2a48065012500f603a80351fce0004811883d208a395c48489750b6e20e482c83bb0fe500d601a9045107a00c474d8035208a4fc47cb80771eee05340009023007a01d480981d51cd61f0a03bc0311d3600d482293f11f2e152403a8053005a3fcca108c25202500d60188e9b00a601dc8188aa7048601d40168ff30002408c30880351eee5084a25808720b2178c30586f30b6a1d44037814f141a24446cc91c9011900d600090230b6e02143929055005a3fcc0188e9b00a601dc8188723008a01d40eb8f9700de40fc2a38b27006a02dc7a28f1d1e060484320408580aa0212046cf4d1e05015601880551d35021e809802d1fe600c474d805300ee40c43918aa705b611f403a80012046512c82c85b5126a3e5c0a58ac1269a35f2042c0530dfe1d7c0188e9b05b63814553407785b62a9c37f824326be1ca429a875f1c8a239203ac05300623a6c00090230a1601d4822850d207e40c439480771fce1bfca3e859b0ebd01de02980311d3600048118075208a1434818903f0c3a3c0c2858729192641442b0802d1fe600dc175900102821b2c9da86fb008641642dc8f770776096a029c0311d3600b40298ff280eb142c0188e9b00ea3f9c0228077206201cc39495bb017101de41e80751fce142c276903f005a00c474d8045164e1bfc64b8f1d1fe6404c9f88f9707ca102c16d8c07068a38cc45b941a80eb20f4809850b00623a6c0168ff30002408c1258037200240fc41b8d4f1b0641641ee863d1eee0edc97e40658002408c01f80311d3601cc4a69307106e3e5c7bb905903aa053407440318002408c01890131c8600c48098001204600b47f9807700ea3ddc0f0805d14a6019203ac07500ee00c4809802d1fe6000481194211fce00dc80082b90f8a20e482c80850b6a4144605876705c249e2042c0372002000481186f70c2201740198de120b216d458a8a531816240c48681d103b60b84175918b10fe21b47cb8f031276094c0a7804902420ea40c2818b0722086410d831706720cbc2eb827108da16a41f1947880eb415403a90510ec6000481186ef005a3fcc38e80770062404c02e8033047e131c6ef8de3010a50847f3808720b216d458a8a531816240c48681db2316252c436827326461f74129832508ae238c1f8408780620cfa042c02d1fe601dc000902300ea41443778f7700ba2a6a03ad05500ee00c4809802d1fe60174000902300ea3f9ca108f7715364c6c379887520b2462c1e795c704ce400203ac02d1fe6415438e80770062404c02e8001204600cc6f080370dee400454d82b90f963ddc81f80851e06351c7a28577019604e481880a91f2e07c403a82e127a2475a03ac07507220e5c18b8337096e09cc23688c11096245c3aa40858f960c1c0249405027e0e4477384991b3603aa03bc761006300b47f9805d0002408c019803100ee230443e89171ab2024482281d91f2e2534049403180623f9c0009023006600b47f9850b0a22146c8189045207e1ca44a685771c6e3e5c8008d5b1e8901de03b9031005a3fcc02e8085061e022a042ce7100ef00c47f38243005a3fcc02e8001204600cc49c8b2f259a3e5c18b83e3010a246443f8d5900ee024404790451eee0744090804f029e021c6e98e1a810f00c47f3802d1fe601747a2903f0116049c2a183cb2001021601680fc806300b47f9805d0002408c01986f70062021443b8875239247dc8f9808704a650641d583b3207e02342bb8093a49240c2046d0590df60b84000902316de06748f9918b005a3fcc37b823f098e377c6f18f450116024c82882e30ee615d48188723165e1d444a583230b4a23c4168408b9fe6415478e940a810b00b47f98001204600c40198d591d0641147cb894d206200b47f993d10fbd00c60168ff300ba000481180330a22146c8189045207e25342bb8f97106e0f9482c9419115a462c13885751e3900b6000902300620aa414e82a3054e3a6c7f39001202600cc01685110a3640c4822903f129a15dc7cb8f4503b2520c5528876805b02147bb8001204600c414e8fe70dee) (ReplayFast.packedGroup 6 0x6c2ef41658036271a0a6c01b11c9052e00d83ea8283006c75c413d8036369a09bc01b1b6d04d600d81bc8253006c72f41278036376a092c01b1c95044600d8eb481fb006c3ff40fb80363962074c01b139d038600d879281af006c4eb40d580362742065c01b1b91030600d8dd2817f006c6d440a9803629fa052c01b0efd028600d87948127006c4114091803606fa047c01b1ca5023600d8e508117006c7184087803637ea042c01b1b31020600d886e80ff006c3714029803600a2012c21d043e116432e82368043179486e401b93d626fc010801b004a561c7de84450f7901de3e5951a80eb10f479e407188de0282033d12d22be147476c401b803600844df401b80360e2c4f540658c2617c2030c63f0d59016e2fa867080b312849f1405590de00f2029c5a70c561a4c2818aec807f09ec9d0403d8d0637ec8c240338fae1d9c3ec402d822e044401481bd2859002e3ac8373058e0114160400388020ff42364001805a413400090230006147474d903f0a1e40c42ba9055007a1bac0058fe715f240043d68959005a413400090230006147474d903f0a1e40c40058fe715f24004022857500e61464822850b006617ec7cb80671fe61cdc4b4829b0aee3ec455080b90056288c9df4033805a41340009023000640fc28790310a162a5c7f98577026d002e01f901300060004811802d209a1464822851d1d36002c0fb81fd1f2e3ddc81683b5116622540b2400b807e404c001850b0002408c016904d207e143c818803d0a3a3a6c0398519208a26ac78180332002002c0a08ff325f202d47bb8011205a22b48c593ef1f2e17ec2bb92f2806700b482680012046000c81f850f206215d482a86eb0f5a00ca01fc02d209a000481180030a3a3a6c81f850f206215d482a80730a32411428586eb040226f44d590011e061eb4a548fe700674fd417288b111b2571402a4003a07e000c74d8001204600b482686eb006621d443e91f312ae34f4030403380063a6c019802d209a0004811803f0a5615dc27c84fd208a3d1402c8d5317f63ddc0e881db269e3e5a01fc0012046000c74d802d00ea413201bd55527fd00d64f48236800700cc016904d0002408c0018ff3207e15148229463006640fc297903100064df47f94003806600b482680030e2a40c4297903e800700d48008001204600b482686eb006e014c3d69055207e15d401f800280a700dc0009023005a41343758741207e00fe0009023005a41343758951239213742d9894f23e600cc2a2852f208a40c43068be3262e41647bb8f9703de29040a791ef1fcd00de019802d209a00048118039007e3c0c7f3829b207e1514297813d208a36cc8184035805a41340009023006640fc2a281410a5e41140529030806700cc032903e806740fc016904d006a3a6c4a7918b00ee40c4038803320a2014c80080370aee016c2ba905501161e9414f8c3a80b700d474d8077206200b48268001204625448e480811e06014c800813f12ae21f4038803717f615dc0e88c170b66253c8c58de10f8e022c03f873705260c14aaa87bd01d9014e4ab887d00ee40c4000805b204500ce0408f030002408c01a8e9b0066255c43e894f231601dc818807100a6378401b8b8b2aba08642bb85751a9a022a040c0351d36255c43e807720624c7c73740778002408c01a8e9b005a2dac826407596d640c2038d03f2026000481180351d3600b48268065129e255c6df918b206221f46118f970aea15dc7a2805917f6022c0f28dbd152d01960009023005a4134375927700c31d0c01e903080b700d474d803314de01562bb8f4480a715dc8008a6f1e8900f6016904d0e220af201bc05d00b63fcc9948f96806b014c01a8ff300e201549838f77007a400401b9031005a41340009023110625448e48b0920b220ec809947120b90156016904d006e40c438a80351fe60004811829b054a3f9c809805511064eec6d240559f2e01a4016904d000235148114053805a413401b90310e2a00d47f9800120464114029829b054a3f9c80993d711063ddc4a8894f148247cc6d74053a08a00b4826803720621c5400090231c12081c9998f76807b00dc81880351fe60a8401e9045005a4134000902301c236ca01ec02d209a00d47f98037206200f47f382a10e2a01c49838f77024a00d47f98747054200dc10093411a9e162201ec0e112d100de01a8ff3152e00f42fd805513022a8401b8fe7008a25a44ad810f144600ac1324037807a00d47f9807100aa4c1c7bb8aa113022a5c2fd80372002014c781804113c2404c9f4941680ab40fc01b9001006a3fcc14d8fe700a63c0c1529013007a01c4016904d0002408c2ba813d20aa4be49888a2f1eed014e0168055209900f601b9001006a3fcc016904d00a60a6c7f3803d1e060156a1984de807b4114000902300a600d47f9829b1fce0a9480993d71eee00dc80087371c022a5c038803d03de26ac81f403d8002408c822829b1fce0a9480991c120b24f5c7bb803f007a178c03882451f2e562c30481dd0b5e16b401480c500aa25444aa91f70bf2478437880ab0c52414434c885f1c624b1a02ac02d209a000481193110e8a41543d9885f20a1014e01b9001208a00f401a8ff3152e178c7008071048a0004811802d209a1bac6f0898115420f8c24e80b9016e06d4490802b021e)) (q (ReplayFast.packedGroup 6 0xfac68e86772b721a8449e918117e226dc65843ebaaba05cc1f591b68a6f0e9caaa83ec82330464694452782c2170208ccacd02323414695852d09fb149c20fcc891a3a1006238867701a61dd420f8a8d0ca215a449288ff11a2100220fc471127e252446488ff08030bec2299588865b05840f442fb81a61dd417841cb8fce055c2d84119959a046468283611a5506f621293e882332e9c566832902322b340de91b701a23414296805705f6072c5748b3513322c6217dcbef1a36266466641cb899a56e468e8677151a263c49e8943129211bc8c0889111fe2f44352812d03b212c202bd1b701ba557434282e107522024a0d8abb026e397418482b700ae3fec7ee8ff70b42279c28584fd115a515c7fc41bd9a0a2cec342821105f6072c08ec485094208441699217022a047445581bd000629f4072834b056e0fb407d804f065a20143c4870c8397084416984a127c61a1434b811d115605540e58e270fca0e9c03d8af10fd60d041a5867106ce0c1c2b78447083e3c4217dc4a105a61214a0d8d710f121e0403f84a105a6047445580fb1cb61002175c7890f0201fa08ccd291a0a14b45668ce10d0a0b8408c8ffb236e168406880dd0a1614dc0b283a928362aec02b84fd06120adc7fc8fdd1fee13cc90489e682333414695841d0d0a121456682fb0d2e333c23784af11ee23ec47e88e1112221c448e82eb1676347430886210c4a19dc5468d231a1e194440384c302321dc43c487810f72158c3c684d72bc2175c2c785a909f601fa17dc68504221214404941b167614e4675849f084a0e7417d4539959a105c4f686211576348a29bcd050a6e329c5e28999191d14de4cb8bf08a6b0e8c9ff452f885e20246b9452d90b634aa294c7351051149e29485268a57303c1ac8c4c85b7128416984830a3e00d416d80bf024e393c8c34035834a05a401a452986b60d7c681452798e60d8464345258a4a326c1b08cae8a4b0d541ac8d028a470dbc164451f8906502228dc44311d5145622193008a1b0da447444f7a3aa2f7a273cbf1196234743938c8889bf2e6c0698b6489bb1d6442044db891633aa266c48f17e109de13b8862899709dc43544c984ee21a21d5c4770755131e044812c896f4e4c2d580ca895703e4095888d111e460447094bb1b95107e20c8c1c883b1234658441b8aae01f42c741198d0603cc08c81130256021c6cf44019b8646840e543fd8c4219221fdc4171b150fe6607835118050fde33e81fc87e702f4545883b29e50fc6052826887d7037414e43e58d0a3902148c2910f6907e6348849b08f617f40fc9548879f12848ec43cd86ae123432643cb901257d21e1c27d01190ece24c91d087570e0c4634397890a138c902870710a50e4624284c286c71d24045433f874a264a19cc6351c8a251c404843d01160cde4108842866b4dcc31581bf0f061df4199c821103a01fa198c2d902690c9e9598134853f1e2442c427784ee293c4e08327053e131c2648a430c3e184c5168a4909f20adc80b430f8eae164c15b854a85ff0c3c6a082ff07d90cbe0b391b6865b1bec37c8af086571414ad54327853e1844a8c89a90c36292402ac48709861a0c10885a70036014c93295a1103a0152192c5d72b42139a191c04d24b90c7e06282031bda0104014431b82ea0e7ca9f81670366025c1014315862a564c0b9816905c50c560d795912b2600942308459020a12cca398166861f01449b194f915e10c161c58d368603023431a88211c8d0bfe6c38af080131a544b0849b236e5574004823685ef1a1408682351e8e567406c8090853f0a7c4e042e58b5e06e40b79366853f28dc243951b2aea4e643b887ef05ca131c26684cb053e290a175c85b0c9106c63228f0c834f069c0d8816685d355748db80d905cf567414e42e584ee0b9451f867914690b9633a867714610b8e08280ff00510b6e25080bf04650b461ad8070857f0af424f86830466461c0db866702ce096c15c42bd820a563a15cc08711a90ade24386851dc20fb4028840f09d61c0c57842b590762152159c42504cd0abe1c691d08557249c13542a78aca107c2df42a58ee21fbc14f42a38d1a1dda13bc277146d0a4633f86910c6e190caba91b72aba567435f93ad03160a449b2857104850a868db95550f7909de4e082772b0e55d4a8d87ef0ee219fc52182a1296e2922150c4c7099a132c33c8615053f158c20f85bc84ef09dc516429d82d204a214cc39d1c2d0a5e49785ee85231a4433f86b0851f15742a58553008e024213bc67d00c109d6056820284e311d4921426b8b86192c2e2426985a6116c1d1830d186a012c0144267873a2872132c2d306da028446b92ea8037014c3498683042218ac2d386050a0a49942ad855d0035096e0b39381019d094e0b4816684a30d9c4b3424d88e212aa122c68917d9090e10889a10ce108fe1aa864c8463121ca82421b8ee2546a10cc7870fa9083621b84270311081e2418222840311848d841ffa9ca3a9ca8d41fd8c8639a20fdc06b04ee49220f7cf6b03cb2dcc56e8161171d07863b392b683bb0eec3fb825283af1c0402ac76900fd006e00d8054807b006c01e402d803600b20dfc01b1aa106f600d8a268013006c004409f8036027a0c7c01b031d068e00d872c833b006c7ae4145803605120c9c01b1ae9061600d8f7482cf) (q (ReplayFast.packedGroup 6 0x4094a208fe883c7078c35684f90bc62094942865f00020f8c285904720661c7c90689151102206c35d81a30e9a13c482741e3890a1ab427c869300ae50540c490471ef21adc41082eb10a620bc0f190148d6f13e481990470a16178c00092850e3e197c90681a312221d348e4904f1202409427894410dda3fa20f1c5fd03c62ca2356c6ad0b97184434c85ca8d5b015c0c486990b4240d47b881e50c3e189459c464b8e2629d230ac483005212dc0b982248a03168481a42e58d12526a14cc1b303521ab206bc35506c22c3a066c59309f2033203cc2c52882154202bc05500ae2b2433b8abd15960adc06b86110c82192c30f8edb0b6601e455a8ac515a256d4542846f0a022a34a4e87f5079a2524079834d156223fc0a295b308262ada06bc05715962b2433b8abd1db616cc5688649129223fc06b95b5150a123c17a819105322ad423795b3079a2a542098ab11dca2ada14cca850d0a120ca0d88090a4a299cae88207156e0c24212936e81af015c324894911fe250444f85b3157a01e453380d7156a11bc20c81611e464c640f4848d156e06445588ee51529035e2d9807914ce3b6c56886850906506c72282e505320bac55b917d06ae2a545588257087618543a780d68d5b12dc8db45b38d0a16ca325c6110d0a506c40485251c8a1e243c08a6305d60ccc3a684ff108a1544305843b0bcb17949e04299884a0a62320ca670c422b2a314cd3529da373a30ec4eb0aa1185616983670615033e067958b0abe0cca306d1271c7a3ac488d409181ba02422fec5f3163a104c58d45fb8e9a1d4c03f45f98a06208430545f78c4a188468645f3882e106465d45e7a36a179c26145ef903a0baa2f3c7890f020cca048c0e501210966169836704b1179607285df80860fb212cc48304b100ae0da802a887310e41b38257013a55b22eec63509f23aca2e6c825036a3b9211fc46f047d16062378a12853b06cc14e44b781ba12da0a8c6750b9904a61d193e280af015402b81290b0238440a845b790421e5c48f4151891e1a24aae8edb27fe05442db85dd087e173435045dd891e1a242418211127a25248c088ff136e3ce47918cbb192212748c945b7966e2c6c4e68b3e8b031a241088b2919f219dc350893d230226dc79c8c9f19ba0b4c412849d2342006c108955d0b024ffa28fc4830cbe16bc10384b301ca062a121c073279904a624186990442147c31a81290d0a55748db8ce11db605a406e82430b4240d47fd83611a4e187c68941298252147c241822100ae1a2434c8cf519f233fc350893d230226dc64f82650d0a55748db82b702d203741218cf30b423952121c0290c6a16da062c2570639015e06285e3048617742ef8aeb00ae01545f6405786c21e8c34c862113da106402b8bd28bbf090c2e140558c5601522eec24317c1172e82093f3208d090e34a8685236e567406e8091046a03041218571208101b605a91bb00da08d2062c5cb018a2f841b08f908baf19d433b8be68bab20bcaba45cf8c6614022e6c6771a31172e06285c39db62fd22dcc4350ff220244a394e1060655822dbc5010b6720840d1429d835200a2094ce350251033606681b31b3904a60ba839f2a7e037401481b30c6a3d82062c51f022501e631a851f2b2606bc71f8a0b250601e432f8029018a081a089d59108c2564c0d7811302520a74aac45658d1221cc4db452b974e0fa634281190a56552c2b28acd29c234ec670849907d2556c3e695cf1772300c6258c0f0e4e31021f4c52b023255740b48a032aea1fec2d894e119c21a148e2847b04222a0406483e9159a159408c852b1a7612641948bf129c20d3434291c501a216ca295c685023214ac72082a08a571a1408c91c5084e38449ff852b2aa916ce4cb8cb08a57159408c847b298a072434291c52a963844aae84270b064ffcaba8acd29660c1ca1480bd088220bc295828d1772303c61380f913ed16a6aba808d10721e643eb4583803200340c5458182a24f8a2bdcb3b0c42348a2b7c01f02a250e22b3c37b1d811596342811909364db4ace85428ac355c43378af08a871a5ca0680d48233046493f85428a93460423784191afd151e0b083be8a87150c6954545890a4e622a1cacd023234145d383610d1e19f435f9587052213340309553199e348c6878b3b08ab11bc20c81610952228470e4265890a1e1c76892730ff6099208ccd29023211545d344e78e921f4222acacd0d0a546caba8ecf0ee21fbc68284552a361dc43428ecf09ce1e6c68e8c892b7213345f8835b01a6561c0468d232922150427e8d0e8a8319dc30f84d90d3a246c2b344e78d0a3b3c2734455ab0e023470882b71a46333c68e8acd1912034c1ad8541167610640b08455111e04b426380830e96343a2a0c685090e0844aae82210d2e05cc14e91b704624d6c064853fa53255d229ed0410f9a400a29dc6210be10a86ac382a08a7319d433b8d148a5b1fec07044fd8b26392208cc1191a5112de07280288233107c08c8ba6883f14b468241199a562b3408c84fd1a09100e8ea8bf0823334ac20f81191a0a121c29285390cea19dc68a817714fa18f440384c3250216a41f685dd0f1216ac07d84b70806032c5444539959a0b6c26695b9131e11bc66745258d0a05d4404843d2836547c1f6441f959a14e46958d050a4a107a29ccacd0232) (ReplayFast.packedGroup 6 0xe0c1bd84770d321a4c0f185a109f25054188845500a606e434c838303c6168418884f90d26109c939837b069a11dc17c8847109215f40c788250666197c33182d71eca0ffc0c8848907be06a42078083013e550c068812d111a4604ade822d1775103e105840f0aa10f7e716928d0c390c4634984f9282a11dc2158437096a0c4c279831086272084417851e8623110c25a843708561a4c1c18477107e4a141ef865f0cda234c426954a83c71a4c0dc805307060dec0aa84772082161425e84630bb616e40f183110e9a13e40d19415267a0baca60925727d60c4a0f1d27300a6109c42388492616208417581e309f2154a0f1c4e303c640dc80c90390a321ec461d45db8c160c443a685db0345182e0298477084e0be4423818f0bb657240f145858d26014c213838306f611dc221832109f2176ca0a954b10aa154c3c085fa8aa7152c30585528643110c190431186222084073875e8623210c18886fb0cd61d7c28187250b0913ce3a9874d250a19b4279460b808e56da28fc2eb10a50ffe27c941507fe11563a681a305d6197c429882b06210ffe93988471092209441083331012234c27983ff1ec906e6029849b08ee06e425e42f9a4e6211c985882106660bac0d182d70edd06e6029849b0d2a084c23b842b086e08dc0dc860b24e61154942849b042611dc32f851f05f2552a305c05302aa0dec1c18a91064302ec34c8427041a0e5c2d081e320323dc41908e8e8c13076473645e58d9a1b543af43a7842a47c20aac053084e55d434282b72a3616cc3fd81a30f02055431885fb237a13fc42385510bca182a0aac0530c4e55d40aa883b0179055602984770c4e231ca708685034655d43fd85b31c22109c76d82110cd21ab4169849927c6147c1d3869302aa1822356c0bb0d321684ae48ed321be576c1ac8c128cd311048d14627aa02014a302c689114626da2f3c76d0f410c4642188470df60c422edc65f09f23d94942933d104a386a188c693108e181494285030ebd0c2e18887050615070e14281c31265147e9ea846c89e716b49ea88d300fd115619993b311a50f7e9ea86050c1214148f443cf848a1a8449e9181136e2fb20e0c8ff0951014e029811d9d9e198c702808f038103063128c0880d7123c035409189f218c46fc406b86aa0472029c05300d601ee55e885b15a101ae2a2807b07521a4c34c8e451012251c706881309e61e0432f83330a06181431883df0b42000481e90272032497c3ed86f30e621c943f88fef206e25c4035850f162d01ee03d8b8d012201ec24191430d0a546c3b8822301a2030414cccff19f2150467940c18b6618c46b392850532147a048c07b171a1a4c34c86850b66068c28183cf012203943078d670cd616bc2d080c10b0d0f3e342820680f7014c42d807b05fb38445d5407b80a6216c03d8baa823b36244db407b8906084408e805310b6349c5fa8d210d121a142d992732a36068c48287710a06088c06882fd1396150465a8d1301f618c46b3874d250a1ce414c807b0006490208ec05310b62eac1098cd31a4e1a142d992732aea546c1f589050f022cfc3108455196a047425088ab01f60f3c42681b9074d11560b0841908de0d5424684550952344c47c8d67113e40ea078c5a70c564e12029c0531c0a014c72280f08b971a0440a45b599b2335c26c8cd48a171e348ce43db8a96011c2a940f19c1a13cc2e584f10cbe2084942402b873a209424e8425005650441ed92b301e1140603d860e89e70bac4a343df89c61c1c1ef43958c5639142d3929704aa0bac27f8aec8723122c5ec433d969626dc5b8433b86aa1b72192c34d0be1095631585a70d0212144038a0f2942130a115c675170d07d64538759134901661698058838b0d542f840cd8c6603320bdc78726e5014e029817b1bca070634982651d9e12149398ed10cbe1fec070814d10421d242818aed0e7238cc307863500f60ceca1480030389007631a801d1c7d05ee029808f9c161a4c3c38ecf24e63b4432f87fb029a038441087490a061ce43e9860f00f60dfc0e0828c810306243258f7880d32f842b28c9e80af1a042ad855d0102023c2ed405380d2014c315869300ae13e4a0a822a80af1a4c034805304aa18ac2d3805703ea201c5078681090a21640bd832484ab18ac952881d04570bac1c841f58c56169c0fa41fb845606bc0fd422b8c56169c0fa81fb890a179a0fac8070d02383a0f1c6990a0101a6034805714f101a60f1863500d106360c681f50a1e286a0fad02b0a3a3a320c6d017203a145c74540398072146439e40a7842a48ca034c1e309e213e497b84f109f2078c02b82e10bc607d47b28d670b5e142c0e8904720663e6403484f3122224548f0862703f6416c4178209040a029c0c641fb84aa16d47bc902500a206320fac4f109f21a4ca0a81e3035206bc1d38de503ea2084242927305d60ccc3ce84a311a507d60f184f100ae06bc27c9033036606a434994150a162e642f1928500021ab438f920d1232230c81980010e3e197c6f283a70322142c0fd82d303ea2a240d193e30e9a0cf4a9741f5862e03ec3cf875325ba211c8278ff503ea19a474e41fb851a0e547fa900314f635ac11580f903f50a7e2428805053d1ab605885dd0eba1114105840f108913c634c8eca83c71ab431881e284ab47248fb8b0904aa)))) (q (q (ReplayFast.packedGroup 6 0x14c33b815100aa2e7a029c069091a014c04781c10d121a844a488ff1e46151c2b2809f0f4603c46648c69156a3b6c28c40f18a8e38147088b68813f01a4246808f00a6070434486a1127a46041168191129223fc79185471e7252740798565013e31a455a94e516f5027e12a851f18de2a8c412809f01e109565ab8b690a5e2e020e0c1c10f460cd45f686210c92252447f85471696170c5e141c1891a07045e98f23169623f402a891d07fa2fb20e0cbf506ae2d2c02a8bed0c4219244a488ff0a8e45f45e18bbb0a5e2f62034c0690cee33e2078c481101210941ce893307b217fc4204069811e450c350894310e223bc49f892711c224f48c0805317c201a455e849505ca3ce411680f319ba20940c88d6719e633e4078859b066a33fc5c684d9056e44b2078c8250322359c679862519f234240788c770eea11ac5c6878d00aa4cbc67f84ed09b214842b181d31f5503c6679862504aa33fc26c80f119822e340b085c50b7e1fbc32b94bd15e103c62978c30813f13e42ca9391013d014e0478b2900a619dc33a8adf00aa2cca029caeb0d121a844a488ff0a8e1594078805313ba296a029c9dd00a503c624686890d4224f48c0822d0322252447f8547160e014c59b86a1129223fc2a38b07127e249c4708b3f15ca0f3434285b301c601542378d6707da2ce458d8b3102b6136430f941b0b7e1dc48f240918b2a37a2047c08f012215f455840918d2a0bdc5b8408f8af21234078885b011e566402e8091156e2a8ca748ac914ce2b4420b84710cee0cd42548a790c822b2c47b8e112aea249c55a81c10fde0584a84408f90b61a5408682f713fe023c5d583350b3612d40c485fd15ca16141ca84471ef916161a78b68811f1a5417b808f175515f6acc809081e35664078809100ba15e455194e90a8e361447e8335123a190432441fb8cee19d459940f18af21a5408682f713fe15f40fd80f10b360cd425a81891efe0e565d2816116f503c62468b69173e2e045d58471059a151c33b8775079a23d447b88fd0ca2194c32a88e1123a23b42b186490736135ca788b7b0d0203c20fdc5790afa04344ff869505ee023c34a8b8117560d5c8be88fd123a192430894f1072a07ea2bec69505ee2b922bcc5790d2a0bdc5c64579ab32024455e455f88e2384a0e0cab50c82106434e81c11291146633b854515ca2eac1c28ed10f0e381428c87ef0bee1a7449f89270aa72e945bd8b9702c24ec22a3c48d069e48ba299c2f10a6324c434e451fa9ca014a235c77508d514662ce89d88a0311c47ce44f3a3ca16fa053c69300aa1a14aae959d2a3655d4706818b24d61c043fd85af014e156c0eb83332899132604291aa888f111c1c58f7a80cf019c41089b4896b251c7228e0d0f0603849a3446b86a61ee222ac625098e103e33b888f112223844a185690ca21a72048c45500ba0fc422a840f012211aa23bc93f1e4e250a048cc9f19f22ca416680d30122223c4648b8d1c22546c660877108e60bc2048c12d098e020c0488cf288d7017463b4455881e0174ab595cb0f46115423580d3096a11dc0768ef31df21f3c3e687c71dfa3bfc780871113c61dcc4b14477ab96561c708951b2aea11dc65685fd0ee21fbc6488a6502c23b5a25ac0d32b962c4457284779c22546c2fe8771142911aeae58b0718de2da420b95871c2255d46428c690fde11bc0b08ecd077d11566418ce7166e11c420b84a911ee236c5cf95871c2255d468c8cc90fde151a207c40f00ba1a645c6951b2aea121c3428ea70ff606740eb87671b1a4b1a207c05d2b96103c42d8b3f191a348465a8cef01a6105c53288f717562324a8d87712ac9103e02e83df1b090ffe1ff8c9d06be31521ffc35906a231d21f8d581193d0b762af82dc87bf0d8443c835b18b50b1e09b83ec84db09b4027804b07d90b0602085de806f00dc8db420d8a3a3d2a074c7fb100a03a2022c2c1058e011405a400585a60012003c007041a11aa1cbc69323a60e5cad54313909e118c1c18477130a4f4a02ec05d06262a521d2c04709d50be627f874d05f10e5e8e994b88643227444f89271282542434e4313930a014a188c427158d019e27c939100cd0be6410873880cf13e43498de900ce4d0c2f342d7892e485a0f1c0f701ea1322002c28503c60014236414586d222fc1428144841b1dc46c841e3874a0a1c1f841558d02499208ec5310a6654ca04fc69300ce16249a1860f104e179a033c4f92679017602994b3013e18c402986990c6a11dc0aa805d017a0e0c2d089850c56047441b885306065774033411d80ba49cc08e894710121e041998840823b027c31880530d3218d40aa805d017a0e0c2d089850c56019e0c480bb00ce39dc2bc8b0080bb027c31a86310d32014c0aa89850c560e5c23b842b086e0ad441d820d03c620f432f865d1da2214c2d082d700ba2a84280828c80bb1a642d080bb00ba019c7568ed51cee1edc2bc8afe80cf2c040448c3c80bb3c7c8af8ed92152459c8b2811d00ce0c24ae6805d1a7d0b5e181903d1ee23f8c1dd8b4e823b062476c8f7f0112079204fc053013e047405e41a9972e187c5d2411d80a611dc0f18443088249cc213809f118e055408e81a9064213e49428d670cbe2e541ef41e3903a0c4a0dcc553109106a60298477013e4e1a0c7c8530bde210a04fc1b900a6) (ReplayFast.packedGroup 6 0x8bc791819101e619a44128ee5037a2fe4ac48c1e8cd31274108848305a6038c50f4641801208ec4128ec5186102be217837104f202bc9b44631825e0024313c379011a1e643a4859b0fad051e5f0885b17e904be097823b1696051c30ecb8d0c1f216c5d5460b8d4a33bc0c888251dca314a2fbc0f31445051e34480090cee0cd4a78869d0d12051c077412f801208ec3078b4b0d1217dc5c68a8d091e1a2449e8949230223fc79c86a51e460644305861d025e27d45ae461d904a189c9f445f78d1219dc1bc85f70d3e10fc3128335171e1e6c75245f78d1224f44a4918111fe1874352819101de123c79188250c4e4fa42fb462788221094ad9847116b51876344893d23023ce40a38b7c8c1f2d2c11d80090d1219dc3508689127a460479c8b8d091e08bc0798a231701182e2478f2316b627d45bc414786f2043c3cd859b0292051c04895852b06010405c45f7971a28ec5bd4091821e02422d1c4792876496c0b3452da5c20022131c689043108eea6180088273166c131412f927a460479c8cee81df24f48c08f391701027e0878a2280f3051c0a4804101dd014e3ba8053119e5472029c677123a23cca95400980f2014c5888427195a188423d8b71001238445e48c91298a326434485e080f317dc09c8079166e2b2402984271a3218843028beb00122e7a03cc13900a614b409787270c3a14b40298139013e017409780d30e4e109c34c80790c1e0024a8d95750eea2fb475387fb0c4206740eb840f0ece46749e1407980a6027c09c852d00ba1484213812f01a61c9c5d58b4b29e21dd424d8455081e2e5c9e1812d0c6213e4079808316ae08ec22094030eba0a5403c412f884e01740978605178600245b4452d8272027c02e805314ce29e410886850012546caba84271c2256d475387ef0ff62b2c3208ab50d261a740eb8161127e168c338409f8272014c296860b0e4e0d44069861d0c4e0024a8d877108aa027a313c6b516ad1876575800915c9182e02981390d6a2a52296c47b00ba2a8c213812f0c0a2f0c24d89bb1809027e04f8be4872b52ac621413980a6182c09c8e1116aa2d2a09cc42708f60e5409c8ae4872b002429641399696062424d8139072a3dc2307cbab00122fd2305c0530c16029c572460b892a109c3058c09014e53c2305c47b032e53140538b808bcf166c07087d48a5b52ac5dd42198c4217820a5c59b043102ce02e82a0813f18c42f3814b013e02ca263c6251126131a10cced124e614b410c40b389f218c43ab85931bf206e42208e2d016638522fed58702a1027e2c9809e8bcf20942f345f780a6109c0a845ef884e2e622f3c42b1e19177e2c98ef88bb7034c5a045c58b2a38522e1caeb0c4a2f922dbcb812ba22b922d7c38726a5163623d8809128e381475584370b0f11846d1458580ba14be076852e8afb17dc598861f167115e659884d91671158e1e78cac8ac32cfc3108d268aa70d7c3ba80d30dad14be782852b9e1e29e2290c35106b2323228ccc992ba22f2209cc4bf0272258217dc35f05f50ffe42d89ec87bf1a1c28c414b8c56052a1e9c3ff02420f7a1e2c3d30789012e0258560879710dc1e544978c263e6a138c49704e1008e21e80228723123c1c842659c0a099228fc05d0a550cfe40f833e84a30b4c1284193893a064a28cc6751ec514162478d428997186cae9419d811a067225ad5870f79111e3458ee287b71c643c743c1aa462dd21d8c4850f0e21621d2c1910bf10bde246848f17910a96238856a851f123455841ed891633ba0cac48d1951027e31884f90eae37e40a5809f0372152c1ed897f074a1c0c9d340e98996246204fc69509f218c43ab8587051e3852047c8091c8a251c41f88210115014e02980e910b6027c0478bc919522c4465a86890cee0cd465686210d3a24fc4a088e1124e227c5b895752a36023470882b70fde1dc43a48c910c4610640b08ca303da18c427f897281d3327c04fc053011e027c42d82a5032a0cd407482f70c2217dc27c830f29e10bde1528195066a0544344848d18121a740c8893d230208bc07982f70b6e023217bc2a5032a0cd40a8848d1812065c344869d127a460411780f303221814107833502a21a7449f8927091a2e7c5c08a79104a166c28c8d67096a37545b4855303122dec22b83b11ee103a642d8195066a05442468b3901d2184430f8b3109f20c3c57240e98d12181434e8a67127a460411780f30b3603a45724195967e34840ca88072aea2eaa0cac6770d1212346938bab0c421a14aba951b1812181434e8e0d0fde1dc40ca893f1282252466988db11c2249c44f88ff083211bc0b08623095209ac1e081ed069e1b02152cbeb15d62fd433b833517da188417b869d0ca2193c2238b4b2aea0a94a8d444789ae13645f286310eae13e42c642f7891a252447f8b4b1c223b6c5e98bc3083211bc4c841c18cee19d468b414b8b4e1a4c27c85930eae4a14a0a854b09c20ccc070917a813f2ca40a5809e81d355d4046879701d1052e24a868919f219dc5c680552aea546c67f87ef0ee21884604869d0322065c49f8cdd11c2249c41286231ace33ca078d4ef0d39027e0478be080d34cbca7e85050295014e0348053013e03c40e0805519490706588848f0d121a844a488ff1e46384464840f180a62dc204fc053011e2f22034cc9f00a7)) (q (ReplayFast.packedGroup 6 0x19dca9681db043e186c34d893f1192146400494e5178646dc3ba82cd06a6034417884731c222f4a10fcbf11e3233aa0edccef1a562fd430d95d08387186c9c441bd884a202413092b3012604d4a0841818302000c5d38b8d037a07240e18bd903363e620e1c6770c3616da0decb4b0cee002478a8b708327166c046874901371e5c3eb407f821635b47cf403d800601fc01e83790136064c08584c51f3e19740de8a3d0377121c0dd41bd857a0afc0db8167232e050c021821e8327186c0c9867717c257443358cdc8137064c27b81930cee1a643358cdb013657420c9c379076500f603f8003007a064ca2e89891f4a28f422c81bb9c224e64935955c832719dc0b8409bab0e0f4201ec67700060e3423c91d1281e52ac463848903923e6401e8fa703362ec201ec38d08f2503c4638677007a0e3423c88c72956503c312862103b62f5c74e809b0b46311203fc00300fe06064b68b8c80ff19dc5c68ba70c3602cc03f417197c2327c0048d04819f1e0c3be809281670e34487407f8b6e2d2a01ecceb2ba22fc2004c4951f4d000e00d8b37003600241ba8003068a216c6908685090e0994aba93991c1a320c3f781511a32332420c816100fe00f467383bf04c6236c5f588f71d7a2994564407f8c4202343cc866b050e2b2417c8d0b0642387201ec48b19cd000e1ba80b307fa00241ba8ebd068a006c0c98003190611c40dd40039d7a05fc03f83c300062fac6418d2102a23464344835d0a75000e2438685093a08442d3862b100e283c261833f02e23a9cad0878b13b61d9c0c0834b050a000c01e8167019d064e00d834500120dd475e83fd032638441e181bb82fe2fac673868907f5064e004866b06e905fe2478bea80ff209424e821108fe10940c9839d1c8a06f40e192d500fe06ec07e870902fe00a41ec82d907890ff6a728374878711c42378c6286eb006c5cf434580360d1467c41ed895a07b425843458012006c23d937918850cb659f885b16510b1e1b988d685571054196423b86b608ea0f6c35d03d908ee245864c80d30ddca07401b8012475400d402b86f201a200dc02b00362baa097c47b26f22c02015c01b005601741508ae4805700ac00d8009025e2cfc42d8b2909320dd47608b00825f1a2433b800906f20cd459c8ae52aea02343f787991d4a15e42be955d0d3a056c155893e80571a2400d8677025e00ac02e86a1129223fc5948a67002a2c1a015c12f00561a2400d867700122ca459f8a8d293a252407988ff13ea2c1c51182d306d62c742c08b1b15ca038c8d58b00825f00ac344801b0cee1a6411d805d0d4224fc4a18b3f14ce2c1c470889110e204ba048c35b08e23ea2015c52d003619dc0048b29091e0b940798ae51602023c046401b8056006c02e82a1169501ee21989828057024400d805d00f600ac150861c84d731dc42d8c8c8057006c03d802b00ba002413580d3058e0dcc15080ed1de60d6c5c642c780ba0a845ab426b80ba0a845b4408f86e61e6491d407b80121264213847b26f2531c3fc8c211892098c614402b8122006c135807b00ba0024150833501da14ac1638809090200ac24088090d1219dc77c84cf011e1844077869c858f192c0c48eea84d714b400d805d001211ec9bc8499298e29ac108951b2aea384475388050ff6365ca3c8536806f109c3fc8036827309e4162412f81a61dd41af856902561ee42ab850a8123024400d80b281e3127492140918036161202aca7301a62d7200dc01b025e08ec33b80550c62051c34484872732024442d85610d39024633b80f080d31e6c784813880ab006c097823b001224f48c08055028e1a2479c806910b6182a034c6891e723374a8d95750ff6201424393990d0a38341088009093a539475385351b2d015649f88db025e08ec004837900aa19acac38e11011a55d4a8d87990fde1dc4752955d02b601a45ec83bf17a501a649388e117ba188c5ed4055927a4604004868900aa123c352822f032203cc04687991042247a02ac93d23021a2479c800906f224fc493866b2b0e3844046957519b232dc3cc87ef0c42058475285b504d5006e097800900d20ff432080550036207432486110c42170c5ec8bed012213e42ca841701f61b94270854a80ab19041fe8069025e00241e1894911fe0e44791893f124e238402a82c72b122f0a163ccef0abe2f0202ac10f0906038c1b591ad022a1ab402a8e45058e03ec1758289068901561b581c701c60fb402785b300aa19dc5e7926b0c4213cc6b384d917991ab624182d301c60c2a0e3c2d3038d0f0e1fe812f0012043c3cd813907862d4a320c23b00d22f82279c48701c60dac8d683ed0ee2056c279413986f2043c09c43fd825e1904412801b80362a341fe82448c8301a409780091286252443888ff0c821ab441294e517861dd41ae87b909622eec3c684112abd1ab6034812f001219b65fa866b890e1a141bc808d0f321d2414383450fae04cc1114181830205c4080c101020e00a2034c6770d121a8433586310d1204bc33b8009127a25248c088ff1e7233bc336848f0d4a27d4a4e8f2318de03cc0c8848305a6038c1b581c7061616cc1f6804f0d5a391407d80688d5b1a2449e91811e7232ea336c66b0d1224f48c08f3904763372335c6890cee1a84320848f0c621a240978009127a25248c088ff0d4a) (q (ReplayFast.packedGroup 6 0x12940908119135a24fc4938677088e02640de84831776076c0f340998012000c252802d0242046433b8447135a252447f80990386004a04ccbd305ee3c8a016c013001219dc001802d013202bc343861b0d3e24f44a4918111fe56c406091d51786157c5ec40c18d0e186c34f894911fe572c062841701810316637854719310306343861b0d3e250444f856b08e231bc0cd9206815f02bc56684db19d6322420b8471018212b409b88f92b72227caae8abb1f4a056c69181910c4207a2057c0af017e17cc33b80c10d0e186c2b591d50721030626d8ceb095a23d48c08a01080502be05f85f30cee572c05786870c3615aa05fc47108de31a2057d5cb19d632246678cb1073611c409b8581059a522a04cce11015e17cc04c40af8912122cae58391156e0b4c1b5810b01c601fc1a081c70536050a04cc67701321a1c30d856b08de539455a4099a9ca2b32016c013001219dc0018099018a11fc05f80af0d0e186c34f893d230256c40608a851afa0b640168a9481830e74108849d08fe4b54342842501fa19aca0d825d256902be1ce8acd1912087c06080af11fa2474538843f1a45030608584c5057a3e7c32e8667036e096c0b240af88e219dc2668bf1095a10446278405015e06440608d0e817f026433b80bf0d0e186c34f893d1292460447f95b1043a096455185471561096615e8685236e03640b240bf8cee2b346448cb1083a087c23880be818b000c0048013013219dc06286870c361a7c49e8949230223fcad8825504b22ac45428ab5154610642588a9506ba002c568425984b209a4137c10b1f3e0afc0db93fe84d309645e18bd3083212c41ae866c84b3517410e4255891a151c7918c68843b2f0c2a38bc8818b2b3466780c528ba1332062c21f018904de23886771962107405fc34f0c99026633b8483026e1a1c30d869f127a24fc8c089272b6202fc04c8abb15962a540edc39d0842095c1eb921b1971026604c8bbb01c6120c71a821d057a05bc0ed40bf826e19dc343861b0d3e24f48c095b10422095424e82d329ca2a149f183a3152a096405f8250822f1e1c08b4255826e19dc343861b0d3e252447f94e5156a0a3c7914137959a087c12a80c5199e313c04cc0e306fa108412b91ab0f820b5409b809904fe53ea12ac41d099a042c334421fa8ba56e2062cf2311fa247454640138012129433b80030026048408c89ad0c36252447f8b5704d2095410f8b810566105c5b883ff018a2eaa134c1210a5603b45b4835b0a8e3bcc2008b7106e62eaa12ac4a50242046433b8447169647545b8825504d1004e0048677000609bc0098ba717022da4343861b082e122c1524013800600241378677174e1a1c30d869f127a25248c088ff2b622d2c53c8b690a8e2dc40858279073a12046be82d9002612c42088b5710120c9c8cf4013890235f416c839d0426127c96a834d06ba2d5c5d58421011e4d84009813484f319dc1378ba70d0e186c34f894911fe2da42a38b71127a4604ad88b4b16f610642588b57069a0d7413c8e4d175509be33b8283043e2e9c343861b0d3e24f44a49181118a23fcad882b314f22d2c5b88b8105a61284085836b082e122c0cd8341263209bca9842b38d0e186c34f894911fe24f4462848d0566112c5c08b57082e066c8be83ef06ae09bc6e88baa85671a7c4a488ff091a12b42f8841706ae3814677421f974e1a1c30d821f09162e02141c28304ab0f8c1708254837b0e7424f821327c60b5423e88d303790a0e5d38a7904d219dc343861b0d3e2dc449e91812b622d2c085825116ad09a633b848d174e1a1c30d821f8d3e252447f8f2316f500f62ab9268801300245c68e11007a002433b80030232186cacb869d127e2e344938cc12aea561c3f7941319fd00b61ce84211bde04d4202400b885e0dcc13c800b005a259c198936083b7352c6be411786da0b4c24f8483042230d418680dd000a11b41a0811704d1070e24f82f8806f20241594009807a000c0e183e905e6087c00480370cee186c343869d127e249c23c8e11084e55d419f87ef067a4de4a0985628013070c1798037038638440e1800307d211e417986770c3655d404687490da61b2436a826d0012076c220838926963c4c1418d0105821d6c05a40098cee10ac78b930100110cf633b861b0d0e1a7449f88c918a62eec19e8c04867f19dc30d86870d3a24fc4648c6919a62f4c19ec5531f4d0c860cd819917b100de24d803685f31a14ace85432ab90bce00181c307d2087c70892fb0c3619dca9681db06f611042138ec12aea23ac24487ef0a323e9c1e7817117a5087e33b800303860fa4343861b0d3e24fc493821f1c222ad210fc61b0cee109caba8acb0fde169429341e795762fb20edcbbb2ba230a2004cc1300122eea0e1c52f14f219dc28f86870c36070c34e4181893606020e1c93d2302060424c849b067906062b38b5682e30584265403d8cee000c01e818103b6565c6828d090c361a6c49f894311c221c40b88697021a47547d28c9f29ca31dc3ba846b0f1a46dcaae80d1269e106c2b44171800600f40c081db2b2e341430d86771a121a6c4a0889f127e232449e918102e22f847d395d11a62114c2248cdd01e619a463b87750332186c8db955d01a2056c17882f30386079c1a6824b0822020cabe8c3083b725b400194c32b72) (ReplayFast.packedGroup 6 0x31467c800b1a42216c08b861b0d0e3324237841907fe2b24043826f02a206542b5411797d605fc4ce8fa719922e7c5388150818b000c0048d1d0c36531c673819b08f6109c08b8beb018a1a146eb8e1126da0ad4ace926b1f25045e21381510336186c08b40ef89360be2005c0c50bfa002406286851d9e320c24388550fde000c68e813501de3834ac38cf91992346420c8161282624ac47f88df01320efc6218ca90016339a09ac0c50d0a121c42a87ef0006002468e8beb026e33e4ad88e0d2b0e229466481351a3104de00480c50006347423c861b17d6066408b8ce71e2e310a08bc493181103be1f28164818b00245cf40af96da151c5b0402f928e20242408e05086e1fe435a85868013000c004802f015e216c252841f0c1e1a1424395751c1a4e643f78cd302e2349a059c41908de12a2057c02f094a000c05980af0d0a546caba8ecf0fde023470895870d2e02a408c861b0d0e1e5c3b886770d3a24fc4a188c911c2249c44880c5022e0d6c069812b08ee15a4ab280f30e6e155c07787bf0b15045e5659413156903166349413190902be001802f01662e9c30d86870cee1a744a488ff018a475408b80bf16d22e040578b70822f2dec5b8811716d103160018ba71da205ec70287ef018902ce0178677000656e405986852aea3b3c3f78e112b0e04dc30d869d088e24fc5e9813517d904deac38e112b7219dc1f48c89199e348c09b84190c4219ac658809911fa247434e411788320262059c003005e19dc5d38447169502be20b809988e212344c8402f8012000c057802f01321a142439575083e38349cc87ef022d02665c6802f81d2084c057849b08f600bca078dd725f6546caba955d236e56743808c150f1608cc3b5846d07ea0f22017c003001202bc05980e9093619dc0ae8427175625b45d3852b14f21a1c34e8b69127a24fc4a189410eea0d7c49688c911c2249c448889f0ad20bbc22a812b025a1564125823d172e03cc0418ba516ae1d7411984411d820dbc1628191052a386450c88410e3e0264017415d830203a207fc479296903a60578009000603a434284872aea1fbc0ae80ff2732383408b40ff800600240ae95750fde121c05995b90cee1a7449e893f2302249c708842701fe19dc4ef849501de4de4624941318410576243841f1c22109ca628136826b249ca09411799fe05c466040ff97a6504c5f640ef995a504c64840e98006002405780b32b7219dc34e8b8d169611eca6280ee8167186c310841f084e348a02fc475298900be0f481eb005e057402f80e909e902be05780b3054202cc08b80a9ab3a06ec7d24087857a0afc07f80a90572021c22d80df02ce04d4a75416589360abc15041178166384405780b3054202bc0598117000619dc0b2861b030655d4ac387ef037a330466e826319fd06f65ea8bdd1796066c1558e232825060e00180af0166045c0b286772aea561c33587ef0306330467f8c9f02c212543f4418397ba05c45e54165ab722f7c65f9587164a33ec2f08cdb0b3600cc6174117800654b408b861b2aea0724150838d295602f441d8f93033606645d8411788f20fa41c688c7299252ac2138bb9183a31141318c26816702cc08b8b8c823b166c019c759071610bc3eb87d900661e0c04988410ff6217c9a54117893611ec4dd8b56816702bc0598b8c817f12044048947084a0e743c1877d1b46024c26e40b388f6000cadc80b30a5603b435a92e1298a07247768321023902ce00184270d3202cc08b81371696186c33b8199017d04deadc8bf11a4633ac10c8cce8263161c4a3411d81da19dc56684df07f23bb477c84c70b262f5a08bc0b3071a109c44d8809086e0f2c2c694410eb22124323811d144103f6aba87ef01e347f41ef40af815e3b6c5c68ed10fde38142a28edb1316147c062cba502e22dea057c003015e0312071c46327a502be3c3951b0cee2e3430d82650f0e546cadc83ab0d3a24f48c080af169503163c38ed10ff649cc28f83850bcd02fe6048493170102be79c8a3313bd02663f79400807b0d743fa402d826246da009c3d306c900260018009094a004c0168121023226b44a488ff007a026470885f3017e12c498c835b18dd026601e802d0242004c057809908fe08443428a8101830b640784099815e00f4004802d000612940908119135a252447f8677088e0264060841918d23084005835b0802334a060c009005a000c2528121023219dc22389ad129223fc01e8099015e186c1ff84b106b630140058c8c81332f0c04c8bd2815f00f40048003094a00b40908119135a252447f80131c2209546488c5d013310641ad84b0807b00240168003094a048408c8013013200f470882d3135a252447f893f11b6186c33b8447042217cc1ff80af09424f8c1cc80c104ca334a060c68508de1604677831d077a0ec2057c3911e462f4a01ec483094a048408c89ad129223fc30d86870cee111c10880af0182031420884171852326412b833b08a2113c34288090306281c6d8956119d235c42d285b1007a196a062c61b07fe12c41aa8edb1969030628c8bd906aa45f2057d5cb1e4617cc648835509610266004802d0006129409081190c3619dc2238013042202648d080af278a3084060841907fd030608b8c52815f2f4c5dd8419279e0ffc3cd8bf48133004c004802d0006))))) (q (q (q (ReplayFast.packedGroup 6 0x6de21e8525101237045ab899f1971004e0ac8013036d06562958ac8802712940ca87a3002605640ed885b18d2100466441dbaade216c5b48401173d06560ca8159036f2ad40d3d56f14f106560ac84a5032a069c08c8b7b2aba55d4ac3815b0fde0f7c66541a796f608c4ac94195894a10f4ab788091e7e251c3b8819502321a1c5d58ba5173e069c7aa80d30a822e5a0cad56f0329069e6468c83190a3d5429581978a8231ea0cac339175505660048b1b02973844572414983564daa09ec48f1e1500ae2cd802a826f053c91f41338f122044578404b832a012a071c0e3097d04c61c2814a824f564c1cf82e2820b049c32f865d046e08d4230810505c604f40ac412f8b3604da025d20b009504762ce814882170f249ce406386f21e6c757404b8216018c2cf81d11a0e012c68f410b9752042c031809b871a02f4aba808d1072026a085cba900c6189c05480632a361df4ac39575090e084408584a32aba0f242b7846d025e062a08bd55d2b3a49ac7d2410b8216314204dc59b0135042e08e8062816710dc23d87f9101204c2031d44700c6341a053c6710b5a03ea043d2cf049655844c440639a3e34b46458ba9010e018c8db80d12aba056c67693710d0a11c40d395751c1a1fbc1df8cd080c71a1404384a50216383409080a7062e4e2c1ae847117e633b466885f3041e065c059839b100623d48c088c51e7208a41f786530e42018c4768273059e24da053c35d27162fcc6768cd11966083c059809911ea194c5d9408797520d743ba84a50216074424380a7093e021c708826f27fe55748db81b7074e08cc9cd802d1ffd029e08b84a5021607440534117a8b61a141ae84a5021638345f98cd11a5215244ef410d890e1a14a92826c820f0214051810c8097042c01f804b0266041c08b8b76820f1a1424384b3236e02341298799020e07a2099c03f0216012c0ed8ced08262ea41bc8685090e12cc8db808d03ba079c2d482530f3204cc0f4c28916a5079e1bc86852a32121c15b84b3236e094c04b8107029216740f3883321f9079eaef8c4683bb1a1424384b3236e094c0838d3304f61efca8d41db8216012c01f8c51038f0de405587592b49012e659803f009637dc668404b8096322a0dec6d12731012e02581bc8387166c3428487096646dc046950f04a506f62378ba919da1a1424384b3236e056c06881a703770efc3f79574834f0b341a788dd119a086c178404b807e042c025803f034e02fc5bb404b80962d9c0d3c685090e12cc8db81a704a6546c3be8783011a10c40dd404b80962ea2067c43126e6033c987404b87521a1424384b3236e012c1298305114e1a1424384b3236e094c04b80d102b65464a8d95750ee21fbcab288cb1252311c33c8c4b0b4a170430881428377024c145418f871602ac9ed410b8216347a03fc36b05a601fa042c9891f4a118c0d281ab024e0214a7e41438862069c104410d9f4a04340d281ab010a050a0c6c4450156069c13f8209142e102a0c2c485031d05c6404843902e226e400f816a82170614683407f9f3e1354250810b034a06ac03f8085031906160c28195a9ca2ea20c7c635066e063a0b8c36b05a605c20c2c1851a5906360558371028506160c2803f17521a148db955d2336094c0258c51012e55ea0c2c03f175232cc64591b72aba546415b877501a2094c6929565012e233c4798de71a22060e2ca81818c8a4b7a0b5c16b02f200a20b8c4390991059e16a94fc82cb18cc2e240c78cfe52da030d49915165534380867d08f62a04753878b018e032436d876700c1057612f8028826f3e940868eb7268e1cbc99e41358e921f4a06bc67d01ad04be00782de807f2cf493f803e822f55dc7064099891a104c1cd89f101310206169847b02520b5c1438285096e0bac127403f967a00fc572954d0102526418383f281032cfc0978081166e53445838117084e55343b88ad715c204d452b8353026d0206097954d15161c043c587690ece1b6c33e8080826b19f456980d7a96e07e2030c06101030614a58949904221a3ca9a86710eee1724aaa8dbb2a7616c2030c211093252d425f84bd255a3634149834a807f00fc5729535054100fe59f8b370cfa02040308485273200fc5988b3909b233842429399056e19f442a94d3106e057201fd4a501ae3384242867d03462154347879f007e43843559163106e1eb48af403f890a4e6415b867d03461afca52885710aa05948bf955d2b3a3e44a6983090b0604d441b803f271a06320b2c79f0e6e381a01fc79f0e9e09f401f82c281af035c7c8412985a612740944135963e0d8453040818cfa0594030848527321afc0c4867d0346215c42a870109c602041818b31167213647b68fdf0d1e1abc15a9005076a2b62040c6bf01022cc459c84d91fee05743a781348103534404041658cfa0184a68848527321afc33e885710aa1c0427194d3106e05941b38b0082cb02045988b3909b205767fb87b7203902060c480811ef2400c812836103ca13645914135826a2bba09bc6790955035e09b8b0d01ae297209bc35706b2297a09ac35715e5045e52b80d315a903161c38ec080171bd40ee40098012000c0058d1d1a42186c0628cf910b6045c673819b082e0ffc5648b9f090e1a14a728c83096611c40f6815b1b41045e0048b9f1c2200245cf80031a3a) (ReplayFast.packedGroup 6 0xbc41778453049a0edc5e94139885a04e2117d51705e108b66c08c00840b123c25783611919080e493816da3fa1702087c35d150501060208b8c815f125464f40578cee1592020c05701e6003c02080af0d12123c117918111ea080c1028b60815f03b40b68a688083015c07980410d12123c117918111ea043c05782058cee5272101c01514f1015e02b8b8c80f3003c542405780ae003c03c80ed02da2da4238835b1f522e7a0b6c2191e0901e653c8057971a015c0208b9f16e205b45b4846f0cee01e20b6c677013a2d6c2388079869e1fd2031c00f17d5015e0b6837900ae0de42cd80630f3601e42c480170aba1cdc55f416d82da2e320b9c1b3065505b65d5804116d21a244fa88fd123a05565468b9e8283003c5e1411d8cee2e7a06ac09d18d102ae209820281331dd449388e11ebe136432b865905da16f202bc0ad023901065a5800f928a084c04c800f02e6046431685a70d2a06bc30392a70e660cac2d3862d00ae0552010c63d02ee1a0c94085d910164bba007c205013205ccab392ad0442116c0b6845902ee1a0c50180ab0d2e475406a9187001e0134020863d0282398422288390ffa202c4178a87071e038401085770fad08165b48099084e02ac04c809d16f608142398687019e2e7c5c68b810cee08ea055c0992a32475400986971e7608143438b6917562e7c5b88b8108e619dc248898f015508160b98a7883cf02c43ae82c523a615420e7c665230d06f647e891d0d4105ce0de8098829311145ab41118942084caae86850222121c0b48a8105b211b43f29574804b00440b9831f0049026604c81490462564c8db84870d0a2a04064955d02d2567410986970a7e04920a4c2e9013100d624d8479006a567419782e30291026604c8ba482fb554408c4099813202ae4a28b8c81331a5c79d91d5002602ac329865516d22e0404c8b708157475400980bf08de12940558a7916be19d432640bf891a2dc2055cba512da475433a946b28ba2e9c05586130d0e2da45c08b8d16e2104c28088fd123a1a6a055d1d50025029e34980a70691027604e83a9024e02fc009956f16950276093956f03ce02740be867516d2049c5d2863d015505f61d480bf0046076c0f38b69039e184c308809d01570ea405f81db092a008c3438127174a1b640558191045a460447a817c839f1a1c34f894911fe05f62a38b8c813b079c1d480bf00461a1c00981db024e02740e7867502fa2d8a0e7c3a9017e008c0938013013a073c3098ba483cf0ea4093843d017e008c2f180e70c22079c10240e79c1a198c4a388091086212407382410eb21f2c2c642419d4e1e2c36d876b04e220a2115c565153d08162f781cf817e076ca498a7882fb19d411589c914e902ae05595a2817f049c05f91d5013b172c2f4868102fa10f431e89530db216ac8ca8205013a073a11eccdd092606841238cfe817f049cab780be846b11c424782f524f606841ae8cee846755bc09340bf817e2da2114cc850c2632220b2c52b190502fe05f91d5169502fe240812702ca10f44048339017e08944298b9901d21df411486890d3e24f45d38edf170108a630888490eb209246d142258902202442a865f10a621043f6836282cb08945d28127175619d424784710d120d74ac4898f24f623d4309861f23021a94117819101e629e45d38165172d00de21e848103da00da112c1271eae2e3210fc5fb10890876700951484370e4425741e383c6090210cc5db16922ef2101c1a10a0907b61ce878502d6030610b80c083bb19d424b85a526590416082857a82eb07543044021a1d60084878407b88ea01ea074c6cd0d9220a2011c0130046006c0ba80e92ade2e9a074c4a501d22cea0bacd1d0037077400d8174830b1504562401b8672006a0bac02303ba006c21a81eb03da061400d8175003655bc53c852b0a42265a0c2c18500b907b60098b4b03ba55bc00d41dd800655bc5cf4185870202f20bac435101206140f341098eb22122011c0231c222e9a011c0230672000a011c02305fa216c081c8092aea2e32011c023174e55bc033c0091675008e0f580130212008c0018635087a20242e58b990aca29e40338f35174a2e5c0818b9e8047000c34c80228213000c34c8b4b0047202424081dd0a4a008c342817515e21c141128ea70f1636ec93a855b258d040e26c861f2035019e27c859500ce02b42a68109020651040b583dc83d7076c64841e98c3e1a720f3d4ab0165077631a831a83b738445b841b79c0a02fa0d5c1a11ad5041e06495930b6249a2009c1ab128a041c0098cc08357041c06f415986b20d446334107820e004c4a28158834b52fc4974159aade2e32083c01316aa002459441058c36184c59c4085869a041a009c013020a02140ac417990b6334a0accfa5034a06ac1978b7a820b021406fc009163502160428013010e037c5b8408780122c42042c013010e539404280a380122b92043c1272ade0564307956f17562da41ab82cd101210f40518105174e2e9434386130cea2e7c3ba869b127e23240434159824e04be19c88091c1a10f47aa812e8297002419641278012052a042c47d13120214230817904be10f41eb4105887a203c6ff863d232a02ac55440a38c6a028a06fd19b2a7e037c06c81048147049c0bc8127035e028c1014013802605640db83eb16f5)) (q (ReplayFast.packedGroup 6 0x2dc203fc00f0d12027c5cf8a8d129223fc2c08b8080cb0474029806508de02fc03f8687174e51ac5a5407f801e0354326808516850196007807f1695014e5d58b7b00a61a245cf8a8d129223fc0b881eb06ae12c4208893d230224fc493800f004635e433b88091702370413380db073a17a40ad816b04c213ac5d280650c26169475f8b9682e32dec007817116ad014e00780531695063621181ec830719d40f4408184220202054c2e90151059eab583f0815f123c057414183f600fa00dc5e3003504a610a812880b3084c02c40238752008a06dc0db02cd00260e88008819b1a4c06640d590b60f3205bd587061d00ee42d898e801700ec005405380fe004a020c67716c100765cf805716e1003e00e8427016e014c0078041177e050454f801d18fa19dc2b28c5709320ddc8e88b62816f050406a818c8083060c05b801d031a030c020418d80a62da20c1c0b70b3e007205bc14101aa02da0a0c053028102de0298675016e007469d8499028229b42b28b5882830074a558c04816f0504029c01d016e014ca70951b069a14f406ac09d003a1a6403b8eca8187546c22181b10c8a1d5c04694e10e661f340dc40b780a602dc0768f0501a62e7a05bc05314f101de322844308f604348db954f2a3653146fa84991b0e079a020c01d08f20744ace91b705fe34eca7094c5093213c4aad8077255a0a3405b804080ab01545bf407981b21844104829d2b51014e03c8053003a110c30894e1295655748db82b704a604ec09f8209036601f42a695a880f30074a558b5680c7110c715405380a618d48234053803a167c04e800f003a01e403195b90186014c00e94ab18a5014e23991b701a219dc3ba80530d3624fc47089270ad2195caae815b08f6110ca5595412aea55a460640c399a646dc06886770eea1a6c49f88e10ad2195c34d893f124e55740ad95752ad2332a03cc3950039018e00e847b03a2027422194ab298a55046b79047202a3fa43228b7b076a0edc7bc905b28c24d8c9838837051a01068128e9d209e08347fa401d80c631dc06180630082003c06a807902321b7c15b81832a36023418091430ee21d2422291b701a20074679854118590076410863509fe00742a8418380c633fc03180c303061dd46844183801e018c02080d52286030c03c81192a2e0adc2a08cf30bba30c203cc0c300c60104ac38cff008255d43f7867700f1035606180412aba46dc129815b2a320adc068806319fe019406a410f847a341206ac23b19e5030e67c80638306043c344804101aa11bc0c6867700c6046406182450601030e0c6810f0d12064454640638082561c06a846f021e1a24055818d0cee060c0318041018619140cf822b18da315c350822d0321067e06a846f021e1a240c68677013a0104086848f0c2615acaba90850fde0ed41ef4191929223fc06a846f0306043c03182051545030e2378689015619dc350949d0fea24f44a480f3069a460447f86a52b66064420880c3045631b4600936118ad030e34486770d4224f48c086a5033e11bc4a488ff2b661fd4a4e809d021a123c10786130b4a55d43f783df03ba0ed41d6816309b237f44768a9d13e6196c06187650632078a0c6c0631905035603180d483070104087868900c65464aae91b702b6094c0688097030618d40d98209082206ec6418677031a11bc120418d813a319411d8c60830701048db955d04a6546415b80650082018c0c191b701a255740ad9519190a08ec63d4183808246dcaae8253013a0434087868900c60f0c6318c7f015631ac0c68bfe821f018c0a0409183760822032c0970305018e031810f04060194020809d0c6a024433b8471007a1a241238235012219dc238803d0d1206f42a38581155e2a4c2e68cee848f18d43448471046a2aca087c20300c60194020800f048e1114180810f088a0c04542840117e9091e0078bba840701040318065040619dc23886892aba46dc12980972b3a036414e8635041209162088241837a56ca101c0412aba46dc129809700ca0364a8c8063001e080a11dc67709b2187c11d893f0d36194432782a6847723844938fae8407567414e82b70cee11c431a8209082211142188391037612b447e891d176a080c12286a08407136430f9134837717542e7404d82ee18b469a88d5009a0364314829d04e9018e03280410dbe0274020806500c606ec23882030c6a1a2411ac08d060210441d28504840734842388151091e1a244c78ac8837718d4238955d2b3a46dc06c8253053a025c1048411086256cc47b88db1992339caae815b0375043e1ad810e80f316943098497040624fa032c0412b0e0194090811906b6003c238804100f200547d488fd123a090203cc5d7024204641ad95b908e22fac5f680d3092e193449f951b08a637ca032c23500ca04642388079158e010401e847115962b44309808d089a49ec07994e9011e2a52032c065046b546402040658082070c032804108e20274086955d236e094c11a8539007a34aa11ac471047619dc01e8d270c2608d40c68c52847708ec120c4971a3108ee4a488ff13ea3482032c0410386003c5f8809d0082003cadc80650bae56e45fa8bed04762a32032c5d708e205fc5f48be706ba019211dd55d236e03440ad8bf106ba252447f893f124e232423885a50c2617043f78af10ee2) (q (ReplayFast.packedGroup 6 0x1e1ca8d80a28123008c035851f0d0e0244056846f091a0d5476887871d9e1fbca8d86730d022e945cf86130b4a0f7c34e815b127e252449388ff0b7a12a426c8b57082247345cb40ad804601ac28f8687015a3b443c38ecf0fde546c339868124e61fec5c386130b4a2e1434e893f124e16f426c814d01c2139c5c140bf8c261812035c0ad004601ac5b895872aea32b400487ef162203c408c8301088a304a035c0c500122c1c05f80c52aea1fecac380910752008c06c846f02a2038c5e1806b0c0a1044180822881c7557434b8ec72b3a46dc0b480c90226536206cc0ad18ee031605f80ad0122008c1a882cd018a0364ac3951b02a200240018b370ee2046408280d30d0e14c496040d9818a0b34048835108e602fc05695872a3633d4004800316421dc4acb8b2501a614ca062c2cd01220d4405f821100460314ac386852aea546c04688050ff61dc43be874901b2038c046958717d62fb406992c1119e23cc6f38be501ff191405bc4fb016d03662398689136e1c9c03591811a32104c49e8ce7030602a43228d0a818b024405f80ad0046561caba87ef01b20312071d55d1d8e46dc1188169020d031667f8be12aba08c40ad959301890366a8d8771059a0d4423989b7114a23241174025ab26044c0d78024818b0f7c08c40bf81462da404880ad02ce008c16680ed171a2e7c05f867701a61c9c5a580c5174a03645c0839b08264d5447b8b57088a357c6b1845681b3008c0fa959502fa03cc34386131aed03162399373019e1dc45c082f10826232447b9354815b1ad460986b508f60ea4056838301c502b600480910046109c05686852aea546c3f787710186000c0a083e9018a03645828a4707bd0366343869908e60d4416680d305e2233c48e84d30d3903160048af68187109c4a2844301860c04aae95a907d2056c4cd860507be2eda056c0ad00122c02056c945177602445cf8727169902461d480230122002404b8085011a561c34284871db6557436a8d8d1d8e088c0b49593019216c434b947e803f007c25a40918752008cada80090122025c0428211011a561c243951b1db61b5436486d30e92019c05380a9094646dcaaa939b283902a62188093108d029ea8d87710012025c0118645236e034404dc1851591025e0118a668123002401180852aea1fbc5338685084e110caad830126da0fa40ad83df151d02160118a7880cf008c56540638d0650f2026c49303421304604402d86da25aa011c023295600b40018023005a53845ab959d236e036409d8062805b00b40338023005a52b4627403581a21502015c2fd02f1008e01a885b0056008c0a58d21010a051c3448bab0c6a0134a8d959d236e5574693877101a203641298541053a025c0488d128133040c66040358046052c01a8b8c810b51ac0154035804600ac31a82110d0a55d4a8d959d236e55740ff88050ff6075c0b48253012e050c0428101014d00ae011802d083d008e011802b006a000a015c023001200b459d8c4f038e00aa01ac02b0c6a269450881b51eb220943ab958b0439008e01180030069008e098803503ea00b40118635013202145ab4099831e1114a898759108e2124930800d2ae102161088315090e55d4a8d91b72aba128c0854035805a002459d81c3174d00ce42d8b8c805b00d409380df006611eca62802d006600d42138ae517022e941318b4b093603145ab4035806652b40168b56806700cc016860f006900ce01680330b3e028a019c033036e3cfc0168b9900121a1c5d28ae51702184c34e893d230235e40978b4a806700b40048ae5006a00cc9cc8459019e18f40df8817005a2e040168b7b1ed226245a54033805a028c016803280f318643098d0c8067166c5bd8ba50b4a184c33a8687173e01e45cb8149006501e633a84d90d3a24fc49385bf0b7a0eec7f19441203100d60168b8c806716943098757015a19147aa953d108e15543f784ed102e135c0d285ec805b0214004802d29562c02016d57500660214a72868526da4714a2a84870646567407f9519006a55bca4a94ad04a6110ca70954f012e0d34016813f091216240c084ed00f22eec6108c13187a083c61f868718a6310c6028c4918520b3404c85a503420a5a042c033029600ccaba87ef2a3255740ad808510b60f7c693403381361a1476780ff001202a40e18127022e2c445838b1b069e01c458e859b00662c0208bc1c30012064c1c58af2815300240e180a915d50086010956681ff03fc004811710b655d43f78627065a5464aae8d2702b60f7a08bc6272aea1fbc243800901fe0cb4110955d02b602161ef8cfe807b00f4042800900a605ac2138141022e06ac58e416b8006019a08bd4c70079027e6bc8b12807b0214344805300060024093809f166e2cec5948b1b0cee123c23780ab163a045c59f803d05ca17dc583411780a60024042868900062cec0938b1b08de02ac58e8053001219ac572409f813e02140578053024e1a240048b3716222ca458d867708de045c06a8b3e822f00240298003166e19dc0938b1b08de0214344958703260414192408580a6021406dc00915d5021604f9587010a027e02980a2810b014c093811680ff049c0098ae680cb19dc1e08b9880a7014c098800e80c70a740314053801e541c00794e5171a2eac0298065023a1a24237807f01aa) (ReplayFast.packedGroup 6 0x32d46588677151a24f48c08d791932531c0f58689015e327c01dc46f007500de4db88a9112203e400d80570012348459b856506b2003c0a8812b090a00dc5cf404d9562008c5668495009a2af4188842700362b2c30982f50342531c55b404d95921a2433b8ab515a211bc06a404188fa108c060818d073a1e443c2815c806f03440314033a3c6003a017c01b00570fac00740238036000c02e800e804300f400dc0210036008c0158e1102f23302015c0230c1e006c5c640238036008c0198f3f006e00ac020804d024e20244a3843d06721dc47aa81190d0e00bc0478c83032e3212017c023009a00cc0178127101210f47aa801b006e00ac02080ed1e7e2e7c0628ba4809b384401940419da21e1c02c836d078d00ae019802b1c222d2a01bc0331e7e00bc01580210046004c01acbed1c2201aa019c021004600cc00982650082044406f403380560152017c01b004600d47028e111012251c79f80090ee2019c04b843d06723d5408c8687032a026a015c021005e00cc42d802a8067006c0108098805f006c011802f1e7e049c0db8e1110120ce421e8119044a3d5440b8079009a2e02017c0370d120084017826500660024020951b2b0e1dc46648b1b1996034c2a080b7198900ce0108c68805f008401b802303d600bc1708edb02f6147c0198613199500be01081eb006e00bc4e5951716f500de01a8e11010900be00d8021197a1c9c62f401b80ca00dc00d8b5501b5006e03285b900ca01dc01b8069128a01947088219004603b4017843700421a6400d80e70c8a168477c4037805e01944a38069024e01fc286807b101210dc01b80910c6a212497f8475093212ec1a6807508ce384470686610cba1a245b48b81173e034c24992712921024603a83a1128e3a9c404843701ce20a432284b9108101fe0328069024e008400d81eb0b723834339843701ce1844302407780f602ca034c02300ca384453c406580ca0154010847b00d2004a032c02100461a2401a80650a3e002403b861300fe19d4302869d03d624f424c83692302553c487809e80ff00842f78605296607aa03bc4270042332a034d3791841019623d806526f200846104065808200bc01a802103d605644d1404180422dea017c02f00820024010806515ce01fc0348ad880cb2514020805580422f4a020c02f0012008458d8313004211ec28a81eb006a008c02095752ab61fbc0614041806a008423d851503d62d6c3938b74806b00840118ab4806718140328040804300d402a803310b6008c010826b00ba107c2a28cff01fa2e32019c055006a008c010826b00ba107c34385450382024430985a50d3a2eac49f9575124e1fbc0b64021806a01540a582e1006a0154053814700ee216c6188021006601de01a8055014e051c17080771756008634295752aba0084ace91b7016305a41098697024a0b9c08980c92531029e17080550752008c34480a710b62af405f84872aea546c08693990ff61dc406c844519f20adc0698727053202c464f40d9814e015442d8c30817f029c019c055006502c632280b10eba38a42a88847027213e429440a7806a1a6402a8077088a029c24393990122546c3b895750ff60ea4170810d01b21a240118d0906b6123ca2a8ea71a42075c06985410e4e52446898cb501e61914058875d1c524b1c42381390a5102b63a784450502024c054840b03ee0b12053c035175501560048054812300d46934077806a314a02ac077015a11ec02a80a701220ebc9bc8b110cea000c06d80bf16750366011803515a102b6004805515c9029e21380551671024602a8b0080ef0154004809680ab00d41d480230d3211ec02a8a030d0a546c8db94e119c201dc2d094551502363475392ad01922afa02acf5700aa008c2138945174a01ae33a8b7116962e7c30287270c26147c5b44055806a008c2138067128a56d41d4808529c2546c8db8ce10ee2034403b809a80431114110863d02ee559c22c820b0d464a4c0e78020803f007c763403580d600d402a800904ca2c1a02ac035012201ac01180552aea546c00480030fde1dc43be8097015a0674ac38799014e0d6c59b8b39020a034c2a0840f166213f409540a7800604640788b2280ab0b8401a809100d6008c00480ed012e2b6c1ad8b3701a63bcc1b98b00806b01ac1d4802304ca015405395872aea546c0468111100a1dc43be8799016e0364adc8c83190a31ec01a91b6814f01ac132805516d1023e011816480ab01ac13281d101220ea401180552b0e55d4a8d808d02221fbc40287710efa1e640539517016e036408c80e32b720d6c04780ff0c260f7c2a0840f02c6057c5158be5025604b407b80f504ed03fe1ad8bed091e01c4a488ce901e65614624408f86b605fc5f5949101e6023c62140e3a2860a6206cc08d0c6a1a4c199850304624bc205bc0ff0119029ea8d87712b0e008c03395b5014e46dc068809b016e023202ac06b04ca024401180ed010a01545d28b9f01a6177c062c0d30f36008c5cb81a9018a046431a8efa818b034c34385410ee20b1c5ab4055810a008c035826501da024419a80cf0c7a04640df91d5102e031477c8b4901a6015498484131709031631e81bf2732117422c93730f361f343e48343068e4d7408d95f6815b1a1c59d4091a5c201ae03580911db62dc2048c06b0122)))) (q (q (ReplayFast.packedGroup 6 0xac01d81d1003e014a04bc02b0009024e0e481e517ae3d9a025c4d1017100f601e80d30095019e1bf809280c700ac00e405d80c601742098066804b0fdc31a802500a5024e3c392731da21fec0a680e1026900d6346862f006902462e8813680e32cb4038408fa9a200aa043c5990055021666981611745020e34894ce81031afcac3818a80f7185c03d40238c6e19eca578665004501fe348867d0d6218bc21782b508b208e42b889d280f710640b0822680f32a2c35f880729ae4ffa03bce951dfe048c7a040758b2239fc0ef8f6680e3365469c81d31b5901ae2b6867080d31c6403488190d8a1aec90083da80d31c644bd888112ca255435c83da8007000c5d0403f800600fa033c00319c901960018cec80c7000c67b405d8006331a02cc00315c5015e0018c8080ab000c5c4405380062ea2026c0031725012e0018b9c8083000c5bb403d800629da01dc0031a5900de0018d10806b19f435540338cfa068a017c0730a1100b6001920a8057000c025402780060f840254023900e528c9b9401b80120fa431a82a300120fa4aae801b0c6a0c0404681f10bf100560018022801355bca6b800f002a3d5c0044021888a042200ac0150012008416d81108043000c0048acf0d0a2fcc0108ced05a2322c011cecf065100860018023021a0014aba951b011a20143be802080471a1401640158006341a004d4d7001255bc007c00319a1002600486852aba54648db959d016255d2004c009299a000c00a80230012003c1d48bc72aea546c0468edb0e021df40868c5905a232540568c10802b000c0118009001e12941d48aad236e5574a8d939b0029008e01194cd0011008e004800f003a000c5f9800306aa1a141d480712aea546c76787010efa04340468ced004302b4628401d80062b3a00dc00306510056a8d877d2aea1c0424382110c8602343fd8749015251e4ad7400f8012003caad94cd0027000c628400f800649fc68340098d0a5354002c00306522b3a001c01323aa000c093801d0d0e006c04e800500262d2c0048b811af2460449e8154801304a40204003800a2dec0078009002a109c0018104802b0054007c01b007a00840028b8114f22e3424580a3000a004c00d800f003a1a1c1328bab023a00ea010c009000a028c002801b001e007424286130c322e945cb8431100e130c3c4878101264e5c01540098042002400280a3000a006c0138949004623fc5c08581084e2e32013c01d0d0e006c002811d0d3d008e011801b001e12140028a790d02250c43880cf100e130c218863d053e2eac3b88781004e024c9a440238026006c007800508522e3200ac47b0026126400d800f06d212fa004c0051732006c004801315ca003c00e86870d3e252447f8015171a16040178265004500be0028b80804700140048ae5003a29e45cc8687171a008c5a581ad0025008e247803b17550056002800915ca00544a28b4a802b006c004800515ca003c009836917320074343869f127a46046bc890f170100160048033000a2bac8ea8012800b00cc017812100460fa459b867700361a24350893d230235e458e894911fe250c4388891127e232409382110026121c0028b07021a00545948037006a2cfa01bc127163611cc069801300360d7c3ba82fb025604b43dd87b9059603cc041873b16021e34a468522800b121c34286770d122c6c1088129006e2ca410393ff091e00ec06e8133000a2cfa01bc49d090e0844169921702520da404081451e4203ec06580e5061500ce01980130036003c16d8beb0036003c76d80330026006c00782db003a19dc343802f0d42014c5f0894911fe2fd41b0823317a611bc02a821a806700bc01b86770036003c00e801302a2280c0998cf90066339c6bc918111ea14942c08cc88067006c019800e806f00dc026400585a6127490b80a10009013600d804d003a003c009805500ae149400d81ab1975015e2478687003611bc01d80ab19dd0156342801b001e00b614f8032800b0db4169849d242e00b41438005014a0c32029c01b0a36003a026c01d0036003c0908013009a280c099803303563372026c6850036003c02e80130a360a7c019810e805f0084017403586ee231a017ca670036003c0178525156900be009801b001e0b6c00e9503005d00ce08a868505a6120c108849d0252485c9f1861501f60a1408d8200805f1a1c009801b157a2a14564846f0cee02aca4e8ab701e6094454a402b8c76087a00ec01b001e014c28f4013802600745b8802f010d004e004802b003a004c00d803d15ca003c28f80330d0e047400d803d009a29e2019c02b15ca2e344a2801c8057007401580330026006c01e802307d21a1c59b8a670cee00d4026c01b091a08fa015c01b007a008c1f4868702a20074009803508de00ac246801b14ce04140e2403581de006c0158b28803b008401a801d169500d600e803501b500ce00d8032803b013402a801b0039015653c804d806a006c0048b371622015c5334035806a00de00d8edb001d00d601b8bf5006a008cadc804d006e3cfc0048bd317d62bac33b805917c2280c5a54035806e01342eb80232b72006c350894911fe00d402a8bd280b30bdc01d4055803600245e48aeb001e2d2ca818be108de0cea026ca85006f01340ed8037034e049a026c04d006e008c00d86891952) (q (ReplayFast.packedGroup 6 0x21b44b8918b00fe00fc0ef80790fc2025474285ff1d0d008e03c8003002600540268611200a401c0208066802b021c03c809900fe46ec00884d126ae084c00a85710116027c04c809b006d005604c807f00f2021c8dd84d1042600449ab8031093e02ec045809f01360aa4030857100b5004e03f80790132004c04791bb01061342009c003002620dc03f809d001f01fc04d802d2aea0622001c079013201fc04d94270006005401f8a4b003d000e001809f001e01e4011849f046e4b942b88092804701e404d886700fe01e40018087013e008ca138099008a28f400f803e808b01e404c809b09d2463c07488408047011c0364003800601e404d82fe800701fc03c809b00460144001402380f2026c272400f801e01fc5028079013650ac04c801d8426072422f846907ae36b46ca8dc714123732007c21300f2026c04c807f001e005626884e4801f117c2328469081220b40534005817a023c00e8023002a01fc01f809b005a2aac007818919c2001200ec01d0179009e05d807326be2a5c022401d80f201fc05d80232596003c1bd836f1c5e025c00e4023802a01fc04c80790136009c011849b017a12f4047845b017600c4525954505760172011c4d10392008c2d791ba804f01fc0138015013601240c4809c80bf3db47b780411cd9005623d8015013201fc25e94c509360722024c09900fe2d5402f81c8802b02f4007809f010e01fc01f807901364b2c0468015017638bc1bd801d80f2026405280a3100a3a9c3c5802f03c1005603f803f017a021c00f80ab0422005400e8ce1009102ae04d807f007e007c0168188811b02f4043849906de54a425e80bb08ea02aa012cb2d0119006e04d8025240a006c41d80208037026c0129449013601fc01280af00360fb400140a9812e02a2001c03f1e6a000c7b8409d807e00e604e8e8e803750ac01c8a5508fe006a01bc671253200dc42040af8132009404d807f147a1392012c08f1e6e0092034c7ab00d100267408fbf00123eca04ecf7103be4022049c08b013e19c404989b10d9a138a046c08b00fa027402981d101190276045809f0dc215b4338803f013a17d2056c08f2575024e049809f0b8d02ae0c4801e807b3dcc7b7803d1ed901c6038803e806b090c4d58011006902360ab857723fe4bca005c5bb0015012e04b808501190126024804a8153533c0254027804e012a01ac035009500ae015804a814f53d402540838106012a040c081009500ce019804a814b2a2c02540a3aa9a012a050d4f70095027e353804a813b18e4025409b8c6e012a04cc62f0095025e347804a812719ec02540918d62012a046c6af0095022e354804a811319fc02540858cfa012a03fc643009501ee1f385b480f318fc02540778b2e012a037c1cd0095018640f8406802b04840078015000b018400240158d0a11e442a801519c2548405e406b830e4be2033ce89107a3a4202ccf95007a3e32025c00f012d007600e94b102de01e2024c68f29321ddc02485990d1e3cc407585c9280d009602c8e8e800707440018025011e192a001ca4b1d1e292c43380671d26138c38381d10006012c90286a910a1012e0338a4b289248140e880030b32165c3258085009615d42bb80770f4a3a5a025ca4b1d22012c746406783a2000c01285990c9501968039005007a4032031c7e3108101768139019007a40da02cd03700124062026c04d1d163a4c01e8e8c80af4084817803d209501562068054809b013480e8041205501360268009202d015654b840a80a715cc03540098a3a0022026c5170011012e289800880831444004403d8a1e002201dc4ef0011006e1ce801a807307cc04840378c02072a016c6bf005900d633f93150086465a015c6370d521a9ca1a402781de031ca9681c8804b0224004402380de012a00dc4252b81004e2a7860d0013004c01b95350cfe534c2e9959d236e5574aba951b00121afc321883b106e501c337858301d602d467080bd059230aa004c009006e16640124009806e008c004862f158a006c5f287b50025009601a80088047003c68940098026561c00980091662343c6868617006e0a4435f8be5198a1a2c03d85e119e654b4671400980120fdc01b4009801233cc01380370c862f9456286b3006e006c2cb8d128013343c01b95cf29c2004c004813f2931007e2c8817500e9003e00f87a324fe003a00fd27f298e00ac029808d0e92007c00489a502310086a8d938300a5000e02c80030081006e010803f0036004a010c03706c21294090867d0d7e33142378419027a52dc08c401b8242006a009c04d0cfa1afc5b9802300262d1c34880d703fa1abc5c18add031210640f7807f16a1004e026867d0046535456e804d0cfa52dc5c886bf16e62e3c009807b1705004e02686bf03122b7433e94b7298e07e4049400f813200fc0098445004a018c01d9527001e1a4c090875900ce026c18083390c6a03b4010930b108e201407088210666022c2ad92d305ba1e7422e80cd10ae138c32f8173072e047c2c78603007201747878efd1dfe269c77892b11dd900e677a900d2016404480780392009003e0908119001200b403380ed00ca003c01e8ef4801f0154209800e804b018c090803b00ae009408c800900a5026e222875926b9015e23d83892365007e015801e807b3c3c01e80568133) (ReplayFast.packedGroup 4 0x1bc0098003001e01fc01f801f002a005e6e681d91a71004e0428079001e025c04d86e10bea01fc596857f0ce21574009807900fe026404793592375004e03c807f001e00944a6801b013201f454b803f058a00e40a7804f0051000e007807f007e01e404c809b00064d7c9518017002608440c38074802f01e404c800f25464d7c03f809b0112022c0c3809c8027000c04b80910013003c03c80992546005c9af883700fe00fc04d8087003e15b403b8053030e160c01587eb08fe2a04a7385e48007003c03f803f000601e40098009003e36b400ac08b013e026404d856d00a600ac0a9953900c5004e0078079013201fc04d807300aa004c043808b23b602ec1218027055a004400e8bf700a5004e03c800f013201cc397840d152e3eb47e48fbf1f423f0c7e383e700d1003e054808700fe00fc00180790136004c007804d00ca075401e91db00d6010c00c8080801f001404c8087023201fc01f8013106e20c400085eb200e07540078f6e8027021c0098003000a01e403f809b1f1a3e3c7c58f990082016473f88310176000415d82a91f123e1c20584a700f5004e011800300f2004c00a804d106e003a011c02300fe01e4001803f002600540268837000a0264043811900be077c74c8e8d1d1600ec03b883100021f6c1dc897d12ee))) (q (ReplayFast.packedGroup 3 0x15b40438011001a2fdc28486710d921b4ca5380070f1500160458087015a00bc12186d500220f542d880528003021c001883d00f20004002942700990016001807900fe026c05d843b0009000600188350002021c41d883d00f2026403f809b0012003c05d8441056204645258057007a1f6c00585eb00b1002e7f0800b202d003e001883b107a01e404d800f00990026043809b00f2000c41e8009009a20ec007d205004100260018079013201fc05d842f006100162c192f8800702140098003001e01fc01f800500f2026404d806f0036005c0048014803700fc0438119033606640398055006a15dc9ad8b44802b) (q (ReplayFast.packedGroup 2 0xc41d82b5014a116422e8392800b01dc0008003107601e404c8005003214240508ea70041001603c808b0002026c03f80990006001404f80070012014c5fb85070066026c04c8079013e022c000800700fe000c002800900a616c436d86cd00ee20ec3c580208013085c108821500e2061c014400780ee) (ReplayFast.packedGroup 0 0x2580a9000620ec050800500ee00042ba857700f2026454b808b010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36218 : (runProg 6 (evenMask 217) (s36218,get4 s36218 0) p36218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h63 h80 h102 h103 h124 h126 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2978 126),(R (R Z7432 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z611,Z4382,Z611,Z611⟩,⟨Z1403,(R Z5320 u20 20),Z1403,Z1403⟩,⟨Z2231,Z6406,Z2231,Z2231⟩⟩,⟨⟨Z139,Z3373,Z7547,Z139⟩,⟨Z971,Z4774,Z971,Z971⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5476 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6771 u40 40),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z329,Z3620,Z7698,Z329⟩,⟨Z1133,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1133,Z1133⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z503,Z3856,Z503,Z503⟩,⟨Z1241,(R (R (R Z5137 u14 14) u63 63) u127 127),Z1241,Z1241⟩,⟨(R u103 Z2021 103),Z6122,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2769 126),Z7275,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3033 124),(R (R Z7450 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4540,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1441,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1441,Z1441⟩,⟨Z2255,Z6494,Z2255,Z2255⟩⟩,⟨⟨Z177,Z3437,(R Z7596 u128 128),Z177⟩,⟨Z1021,Z4809,Z1021,Z1021⟩,⟨(R u93 Z1593 93),Z5547,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6797,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z353,Z3675,Z7738,Z353⟩,⟨Z1160,(R Z5003 u102 102),Z1160,Z1160⟩,⟨(R Z1840 u40 40),(R (R (R Z5813 u63 63) u102 102) u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2590 49),Z7017,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,(R Z4052 u14 14),Z531,Z531⟩,⟨(R u93 Z1287 93),(R Z5173 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u102 102),Z6198,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2835 u127 127),(R Z7324 u40 40),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u124 Z3100 124) u128 128),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u128 128),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4656,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1457 124),(R (R Z5384 u20 20) u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2286,Z6590,Z2286,Z2286⟩⟩,⟨⟨(R u1 Z195 1),Z3505,Z7636,(R u1 Z195 1)⟩,⟨Z1037,Z4862,Z1037,Z1037⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5607 u63 63) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2497 49),(R Z6840 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z398,Z3760,(R Z7769 u40 40),Z398⟩,⟨Z1195,(R Z5058 u14 14),Z1195,Z1195⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R Z2651 u20 20),(R (R Z7077 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z557,(R (R (R Z4187 u14 14) u63 63) u127 127),Z557,Z557⟩,⟨Z1333,Z5218,Z1333,Z1333⟩,⟨Z2159,Z6278,Z2159,Z2159⟩,⟨Z2870,(R Z7372 u40 40),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3319,Z7496,(R u1 Z99 1)⟩,⟨Z927,Z4741,Z927,Z927⟩,⟨(R u93 Z1489 93),Z5433,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6694,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z285,Z3572,(R (R Z7666 u40 40) u128 128),Z285⟩,⟨Z1095,(R Z4914 u14 14),Z1095,Z1095⟩,⟨Z1752,Z5668,Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z6875,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z475,Z3817,(R Z7809 u40 40),Z475⟩,⟨Z1221,(R (R Z5093 u14 14) u102 102),Z1221,Z1221⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨Z2681,(R Z7157 u128 128),Z2681,Z2681⟩⟩,⟨⟨Z580,(R Z4270 u20 20),Z580,Z580⟩,⟨Z1359,(R (R Z5267 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2188,(R (R Z6342 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 (R u124 Z2985 124) 126),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u1 Z15 1)⟩,⟨(R Z616 u80 80),(R (R Z4420 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,(R Z5329 u20 20),Z1409,Z1409⟩,⟨Z2238,Z6422,Z2238,Z2238⟩⟩,⟨⟨Z159,Z3384,(R Z7560 u128 128),Z159⟩,⟨Z981,(R Z4785 u20 20),Z981,Z981⟩,⟨Z1553,(R (R Z5498 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3637,(R Z7707 u40 40),(R u103 Z333 103)⟩,⟨Z1140,Z4966,Z1140,Z1140⟩,⟨Z1815,(R (R Z5749 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6972,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z508,Z3868,Z508,Z508⟩,⟨Z1245,(R Z5143 u14 14),Z1245,Z1245⟩,⟨(R u103 Z2026 103),(R Z6138 u40 40),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 Z2778 126),(R (R Z7295 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3051 u127 127),(R (R Z7454 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),Z4576,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1445,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1445,Z1445⟩,⟨(R Z2267 u60 60),Z6518,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z183,Z3464,(R (R Z7611 u40 40) u128 128),Z183⟩,⟨Z1025,Z4816,Z1025,Z1025⟩,⟨(R Z1627 u16 16),(R (R (R Z5558 u63 63) u102 102) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2472,(R Z6805 u128 128),Z2472,Z2472⟩⟩,⟨⟨Z365,Z3710,(R Z7743 u40 40),Z365⟩,⟨Z1169,(R (R Z5011 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1848,(R (R Z5856 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z7041,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,(R (R Z4119 u63 63) u127 127),Z542,Z542⟩,⟨Z1307,(R (R (R Z5186 u14 14) u63 63) u127 127),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6218,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z7340,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u124 Z3104 124) u128 128),(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4691 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R Z6606 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z7641,(R u65 Z227 65)⟩,⟨Z1041,(R (R (R Z4875 u63 63) u102 102) u127 127),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6847 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3764,Z7779,(R Z404 u80 80)⟩,⟨Z1199,(R (R Z5064 u14 14) u102 102),Z1199,Z1199⟩,⟨Z1864,Z6014,Z1864,Z1864⟩,⟨(R u124 Z2659 124),Z7083,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z561,Z4198,Z561,Z561⟩,⟨Z1343,(R (R Z5234 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2166,(R (R Z6298 u16 16) u80 80),Z2166,Z2166⟩,⟨Z2878,(R (R Z7376 u40 40) u128 128),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3325,Z7507,(R u1 Z103 1)⟩,⟨Z932,(R Z4751 u14 14),Z932,Z932⟩,⟨(R u93 Z1494 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6724,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3582,Z7670,(R Z295 u102 102)⟩,⟨Z1111,Z4931,Z1111,Z1111⟩,⟨Z1762,(R (R Z5692 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u49 Z2524 49),(R Z6882 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z486,Z3825,Z7818,Z486⟩,⟨Z1229,(R (R (R Z5101 u14 14) u63 63) u127 127),Z1229,Z1229⟩,⟨(R Z1948 u40 40),(R Z6070 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2713 113),(R Z7180 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4300 u20 20),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1370,(R Z5281 u102 102),Z1370,Z1370⟩,⟨Z2199,Z6354,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2989 126),(R (R Z7440 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4510 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,(R Z5335 u20 20),Z1413,Z1413⟩,⟨Z2242,Z6442,Z2242,Z2242⟩⟩,⟨⟨(R Z165 u20 20),Z3395,Z7573,(R Z165 u20 20)⟩,⟨Z985,(R Z4793 u20 20),Z985,Z985⟩,⟨(R u29 Z1564 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3644,Z7714,Z340⟩,⟨Z1145,(R (R Z4978 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1822,(R (R Z5782 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6984 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,⟨Z1250,(R Z5151 u14 14),Z1250,Z1250⟩,⟨(R u103 Z2061 103),(R Z6166 u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2810 u39 39),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3086 124),(R (R Z7459 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z767,(R Z4595 u102 102),Z767,Z767⟩,⟨(R u124 Z1449 124),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2276 124),Z6546,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z187,Z3491,(R Z7617 u128 128),Z187⟩,⟨Z1029,(R (R Z4825 u63 63) u127 127),Z1029,Z1029⟩,⟨(R Z1631 u16 16),(R (R Z5576 u63 63) u127 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6828 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z382,Z3719,Z7750,Z382⟩,⟨Z1179,(R (R Z5020 u63 63) u127 127),Z1179,Z1179⟩,⟨Z1852,Z5954,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,(R Z4130 u14 14),Z546,Z546⟩,⟨Z1317,(R Z5196 u20 20),Z1317,Z1317⟩,⟨Z2133,Z6238,Z2133,Z2133⟩,⟨Z2851,(R Z7352 u128 128),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7481 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z906 u20 20),(R (R Z4708 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1472 29),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R (R Z6626 u40 40) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3534,Z7647,Z247⟩,⟨Z1065,(R (R Z4900 u63 63) u127 127),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6855 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R Z7793 u128 128),(R u65 Z440 65)⟩,⟨Z1204,(R (R Z5078 u14 14) u20 20),Z1204,Z1204⟩,⟨Z1868,Z6030,Z1868,Z1868⟩,⟨(R u124 Z2665 124),Z7107,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z565,Z4238,Z565,Z565⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨Z2177,(R (R Z6314 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z2887 u128 128),(R Z7382 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3335,Z7524,(R u65 Z117 65)⟩,⟨(R Z957 u20 20),(R Z4755 u14 14),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1502 29),Z5454,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6753,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z299 u102 102),Z3596,(R Z7687 u128 128),(R Z299 u102 102)⟩,⟨Z1119,(R Z4939 u20 20),Z1119,Z1119⟩,⟨(R Z1786 u39 39),Z5713,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z492,Z3842,Z7827,Z492⟩,⟨Z1233,(R (R (R Z5114 u14 14) u63 63) u127 127),Z1233,Z1233⟩,⟨(R u103 Z2007 103),Z6090,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2734,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z594,Z4328,Z594,Z594⟩,⟨Z1383,(R (R Z5302 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7416 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3021 u60 60) u63 63),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z25 65)⟩,⟨Z714,Z4526,Z714,Z714⟩,⟨Z1425,(R Z5342 u20 20),Z1425,Z1425⟩,⟨Z2247,(R Z6462 u40 40),Z2247,Z2247⟩⟩,⟨⟨Z173,Z3424,(R Z7589 u40 40),Z173⟩,⟨Z1017,Z4800,Z1017,Z1017⟩,⟨(R u93 Z1581 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z6790 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u103 Z344 103),Z3651,(R Z7729 u128 128),(R u103 Z344 103)⟩,⟨Z1151,Z4985,Z1151,Z1151⟩,⟨Z1832,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z7002,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,⟨Z1254,(R (R Z5158 u14 14) u102 102),Z1254,Z1254⟩,⟨(R u103 Z2065 103),Z6182,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2820,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3093 124),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1453,(R Z5377 u20 20),Z1453,Z1453⟩,⟨Z2281,(R Z6570 u40 40),Z2281,Z2281⟩⟩,⟨⟨Z191,Z3498,(R Z7629 u128 128),Z191⟩,⟨Z1033,Z4849,Z1033,Z1033⟩,⟨(R Z1653 u80 80),Z5588,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2491 49),Z6832,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z389,Z3735,(R Z7762 u128 128),Z389⟩,⟨Z1183,(R (R Z5041 u63 63) u127 127),Z1183,Z1183⟩,⟨Z1856,(R (R Z5970 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2626,(R (R Z7073 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z551,(R Z4152 u14 14),Z551,Z551⟩,⟨Z1323,(R Z5202 u20 20),Z1323,Z1323⟩,⟨Z2152,Z6258,Z2152,Z2152⟩,⟨(R Z2864 u40 40),(R Z7362 u40 40),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7486 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z921,(R Z4735 u20 20),Z921,Z921⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),Z6658,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z275,Z3547,Z7653,Z275⟩,⟨(R u93 Z1082 93),(R Z4908 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R (R Z6862 u40 40) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z455,Z3800,(R Z7799 u40 40),Z455⟩,⟨Z1211,(R Z5088 u14 14),Z1211,Z1211⟩,⟨(R u45 Z1880 45),Z6046,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2672 124),Z7121,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z573,(R Z4256 u20 20),Z573,Z573⟩,⟨Z1355,(R (R Z5257 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2184,(R (R Z6326 u16 16) u80 80),Z2184,Z2184⟩,⟨(R Z2892 u128 128),(R Z7394 u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3353,Z7532,(R u65 Z127 65)⟩,⟨Z967,(R (R (R Z4767 u14 14) u63 63) u127 127),Z967,Z967⟩,⟨(R u93 Z1529 93),Z5469,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z308,Z3616,Z7692,Z308⟩,⟨Z1125,(R Z4945 u20 20),Z1125,Z1125⟩,⟨(R u103 Z1796 103),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z499,Z3852,(R Z7847 u128 128),Z499⟩,⟨Z1237,(R Z5123 u14 14),Z1237,Z1237⟩,⟨(R u103 Z2011 103),Z6106,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2757,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z601,Z4356,Z601,Z601⟩,⟨Z1394,(R Z5314 u20 20),Z1394,Z1394⟩,⟨Z2223,Z6394,Z2223,Z2223⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7425 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z2979 126),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u1 Z4 1)⟩,⟨(R Z613 u80 80),Z4383,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1406,(R Z5321 u20 20),Z1406,Z1406⟩,⟨Z2235,Z6410,Z2235,Z2235⟩⟩,⟨⟨Z141,Z3375,Z7548,Z141⟩,⟨Z972,Z4780,Z972,Z972⟩,⟨(R u93 Z1534 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R Z6778 u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3632,Z7700,(R u103 Z330 103)⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨(R u103 Z1808 103),Z5739,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z504,Z3857,Z504,Z504⟩,⟨Z1242,(R Z5138 u14 14),Z1242,Z1242⟩,⟨(R u103 Z2022 103),Z6126,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2771 126),(R Z7277 u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3034 124),(R (R Z7451 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),(R (R Z4550 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1442,(R Z5352 u20 20),Z1442,Z1442⟩,⟨Z2257,Z6498,Z2257,Z2257⟩⟩,⟨⟨Z178,Z3460,(R Z7604 u128 128),Z178⟩,⟨Z1022,(R (R Z4812 u63 63) u127 127),Z1022,Z1022⟩,⟨(R Z1604 u127 127),(R (R Z5550 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6799,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z354,Z3677,(R Z7740 u128 128),Z354⟩,⟨Z1165,Z5005,Z1165,Z1165⟩,⟨Z1845,(R (R Z5842 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R Z7021 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z536,Z4054,Z536,Z536⟩,⟨(R u93 Z1292 93),(R Z5174 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R Z6202 u40 40),Z2083,Z2083⟩,⟨Z2840,Z7332,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u124 Z3101 124) u128 128),(R (R Z7468 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4671 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1458 124),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2287 124),Z6594,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3506,Z7638,(R u1 Z206 1)⟩,⟨Z1038,Z4864,Z1038,Z1038⟩,⟨(R (R Z1658 u80 80) u128 128),Z5613,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2498 49),Z6841,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3761,(R Z7770 u40 40),(R Z400 u80 80)⟩,⟨Z1196,(R Z5059 u14 14),Z1196,Z1196⟩,⟨Z1861,Z5994,Z1861,Z1861⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7078 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z558,(R (R (R Z4188 u14 14) u63 63) u127 127),Z558,Z558⟩,⟨Z1335,(R (R Z5221 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2160,Z6282,Z2160,Z2160⟩,⟨Z2872,(R Z7373 u40 40),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z7502,(R u1 Z100 1)⟩,⟨Z929,Z4744,Z929,Z929⟩,⟨(R u93 Z1490 93),(R Z5434 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6698 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z287,Z3574,Z7667,Z287⟩,⟨Z1102,(R Z4916 u14 14),Z1102,Z1102⟩,⟨(R Z1759 u102 102),(R (R Z5671 u63 63) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2521 113),(R Z6877 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z479,Z3818,(R (R Z7814 u40 40) u128 128),Z479⟩,⟨(R Z1224 u20 20),(R Z5095 u14 14),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z1945 u40 40),Z6059,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2682 49),Z7163,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z581,(R Z4272 u20 20),Z581,Z581⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2189,(R (R Z6343 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z2986 124),(R (R Z7437 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z617 u80 80),Z4442,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,(R Z5330 u20 20),Z1410,Z1410⟩,⟨Z2239,Z6426,Z2239,Z2239⟩⟩,⟨⟨(R Z162 u20 20),Z3385,(R Z7563 u128 128),(R Z162 u20 20)⟩,⟨Z982,(R Z4788 u20 20),Z982,Z982⟩,⟨(R u29 Z1554 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z334,Z3639,(R Z7709 u40 40),Z334⟩,⟨Z1142,Z4967,Z1142,Z1142⟩,⟨Z1818,(R (R (R Z5760 u63 63) u102 102) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z6974 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1246,(R Z5144 u14 14),Z1246,Z1246⟩,⟨(R u103 Z2027 103),Z6142,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2783 u102 102),(R (R Z7296 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3080 124),(R (R Z7455 u16 16) u80 80),Z35⟩,⟨(R Z746 u16 16),(R (R Z4585 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u124 Z1446 124),(R Z5363 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2271 124),Z6534,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z184,Z3467,Z7613,Z184⟩,⟨Z1026,Z4820,Z1026,Z1026⟩,⟨Z1628,Z5566,Z1628,Z1628⟩,⟨(R Z2482 u128 128),(R Z6817 u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3715,(R Z7745 u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1175,Z5014,Z1175,Z1175⟩,⟨Z1849,(R (R Z5859 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,(R (R Z4120 u63 63) u127 127),Z543,Z543⟩,⟨Z1309,(R (R (R Z5189 u14 14) u63 63) u127 127),Z1309,Z1309⟩,⟨(R u109 Z2116 109),(R Z6230 u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2845,(R Z7342 u128 128),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7476 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z883,(R (R Z4692 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1469 29),(R Z5403 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R Z6614 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3530,(R Z7642 u128 128),(R u65 Z232 65)⟩,⟨Z1042,(R (R Z4888 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6848 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3765,(R Z7781 u128 128),(R Z405 u80 80)⟩,⟨Z1200,(R (R (R Z5072 u14 14) u63 63) u127 127),Z1200,Z1200⟩,⟨Z1865,Z6018,Z1865,Z1865⟩,⟨Z2660,Z7088,Z2660,Z2660⟩⟩,⟨⟨Z562,Z4202,Z562,Z562⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨Z2173,(R (R Z6302 u16 16) u80 80),Z2173,Z2173⟩,⟨Z2879,Z7378,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R Z7511 u128 128),(R u1 Z104 1)⟩,⟨Z933,(R (R Z4752 u14 14) u20 20),Z933,Z933⟩,⟨(R u93 Z1496 93),(R Z5445 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R Z6747 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z296 u102 102),Z3585,(R Z7672 u128 128),(R Z296 u102 102)⟩,⟨Z1114,(R (R Z4936 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1763 u102 102),(R (R Z5697 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2525 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z488,Z3829,Z7823,Z488⟩,⟨Z1230,(R Z5104 u14 14),Z1230,Z1230⟩,⟨(R Z1950 u40 40),Z6074,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1374,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1374,Z1374⟩,⟨Z2209,Z6358,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2990 126),(R (R Z7442 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4512 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1414,Z1414⟩,⟨Z2243,(R Z6446 u128 128),Z2243,Z2243⟩⟩,⟨⟨(R Z166 u20 20),Z3399,Z7574,(R Z166 u20 20)⟩,⟨Z986,(R Z4795 u20 20),Z986,Z986⟩,⟨(R u29 Z1565 29),Z5525,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3645,(R Z7717 u128 128),(R u103 Z341 103)⟩,⟨Z1146,Z4979,Z1146,Z1146⟩,⟨Z1826,(R (R Z5785 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z6992,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,⟨Z1251,(R Z5152 u14 14),Z1251,Z1251⟩,⟨(R u103 Z2062 103),Z6170,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),(R (R Z7300 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3087 124),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R Z4596 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1450,(R (R Z5373 u20 20) u102 102),Z1450,Z1450⟩,⟨Z2277,Z6554,Z2277,Z2277⟩⟩,⟨⟨Z188,Z3493,Z7623,Z188⟩,⟨Z1030,Z4834,Z1030,Z1030⟩,⟨(R Z1632 u16 16),(R (R Z5580 u63 63) u127 127),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6829,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z383,Z3726,Z7751,Z383⟩,⟨Z1180,(R Z5022 u102 102),Z1180,Z1180⟩,⟨Z1853,Z5958,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z547,(R Z4136 u14 14),Z547,Z547⟩,⟨Z1318,(R Z5197 u20 20),Z1318,Z1318⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨Z2853,(R Z7354 u40 40),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z71 65)⟩,⟨(R Z907 u20 20),(R (R Z4718 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1474 29),(R (R (R Z5414 u20 20) u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6630,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z263,Z3536,Z7648,Z263⟩,⟨(R u93 Z1070 93),(R Z4904 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6856 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,(R Z7795 u128 128),(R u65 Z441 65)⟩,⟨Z1205,(R (R Z5081 u14 14) u20 20),Z1205,Z1205⟩,⟨Z1869,Z6034,Z1869,Z1869⟩,⟨(R u124 Z2668 124),Z7116,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z567,(R (R Z4250 u63 63) u127 127),Z567,Z567⟩,⟨Z1350,(R (R Z5246 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2178,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2178,Z2178⟩,⟨(R Z2888 u128 128),Z7388,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,Z7526,(R u65 Z118 65)⟩,⟨(R Z959 u20 20),(R Z4756 u14 14),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6754,Z2329,Z2329⟩⟩,⟨⟨Z300,Z3613,Z7688,Z300⟩,⟨Z1120,(R Z4941 u20 20),Z1120,Z1120⟩,⟨(R Z1787 u39 39),(R (R Z5716 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z496,Z3843,Z7828,Z496⟩,⟨Z1234,(R Z5117 u14 14),Z1234,Z1234⟩,⟨(R u103 Z2008 103),Z6094,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2744,(R (R Z7196 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z595,Z4329,Z595,Z595⟩,⟨Z1388,(R (R Z5306 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2217,Z6378,Z2217,Z2217⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7421 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3023 u60 60),(R (R Z7446 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z715,Z4528,Z715,Z715⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5345 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2249,Z6466,Z2249,Z2249⟩⟩,⟨⟨Z174,Z3430,Z7590,Z174⟩,⟨Z1018,Z4802,Z1018,Z1018⟩,⟨(R u93 Z1582 93),Z5536,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u40 40),(R (R Z6791 u16 16) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u103 Z345 103),Z3656,(R Z7733 u40 40),(R u103 Z345 103)⟩,⟨Z1154,(R (R Z4990 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1833,(R Z5803 u102 102),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z7008 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z522,(R (R Z4046 u63 63) u127 127),Z522,Z522⟩,⟨(R u29 Z1255 29),(R (R Z5159 u14 14) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2066 103),Z6186,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2823 103),Z7308,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3094 124),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u1 Z43 1)⟩,⟨Z776,Z4650,Z776,Z776⟩,⟨(R u124 Z1454 124),(R Z5378 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2282 124),Z6574,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z192,Z3500,Z7633,Z192⟩,⟨Z1034,Z4855,Z1034,Z1034⟩,⟨(R Z1654 u128 128),(R (R Z5597 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2492 49),Z6834,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z391,Z3756,Z7763,Z391⟩,⟨Z1186,(R (R Z5046 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨Z2628,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z554,(R (R Z4154 u14 14) u102 102),Z554,Z554⟩,⟨Z1327,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1327,Z1327⟩,⟨Z2156,(R Z6262 u40 40),Z2156,Z2156⟩,⟨(R Z2866 u40 40),(R Z7369 u128 128),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3284,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z90 1)⟩,⟨Z923,Z4736,Z923,Z923⟩,⟨(R u93 Z1485 93),Z5427,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6662,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3564,Z7657,Z276⟩,⟨(R u93 Z1083 93),(R Z4910 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1735,Z5657,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6864,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z459,Z3811,(R Z7800 u40 40),Z459⟩,⟨Z1215,(R Z5089 u14 14),Z1215,Z1215⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6050,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2673,(R Z7136 u128 128),Z2673,Z2673⟩⟩,⟨⟨Z574,(R Z4258 u20 20),Z574,Z574⟩,⟨Z1356,Z5258,Z1356,Z1356⟩,⟨Z2185,(R (R Z6330 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R Z7396 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3355,Z7534,(R u65 Z128 65)⟩,⟨Z968,(R Z4768 u20 20),Z968,Z968⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5472 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2356 109),Z6761,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z321,Z3617,Z7693,Z321⟩,⟨Z1128,(R Z4946 u20 20),Z1128,Z1128⟩,⟨(R u103 Z1797 103),Z5732,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z500,Z3853,Z500,Z500⟩,⟨Z1238,(R (R (R Z5126 u14 14) u63 63) u127 127),Z1238,Z1238⟩,⟨(R u103 Z2012 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2759 u62 62),(R Z7230 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z605,(R (R Z4366 u63 63) u127 127),Z605,Z605⟩,⟨Z1395,(R Z5316 u20 20),Z1395,Z1395⟩,⟨Z2224,(R Z6398 u128 128),Z2224,Z2224⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R (R Z7426 u16 16) u40 40) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R u124 Z2983 124) 126),(R (R Z7434 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z614 u80 80),Z4384,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1407,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1407,Z1407⟩,⟨Z2236,Z6414,Z2236,Z2236⟩⟩,⟨⟨Z146,Z3378,(R Z7551 u128 128),Z146⟩,⟨Z979,(R (R Z4783 u63 63) u127 127),Z979,Z979⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5493 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6779 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z331,Z3633,(R Z7704 u128 128),Z331⟩,⟨Z1135,Z4959,Z1135,Z1135⟩,⟨(R u103 Z1809 103),(R (R Z5742 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,⟨Z1243,(R (R Z5139 u14 14) u102 102),Z1243,Z1243⟩,⟨(R u103 Z2024 103),Z6130,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2773,(R Z7291 u128 128),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3035 124),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u65 Z31 65)⟩,⟨Z722,(R (R Z4552 u63 63) u127 127),Z722,Z722⟩,⟨(R u124 Z1443 124),(R Z5353 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2260,(R Z6502 u40 40),Z2260,Z2260⟩⟩,⟨⟨Z179,Z3462,(R Z7605 u40 40),Z179⟩,⟨Z1023,Z4814,Z1023,Z1023⟩,⟨Z1606,(R Z5552 u102 102),Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u40 40),Z6801,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z356,Z3679,(R Z7741 u40 40),Z356⟩,⟨Z1166,Z5006,Z1166,Z1166⟩,⟨Z1846,(R (R Z5846 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z7027,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,Z4094,Z539,Z539⟩,⟨(R u93 Z1293 93),(R (R (R Z5177 u14 14) u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6206,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z7333,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3102 124),(R (R Z7472 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4672 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1459 124),(R Z5397 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2288 124),(R Z6598 u128 128),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,Z7639,(R u65 Z221 65)⟩,⟨Z1039,(R (R Z4867 u63 63) u127 127),Z1039,Z1039⟩,⟨Z1659,(R (R Z5616 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2499 49),Z6843,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z402,Z3762,(R (R Z7775 u40 40) u128 128),Z402⟩,⟨Z1197,(R Z5061 u14 14),Z1197,Z1197⟩,⟨Z1862,(R Z5998 u40 40),Z1862,Z1862⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7080 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z559,(R Z4190 u20 20),Z559,Z559⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨Z2162,(R Z6290 u128 128),Z2162,Z2162⟩,⟨Z2873,(R Z7374 u40 40),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,Z7503,(R u1 Z101 1)⟩,⟨Z930,Z4745,Z930,Z930⟩,⟨(R u93 Z1491 93),Z5436,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z6706 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3575,Z7668,Z290⟩,⟨Z1107,(R (R (R Z4920 u14 14) u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z1760 u102 102),(R Z5675 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2522,Z6878,Z2522,Z2522⟩⟩,⟨⟨(R Z480 u14 14),Z3821,(R (R Z7816 u40 40) u128 128),(R Z480 u14 14)⟩,⟨(R Z1226 u20 20),(R Z5096 u14 14),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z1946 u40 40),Z6062,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2700 49),(R Z7171 u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z585,(R Z4275 u20 20),Z585,Z585⟩,⟨Z1368,(R (R Z5276 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2197,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z2987 124),(R (R Z7438 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z618,(R (R Z4466 u63 63) u127 127),Z618,Z618⟩,⟨Z1411,(R Z5333 u20 20),Z1411,Z1411⟩,⟨Z2240,Z6434,Z2240,Z2240⟩⟩,⟨⟨Z163,Z3392,Z7567,Z163⟩,⟨Z983,(R Z4789 u20 20),Z983,Z983⟩,⟨(R u29 Z1555 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3641,(R (R Z7711 u40 40) u128 128),(R u103 Z335 103)⟩,⟨Z1143,Z4968,Z1143,Z1143⟩,⟨Z1820,(R (R Z5773 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2574,Z6975,Z2574,Z2574⟩⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,⟨Z1247,(R (R (R Z5147 u14 14) u63 63) u127 127),Z1247,Z1247⟩,⟨(R u103 Z2028 103),Z6146,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,(R (R Z7297 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3081 124),(R (R Z7456 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R (R Z4587 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1447,(R Z5366 u20 20),Z1447,Z1447⟩,⟨Z2272,(R Z6538 u40 40),Z2272,Z2272⟩⟩,⟨⟨Z185,Z3488,Z7614,Z185⟩,⟨Z1027,Z4821,Z1027,Z1027⟩,⟨(R Z1629 u16 16),(R (R Z5571 u63 63) u127 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2483 u80 80),(R Z6821 u40 40),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3716,(R (R Z7747 u40 40) u128 128),(R (R Z379 u16 16) u40 40)⟩,⟨Z1177,Z5015,Z1177,Z1177⟩,⟨Z1850,(R (R Z5865 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z7056,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z544,(R (R Z4126 u14 14) u20 20),Z544,Z544⟩,⟨Z1310,(R Z5193 u20 20),Z1310,Z1310⟩,⟨(R u109 Z2121 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,(R Z7345 u40 40),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3202 126),(R (R Z7477 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z904 u20 20),(R (R Z4706 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1470 29),(R Z5404 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z6618 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3531,(R Z7644 u40 40),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),(R (R Z4893 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5639,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z7788,(R u1 Z408 1)⟩,⟨Z1201,(R (R Z5073 u14 14) u20 20),Z1201,Z1201⟩,⟨Z1866,Z6022,Z1866,Z1866⟩,⟨(R u124 Z2662 124),(R Z7094 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z563,Z4206,Z563,Z563⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨Z2175,(R (R Z6306 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2882,Z7379,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,Z7515,(R u65 Z115 65)⟩,⟨Z934,(R Z4753 u14 14),Z934,Z934⟩,⟨(R (R u93 Z1499 93) u125 125),Z5447,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z297 u102 102),Z3589,Z7679,(R Z297 u102 102)⟩,⟨Z1117,(R Z4937 u20 20),Z1117,Z1117⟩,⟨Z1765,(R (R Z5701 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z489,Z3830,Z7824,Z489⟩,⟨Z1231,(R (R Z5106 u14 14) u102 102),Z1231,Z1231⟩,⟨(R u103 Z2004 103),Z6078,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2719 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4312 u20 20) u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1380,(R (R Z5297 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,⟨(R Z2942 u125 125),(R (R Z7414 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2991 126),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4516,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,(R Z5340 u20 20),Z1416,Z1416⟩,⟨Z2244,Z6454,Z2244,Z2244⟩⟩,⟨⟨(R Z167 u20 20),Z3417,(R Z7577 u128 128),(R Z167 u20 20)⟩,⟨Z988,(R (R (R Z4798 u20 20) u63 63) u127 127),Z988,Z988⟩,⟨(R u29 Z1567 29),Z5527,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3647,Z7723,(R u103 Z342 103)⟩,⟨Z1147,Z4981,Z1147,Z1147⟩,⟨Z1827,(R Z5796 u102 102),Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z6994,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z517,Z4006,Z517,Z517⟩,⟨Z1252,(R Z5153 u14 14),Z1252,Z1252⟩,⟨(R u103 Z2063 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2817,(R (R Z7301 u16 16) u80 80),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3088 124),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R Z4603 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1451,(R Z5375 u20 20),Z1451,Z1451⟩,⟨(R u124 Z2278 124),Z6558,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z189,Z3495,Z7624,Z189⟩,⟨Z1031,(R (R Z4837 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1637,(R (R Z5583 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R Z2487 u80 80) u128 128),Z6830,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z385,Z3729,(R Z7753 u128 128),Z385⟩,⟨Z1181,(R Z5023 u102 102),Z1181,Z1181⟩,⟨Z1854,Z5962,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,(R Z4138 u14 14),Z548,Z548⟩,⟨Z1321,(R Z5198 u20 20),Z1321,Z1321⟩,⟨Z2150,Z6246,Z2150,Z2150⟩,⟨Z2855,Z7357,Z2855,Z2855⟩⟩⟩,⟨⟨⟨Z87,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7484 u16 16) u80 80),Z87⟩,⟨Z908,(R (R Z4720 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1477 29),Z5420,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z6638,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3545,Z7649,(R Z268 u14 14)⟩,⟨(R u93 Z1076 93),(R Z4906 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6857 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3797,(R Z7797 u40 40),(R u65 Z446 65)⟩,⟨Z1209,(R (R Z5084 u14 14) u20 20),Z1209,Z1209⟩,⟨Z1870,Z6038,Z1870,Z1870⟩,⟨(R u124 Z2669 124),(R Z7117 u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z568,(R (R Z4252 u63 63) u127 127),Z568,Z568⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨Z2182,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2182,Z2182⟩,⟨(R Z2890 u128 128),Z7389,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z7527,(R u65 Z125 65)⟩,⟨(R Z960 u20 20),(R Z4761 u14 14),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6755,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z302,Z3614,(R Z7689 u40 40),Z302⟩,⟨Z1121,(R Z4942 u20 20),Z1121,Z1121⟩,⟨(R Z1788 u39 39),(R Z5718 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z497,Z3847,(R Z7829 u128 128),Z497⟩,⟨Z1235,(R (R Z5118 u14 14) u102 102),Z1235,Z1235⟩,⟨(R u103 Z2009 103),(R Z6098 u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2750,(R (R Z7199 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z599,(R Z4336 u102 102),Z599,Z599⟩,⟨Z1389,(R (R Z5309 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2219,Z6386,Z2219,Z2219⟩,⟨(R Z2970 u60 60),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3028 124),(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4536,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5346 u20 20),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2251,Z6470,Z2251,Z2251⟩⟩,⟨⟨Z175,Z3433,Z7592,Z175⟩,⟨Z1019,Z4803,Z1019,Z1019⟩,⟨(R u93 Z1590 93),Z5538,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z346 103),Z3672,Z7734,(R u103 Z346 103)⟩,⟨Z1155,(R (R Z5001 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1834,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z7009 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z524,(R (R Z4048 u63 63) u127 127),Z524,Z524⟩,⟨(R u93 Z1281 93),(R (R Z5160 u14 14) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2075,Z6190,Z2075,Z2075⟩,⟨(R u103 Z2829 103),Z7315,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3098 124),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1455 124),(R (R (R Z5381 u20 20) u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2284 124),Z6578,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z193,Z3501,Z7634,Z193⟩,⟨Z1035,(R (R Z4858 u63 63) u127 127),Z1035,Z1035⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5599 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),Z6835,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z392,Z3758,(R Z7765 u128 128),Z392⟩,⟨Z1191,(R (R Z5050 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1858,Z5978,Z1858,Z1858⟩,⟨(R Z2649 u60 60),(R (R Z7075 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z555,(R Z4164 u14 14),Z555,Z555⟩,⟨Z1329,(R Z5213 u102 102),Z1329,Z1329⟩,⟨Z2157,Z6266,Z2157,Z2157⟩,⟨Z2867,(R Z7370 u40 40),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z91 1)⟩,⟨Z924,Z4737,Z924,Z924⟩,⟨(R u93 Z1486 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6666,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z281,Z3568,(R Z7659 u128 128),Z281⟩,⟨(R u93 Z1088 93),(R Z4911 u14 14),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1736,(R (R Z5662 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6866,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z463,Z3813,(R (R Z7802 u40 40) u128 128),Z463⟩,⟨Z1216,(R Z5090 u14 14),Z1216,Z1216⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6054,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2674 124),Z7153,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z575,(R Z4260 u20 20),Z575,Z575⟩,⟨Z1357,Z5261,Z1357,Z1357⟩,⟨Z2186,(R (R Z6334 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u49 Z2902 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R Z7538 u128 128),(R u65 Z129 65)⟩,⟨Z969,Z4769,Z969,Z969⟩,⟨(R u93 Z1531 93),(R Z5474 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6763 u128 128),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z323 u39 39),Z3618,(R Z7696 u128 128),(R Z323 u39 39)⟩,⟨Z1131,(R Z4947 u20 20),Z1131,Z1131⟩,⟨(R u103 Z1798 103),Z5733,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,⟨Z1239,(R Z5127 u14 14),Z1239,Z1239⟩,⟨(R u103 Z2013 103),Z6114,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2762 126),(R Z7240 u40 40),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z606,(R (R Z4368 u63 63) u127 127),Z606,Z606⟩,⟨Z1400,(R Z5317 u20 20),Z1400,Z1400⟩,⟨Z2229,(R Z6399 u128 128),Z2229,Z2229⟩,⟨(R u124 Z2975 124),(R (R Z7427 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R u124 Z2984 124) 126),(R (R Z7435 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z615,(R (R Z4418 u63 63) u127 127),Z615,Z615⟩,⟨Z1408,(R Z5328 u20 20),Z1408,Z1408⟩,⟨Z2237,(R Z6418 u40 40),Z2237,Z2237⟩⟩,⟨⟨Z148,Z3382,Z7557,Z148⟩,⟨Z980,(R Z4784 u20 20),Z980,Z980⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5495,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2383 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z332,Z3635,(R Z7705 u40 40),Z332⟩,⟨Z1137,(R (R Z4965 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u103 Z1810 103),(R (R Z5746 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),(R Z6951 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,⟨Z1244,(R Z5141 u14 14),Z1244,Z1244⟩,⟨(R u103 Z2025 103),Z6134,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u126 Z2775 126),(R (R Z7294 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3045,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z32 65)⟩,⟨Z724,Z4562,Z724,Z724⟩,⟨Z1444,(R Z5357 u20 20),Z1444,Z1444⟩,⟨(R Z2266 u60 60),Z6506,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z182,Z3463,(R Z7609 u40 40),Z182⟩,⟨Z1024,Z4815,Z1024,Z1024⟩,⟨Z1624,(R Z5553 u102 102),Z1624,Z1624⟩,⟨Z2466,Z6802,Z2466,Z2466⟩⟩,⟨⟨Z359,Z3708,(R Z7742 u40 40),Z359⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1847,(R (R Z5849 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,(R (R Z4118 u63 63) u127 127),Z541,Z541⟩,⟨Z1304,(R (R (R Z5182 u14 14) u63 63) u127 127),Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6210,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2842,Z7338,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u124 Z3103 124) u128 128),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1460,(R Z5398 u20 20),Z1460,Z1460⟩,⟨Z2290,(R Z6602 u40 40),Z2290,Z2290⟩⟩,⟨⟨(R u65 Z226 65),Z3527,Z7640,(R u65 Z226 65)⟩,⟨Z1040,(R Z4869 u102 102),Z1040,Z1040⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5620 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6845,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3763,Z7777,(R Z403 u80 80)⟩,⟨Z1198,(R Z5063 u14 14),Z1198,Z1198⟩,⟨Z1863,Z6002,Z1863,Z1863⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z560,Z4194,Z560,Z560⟩,⟨Z1342,Z5230,Z1342,Z1342⟩,⟨Z2164,(R (R Z6294 u16 16) u80 80),Z2164,Z2164⟩,⟨Z2876,(R Z7375 u40 40),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3324,Z7505,(R u1 Z102 1)⟩,⟨Z931,(R (R Z4750 u63 63) u127 127),Z931,Z931⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z6710 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z294,Z3581,Z7669,Z294⟩,⟨Z1108,Z4924,Z1108,Z1108⟩,⟨(R Z1761 u102 102),(R (R (R Z5679 u63 63) u102 102) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2523 49),(R Z6880 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z483,Z3823,(R (R Z7817 u40 40) u128 128),Z483⟩,⟨Z1228,(R Z5097 u14 14),Z1228,Z1228⟩,⟨(R Z1947 u40 40),Z6066,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4294 u20 20),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1369,(R Z5278 u102 102),Z1369,Z1369⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u113 Z2933 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z2988 124),(R (R Z7439 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4468 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,(R Z5334 u20 20),Z1412,Z1412⟩,⟨Z2241,Z6438,Z2241,Z2241⟩⟩,⟨⟨(R Z164 u20 20),Z3393,(R Z7570 u40 40),(R Z164 u20 20)⟩,⟨Z984,(R Z4792 u20 20),Z984,Z984⟩,⟨(R u29 Z1556 29),Z5515,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3642,Z7713,(R u103 Z336 103)⟩,⟨Z1144,Z4975,Z1144,Z1144⟩,⟨Z1821,(R (R Z5778 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2575,(R Z6981 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z511,(R Z3980 u14 14),Z511,Z511⟩,⟨Z1248,(R Z5150 u14 14),Z1248,Z1248⟩,⟨(R u103 Z2029 103),Z6154,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7298 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3082 124),(R (R Z7458 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),(R (R Z4588 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 Z1448 124),(R Z5367 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2274 124),Z6542,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z186,Z3489,Z7615,Z186⟩,⟨Z1028,Z4822,Z1028,Z1028⟩,⟨(R Z1630 u16 16),Z5573,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6822,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z380,Z3718,Z7749,Z380⟩,⟨Z1178,Z5017,Z1178,Z1178⟩,⟨Z1851,Z5915,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R Z7067 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z545,(R (R Z4128 u14 14) u20 20),Z545,Z545⟩,⟨Z1316,(R Z5194 u20 20),Z1316,Z1316⟩,⟨(R u109 Z2122 109),(R (R Z6235 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2849,Z7348,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3204 126),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨(R Z905 u20 20),(R (R Z4707 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1471 29),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R Z6622 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3533,Z7645,Z244⟩,⟨(R u29 Z1050 29),(R (R Z4897 u63 63) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6853,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R Z7790 u128 128),(R u65 Z434 65)⟩,⟨Z1203,(R (R Z5075 u14 14) u20 20),Z1203,Z1203⟩,⟨Z1867,(R Z6026 u128 128),Z1867,Z1867⟩,⟨(R u124 Z2663 124),Z7095,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z564,Z4226,Z564,Z564⟩,⟨Z1348,Z5240,Z1348,Z1348⟩,⟨Z2176,(R (R Z6310 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2885,Z7380,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3333,Z7522,(R u65 Z116 65)⟩,⟨Z936,(R Z4754 u14 14),Z936,Z936⟩,⟨(R u29 Z1501 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6750,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3591,(R Z7686 u128 128),(R Z298 u102 102)⟩,⟨Z1118,(R Z4938 u20 20),Z1118,Z1118⟩,⟨Z1774,(R (R Z5704 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z491,Z3841,(R Z7826 u128 128),Z491⟩,⟨Z1232,(R Z5111 u14 14),Z1232,Z1232⟩,⟨(R u103 Z2006 103),Z6086,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2731 u125 125),(R (R Z7193 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z593,Z4326,Z593,Z593⟩,⟨Z1381,Z5299,Z1381,Z1381⟩,⟨Z2211,Z6366,Z2211,Z2211⟩,⟨Z2946,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2999,(R (R Z7444 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4520 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,(R Z5341 u20 20),Z1419,Z1419⟩,⟨Z2246,Z6458,Z2246,Z2246⟩⟩,⟨⟨Z172,Z3422,Z7581,Z172⟩,⟨Z1016,Z4799,Z1016,Z1016⟩,⟨(R u93 Z1580 93),Z5528,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z343,Z3649,(R Z7726 u128 128),Z343⟩,⟨Z1148,Z4984,Z1148,Z1148⟩,⟨Z1828,(R Z5798 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6996,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z518,Z4022,Z518,Z518⟩,⟨Z1253,(R (R (R Z5156 u14 14) u63 63) u127 127),Z1253,Z1253⟩,⟨(R u103 Z2064 103),Z6178,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3092 124),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1452 124),(R Z5376 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2280 124),(R Z6566 u128 128),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z190,Z3496,(R Z7626 u128 128),Z190⟩,⟨Z1032,(R (R Z4848 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1643,Z5587,Z1643,Z1643⟩,⟨(R u49 Z2490 49),(R Z6831 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z386,Z3730,Z7760,Z386⟩,⟨Z1182,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1182,Z1182⟩,⟨Z1855,Z5966,Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,(R Z4150 u14 14),Z550,Z550⟩,⟨Z1322,(R Z5201 u20 20),Z1322,Z1322⟩,⟨Z2151,Z6254,Z2151,Z2151⟩,⟨Z2858,(R Z7361 u128 128),Z2858,Z2858⟩⟩⟩,⟨⟨⟨Z88,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R (R Z7485 u16 16) u80 80) u128 128),Z88⟩,⟨Z920,(R Z4733 u14 14),Z920,Z920⟩,⟨(R u29 Z1483 29),Z5424,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R Z6650 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z270,Z3546,(R Z7651 u128 128),Z270⟩,⟨(R u93 Z1077 93),(R Z4907 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,(R Z5654 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z6860 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R Z7798 u40 40),(R u65 Z447 65)⟩,⟨Z1210,(R (R (R (R Z5087 u14 14) u20 20) u63 63) u127 127),Z1210,Z1210⟩,⟨Z1871,(R (R Z6042 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u124 Z2671 124),(R Z7120 u40 40),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z569,(R Z4254 u20 20),Z569,Z569⟩,⟨Z1354,Z5248,Z1354,Z1354⟩,⟨Z2183,(R (R Z6322 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z2891 u128 128),(R Z7391 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,(R Z7530 u128 128),(R u65 Z126 65)⟩,⟨Z962,(R Z4763 u14 14),Z962,Z962⟩,⟨(R u93 Z1528 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R Z6756 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z305,Z3615,Z7690,Z305⟩,⟨Z1122,(R (R Z4943 u20 20) u102 102),Z1122,Z1122⟩,⟨Z1789,(R Z5720 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z498,Z3849,(R Z7831 u128 128),Z498⟩,⟨Z1236,(R Z5122 u14 14),Z1236,Z1236⟩,⟨(R u103 Z2010 103),Z6102,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2756 u62 62),(R (R Z7200 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z600,Z4354,Z600,Z600⟩,⟨Z1391,(R Z5313 u20 20),Z1391,Z1391⟩,⟨Z2220,Z6390,Z2220,Z2220⟩,⟨(R Z2971 u62 62),(R (R Z7424 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3029 124),(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4538,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5348 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2253,Z6478,Z2253,Z2253⟩⟩,⟨⟨Z176,Z3434,Z7593,Z176⟩,⟨Z1020,Z4806,Z1020,Z1020⟩,⟨(R u93 Z1591 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2458 u16 16),Z6796,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z347,Z3674,Z7736,Z347⟩,⟨Z1158,Z5002,Z1158,Z1158⟩,⟨Z1838,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z7015 u40 40) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z525,(R Z4050 u14 14),Z525,Z525⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5164 u14 14) u63 63) u102 102) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2076,Z6194,Z2076,Z2076⟩,⟨(R u103 Z2832 103),(R Z7319 u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u124 Z3099 124) u128 128),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1456,(R (R Z5383 u20 20) u102 102),Z1456,Z1456⟩,⟨(R u124 Z2285 124),Z6586,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z194,Z3503,(R Z7635 u40 40),Z194⟩,⟨Z1036,Z4861,Z1036,Z1036⟩,⟨(R (R Z1656 u80 80) u128 128),Z5602,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2496 49),(R Z6838 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z395,Z3759,(R Z7767 u128 128),Z395⟩,⟨Z1193,(R (R Z5053 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1859,Z5986,Z1859,Z1859⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7076 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z556,(R (R (R Z4186 u14 14) u63 63) u127 127),Z556,Z556⟩,⟨Z1330,Z5215,Z1330,Z1330⟩,⟨Z2158,Z6270,Z2158,Z2158⟩,⟨Z2869,(R Z7371 u40 40),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,Z7494,(R u1 Z92 1)⟩,⟨Z926,Z4740,Z926,Z926⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6690,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z284,Z3570,(R Z7660 u40 40),Z284⟩,⟨Z1091,(R (R Z4912 u14 14) u102 102),Z1091,Z1091⟩,⟨Z1737,Z5666,Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z6868 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z469,Z3816,(R (R Z7807 u40 40) u128 128),Z469⟩,⟨Z1217,(R Z5091 u14 14),Z1217,Z1217⟩,⟨(R u109 Z1917 109),Z6057,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2677,Z7156,Z2677,Z2677⟩⟩,⟨⟨Z579,(R Z4265 u20 20),Z579,Z579⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨Z2187,(R (R Z6341 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2916,(R (R Z7401 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z7546,(R u65 Z130 65)⟩,⟨Z970,Z4770,Z970,Z970⟩,⟨(R u93 Z1532 93),(R Z5475 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z328,Z3619,(R Z7697 u40 40),Z328⟩,⟨Z1132,(R Z4948 u20 20),Z1132,Z1132⟩,⟨Z1799,(R (R Z5737 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3855,Z502,Z502⟩,⟨Z1240,(R (R Z5129 u14 14) u102 102),Z1240,Z1240⟩,⟨(R u103 Z2016 103),Z6118,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2764,(R (R Z7271 u40 40) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z607,Z4381,Z607,Z607⟩,⟨Z1402,(R (R Z5318 u20 20) u102 102),Z1402,Z1402⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u124 Z2976 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36218 ok36218)
