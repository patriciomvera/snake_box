import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 135253218738246) (lf 57349)) (node (lf 972878684850667656) (lf 109955995164712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107757) (lf 1144009971319816232) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 16845930564) (lf 1827019) (lf 1827019))) (node (node (lf 7305658333200028598407) (lf 3359023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841275035655) (lf 963886874261880867) (lf 25841275035655) (lf 25841275035655)) (node (lf 1646665) (lf 100067235512366) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204107) (lf 3375457) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745419407) (lf 7822320286348798918672) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097415308) (lf 131954818023496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13282128667113555558440) (lf 1044909887320621064) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136348821) (lf 900803493190197272) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 954848888546983964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 101165002326036) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1335435) (lf 3293453) (lf 8707610890496253411364) (lf 1335435)) (node (lf 103914386137229) (lf 918828892922937388) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564831) (lf 1008918473160097832) (lf 1564831) (lf 1564831)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3440955) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 123156242071648) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 131953073193006) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1130534363923857512) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 9372026932528314974224) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 783715955829489692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 7896125283639350624284) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1130537656284774412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416615636) (lf 107762206408726) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 8560118003799113007142) (lf 9463472261)) (node (lf 855771350710796430) (lf 963869282075697204) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 131949717749800) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1130537658029604902) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 139646433460291) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 131953475846196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 8707502788712033533960) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 1080947480969150488) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 139654083887216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080994218402152620) (lf 8707745985290935238668) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 86869740421150) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438565960) (lf 10403086356) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280365782) (lf 108862657576996) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 8707836088069808390212) (lf 1543626759)) (node (lf 55528357437477) (lf 13422362691) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 116559775957036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 1044942876092203076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 1008885487810969616) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 139650191573046) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980732527781374738436) (lf 918841536031588368) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 8855392002071987912728) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 882790748243132424) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017710) (lf 107761669537806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330573028832560988180) (lf 963857187447791646) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056381) (lf 8855401012569777553438) (lf 2056381) (lf 2056381)) (node (lf 977398781112287384) (lf 882790749182656534) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 115457101795695841518534718) (lf 118759604551736) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 16375513168) (lf 155659)) (node (lf 253979) (lf 116561319460904) (lf 253979) (lf 253979)) (node (lf 1548445) (lf 900819985864507432) (lf 1548445) (lf 1548445)) (node (lf 2056403) (lf 2056272) (lf 2056403) (lf 2056403))) (node (node (lf 40133852274697) (lf 3506479) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 116556554731587) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 109962840309806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 138004547862608) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3539297) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 109960827043856) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 139651399532616) (lf 14966907023) (lf 14966907023)) (node (lf 132506789388489) (lf 8707908112678497615880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230218758660702340) (lf 963853888912908312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 6420241642551826022428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511405016791359471638) (lf 16845471756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896691) (lf 127553281785876) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 963864884028997667) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 1144026463994478632) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1071946881670430756) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 16107724912) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 7822320306140008218676) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 1130537662727225452) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 3457393) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 6346382606463792283672) (lf 3691405331) (lf 3691405331)) (node (lf 62127843385361) (lf 1144030862041382996) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930637) (lf 134149814779916) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985504407) (lf 900827138327379996) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 116558702215196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 16845488142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 135249997512726) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 1044926379995037734) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 1144013269854871604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 1130522266074546232) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 7895891089861657165840) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 109963377180726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1892455) (lf 9002677715489687502856) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 8264916047727113371672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 698136016694919176) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080994217999302828) (lf 1062926485121794060) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13745439023113) (lf 1144000075715338268) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 95668115193886) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 137998642053140) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050110474928310) (lf 129753378816036) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 1044953867785797712) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 954875282128011340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 9371909854331165917228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101313244) (lf 1130534361507938372) (lf 15101313244) (lf 15101313244))) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 6420241635954756255760) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 9371864833728054919240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 10939924496) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 1008889887736987672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 137997836746760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 127552879132686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462613) (lf 1080971123556745246) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 1008893186271871006) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1098963531296833558) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 135252279214136) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 135254426697816) (lf 1204357)) (node (lf 1269907) (lf 1335336) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 918844280247222312) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 15838961772) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531652258) (lf 14362001475) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 116559910174766) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 1044953871208480856) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 3342691) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433745) (lf 9371864802941729341456) (lf 1433745) (lf 1433745)) (node (lf 130855441318030) (lf 117661435084876) (lf 130855441318030) (lf 130855441318030)) (node (lf 128108541542600) (lf 639588118269378572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 17044108140563) (lf 1143997876692082712) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015777091751) (lf 8264925057125391384604) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1130511268005314572) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 6789140490831622602772) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483101701) (lf 3358995) (lf 8707745998485074772004) (lf 2483101701)) (node (lf 34636696838159) (lf 94568939749420) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 116556554731560) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 1130511269750145062) (lf 14832803997) (lf 14832803997))) (node (node (lf 900803498022609028) (lf 3260741) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7181033515) (lf 1144046257687216240) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 112162266251316) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 76974940848136) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851340) (lf 3228021) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16308936883) (lf 9371648634557661675544) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226405969936) (lf 14362312790) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68726792233005) (lf 7969732107153134878732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 882790748645785614) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975260727) (lf 8560027923010472411158) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 882806687403638840) (lf 13221666949)) (node (lf 417827) (lf 1080963973643788342) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 95669054717996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 1071957876786708536) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 6420169578360718196752) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 95667712540696) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 698140414741495816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143666995246) (lf 8707908114877520871436) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346057) (lf 810734798842003486) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 7896107270340352737310) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 1130533258775068692) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007723) (lf 101166210285606) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 125905692565637) (lf 1080976068271767619) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 131952938975276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827427) (lf 1107993270875504708) (lf 827427) (lf 827427))) (node (node (lf 112711552966797) (lf 3178841) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328850567594852390) (lf 8264925050528321617936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 954873080487510088) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870068535266164902) (lf 8560117987306438590472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 1143993478645571600) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796967) (lf 9372026936926361485336) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1130531058946473992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 6125057700878335901710) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119309428007063) (lf 1144003926154002462) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 1007699) (lf 11006861348) (lf 1007699) (lf 1007699)) (node (lf 8389533793) (lf 127556503011396) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 135255903092846) (lf 1204359)) (node (lf 10478164980977407000588) (lf 139648916504616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 1080973869248479272) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 16509747227) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3211577) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 1080987068958376032) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 8855446057362144362542) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1098997066737025112) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 3260777) (lf 10671497359) (lf 10671497359)) (node (lf 1974445) (lf 123154966773776) (lf 1974445) (lf 1974445)) (node (lf 53331750395977) (lf 1080976069077368908) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976939) (lf 6051207673089068548108) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 89620666974236) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 810733703155580956) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1044920335097200652) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 9002983966861419020308) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 95668451377198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 15033172008) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3211591) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 17046986878) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 8265105214304626065460) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 630578719991365640) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579221) (lf 9371657641756916432920) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 15033401440) (lf 14430150867) (lf 14430150867)) (node (lf 130307900154029) (lf 8707610877302113878028) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 963877533110681628) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638497305) (lf 1144000075715805212) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 1130531059349127182) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 8707908120375079010326) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 891820483728162884) (lf 1006706695)) (node (lf 1466531) (lf 918844280247222339) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 109962706092076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3244369) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611185293) (lf 86871082516496) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921869) (lf 1008906380411404342) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798631) (lf 127552476479496) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 107212047712272) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 109961363914776) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 747682759421771784) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194287) (lf 6051207674188580175886) (lf 16175194287) (lf 16175194287))) (node (node (lf 48932092846101) (lf 900806791725080606) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 119311307448473) (lf 1107970730417373204) (lf 119311307448473) (lf 119311307448473)) (node (lf 8389566573) (lf 129753513033766) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682161262724) (lf 112161125793868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503909063) (lf 139649520484396) (lf 15503909063) (lf 15503909063)) (node (lf 876611) (lf 1044943975603830854) (lf 876611) (lf 876611))) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 98965710602256) (lf 11745452199) (lf 11745452199)) (node (lf 990904631520952460) (lf 117661166649416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129453998121) (lf 8560172030501967134728) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108257235077) (lf 711652308504789016) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 711654505716105244) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587159) (lf 1130537656016338952) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507192107241) (lf 8707908115977032499214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007049) (lf 107213926793256) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 11543085096) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 16845684774) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 13288210502) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 14496235600) (lf 155653)) (node (lf 972878684850651272) (lf 109964249595944) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107741) (lf 900818886352863272) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 13288824902) (lf 2056415) (lf 2056415))) (node (node (lf 1122313) (lf 3408175) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 1080980471888609364) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 7527172397661583638574) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 138003205521488) (lf 1990885) (lf 1990885))) (node (node (lf 25839664226315) (lf 3408225) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040452263) (lf 7896107262643771342864) (lf 16040452263) (lf 16040452263)) (node (lf 16040681671) (lf 1080973870054113352) (lf 16040681671) (lf 16040681671)) (node (lf 13282160193960348811304) (lf 1062924286098538504) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 6641530511650192507012) (lf 918823944382414872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 1008892084880736284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1130484879725854732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 107762072190996) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597579) (lf 3162383) (lf 7231952429390097743908) (lf 1597579)) (node (lf 121506572181645) (lf 918841537910636588) (lf 121506572181645) (lf 121506572181645)) (node (lf 2089151) (lf 1080976068271767592) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 828752501791981604) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3473723) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 1144037461594194016) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 11677958190) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181))) (node (node (lf 6420178585566483398790) (lf 3309933) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 9664692240) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 131955623329876) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930667) (lf 9395896332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84023517546404981246148614) (lf 810733699330375708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 112160655638556) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1107970729880502284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 108861718052886) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 999886538786652302) (lf 12080930868) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 1144046255204073512) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 1130538757541249062) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 5756068777307456864272) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 12080611380) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 81372987424776) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 10200875032) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 17046683772) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 8707754992490189996044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 8264916051025648255006) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 9933119508) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1144050111280365750) (lf 11006509092) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 8707908145663846449220) (lf 2617368583)) (node (lf 29140078338053) (lf 13423370312) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 8265105209906579554348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095064) (lf 1130531062973005892) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112709673787525) (lf 3473749) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 1080943082922639376) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237074) (lf 963849490866397200) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 116558433779736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 1130511267736879112) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 108861181181966) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988168) (lf 1008895937332641822) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 1008925627905540248) (lf 137998776270870) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443678910) (lf 127555697705016) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 16509747280) (lf 77978150488493595035746308)) (node (lf 221203) (lf 117653516083240) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 1008906378532012072) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 14496784472) (lf 1728667) (lf 1728667))) (node (node (lf 40134926016521) (lf 3424565) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 1144030862041055299) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 8855355985369596788782) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 138004682096720) (lf 1990887) (lf 1990887))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384938639) (lf 7822338300747308433424) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1144024264971616328) (lf 16040648847) (lf 16040648847)) (node (lf 1080992019110461640) (lf 8781713103371979554824) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230220957683957892) (lf 1080971123154092056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 1130494775330652172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 129752305074196) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7305793448880598712356) (lf 1089541)) (node (lf 990895282651873420) (lf 1080958479508570156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 1008922871206674472) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 1098968476816801819) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3178821) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999369) (lf 131952335093872) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 7896107282434980642868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1099009161364930670) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717969971) (lf 8264843990133075312664) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930605) (lf 135249326424076) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171548823) (lf 918823944650850332) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 117658213859356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 738675560569667598) (lf 1777753) (lf 1777753)) (node (lf 134705476960436) (lf 6125057705276382412822) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 1062940778772955174) (lf 11074117765)) (node (lf 303139) (lf 900819985864613942) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 7895990184446622285868) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321375) (lf 1044936279022436408) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143965709) (lf 3375437) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856059404) (lf 83572547584016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296258696) (lf 8265060179407863906358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449944167) (lf 90169080578056) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 94568200896536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 1098955282677628940) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301653) (lf 89620801191966) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 8264952079822667284510) (lf 499755) (lf 499755)) (node (lf 119311441764553) (lf 972862741596012564) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024123) (lf 130852890460196) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 1062977062656868432) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 123156845821996) (lf 1630279) (lf 1630279)) (node (lf 15101313240) (lf 1098986071620747332) (lf 15101313240) (lf 15101313240))) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 61027123585063) (lf 7822194185559232315408) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 7896161336625625464904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 6789149491433807593480) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235091) (lf 9664225296) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 9371954879332323426328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 972862740790706184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 129751902421006) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280507029) (lf 10603749406) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 1107970730551590934) (lf 778315) (lf 778315)) (node (lf 8523849841) (lf 108864805060676) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 129757942218856) (lf 1335429)) (node (lf 1269899) (lf 1597480) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 954873077803057192) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 16846258284) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 1144031961552699427) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 8855401021365870575662) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 1130531064315183192) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 3178857) (lf 9731956875) (lf 9731956875)) (node (lf 1974447) (lf 116557896908816) (lf 1974447) (lf 1974447)) (node (lf 130856783528078) (lf 123158993305676) (lf 130856783528078) (lf 130856783528078)) (node (lf 131957033582792) (lf 81373255860236) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 30238247673875) (lf 734173611149213724) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505339063) (lf 95667980976156) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 1130512367516958732) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3490067) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 94566322036780) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548473) (lf 1008923970718318632) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 137999850012710) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 1335420) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 8265096207105371308084) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250851336) (lf 3277173) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12282388627) (lf 711652306692849688) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078722576) (lf 139652339056726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 110016824881924623630630988) (lf 8707601870102859120652) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118208171532435) (lf 954870333855924252) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 131951865233436) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 1130511268139532302) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 9002749780780306956310) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 1044936275599687736) (lf 13221798021)) (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 98967589650476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1130534360702631992) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 7822122127965194256400) (lf 11611234445) (lf 11611234445)) (node (lf 1663115) (lf 117659958689846) (lf 1663115) (lf 1663115)) (node (lf 7449927751) (lf 108860778528776) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3244417) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 9371729699350954491928) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 10402988040) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194347) (lf 9003074034455920082956) (lf 16175194347) (lf 16175194347))) (node (node (lf 48932092846103) (lf 819744752982736926) (lf 48932092846103) (lf 48932092846103)) (node (lf 1007679) (lf 8855337962174994251806) (lf 1007679) (lf 1007679)) (node (lf 119311441666201) (lf 1071941933398343700) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089211) (lf 11140726822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 9003074085033454960744) (lf 13355786375)) (node (lf 810742502000967812) (lf 1080976073842098252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430052551) (lf 1080958476891324460) (lf 14430052551) (lf 14430052551)) (node (lf 942183) (lf 138001997496390) (lf 942183) (lf 942183))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328842320922066958) (lf 95667175669776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121509793800333) (lf 9371900862525073948744) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 8707691939896383438856) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 734172511369134104) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638441930791) (lf 10201563160) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834291348) (lf 1130533257969762312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194641) (lf 6789140487533087719438) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715094446217) (lf 1144001175226966046) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 918828887084204072) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 16845668388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 211114689265760) (lf 129755526299716) (lf 211114689265760) (lf 211114689265760))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 135256305746036) (lf 1335431)) (node (lf 10478164998020038606868) (lf 783720904101576748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 13422362664) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 16510050422) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499207) (lf 3277113) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1130537661385048152) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 3309929) (lf 10671480971) (lf 10671480971)) (node (lf 16174653585) (lf 9371954874934276915216) (lf 16174653585) (lf 16174653585)) (node (lf 62127843418185) (lf 13691224140) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 107212853018652) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8264961085922410414108) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1130531059214909452) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798452) (lf 8707908119275567382548) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 9003074047650059616292) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 1144009973803499566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 123153624596520) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 1130533259983028262) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3227975) (lf 11476770955) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 17046683715) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 117659824472116) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 8559919828922833928200) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956873) (lf 3277175) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412517) (lf 810731499300388888) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 139653010145376) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 882782498147827724) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6715326495144419672198) (lf 1008892084880695324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511025036863824265240) (lf 774706000279437342) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332377) (lf 1130533258372415502) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310323415) (lf 91270471270436) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 972885277557784644) (lf 1543577607)) (node (lf 1351717) (lf 954873077803057219) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7896125292435443646508) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018385) (lf 138001863278660) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293049483) (lf 3293521) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218149) (lf 900799095143464976) (lf 15906218149) (lf 15906218149)) (node (lf 42336231399437) (lf 9371954895824997842998) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 878296495001272336) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 8265060162915189489688) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237829) (lf 1130494775062216712) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718443) (lf 90169483231246) (lf 17114718443) (lf 17114718443))) (node (node (lf 48932092846089) (lf 918821190502998046) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 7896161313535881281566) (lf 1548467) (lf 1548467)) (node (lf 123709622395033) (lf 10403102742) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852565098911132447113276) (lf 135251071254566) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208417415) (lf 3440941) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 112158508154947) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 1144008871808827436) (lf 14430036103) (lf 14430036103)) (node (lf 942147) (lf 1130531063107223622) (lf 942147) (lf 942147))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452175) (lf 8264961079325340647440) (lf 11745452175) (lf 11745452175)) (node (lf 1062962225558880396) (lf 123158724870216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13282160193960349040712) (lf 8707745983091911983112) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136316053) (lf 774708756306296856) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 8264852999531353325596) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 1107970729612066824) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 82473304375316) (lf 16175194349) (lf 16175194349))) (node (node (lf 828746454143238280) (lf 95668450738216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 94566321848360) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 12349300792) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 118760544075846) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 15570108496) (lf 286725)) (node (lf 1269787) (lf 112155286634531) (lf 1269787) (lf 1269787)) (node (lf 1548469) (lf 954862082686615592) (lf 1548469) (lf 1548469)) (node (lf 1826971) (lf 16845946950) (lf 1826971) (lf 1826971))) (node (node (lf 13745036271623) (lf 3440943) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628540203047) (lf 14228414548) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 7896107279136445759534) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 127553751547984) (lf 1876163) (lf 1876163))) (node (node (lf 25839664226311) (lf 3440993) (lf 25839664226311) (lf 25839664226311)) (node (lf 16040583343) (lf 8265042144118633463824) (lf 16040583343) (lf 16040583343)) (node (lf 13624729743) (lf 9372026963314640552008) (lf 13624729743) (lf 13624729743)) (node (lf 13282160193960214593576) (lf 8560262102494514708488) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7822122132367603810436) (lf 918817891968114712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 1080949679992406044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 1130485979237498892) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 9932767252) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335443) (lf 3211535) (lf 7969822192339821985828) (lf 1335443)) (node (lf 846763051944411276) (lf 954857689941966892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 13690830888) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 882795697320525860) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 16107462768) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 139649654702126) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 1108013062084804712) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3162479) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 139647641436176) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 14228095060) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792478797) (lf 127552744914956) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84023517546408279848181766) (lf 819744752848519196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 918820094212669468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 698139315632504846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706416484532) (lf 127553416003606) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 11074084997) (lf 3473689) (lf 882796791798988838) (lf 11074084997)) (node (lf 999903581552459926) (lf 12080144436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 1015848) (lf 1728707) (lf 1728707)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740152582155) (lf 3408201) (lf 24740152582155) (lf 24740152582155)) (node (lf 11068316684945203691532) (lf 6346364587667236257808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258756) (lf 139650057355316) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15369543845) (lf 666607517010395144) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 83571205537816) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 698134917183275016) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080994218401956012) (lf 972854491232206860) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 94568603549726) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 1130504671472320532) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1144050111280234678) (lf 118758262374436) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 9003074065242245660740) (lf 4764852231)) (node (lf 55528894341157) (lf 109959484866627) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 117659287601196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 1130533261996294212) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 9664004112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 1080943082922860560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 117657945423896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 891797947497889800) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 9530114062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560971784) (lf 1008893184392585246) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 8855446048566051340318) (lf 1564843) (lf 1564843)) (node (lf 1008925627771322520) (lf 972862741730230294) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1148555360443547838) (lf 129754720993336) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 127557845188696) (lf 1106053)) (node (lf 1286299) (lf 123156241842216) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 1080963973643681832) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 15570526312) (lf 2056395) (lf 2056395))) (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 1080981565829988419) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 112161863598126) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 138005084799056) (lf 1892547) (lf 1892547))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433773) (lf 8855355968876922372112) (lf 1433773) (lf 1433773)) (node (lf 130856783528134) (lf 116561923440716) (lf 130856783528134) (lf 130856783528134)) (node (lf 131957033582820) (lf 9003074032256896827400) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7822230220957885309060) (lf 10201096216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957911) (lf 94568469331996) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 1130504670935449612) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 134150351650836) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 3457297) (lf 7969876235535350530084) (lf 872488965)) (node (lf 8117414155484147122316) (lf 1080971124496269356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 1080980466318344232) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 828753601303609382) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803497552822404) (lf 3195205) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920724715757726105608) (lf 131949717749827) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135164195684672269221896) (lf 109963242962996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1108016360619688046) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3178869) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 85772107743256) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 9371954913417183887446) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722466349) (lf 6789140486433576091660) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879239) (lf 918820090991370268) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 963856090486456348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1130494775464869902) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 6789140491931134230550) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 8707908129171172032550) (lf 13221601413)) (node (lf 319523) (lf 918834384642531382) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827031) (lf 1130531062167699512) (lf 1827031) (lf 1827031))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 9371630615761105649680) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296242312) (lf 112162400469046) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986815079) (lf 91268592222216) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 9371720692151699734552) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 698139315229851656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 1107962482066587660) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945346069) (lf 774708756708950046) (lf 48929945346069) (lf 48929945346069)) (node (lf 1007677) (lf 98966650126366) (lf 1007677) (lf 1007677)) (node (lf 119311441764505) (lf 1130522263658627092) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040507) (lf 134151425392676) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 1099008059235991632) (lf 9597689991)) (node (lf 99517413499013) (lf 963882476215304259) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 1008900882853265452) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101296856) (lf 1130537660042870852) (lf 15101296856) (lf 15101296856))) (node (node (lf 112710479093893) (lf 3473751) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 8265096218100487585864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 13087408144) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 131951596797976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 1130522262853320712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211025) (lf 134149948997646) (lf 7584211025) (lf 7584211025))) (node (node (lf 101715094462601) (lf 89620801880094) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 131951999451166) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 11006148635) (lf 1007711) (lf 1007711)) (node (lf 8523849825) (lf 13153992772) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 135255500439656) (lf 1597573)) (node (lf 1286173) (lf 10939760680) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 963880277192015912) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 16846274670) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209030) (lf 3473719) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 1144031961552699459) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1071975468972752984) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3211625) (lf 9731956871) (lf 9731956871)) (node (lf 16174669969) (lf 9371900831738748370960) (lf 16174669969) (lf 16174669969)) (node (lf 130856783495310) (lf 9371954907919625748556) (lf 130856783495310) (lf 130856783495310)) (node (lf 131957033566408) (lf 9002677717688710758412) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 47830433718291) (lf 711654507528044572) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 137998105182220) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415253) (lf 9076536755975767752724) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 8560181053094384680996) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 107213927448620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12752224440) (lf 14362001448) (lf 12752224440) (lf 12752224440)) (node (lf 1008927826794610844) (lf 1130522264866586662) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 1015875) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 116560312827956) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 6124949611188743929864) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250834952) (lf 3309941) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8929043885775664726162) (lf 8264852997332330070040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461164236816) (lf 1144031961553010774) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 110016382146554406048989228) (lf 7231871351402665394188) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488007) (lf 963856087935901724) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 10469998620) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 972862741193359374) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798700558169410289718) (lf 9076536757075279380502) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 8707908139066776682552) (lf 7231862348606289805445)) (node (lf 1368227) (lf 100063880175670) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1130537659237564472) (lf 1826975) (lf 1826975))) (node (node (lf 86321394720907) (lf 3178833) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906218155) (lf 85771570872336) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 9127460872) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465171) (lf 702640711203520528) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 8264952076524132401176) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 16845438984) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194343) (lf 81373390077966) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759285257) (lf 819741998096760862) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 109961766567966) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 1098963531162615828) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 118758396592166) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3506473) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049378) (lf 13690830915) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503794375) (lf 9372026947921477763116) (lf 15503794375) (lf 15503794375)) (node (lf 843843) (lf 972886381565771846) (lf 843843) (lf 843843))) (node (node (lf 7526974222789667537028) (lf 3342681) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 9371729694952907980816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 8265105225299742343240) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 882780299124572168) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108525703317) (lf 702645109250031640) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 139648178307096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 8560027918612425900046) (lf 7584161873) (lf 7584161873))) (node (node (lf 119307280490633) (lf 94560953106467) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150015983770) (lf 1008900880973791272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 11140382747) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 134153572876356) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 6789149506826970382372) (lf 1597575)) (node (lf 10478164998020038606860) (lf 810742501865848876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 109959484866600) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 16509788278) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370119) (lf 3359035) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 15033172035) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1008901982364893230) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 1130538760896692312) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3342697) (lf 11745222795) (lf 11745222795)) (node (lf 1974417) (lf 131951059927056) (lf 1974417) (lf 1974417)) (node (lf 44535388905489) (lf 139651667968076) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726059) (lf 91268860657676) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 774708756574732316) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418983) (lf 100066027552796) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1130533258238197772) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 90170020102166) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3211543) (lf 9076897052742051069988) (lf 4630683653)) (node (lf 105014031999119) (lf 900818886352986164) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 1144037459110920232) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 1071947981182058534) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476787339) (lf 3260743) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 17047249022) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 8855446060660679245876) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 8707493781512778776584) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 900803493189976088) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 1144037459111149664) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 7969876222341210996748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7895918115861830975622) (lf 1080949679992627228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405154423310975000) (lf 1008893184392364062) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48933972287513) (lf 1098963530759962638) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310323383) (lf 101166076067876) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 1044942872669454404) (lf 2617319431)) (node (lf 29140078370853) (lf 963880277192015939) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321745) (lf 972885282054144068) (lf 6510321745) (lf 6510321745))) (node (node (lf 112710479093899) (lf 3375445) (lf 112710479093899) (lf 112710479093899)) (node (lf 12684992653) (lf 918813493921382416) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162629) (lf 131953610063926) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 819734301515366416) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 112160387203096) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 828747552714588168) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114718439) (lf 91268994875406) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330428896601853558792) (lf 954849988058832926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 8265096195010743402526) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 10067337238) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089087) (lf 107764488110136) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 112163273277516) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 98967723868206) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 1130533262130511942) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980976582788) (lf 3473755) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16040452267) (lf 100065222246416) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097464460) (lf 1008916276016054344) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13282160193960349040680) (lf 891787498379329544) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516339626117) (lf 810731500307120152) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 86871887822876) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1130538755527983112) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 6051207677487115059220) (lf 16175194345) (lf 16175194345))) (node (node (lf 972861642219094152) (lf 100066497314856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107765) (lf 1008901980485435432) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 16845832248) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 127556637229126) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 15838576720) (lf 548871)) (node (lf 237595) (lf 112163272884264) (lf 237595) (lf 237595)) (node (lf 1548461) (lf 12080021544) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1269840) (lf 1728715) (lf 1728715))) (node (node (lf 22541666230281) (lf 3457327) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 14227767363) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 8855337970971087274030) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 138004279394384) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452239) (lf 8855337954478412857360) (lf 16040452239) (lf 16040452239)) (node (lf 16040681615) (lf 13422788680) (lf 16040681615) (lf 16040681615)) (node (lf 132506789404873) (lf 8707836055084459556872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7822230220957885309074) (lf 954846689523949592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407757334) (lf 10469310492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 10403020812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679219) (lf 118757188632596) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597587) (lf 3244303) (lf 8560118002699601379364) (lf 1597587)) (node (lf 990878240020267148) (lf 954857684640227372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 112158508154920) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1044925283906158628) (lf 8389369885) (lf 8389369885))) (node (node (lf 684626317392527492) (lf 3350935) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 16107044931) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 100067638165556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1130538761970434152) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717953587) (lf 1143993478646038544) (lf 7717953587) (lf 7717953587)) (node (lf 53331750363153) (lf 139652204838996) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118207768879251) (lf 900805692213452828) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 10403037198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 129752439291926) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 8707745999584586399782) (lf 13221568645)) (node (lf 999903581552459918) (lf 98964368547892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 17046683688) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 138001057972280) (lf 1843423) (lf 1843423))) (node (node (lf 24740152582149) (lf 3424585) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068532865973856059428) (lf 7822104113566684741648) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 972888033719779464) (lf 1144013269855338548) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9003074085041038983332) (lf 8707529810309797806088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7822194189957278826520) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 1067481769849749676) (lf 1044912086343876620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 85770229014556) (lf 1253401) (lf 1253401)) (node (lf 101717040857240) (lf 8264925058224903012382) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792317210304249880) (lf 882790749048438804) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1112522164304265398) (lf 127554355527716) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 1044943972181082182) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 1144024264971190339) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 963864886579478572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095064) (lf 1071964473856475204) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 79173159026704) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 112163608428616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 8707601867903835865096) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840616371656237060) (lf 1080971122617221136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 123155503644696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1130512367248523272) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211053) (lf 118756785979406) (lf 7584211053) (lf 7584211053))) (node (node (lf 84122774184073) (lf 1080950779504255006) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 123155906297886) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1044920335768289302) (lf 778333) (lf 778333)) (node (lf 1148555359906676926) (lf 134152767569976) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 134154915053656) (lf 1138821)) (node (lf 1302683) (lf 131952334995496) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 12214255656) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 16846225512) (lf 1663131) (lf 1663131))) (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 1080981571400237142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 8265096203806836424750) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 138005219033168) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3309923) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745468561) (lf 112159850332176) (lf 11745468561) (lf 11745468561)) (node (lf 122059348295822) (lf 954875279510765644) (lf 122059348295822) (lf 122059348295822)) (node (lf 1080992019110461640) (lf 78074720927756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 83571205759000) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 7527055294175667142684) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 882790748511567884) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 135249863294996) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 8560172045895129923620) (lf 1409359877)) (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 14227767336) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803498022609030) (lf 3227973) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154485291) (lf 131954482577520) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485861384) (lf 8265060178308352278580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1130538762373087342) (lf 7852564517) (lf 7852564517))) (node (node (lf 1224988445433233416) (lf 3195253) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170899) (lf 702645113075236888) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 131955757547606) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68726792429613) (lf 7231862344203410636812) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118209782161559) (lf 918841536836894748) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1130504671069667342) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260759) (lf 7231862349700968775702) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 9003074048749571244070) (lf 11074183301)) (node (lf 352291) (lf 954863182198366262) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8855220876281263800364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 1130533261190987832) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3440973) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856010252) (lf 702640709391581200) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679563) (lf 8265096208204882935862) (lf 1679563) (lf 1679563)) (node (lf 7047274567) (lf 101164197019656) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 8264925054926368129048) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1130484879457419272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291503) (lf 8560262104693537964044) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759301641) (lf 783715955963707422) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 1044920335634071572) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007731) (lf 135250937036836) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 8707908156658962727000) (lf 10134560903)) (node (lf 125906229502117) (lf 1080976071694614604) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 9371954890327439704108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843877) (lf 1107993268392067099) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142112669538808283150) (lf 9371720687753653223440) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 107212048400400) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1080947481775046680) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1044920334828765192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 135249460641806) (lf 7584194665) (lf 7584194665))) (node (node (lf 119307280507017) (lf 86869740642334) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056371) (lf 10604216350) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 11007123492) (lf 680011) (lf 680011)) (node (lf 8523751521) (lf 118760409858116) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 135255768875116) (lf 1138823)) (node (lf 10478020865789331144716) (lf 13087244328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 1008916274136809512) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 16846323828) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209028) (lf 3178809) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486322024707295297670) (lf 1080987066810892384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 963865986091106350) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 1130534362850115672) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 3228009) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417361) (lf 117657408552976) (lf 1417361) (lf 1417361)) (node (lf 1071978770662473870) (lf 131955086458956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1925227) (lf 82472767504396) (lf 1925227) (lf 1925227))) (node (node (lf 30238650343447) (lf 878288799225069596) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 98966515908636) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 882786896194338836) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 8560262117887677497380) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1080987063388209192) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1044926383417786406) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 3162439) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 1597564) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 954862085371232308) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 7231754255613330292744) (lf 15638241477) (lf 15638241477))) (node (node (lf 79724190736521) (lf 3162487) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 711652312329994264) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 131956428636256) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873101) (lf 747674509326467084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171532423) (lf 963856087936163868) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772715033) (lf 139648446742556) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 1044920335231418382) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310421719) (lf 8707610882799672016918) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1105927) (lf 3440927) (lf 9003074058645175894072) (lf 1105927)) (node (lf 1400995) (lf 1144014369366499382) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 7896107278036934131756) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 891820488761327684) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743115) (lf 3211601) (lf 95117487743115) (lf 95117487743115)) (node (lf 12684992677) (lf 9371648630159615164432) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 123157516910646) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 118756383326216) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509587) (lf 878287698908119056) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 98966247473176) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 738675560167014408) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114734831) (lf 82472901722126) (lf 17114734831) (lf 17114734831))) (node (node (lf 48929945329673) (lf 900806791724818462) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558540946620442) (lf 8265060166213724373022) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493337) (lf 1130537656821645332) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056427) (lf 127554489745446) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284114751620) (lf 13691805772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 11543740460) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1130522267014070342) (lf 942187) (lf 942187))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594819598) (lf 7379508356586416799760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464516) (lf 8855401035659521736776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 57731139051561) (lf 7969876220142187741192) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190661) (lf 878287699444989976) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 1143997876692549656) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 1098963530357309448) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992464) (lf 9002749776382260445198) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119309428007061) (lf 94568939094056) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 1080958476085461032) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 135253084520516) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 8560036937906308562980) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 819749701120606252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 954875276826345512) (lf 1564855) (lf 1564855)) (node (lf 8389369941) (lf 16846340214) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432581) (lf 3391803) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 15033983072) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 9371954891426951331886) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 1130533264412213352) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480967) (lf 3195245) (lf 10671480967) (lf 10671480967)) (node (lf 131953073684624) (lf 1080943083728535568) (lf 131953073684624) (lf 131953073684624)) (node (lf 62128917192781) (lf 117661971955796) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943787) (lf 101164465455116) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447049751) (lf 774704902311346204) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 109961632350236) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1098963530625744908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 91269531746326) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 828753596270444582) (lf 4630814725)) (node (lf 122606218043535) (lf 918833290969448500) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 16107044904) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 1130534359494672422) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 139648916504700) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 123157382692916) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 78074452492296) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724123619464) (lf 3187075) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 1008889885857480728) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 16107143280) (lf 14430134419) (lf 14430134419)) (node (lf 1080994218402152652) (lf 8560172032700990390284) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7896026205551489900690) (lf 1080971123422527516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 10603528222) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 698140415546802196) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310192311) (lf 107763145932836) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 8560262135479863541828) (lf 4764803079)) (node (lf 24741763391493) (lf 1080973874818842696) (lf 24741763391493) (lf 24741763391493)) (node (lf 125907840311429) (lf 8265096202707324796972) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510288977) (lf 1130522266879852612) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835723) (lf 3391829) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218125) (lf 954842291477217296) (lf 15906218125) (lf 15906218125)) (node (lf 44535388872717) (lf 12214829110) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 135249057988616) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 918813493921603600) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 8265096191712208519192) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 1130504670667014152) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718383) (lf 101164599672846) (lf 17114718383) (lf 17114718383))) (node (node (lf 10330573011789929414664) (lf 963857187447529502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638552) (lf 738675561106538518) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8523800687) (lf 12348686392) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 1144026463994478659) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 8264961095818015064110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 12819226791) (lf 7527172381168909221904) (lf 12819226791) (lf 12819226791)) (node (lf 8707854107422429315212) (lf 9371954905720602493000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807456308923179341512744) (lf 972852292208951304) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108525670533) (lf 819738699561877528) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 810733698323644444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 1130481581190922252) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177961) (lf 90169885884436) (lf 16175177961) (lf 16175177961))) (node (node (lf 972878684850667668) (lf 109962102112296) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 11677319208) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 13154607172) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 129755660517446) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p28828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c14550f38dc643ca8ddc4bd08cd46e640d91b7914e230489e46d788721b5c2bd8470a36b0c0c87451b383f202ba8d8c42f0cae43fa8d7c91b0e01247648e8870a1730dd41a1910d217146b6006801d0d82157c23342dd85ba0b4c1fa51aba16622e28d4c7c50f8e1b9427651a791fe21ba8cec8bf233a1bea8d2c6910ec1468e16f84f501ed468634f8700a33f466c380519d91fe246a8cdd11d1225466616e822122d1465e3a091958d221e82892c4370d5a151422845a7888212d489245a58b4a17fc2d351938b9a14e42d151918f121b0434d518f8a8e11428c6c6c10abe449a844c43f21112476453891d0df9160636b858108e1462e8b8805f12364626049881991fe20628c3c1ef00de02b21d6c6eb00e611fa1d5c3ab07c60eb28c2c041026e1f228c1c6b50e2144461259110a173093485c5181849a0ddc150828b225a1c0a413c939104d45fe2ca847ea2fb093414f8289226a024a85cc6d100ce0a2a41fc927107d0db626180ae86d30db41ed8368a16301fc8584fe18c8e19a2216c42d21713e0602080a7002e03da0e1c1c31f02075c7f041c383aa076c7c341bf838600640df517ba2f645f47e382a51fc545f615482ab1f7945ee76c8ecf054e3b2a8bccec31dba0d14765517784a6012c139508d899e143a3d5c147030519962ea86648f4b1eac34187a48e93007c06e908c8e8b1d243408744a2eb251c43ec92b10f945ce28a850d017e048a8b8c6cf0e0145be15782f4a2db1b1413d516b8aae18428b4c0b901e5459e3c486c10f45459608d802888570e4c1c783f4852f109c2158296a2c7051c0de51618cfe457e3408760a2bb180c287515b914e24728acc6bd0e291fde3fb891284cf092c01b82c304cd455e0a38188a2ab02e409151538c9a18423e4c0b901ed1f163e2868b0f91053e107814f0c2145463768296a29f18ac889514d8bea452e2fc850c8cdb10fc314862b08d1091632a82448cd719b42fa866a912724f444951498c6241d2090c42b024108ae106822aa28f02e407a492f928224ba8a2c257056a00a2895c05f2255450e1bb828aa28320443fbc7f7116e11ba89fc01b0d3544f636d846f887211ba89dc43900d611c2499c927126544e60288184a26f0954374869aa26b421440851338c8e143a898c6e900e20a4a885c06d22152186430912f9282204a896d0851225236e47f88daa25710e42378091225322dc49f88109acf129c2468d6691c324f4470475f8ebe048c2875127887e12fc892c04708cd448e34d87d50f1a1842890c6dd0e19447e005885f127e1fd2227c437089d447649f88b6a23717f430784f8a233092c1335117886e1a8c24c844ea22b0b541fa51138c8e1992888c33f0d4a00ec134510f8d461274380510d877621ac49f8896a2170acc05e8122a213051c0c240fd8cae10bc3f340f981f2003c07e51078a4204c2845c42721154416317845509f1440e3e9864f0f7e1f92880c209082a065c11b50ff841e0912276c64921f913a627485e909d943f63e984230fcd161e2c3880910ad43ee69b818d8fd634ea0c3c18700220632058c253008a1b0c1ac8278815f02c400680aea1f301bc05750f780a2118a3fdc8130ff3002c3fd87f8908724f442150f58d6e1182879c255072a0a52878c8f3102d43b602f812d21da3fe2877c6a504cd43b6096805d00b2015c7b28fd3060243ae12a86ef0525158e2b185dea1d309543718292a1931e241cc87c6800f001c00090c8a1cf18bc27e50e5865a0e9a871d0d31131438649f8912a1bf41dc5d180cd171943760a381c08fd31f4c3f4489b924e226a86dc43f04a6014c01444f18d7a13c423050d98c5e184249ad0d90e01249649f89249007200c49a50d9a1a6245286bc6c500a6119286ac8ff1165434e4a08860a1a315d42e150cf8f121f1a866c14907e921a602783610311201e40388688183084c06050cb85fe0be41fa50c98d461c04852845091e7249c47950c18c5642ea639c7ef0fda31ca429d0c110a5431e3e982970dd21bb43f450c58dda0a52861c147037543064a68900a17f05fc0b7802882f305ac0bc8028845318c411450bd8c5e15aa85dc4cf09f1091e2858ff8824319541078121048d42b610690aca1731f4c329875f0fcd42de12a86ef052d207e49c881ea157083485550b5916220e64938838924324e4490488d8f121e82407c80f1119254e49c8952a167250445650b18dde0a52857c921127222ba473c94d11cd23ae424890290f3251443c4809901223aa856c6332157102411550a9916623fc433484f8c66213a3f1c7d30fc5429e38090a5915a250448a47158e361d02389c7130cfe1c52851c80d129124a637287c29017202c49450a181da08aa84fc25704b20fd284ec80b105a04c2424c9451091053e0a78244a137110c2228610a13314dc2c350978e560b2a84ac32d21270acc20583f4a123081c313821aa11f10340b99074a11b08ac113840d0311422e10781a9048942263608466a10f217c842c93f10d5242e3fb890b0cf9221e4958886910325344405083828e00a2840c20f048d250e4a28942a0ff2534429495192a2216e483885a909f0834078840f04552036406884ea0fb081c064821d20f704c483cc849128a20aa83bd07718ba032c57650778192033c5874229841a05d41145075841a08a2268c4d109ed) (q (ReplayFast.packedGroup 6 0x11fa084c1090ff14386889864721c1431e0e691ee9083073442050a18da2460284bc05d22f941f624a918a929b0ffc83e40978da2025a4a2c05d2219250603591fa927f0954863493d8802425a49dc07724b924e6020925a925701b49294927892248aa488c6dd243d243e03391ec87431acc1d049078272466247fc43f2321160621c858091fb01ac8ff48fb849643ba10dc207043508ce10482328473082411c48d38c6642823edc7cb0fb509ae125826a84d3092c134421d840e087210fc207043d085e10382168433081c10c444b886e112a226c4370899114e21b84528477082411d4237841208da11ac20904690a36126828c850f09341434471887211c2144c24d05111f863e687e0915312748c7485d91522172428c8a910a120be454882e8fff241c3ff48a7920e234a402c8a71009206e453881a900323fc40048bf91fe22fa410c8ff1041234649588d0919324ac464482d925620b2463c93d118d222e49e888a914325144504831928a20c2466c9451199228e4a688a2828b25340a2488f929a223a47cc9271275236649c88d8903b250440e47f5927e1fd233ec9110cf923de487867c8be723ec2f948a591fa17ca451c8f70be5228647c85f287af22941eb489f91420f5a419c8a307ad20c644f83d6828b20c40a247ff90660512005c7ff00151ff63fe800a8feb1fd400548019002002a402c8050015465e35d9196a3eb08348fa51d580ca47521b6c1f906d946f603591bc875b11041d651d18926474214bc255052d45b6129916ca263095489842678d56099a89ec06b227944461539110a1ef10fc87b44f1887e13c287ac43f21e9054610881508577095c15d47e58fa61f923f3c7d30fcd0a4e12a8292852309541484225841a0892113c20d044d08b6106822c84f7094c13d427984a609e213ac25304e909de1298276851f09541474463887e118a234c43f08d111fe220847e866b096419a4541888a1502139c25304e5090e10782428493083c1244241841e0902232c43f08c9118621f8460874701ec1d1459d8dd61672879c07b21e50bee12b82faa3bf01dc8ef51038852440a07ec7d301f942de03f90b6a1af10fc86b525f87d60f941d350f9827643e292ec13b0155496e09e80a6821f043c0145243893a490a92cc63103110a2e368824d218a0a2a92bc07104aa0c0414952558bf2144a929c13b014d494609d8122a49f1d9437d524d827646ca8c7c03d231d492e2fa90e18bf2143a435c6cf10d643848b843558d7a0d52924c64b0bc542562129094a3b70cdc0c44871914e21c245bc2a123b521ae126843910d622dc145847106de15d40e0438b87160fd2923c4cf09f944b689686fea48b011c25f91868fef1b3c3fb5243807a443c852918ea1730a8485c40978542025c862d12d0e010e8e12a83a32189466e8cd86fea483181c2d4523f84aa0e5c3768290a47b133c286429584aa0a54149838b21951d263198748a38f09548e348df928a237a8c7c4370d46463a911c05d0e02488c917522d887248b28b5c56522d548ee12682ed0511114621b8450a4731a843805237849a0a2a8edc24d0da2476a17dc71d05f548d61819150a2831b3c8a05233824e02428a8c07b04aa0e8c8a852318d9e11ba858c255216148be01781d7012548b62be8470a1630e54858522b8d4245c28e3c6ed238d48a63ec8d3ea44f42948b852258e361cfa8adc81b22b61bfa911d15b103548868978092a43307cc90c517f80fa45fa2aac5550c21142628486108b3b110403e859d08fd0026004810c8b7316e45b1521f8efa1c3a48fc941123d145626786108a2314443008514a43b1ab42a5879ca21b0a7c1bb910d012d208e49f8822a43707d490cc043015946ee35b91baa42f02cc08652158c9219a2909c653213546ee2b091ba913b253444e83d6a3931b848e45211828607342a3803d02c9483e0eb85490b854836344870ca4171e243e05209a3ee4752903d201011d47ee2be91faa40b1acc38d87790e85480e337846ea403206c45388c108db10e423651fb88720a7c8fd41a5820e06928fdc6db23f647fe1ba91bc91e322dc49f88f10b8546de03591b7237947f612a90b08ae7079c056456f8ade17dc2b951b7a36e21c247ac8030f3921060a185470346170c42088a711e9119e21f8466a3f7469c23851f988de47de0868827117547d63188226a3e71ad48f8c6df0e1946e630386010b3d22b6456894100d646e28e6c4c1239947be01e8547028611440d188ab107724fc41d51ed8ce219bc8edc37505150d5621f804d23b50d3e1aa834f07e947ae2678512812f093404b51e98e321cd21c9c38f07260b728f3c78f07e9479635b84c6a3c71adc3864245848a45528f0c143034545fe3708441096e45fa8efc30121d14776346868f0051469e8d388bea3b713d423251d989e613bc30851c98d6e47228ebc59703814756369846e85f70bec16a80bd0575474e0f483c6a3a3017c36b43a18efe1c321cec39d07420fd2486c941121a19f2459c2550529200e40188b2926f24fc49b51cf8dc212cc8e6c6b70e21472e897808ea37322e489e5143a372023a04bc6d92285025604a8001012d4726259870aa38f0e5c14a50dd83d243728ddc43f237547163be8712a387212442a512fa25e22b28e0c221031546fe0199124a37701448dd51bd849a) (ReplayFast.packedGroup 6 0x4f47e386d119d6245448990b3210a48dc5a181911e320dd47964b439f5e0dd48114af7832a01cc03180a700863f1c67c8af6832b01cc931819516853df604b8063096a12047e18fb51f8e33ac48990851f7a22dc7ce4af78da22bdc45b8faf24863df27dac0a5038e12047e181e717a32b947df8fc717a23dfa7d9c46f0ed6466a67cd08519f13ec64898fada23a44f27d5c6cf08de1a8c8cf4f918cae42027bac6a30e013dc688e8cf9922633ae3ba866e95ef409c3688af697a322a42a388b1216623cc48a85c70a5619ba4ebc6d1214d236e31790ba904b133c88243438eea197c29988db0cdd06567bf8fbd03b23f1204bc09700e244348f64191807249aa04fc6ad08a1025e04b928719d5025e7ad8fbb012e0d0c0c880af024a027c09e8fc116b2018489e88bb104e06541a1819919f106567b8810a813f027c7ce41918686025c04f8fc300e649dc05780ad024a00ac02380410086090c7ce8061104a06445e889d9032a275c7b8c0b51e3506460308fc71f7606440cc8f1b1f7e093452e80b51ee1209603089811f763c6c7e59293016a0bb4412810c8ffb1ff40864343812e0d0c2f191910bc13dce0238f598d6e119267ac6010cd1338e36886db20692c0e19683648e0b1b7c38843439f86496c03990ef24dd025e58187050686025c04f8ce319d747142884ce38082338c09e870299c707e49404c85881241d2581cf5b0e0a0d0c04b809f027a3f0c28890e104862c0c6718107251e321467a87590a5633da120c4270481338e9478bd095ef408c7c8902724864092488c32f02a11c1604b813d00e6010405543439f860d0c675470380e202aa1d6c6df24150d0e1d686b7068624421d6d2750687027c7e18073075a43bc886834303ea49ba1a1c1c724de07e48c6870506d20eac7d68fab0686480c65340979e363f0c04f870315ee07e467580971f7e3d6426f81f51f7e144492592610dba42ec8c18f7f0ae23f342a58ce29eb33c6c7e1870315ee027c0fc8ceb012e3efc26f8f589ee349fc9354f599f862c14288924b21762bfc04c8fbd1f8e30448cc82a11f75025e03983ad21de44341d580971eb23dcc7ba8fb11ee1025e1d580971f7a3f1c7d88fba93af042c4eb87fc99d733ac7e084831f7d33ae03990ef24e51ff641387fc95ef3d6c7e18fb5250e1c0c7d9809f2496498457b86b50ad23f147e08fbf1f9a4a342a28cea9f6b40ac0f98fc3160a3ed43818fb3013e14445818fbd013246649248fbaa0571c0c7da809f0a2240ac850c303226140be46c88ae9f6b3f0c3818fb3013e01cc1d6910d24ee40ba7d8c3750542302204bcfb11f5a3ebc7da8fab0d46018c04b502f9f8640ac0f990a11f7940ae7ce8fc500c23f1c7bf8fbf1e363eec4548143006a10dc05a824d24fd3ece815807321de40bc8168499206d1c0e7ad87030d6e2bde94389108e07497404f92650e064a2a1a1cf7d1f5a0d0c7d9470383ea07e48c685111f3a3f0c58281c70e0602648cc87059f8e3dfc7de8fcd21723eea381c36915ee3ef47bf83431f9919be382866f0e054a2e932928b03e63f0c582925d013e2c0c04c8511252a46647dd52959f8210e489e88b92527018c1268f7f1e363e740a18035016a1fe2945d26525164a4603891ec96072c0c947cfc1251b3f142be8f9ca517499492e809f25033eec7de9249a50249248db8fc0a5131af4923528186ea3e72844c5672111499604f8073075a443494081f924c94a0604f925d00e60eb4886927708fe1a2c33f804708ca133c28985ff008e119c232862f24ca48642b692811f763e747e7837d19914a1e03990eea50b1b74288525da50a01cc92e91cd8a221b748e65285a4ba43bc02386b708ce119431785110dba1c2c3bc9246a507195c12449119222144292ecfc3250601cc92e52839f86497404f8fc3075a443493281f924dd4a061e087a2a4cb0eac7de8fbb2406303c924c2a11f8d090e32a8242a4070dd41bb8fb49953137c2274b01a406113a04fcb01249201bc93290ef1952010c0208047013e3f0a924c06f24ca43bc654804700223f0c81581ef037a07042139249210149fe3fa88aa960301bc65480112301027e0f7809f16022c167ad81291e352c06581924b24c243842b58b05160216b47e2526599520044037918100de07b40f792651f7949f68529278a05f128c24b902ea4f749e4351803d122a42cc22848db91b6246a93cc6a30dfd49de373847ea4eb49747e152739f8e12647df4ca9995201bc7de927183da02b2937cfc709463f12936d1a7237949ae26f9116995301bc7e180ad230e079c93290ef0a22492c92d926112223dfc7e283b10d6e1ad47df856b06d23f342a38343195149967e28fc31f8e4994288919909463eec1508c1aa4cb3f1c251926486bf0d7c2b45269806a151c26f844ca3f747ec89e5267806a1fe2932c47f0b3a443437390a19eb63f1c7dd8fcf21423f2a931c147230149862ff86070a1d49767e3848d1f81496e7e2848b1f81494e06a8028a457192c84050a789be00e435190a7222d47fe3168226a3f723044388288a3df444c3239254a3db14448ccc30320671ba4149502ba05640cc241902ca057125c245902aa32318a47f0518f8c8e42328c5c655085e4202005c83900154286031876b214146060de81c1084e45f632a9080a21b1bbc23f50ef8dc2))) (q (q (ReplayFast.packedGroup 6 0x9a2654c6b119511b4e369802d025a44aa94ac6e10e1d4a4e19683a8a1c7438c1dd4f959f2a0592947c6d505114a367d68810a5171adc25e871098130eac1ba8c08a5031b842599182a4ff01fc14a51358daa017409582ed012244d4144527d8dc212dc388527580f640da939d271052a19fc13c8277069a0b4486583f507220a3a938c2d706a609ca937c4b308c949ae16883f4a4d301648ea9129011d0b861a982e0a4cf01c40565265889e429437f5263807a0cfc134525d898601148c3525b80ce0dd491b524991c217ca921c6c304f1467e01f8487233e09a2916cfb51229489e19684250751482e35c84bb24071b8438851ed80de49c28edc04500e240da8e2c6b904ed467e869891522e1454e29c9152a33718bc9235131807e1ac4853833f116a201c13450a78a8e11427d8cfb10dfd0b861708272a12b1ac488c90a908a140de37186b9206b22cc1498279212a09da819c6c504f140b63628276a0570b6413b5025839a408e47c857d11e13f2e03781ed014d3f2602282729f8344443528934801700f421b8143001648427dfc071014d3ed686982689f5f01cc25d80aa9f3b195487f4f95907221927c9c047098202aa7bec173081a18cc83a4f71807e1a9437f89152166434c227911909aa0af48c24f318d4a1c02796c8bf12363c663688f749be300fc22882690a86476a6f6c6d105460a22280c05d054648ba27dc4fb0bf214020a0c03d0281338e351922703212c0685d84cf0bea1432087c147021e458a185c30b2065157693e81908aab15742aa41a18286072c0d048f980d248b246bc785224a1ed447c88b0812f025c7ad471d8e3a0be246ac03909be14c446b88d5216644745804bd1865a0d8a5a1c6ed05252bde2ff86070a2522f6852866e907f1814307850e8b8b46ac8ea40a18ace11a204bc097014201c48cc846b0a2114b6344873e873b1c7c17cc0bb0575043626b88a0812f025c0868fc109723f12086c0a100e2025c2408fc3021a04945828def1be63f048cc8939097612d437791fd1f96071c7e38fbf05260dbc365876b0d460b9c17c86fb122a244c48b89192166249446c88f311521d447bf871903ce3f247ce82df00c220fc29685c509aa15fc07c8fcf04420e7241fc5210d46245448990b31076445c22580030b5a068a086c097021a22f4050807112723f0c04b80a100e246642408fc1096a3f2c7df8f1b0ed6064426f80b6821b02840389199021a144441f8096917b3f0441fc4bb1f8d043604b80a100e2466441f810d00c212047e084b51f963efc7ce86cb0d46079c7bf88a9116f429437d410d9f86025c0508071233220fc05180a500e209542408fc1088212d43778fcb1f7e0a4c36586a305ce1bec48a8913122e42cc41188d9032222a408685311e363dfc05984d5005205a407a483f9f861dac7e545c3884245f22e0c6dd0d661de4386452f89ba445a05bd02f0a6102867ad8fbb016e02842e141a58efa44820a0c5470899028604b84c31f8a3f0c04b824d00c6120489e88bd11e622dc0d288b9103a42cc21c84bb0986170429780a1027a3c6c5a180b50072137c06887f9089a08540a08543030917065828041127200640378f9d251e197c2e285c103a607342a185451f7a3dfc0c4835b1f9914be7e18097090244f445d88d9116e069457b852f09aa137c26e8f1b1f92171e16f8f80834b120425d84c3014a3f140e3913d118221c445e88f3107e22ec46c86db00c62f442e38f7f03e6079c7de8f9d251e0dd40d245c7917a23cc45c90b3007a151c2e3852108992f460e38bd103ce338c7ce4cf98d661c32671c57d162d2f4632f85c70b8a14cc2a285470af61d8c7c991f31f292d0e7bf92691e3522de2608fbe8cc718ac33145c3812e02dc25d8fc0851b10a41fa40b7851a02dc04b8fc30b863eec2408ce31f8244f488e89131f8e22dc7df49d785be1dec18f48b78d461dd437d45c3897e3f12146cf5b1f76025c05b85ab098a338c1468fc70b86025c2408fc3116e011c0928b05014e3f0400b913d234644747e489130af122de7e180970902170c4eb80470b562bdc7e0913d117622f446c88f30a6614bc3b884d5251e3f2445b85c095ef197c7e149d780de24e45828fc1087244f445c88bb104e018c1268f1b016a042c11781bd22c605049338f7e916f1af42a184688b87025c0f685c28cb71a8437d45c3838e16ac2408fc31f824a3c89e88bd071b23cc32f85c4851b0e347e341a5834a0a322bcc69f0ee21bea1c6c0b7012e12047e18fc11f7a44f41508f70816f3eec05b8f5a86870e340e0419580ce22da05bc097097206547e2809700e612047e18579016e24e45828fc71e36064426f88af11b2197c297416186b615a205bc09703da07cc7e38063049a071c21b84811f860d0c0618f9d1be237b47bf803d1152151c0a188ab11621fd441c88f3016e05821a1c4811f863e7478d83431efd15e604b84b51f7d06560ca8fc6868700f405a84df168506561a1819482c348440b085c70b860fec30d821d0cb615e4451884686870a847de4195812e12d403984b909023f0c0ca8af712720d0c81b902d13ae3cc21a1c07312720d0c7e34b43886e050c2a387f5115611321a1cb0506852bde04b84b50972071c05281f31f8a12045e88fc2832b025c25c8fc51f86025c24084b500c612e47be819515ee) (ReplayFast.packedGroup 6 0x11de9d9800d0c1e1814109820f08ee2d843bd831d0626048c2894b618c1e011c2fe804109f21d123a1c77f0d661d0a563c77f0d664a5223bd3b3001a010c02280470c0a17f418b847706320c343348293015e37bc56384c327612b1e6e08dff0bfa182c2b58e0b0a8e07347038ac716c214ac5af4477862e4ecc022800d015e084c107830d02464ed425d90eb08ee4eda9dac20f0426048c41f53b392564ecc0568939276a029a9dcd3b11bdd4ede9d88096a76b183c302831d062e1d1488d84b50a1d4ece039892b107d4ec66fb829d1c194ebe16d933ea75b44bc91752ad8d864ab250dc8ab05ce286a9b9c56726e53e5635783451f29286e8428288934326840648a1a90c3218488847a78abe1e9a9d5c2110426095403f8028a753183c3028213041e048c183850ca74f013427b53a581fe143a9d1c2ab039e02529d0c6e10e194e46180807723324e429cfc29b01214e7636a876b09320a742ae539b872a0a3a9ccd2ad04f20d5c2b653978c8608e2928c213041e01b492853959bee0a8c706502fa05e113a9c9c69f05461bfa9c8c60f0c0a4e2c286538f8df642940c8538d894212a472e538b80fe43aa954c4a70d4a0aa49545389a0ee2b529c3c60f0c0a144a369c48f0da51c3e359870e9283124c4a04e7583a215f496d4e579cae4e1c243849d1ce9395e72b8e61092239729c3ce79090a3a429c2c211042610fc0238028a7071de439f53818c1e18149bfc5c10a194df67338dd31ca2027c9b58eaa9ba738a4728929d1ba5055e85987f902ae11329bdc7050b454de6371870c8daf151c36b5377813e46fc6e5427b809e09ea574c0cf15d14dd62e6847ea3f301948fc537386c2062a0b0c211041a17f4305818502c2060a9b8c29f03b6024a8eec21104264772674c7df19d14dbe3448746a6db1d9437e4e259c4a014c0238d569c4b35840228e24a3c315d41b7805b03924782478c593075108d60cc82348daf15ec47886d68f571bbc03f87aaa6d70d6413a5369819e08729b3c61b25fd06de0d981b7005109ee1b0827a9213021c09a41b9884e19440dc90fe905f186c9b241ab8ca206ac87f42cf905e2422164c2cf07960b229aec5cd26b9490632692410a2d4d961ff80c90439419e82e8f010912419a9b1c5370b6215429b0c6530fc947d677390390546408213dc6c304f5135e2f784d70a9d05d60ba91f4a68310349a0535f80f211fa9aec1750ad54d6e0d68200a11f18b4847535981ce089a9abc423269d21ee43d82c4a6ab1bb414853538a7e05429a8c47b211908ee321841d0f6608ea98dc62d081241d42118649263610d29a7c405078a10d29a6c077051d4d2e157827f05e14d2632486668693222c1a453478c9e43f29a2c4d301814d0e06182c4a68305cc112533f8d7e09da97bc3ff25ee1e64428894b2645469634591a4a67b18b490a533b8f1e4b324a8c405086908ee0cf87e112a208ea99cc89d10ee0b1a444c88905e94cde32990fca66b1afc13a53339126227a444c85b11114cc613f82eea65f101496f514988124522996c87f101a087a995c88105e94ca607390aca64f16ac3355325855e0b2a991c7310c461f6a990c4cf09ed21ee445887aa63f1914334411389a6044a070c13b0181035e07080d70051044e08980c0a63b1af4233531b83ee199a98cc89310ad4c5e14890b70eba144298ac6e90521203e472880f06954c4e42888e4a62305cc1b3530f8a721682986c27f07014c2e2e89112a61305ec1b353078c52175c88946918d061a4244ac88711294c163168fe0a607192c8454833864609fc419888705e14c063d98d2ea5ff056410d52fd8bd613aa97dc18120e94be63168c8486770c8c44e42cd86760b32452c8a509c94bde1fc861d019e4bd60af821ea5e7175c3148666a5e31b8c14852ef91a22132976c6c304e94bae072822a8d231a4439f52e9809e09ca973c6b904e94b9631690aaa5c709d4139867f001a0a4a970c62d04554b7e20f83c30869441e06681070472441c96ec82d10b14b6e02e84930db6024c8948470a5b3079c8b152d78d72011413b52d5a50e12ec0d780aca50f12ec94352d3a52e0d0487152d183aa498c4308094a10701d484152cf8db60a22966c14906694b2e38f83f49bdb1a9401888131022434c84288fb04d237b41fc82af259143b604990ed01294b26368805d1bda48dc191841305ea221c41952bf8a464afa910d2212249027e2a5809ea58f0494895430b80ee0c2a962c6b903494b0e40c891b24a71b443805035809240d40c5909f24a54b0602684f308c919d6017849f214d068602582768213204441d90851026093492d8375028619d4143810903414afe456844ea5571b14955529d809e4a726f8c6b11be147063289080a06b01248e047ab8d8a014c81a435d809e0d74139840f0f554af602786c306c209e295dc8e90b054ae60268462a56f00bc0ea907ca56b1b140298468a5670aec1fa471f8e3e0aea958c033012548ce016805924654abe2ca84b122194ab61ac8278a557014c23352a9805a1b2c096915b8ed6456c04845918b2216343084f959f2a09a28d7c819235d4a9e1768deca54b076c04a52a38ac243da7d9c6cb1f654a860299036a113014484448a591a2229294fc6b724dd14262828508a53b1ae494dc35704f14a5e1a09296a5331ac422752978d5e)) (q (ReplayFast.packedGroup 6 0xb92479c8f30a2524de319822a91eb032c10e48f3a2aa01e428643cf885e4a0a1c3c37105dd0e161c383cf07090a5e14b90fe91af00c4352907c906b42cc8698df08143014405045a78d3e493a28ad2870c9a12ec35b85a71ee618bc29c85148feb1adc259926f00fe119c87787b58c5e133c8a946d980de051c0f381c08c1f23e48d3925a82c33844106821305be0582305c34504d118160358fb28b5344b4144456d86ea0a2a1f6c6b107d90f7e03583de87db00fc1f64517807e1ac488c4477803a44fa1f6c44f215244621f3c37d03aa462443343df8db647ea1d0c6b125a10df6358926285c7217c41d81a284a31a8c22742318f7e16a2005c04b05c500267088009046218141d086e100161d2c307850c849f37bc14d8df684631dfc35991f08017170436b800b0d66395c71e8e291d2a3ab414d829f275e0b6c1028e511ba600ac13a8e6726d60cdc24f8eab0fea4df20b0c04d09ea03ea005c77f0d664de423b800b1aa2356472b8d6b0efe1acc30283e707da182c8f885a3075e35ec1be857f19a5002e23b8d590016058471081e9809e4eba0b0ce570efe1acc10886050c16083c8f881e9049e08c40b0800d037a4e842cf423186de11dc35991f11af61b6494e8d571ad608441068051046206140c18d770a860cdc35787850f3a24b449b87b5239215ec6b2424f8c0a182c10790c3037e01f42cf400b88ee395c6b583df0bfa0fb43058d4d001608146ab823106d635dc2b68549068a32d2118c60f0c0a4a049bf420580a64eba005c4771cae1dfc2fe860b0ad6358400586b30e1a067634587a08017002c23b8e571ad6353401e84371ab209343bf86b31aee1ab489288ab116224cc8f88d7b0db21e1490e890b068a1c5c7118d56801711dc72b8d6b090212145638d648013384472b84770422083c6ae800904b61afc9d782db009e4dac006802b04ea0cdc00593951c4a35bc6b58d4d1aee1a8c24e90a70a8e22c441c88f31266484490e8d510f0a35ec1cc81bb038a071c868400b9c22002435f82db04ea0cdc6ae936b1cae4ebc029804f0ade00ac006804b04b611dc30283e70c16380c9c891c723321fa42d18517040a002c6db8db51b4a36f46d8938d033a46fa102cde71bc236fc6f28deb1bd21a8c33a85470f0a23d2005c05900163a4472e8d971b963a649c681270392472c9bb400b801615fc7528e711bb21a8c33a819da16a4842005c205041a083c005824f04a228a44da89df15260ffc11887cd2671002e0ce8dd90016368a0cec0590ade083c41a8dcf1baa371c6c0938d0d9a46fc2a288d7086e02d445a8bdb033a201241ac00b1b32367c6c7938d237e1fd63c291dc8017074402c8127016a002c7308e6b271a483c878808e8a2f181430585a3005638946b58d4d1a8a35446a48d7b086e48442a38143016a01842bf883515021fd2004ce2d08ee38dc6fd8009001a01dc6d58dc1024a049c28b8d989b83395c6ae84771c6e380c6ef8dfb1d22002403f8e790afa124c713803103a2016c90340099cae357423b8e371c06377c6fd8e2700623a440e8805b0c0a182c8e38ea50b4637040048811011e1204249910d1cf100262bf81d100b64474411883b23a239e49c591fd05ce0c041b78dab0012068a6e0c4771c6e37ec0928dc11b5604ac7424e0384221814305820f00f60e8c1ca90b10b3e07126fdc2a91bdd357623b8e0b1aba37ec7254d5d9aba380c6b74e0b88ee4ebc705800d2761382e7058d6f1ab20a846ae4e219c42355c6ac82991ab9395e23b860f0c0a395c90692950d664ed2906c60f0bfa084c10793af05b6012c006805309f21d143bd831302464e1a28bc20d0426145a72bd381241a0b7c72b800d275e11dc9c28e36a41b395c00693af08ee181490693811c6e01fc03b908ca7031acc93e93809c5338f414d8e28a41b395c00693af08ee083410980fb270a38dc359920ca70b01dc09f4e578422084c72b93af05b6436c9c2831d0e8948363bf920d0e85395e72b860f0c0a4ecc9dad27d26fd4ece23b8e3727634664302860f2722144a72bc4770d661afc94a4e379c6e395c6b753858c1e17f407184f8a6f7012409f5295a52a354a8eec803243936ae6db82a91b55377e6f382a91bbd38b623b8d529c470b6c3a04e0b9c164772710ce23054a0a7c7104e239c5a0a6c71152959bde0aa47064e4b9c960aa47114dfb855637ea71bd2951c6e0a6c713529585460aa471051dd9c960a8c7164e579ab20a746ab4e0b85560a7c71b4e03854e0aac6ab4dfb9ade0a94713470f8efe1b8c3874dc18426083c18081229083079c053451785be03ca171c6bf05c609da23bc51708ee37dc36bc6e3074111de23b8dfb05324a5228bc4771bf63834153929488ef18143058477038e07cc0fc81ed0a2e4dec12a91c7270a168c9d88841221a395c6ed8e031c1637046ff8e1b00d21b5a420c255270a07b40fc81f30422084c24080a323ba00a4459844106de376c7018dc100d237fc705857d10814ec60fc860503da182c8e385a30c1e4a1c9bf537b88ee07b40fc86050c164ecc9d886b309764dec94353b3a7024ec228bc06d00e201cc28b93b1a7624a568758dee8a2f181430785c10a2d2d8609d850e88ef43ac23b8211041e376c03781bd03760e641ca8def27621dfc5b050eb808a4eba5b0c7130c0a182c25d84c30b3d) (ReplayFast.packedGroup 6 0x3f629e2c40321214f0e2678e2ca78334e418c90faa1db041c87645878a6e161a3f1c30d0fc54efe2fd8e229dfb121c77e53bd865a0e92275c52309d5252e4a587daa77719549dbd0ff00ea42029dac40b02fa03ac11253b3814e4ec40218224a763010405353778dbe1fa2716c4730c9a1432054c04101511f8e9bb8e2d1a7248fc18c83bf262a1f8c87d4e2da6ee0efc7164d5988163eac16c83571ab138b661c93771c5a34e27b5c7c51fb538b60928319078a38b487d90b51ed64e1c9d84f6b8fa6369c7d58f6927221acc35a8f6b0fb23db2716c3c50632102c092820f21f61f4c32b8cd301fa3eac84f90ff21021b9403a850b0eb638b49d8cc9b19ae2d9c043827f1d9938b620580af1f9624e400a80110086011c0e087b70b2e1a6c26286b30d6a38b29d5c27f19a921164168844a7431bb403b8292a72b0c2c1e7539386f23dba9c3c06d270e029a9c8c70d22421b7c3f1538d80da02ac9c3c00f02454e163a59336a7032a0483c812ea6ff4dfc152829f1f754dfe76682991d954df69be82a1053e3b629becfd705563b329bbc40b08694dc636f87c70d061c329b5c3b716cd4da61538fbaa6bb01dc03d8f56a6571d2c3f3532380de070298bc41f08694c462118434a5ff4c549aa87e2a5f700440e048b380e222ca8d1c01701e9426604483ec9c0700fc70147df8b6242621eac859020e221c1774249a5f60f5417782f101fe1f7c8d18248a5f70dfc1c0818f0fbe092407f82f6a5e3065c1c152d999f616f469041818c6206023a6d31525b10ac6158874d05e1490603d9240a5d749842d052d9a16e4d3428852d185de0f541bf493f8cae10bc49f52cf96d232745f48e6b19b14a5694a8cd89acb21f442c4c4d978642fc62648a790fe14744534bdd978635945ee52bf87c60cbc957c11f21014a9e8e190bea53319346cb4ccf88e6131a2f6d07f020e0dec2f6823898bf054c0bd821b042e18840648c5e991f323c13f8ccea1a343449788f5ca52b30ec13f8c9c97fb2ff40838bbca51307c487f416788e614420b1c44909d1000e0b3800302c5181e2fb860709fd4a0e162836984b60da28b6c25922d94a063eb82b707e90dee104907f11020dec44e48a78892229c274527f8c66344a85fc643217d49be39582af058d3e467c88c989cf303c473c526b96f6041c5c8509da13a2162931cbc31c962dea8f8cc4d1c962e428b2d1f118a9047e08f9164a49f0c8444e521d883208e21c4c2ef07aa0e22904c3b72411484608384191ce1483e9a69316a41b3d7c9a68fd0a41309fc7e851fb90fa21328f8ce4b1735477603d8292a3a3195c84551cb8eae194c3f351c78b6234828dfc7a106cd42be8578734a27f0abc89f8e4aa34f05b40be8028a347063c1c24ea58c5e3a927c8c10717c924fe49f80771f21467e3199246a31343fc0a781c095330d941b3804f04ed2a5e54b8a990d3545b61978028a27f4cac423437b85de0dec1194e798c6608b23dec7bd1cf144b60b68028a23340147e1829d1fa53da67ae8f5b053a3da2886c04b2389441e115907500921f22878d0dd06d543b613f8f5ca1a33d6c7b482a9053a3afc7558f5c86630cc41fa50bf820e08e285cc19f046542d664d810717cd429e341867f0f8d4256198836a9c5b38b41b548639242218a816cc392057021c5b34fb3814e13227d5c40b069a49aa7b9c04d08d13ab600f81c08f1b1e3434d4eab80e20a3a752c45509ed3a6622a85d90add3a561a683f49d23195c21787e8830306041164e85869a0b9273cc7b90d35395e3178e569adf18c46b74e298e6238a2738c641047139ae0838e67832e08ca730c42707e93976025902a9caf11549904db1881a36c2728c19f0c8208da725c62726c938f622b86c69c5b0fac17247958f2a2432714c0cd0595389e163883104b60c841b24e258ea61d5434d4e23881a41d2710c64d0a25242606689088213019c0844e0b8832441a701c529257d1fde24187f691ab120c46a4d819af63602307c6db0c1d181624686048bd31b449c944d78bd2135a6fdc05d26e137c6377927e9bd701949044de9891a3eca6cfc6b1233d338e2468ce28abb12642ae4d61890e3eaa3a4c00f0e9135162678d608feb18e46a245a78d96169a357cd9f0fe9182e357860a9bcf14e49ae42358c8208d26f2c40d262137861fd92fe9bbf00b48764501895214026ecc05d254d32a601b8ca89bab00fc84a4dd3807a429a1a1c14d06851ffe02691a28417082c3ff4145841605126e7c1cb2171372e1ff8d769503100c5404dc78c56491a6e0c03f253136fe03592ce9b7b127c8df409f807a027a6dbc06f25b136d62009322881f103c9754db18c624bea170c04b05c136ae03e92ae920f0124483458180d216026d2c4212455234e10688d29b47102411440a18d8202826cfc44127553666029902c9b2f01fc8864d8f80a645b26c0c65701fa334c84586e50f8d35ee21081aa9aef18949b446678c96175c3334d6fa0ea08ac05c90be9ad7187c0ad840304353596310936491eb189447a45998dd6166423f4d61a51213e26aec0e702e935662fd822c8b0f161c11b413384724b740994d578c82066411b4d518c9619a26a6c6551a9304648404d458b5a4262669c657085e1f925edc1a9084e0e92549c75701f92a06313821c9453133c47984fc93bf148c09849b58d72)))) (q (q (q (ReplayFast.packedGroup 6 0x36c4206820d0c663df44698749225a388a0d0c87503420d8a2f6c5ed17cd21d61b186c306cd216e21383a68c6f195495f45ef80fa07022c3c8cd11be139c2f7854c87ab10041658379a2ea1f6a195c32d1cc1097e12f90be865319042d885868303188c39487da820304943f1831f02021034988818084bf216c1eb41818302040420693d317cd0606080840d27a6060413e837906521c8419582090fc618dc190832d19360abc12f8a2907aa21543e58401106118de1b286bf15310cae1048101081a2da45a78b6b0f961004157825f217e215443c8e2686530de4080818104fa10349e983290656040420693d30fc610d45de8bc707c6107c54c8bcf0cfe09fc1db82911fa10cae080840d086a326c0838101081a4f4c12f8379055e060413e832907c6107c1b28a2907aa096c42a885910ae100443c888711260cac162863706d3030c856432b819a1cc41644329820210345b48b4f16d62cd43e58401055e097c85f820910aa21e44188e2906422d6c1b2863304b64d0c923427d9bca0f8c9a741818cfa040420693d317ce040420693d30f26326c194872106f21f8c1b48b6710ea030c0c080cd020e0abc12f86bb12860cb420f877b0656216444382ef04fa22341d3432b820e42fc90882331a2a34b40c784cf065638824a1c107055e097c51483d510aa21642008943110e1f6c177861f185521d608382af04be092420082cb10ee21f483f89470472179c3ed43298cfa0ca41bc8c9b020210349e980c30fc60da498b82af04be1e4c1ea919f10e918de6108637199528a685f8e6b19b522263a588888c6f065c13f83b725a10ca6080840d26221f8c080836919361e4c20693d316ce2ff412482af06522f5c5f381010c661f8c5b38bfd055e097c0928107205a04bc414907f110208e417a86370e9628a22f6c10704be17b461c8829010e04ba124c25f17d234f41248c3a97af097c68a8bd71842092685f810704910f565f492cf252a0f525fec25f178631bc5fa8107189a09260438248927b0abc19448758652344a1b4c40d02e64d049a783e306c61b0c0d04249a5ba04ba10bd1fb059504065d78d3917fa326c124840502020de406482af06d20cb410b41bb80ea06ea124c2491a71085e1ff836506ce096c0a982168493326c202820702021f2c201837901920abc7258847109a21f4162825b06ca0c841f1832d113a104c20c8249179d0e0615782c486d30abc06483ff040e1f2c7258847109a21f4162893d04b633541b28413249d085e20882168493081c3e58403049203241578e4b108e213443e82c504b60d94190889d23962012124c7e316922fd462a8087076e104c13f887506420da444783810f5a334c1248c6e86d3100c423887321220ab40a983688493104c440888f0caa092243ac40306ca0d9c12d8153055a42444068874993b01b40534c7f809a45a262fc421269d2ff69ab8405040e040464d837907fe0abc5fe8321065a201462f889d0f9a1f2c69e4c5f81920ffc3f1884710ee317c9414bfd81920ffc3f1836506ce096c2088c5e97bb13746e049e5884242024a5c62f09ed1d3e210874e865310046da91751c510ac661c8cd726d6195413f8248820304042108950820310149888405086a040419487e3083e4594158827f26d61d347e84329880a1f8c21a8423216a0ca2402c4130836336a3fdc65521151d3e07f917c8d17106483f888104720bd431b932a8bdb41fc2f690bf19b519f621191ca882f1fec0494411a3f60b121c3c85510b220c4443838686f31f8c635436190a2252a080c1250fc60c7c20293d302010cae19693bd27420ea2194cc9f178e107419442b184be30ec5fa8b83187a2ef49538e4a84bf106420d8bea8203101498b840526221014080843482ef3bac77082a71dd904061b087e3080a04941f1841106c605dc08080ff269a105c8b2825f04fe48347dd937f054e01b40f380ab1fae048c7cf877d017e0de47168f6a84bf30ec5fa8b83177a1f2c20082af27ca392a080c361080a0f8c1b1817b08220cac3f18101082e459412f828f26aa3d7c9c9935c84bf3c3c7ae827f27d504063f1926b17fa081c080926322ca041c082810304bd04065e3810105610cae20293d30656254220bcc7f193e105c194432b824a1f8c1b0840507c61044211841f06c605dc0bd916901e602cc158832922ca30e413f90d08653327464f8bc723e2470c9cb42b18fc649ac5fe82071936498c8b28107020a097e125827f17d22f0c4f28beb17ba1f2c20182af04be0984423889d11020ca419582b105e220143a7867c86c31f8c361836104ee004400680450d1625429f6c6090bf615aa9f5cbf501922e0a9f4c84d10fa0b228b2ccd922ca336c5e793e7908e106c83f90bea7cb0dec4235263a4d6041c5f492631786100c9f1c84d01920abc43e82c48d17107c210828f040607ec0e285cd0ba61e84345918318724df69be8ecf1fa20a8c7f153e18cae426a9bbc6dd26ed4f7e14d8f1ca7b741e409a51478c424f6a647d155001a451a615cc8f1855468e9d8804123454f7623985a0922f248448b53db82b6086a9ecc29d1fa14f5e0ad9362a7ab00540138184a7a7108421a536ba6d6335a9e8c6e90ec14f3e32987e70fca1d6c3de53cd820e326a9e5c0cb04314f2606d80c0a783100c47a47e38fc6108c9e053c785b6) (ReplayFast.packedGroup 6 0x326c6958b67083219040cc81dd0266054c73c8d370a46344a770c41521a1379e21193609ab335646f34e3d8d861e8a6f3c7890f4619fc8674d598f4a459c3188de687cf00cc1f34cb98c6208aa657c4092621323e7f18f550d3506ee23b81ba900b007c19992ca8f1b32649d58c368c6f3bb466980fd0dca10bc32b814d041a1f4c0928409213e4f4c8c593b721fe15547708d59276a046c54f8399036e18dc86790f08aab334c20493d3085e195c87f8399231603f410687d323960fd405e82dd23a608921c9c27f05e622541c2434583da43fa172cd152645093e02280a6829b45f412782d105b2483418684071dda108c61c80bb068a0f1c9b08eed084602ec3e983930aaa0b941fa878f066a004413c867f1dda194c05d878f066a1f1c0a6853f0f1a174c9ee478d8032004409280ab1eda48d22aac4230fa6049423b919307ea361c9288e07025a354a1c9c4230fa6083c8f38d80868b45f412782d1241a101c77684230fa60f0c1a283f5071e4d821a2d17d061a30e4092820f2056354c9c382e5a16a369a127ceed08464d849068c3901760d141e38eed22fa0c3421192ff19721f4c09282e50aaa1c4c9c886df0d061f1c3278473211a20143c68393049e354a3c6c78d2469201623985d303da20123c6cc8f024e1e32647cf5b05363d721c9cf6b05b90b969068c3901760d141e38eed22fa0c3421192ff1972101c3e981250ca643f4372875b0a0e142c23b919307261c4c9c885c10d061adc3e38caf0ba6323c8f2910b05c90e4e61c93b90176049423b9193222a0e4a23bc01f0032048a1c9cc392232049471e8c8f072611da71ec12505ca442c124812d0f1b4f7c78d4477a2aa0b743c7847689e7426c3c68610872702ec09286830f8e1ed43d28e3d0d8e0e4c27982e522163db412443938c22491c29f833505b90d16776842326c23bb43298eed22fa108c9068c39061a32e491f83930aaa4e4435b86b50786440c8158345246a17e4943850e868b30e405d8125205648d41b69179030e42d41a25235a16a3afa8bcc36d250e49842b44caf899e13dc27d85fd05b9155685a8f68872748348be830d187248fc1e18eed220632e421187d3024a4e1c32990fd0a0e142c91a939123ca1adc35a85df205a354c1c98555195e170427d4caf81763ac48bc8caea46b40b41244cb99dda108c05d8cd301fa195c65c918b21fe0e6428583c7251207b48f2824909963db60458cfa9eab11dc0118122997348d49ca43459eb63d9c7b68f55068a32e2921c33507e94836776917d23e3101c98851eb84ba31aa8f2c71323ca4e428e5c14d232532e66598b550b6232e28c9c78f066945f6776812522f93b86770831ea2fb10b418f517587f6188497a47e3840e08245bd42278c6605c411341dd83ba1f8c1194e2384ba1cac711516988423e728b2c107026542fe20d90be974f05645d3422781da089a891c6eb224544b60ae9362a1a3215c44990d0a1f70abc1fc8830a1a30c8c1da92f0a12f0ff43ed4a298caa083484f863311a6133c0a78a28a1231d5c74850338d7e1cfa7f1c0210036048a1c1c3b507050cee209833a8f231e4429f83349f3f17d492a4caf972a032c6574c219842335a7b5c335003e004407a4eeda1f634e25d3c15d174d3bae24986db212d0d261a4889e9dc303f4183918a82ab1e243e1414582aa05126bbc6e10d35222e99291fb1aed0c26445889e83c3078442540bd861202f217bc6b904f10bce17b83d105e539ae0d7864d232539861fd862102be086a728c0430305389e20a8e509c4703249f48e4a9b6b014c8194d2d8d6a1e8a4a4c949101a378268ac0110032029a1b0c62708060d845404ccb8096490a626d3d91fc530ae66b8d3b18431ecc6954bfd97ae4bec07b4bd7802e003407b4bcf8c86107411b4bc780821c0a5b5c41d272d0cc6198804506c502ee05d8d3896b712046e04b4f877e10d259ad2d916cd02ee05d8b3521f502ee18980ba966b10b405d47598eb247aa447cd790fb235ca402c64d25d51f8e421885687ab1cac1ea471f88aa42f238ec2b9268917b632787e886ff4c641bf433186c621d413b42b1836a06c401441018faa0cc205dc101077e02ea124ced91d9a0a7476540bb81761f8c092817d8846472c18f40bb880a02ea05ec0bd0e3d02ee05d87e302020f140be842118d609242fa93b7210203fc15880cd24fe17b463542b1851e326c402902d024a3ac478e812f27664a5441493811102223c1588bb0849331ac11582490bdb03245d74249a05a04947588eab1f3a3c747e5806f252a00440e08651210203fc9c08bae82fb1f8c1248c6b0192033468990ad175d02ee061824901762d3c06187e3024a10840be85f5210203fc9db828f193631ac8168805055e3b340979295105220ac20093811102223c43c82b11c522ec43198d148b374ec4020801701e505f67ce806f276102ee061824908422d3c107902d0bda427c05d8e2302fa2cd205dc0c30492083c2108b4f205a17b484f87e3024a0c7c07c80bb0caa133c87f93b70e3a4624308877b0b36143238ec20f2136133c9d386368177083c2f683f50e3a02ea2f6c6031aaa4edc49c40bb824a03e405d80f30576013426842498fc604041e28c9b18d62d9c1578249080217b25a7c3c502012cd60b68a298caa426c957494390ae078642181e0911b)) (q (ReplayFast.packedGroup 6 0x358c91a86e71aea1204955854321ae13546da83371b320af49658d710f0a19e433d8d6909461dac6b6855f1af21e7449889210e6a11f23c2c253088e358c3628e791ab648d43738d750c0611042fd87d70c1a0fcc8918d7d259635c46b4824d09024aac2a192350d9236d419b84a31ada157c6bc87850f3a24b4485871908fb08146b9444788821f5c3ea8253088e1a6c23e8447259e126424e84a1090235a4129844107e20fbc304804517ca09dc74191872436054401480d702254b4690d81f906cd111e96784990942111c24083e907de1b0c6b492611d1a011403980ad230e486c0fc8de31b9223c47238dcf1c654b3e70792cb84a61ae46bb48f1a3fa23c46cb52c980b6073c93552bfa14a027a958c0330a5d39e63eb87d5088239e23cac91f0f2a1cca3fcd20101251bae3ea87d30dd6164c3e0419383261fe271ec7d506b238f2917d28d245d49b6936913a9aef1f5c3ea84411aed4abe02582d90f9304e43e452a7828e07ac0e052958faa1e82941c05326e549fe016812d012149be271844ea4d7128495852638d3e4db2930d261093a128c72d52619cbe12647415259a4b2123424c8e58a4b339cc2438e5aa4ab123474152518d423a32927c6c30f4148d63eb87d504a610fc362869aa43b1a9c2a284dd089540be35186a11cd914d626e86a9205e14d28b8c6a3090e45c2907c4090449000624184dd0d5211bc000844ea41b1ae416d8274a3d71da438c82c30e6916a636885a8a3cf092415482a31f754796021937aa1b3056c0f09146a05318ac7f04ccb8c96108487f4899899e436244bc3591995183e14c860e8ae701bc021857287770dd41dd88971132421448748999132225c4979085205119ce339879ca3a700c49cf51cb85b23662886c2d9221944ee36d913aa0570dbc45950298f3a19cc92d4fd19f7a3f4414d8ece84d700fc1354cb9881232e2586c419020e18f40994b07a0522c1c28c8b0ca053149c2908ce495ff2bfc7738ef305323bba57fcaff054a0a7c8104affa0520a6c82145258a4a14ac57f4ae395c630625a0c405205610d2571cb4101122b8a5fdc72d17f53a161b5840b07d63a128dfd3c5238608da8cacde12386355a1e0c32d07824c228bec3fb043545e603b90e884834e84120516d8c4a4f2a13ec3c504f9235e15488d68e9308343a450b9882a42e25e3c13d178d459e20493d28ccf18a4333460b8076182a8afc6b526f11c761fd9366823b047438e50c785464b226f6c2a31bd921ae035886a82af10dc0ab410f80ea043a83bc437218d24de1068357277e24da206c40d234e45b41b54f058b2a41da77bcef709323c121b1c36521120d8a8a8c3ff0439445600b800d01f543c63608468a1a301ec8b150b5820e4872289c6030c1a144a2d0c64d0b4141de03e847ea083005c00680f29cf31bbc34d44f589ea39e2816c67f08fd0e8e3988f4884830e8c1209354a0570f8c1ec8364a04f007c00880f6a03f138c791501d899210fc22b869a9fc7180c306850c8657083c1954f91a5560b6427d4f7380be358254cc6bb232a1d1a0cec19d15313db635a86b906c93dae83b8bb69eab0ddc6074f0f881a45b41b3836504a6469a778c63309ed1bb651080c913550a5e3769151052d038e07180289297133c4a591cf0a193bb633f936e974b186430d861717493ab603b8eac989b31347de4ee5801e0034091459d8ca63a44217859d21fd3ab6329920f168610a43f44e958d7a118273cc6bd1ee50cbe197836a9ab33d7c7ef81291e3d251e4a38cbd1e46049c76a4cbd825204ac7584be580e601140554a9b90a608da4a3cf651e1e04b475f493786a63a52146c7d3065a0a320bbc9371536251c14e82a902ed2a6e49b82ab054205da4a3cee30546407249bc937128e0a641528176928f410414d8ef0926f409c80f829f1dc9236e3c68b650b5a2d8a445c6d10ab921fe2dd85bf19dd21d630c86171a3520ce0738936901b104c986480590ea46fa3c6c5b50b76347a22dc0171d590fde8e18e2681d3133c07490e6871f04648c5433d819e1cb4445421f997e3bb4216865313ae108c3f28d37043e4bfc19e8409265210d418b8745078e368c6ac8be4867b275c18b8eed085a326c776865321fa1d2c10f89d719321f8c61c8be7083234e463583fd0f9620ca10fceed085a194c87e875b13ae108c3f287d3043e083420492df086a0c5c1c7880507ea0e7415d82250456003c92c421f93ae0c5c776842d0ca643f43ad875d13ae32643f184230fca1ee469b8c39197a0fdc5f38c6b19362ebc3c68a9f153634e4157841924de1a6c3e5872b0c4e21fc43e9339101a251c84b833d0f32087c69080c3019e344c22d88da997b3bb421689d71932440c96f8be7197a106464d4cbd975e2d9c65e8d3890670abc4198cd69a93366499a917709f5335689086dd22bd32f63138de1108e41fc6ab8d2a993319542108d4893af2c640a6c0bb02991e368f58cbe8c6f45dc9748224829b3bb4211842d1cf24bfc3e9814d0812194c3f290fd0f5a1d2c31b8125063e48341d8884f13ae0f1c6d18d590f1a2f9665f8c391936335c69c8d131a4209fc3948799209d1e3664c8f91186e2f943c68cd5197a10641798323112a4c324ebc20d13ae0b54112933b07e939e67769103029a10242168125063e48341d883c30c6e053485a8be7205a) (ReplayFast.packedGroup 6 0x3724207846b01c21834301877901ca1c8c74f8e390d521ec6456894a8e47103c07087228ef313f42b847238d9e1a8c9c7470580ca04a446a46c98fae40ca207c4fd08d61f5c2078e630d721b243bc8e648d93103c7318e5b08d61f5c30686030fa61b243b187691cd21b743b083070a1d1b266e4840f1cc61ae472d84fd0fae1f5412986dd0d361b246c884e10efa29ca364c40f221a398a2c0c46b0c1a4572207ce5b09fa0384367840f1b66068445f891b0ae215e473245718fae1afc6b6440f800e11ac2b88e450542103a2b8c6f3000e11ac1d68d630546103e718830b1fc50eb6022806d027624ac05581f9098906860329230800f001c70040e58616143a04dc6dd1fc5001e27e81a11c9a026c35c81a10d52001c01e815309fa038412980e5252a150c9f684511c7a22ac45a8e47223a206c1d68d69008a130c8c387051bc6160474743ad80be3032072c1530fae1f542fd86090ae23a3460d854b184a30c450487290d361c1c616409b8342001c01e815309fa03842fd860901361b0c2b883ad0d9e0394746854b1862307c394927a81cb14bc85280e4875b3a1c75184dd0a96307a04dc1a10d52001c01e84fd087203843eb87d50fa6094c1d6809b1d0e13746138a07140a30a42278c230e461a6c45587690d924214750890b226e1b9471c8ea70f6246f204dc3ad034213f404d84dd0ee2308a04dc1a10d52038472e8d950136252a1d6c1a10d52001c01e80e10faa1d8c1d686cf0dfe49ec48a85430a9642cc297840e875b1d8c0d086a9000e00f427e846b01c21f541298e8709ba3044503844f099222bc022892104ee0af48f48e251d41068600384fd01c21f5c3ea825303423a2435f873f0ec60eb474386cf24f6150c2a5840f8f423a321d6c7d70faa1fdc60d41a1875a06840038153075a4fb423580e1081e1bcc2628c130a8e152c74d440f800e054c1d693ed09fa11ac0708c0f1cbe152c6098a09098a305c50943ad800e13f407083ad081e280c6078e5f0a96304c5048c1714263a7a60bc7d70faa094c00586bf1b361a6c383873e981f137c60f854b1d5237242e08ea29407001c1d6840f01c2338c8b892bf1cbd103e3ea924e875b001c0a984fd01c217ec3048571081e180c306846b0a1a094c30187d50c1a1f5c070846b0d86280c71e850f06160fa43e983ef075a30d462387ad0f660e9c6074a038b9617245018c11182e1a6c28f8c190eaa14321d6c6c30fae0eb46b6c2db0e8d0eb63e98e9f075a405a207c543007a1a8c228809ba16624548b8400789fa382400384df1849001e7048d7d013613f4726800681cb1b3c3b89278800f03942a180e11ada002c6cd86cf000e103a6b6cd6d1d3d397e754800b1b41039602780e51c9b13746124e3385b204f47c047f78e0e1fda04dc09b1c1136161f085fb06ae07cc4988187027a08aa4a5c03924dd026e6be8dd109ba137c4a5809a8ef31cfc3bc8fe294271ae472e8d9c9297013c072c6b91cba03923fbca130d3503969d78d9c8137137c26e809b01ca38cc6cd8d4700be1fdc8b840e58ae6361204dc4dd09be0394027846b098a13240fa894b013644246c2ce331b0a01a4207409b89be1374027809b014e015c2078e338016384a207cd611b35026e95e804f0bf6026c342840f04ed252e02785fb25d2061c0c4840f1a29039695e846b01c2111c1ab86bf25d23aa46ce894b098a13240fb893101ca061a04dc3e10bf6026c78780d50455000648a8913216644740004dc988d63f8a6becdc91afa374627e8c249afb137426f8dd10016360a6b6c6cf000e35820e9c1d32045359e1b785750db1307602f802f181b07540494c03a05e1b3c8ce494b983a304c3cc8c02926301141ab81f3125b34540c44785922a169a0d0c6c303411cee71c87ad07d20fbc72683a7053e0ddc60646798fae1f4c18193d0888f013c94d41a18faa4af49f687a081c3120407081a121ae111a0d0c1a10902180c33c8d99246a4aac36e87130e76252a33cc0e1088f111c7028d550912380227ec60d0bf613e400584f688fb1cec27e41a19c1e111c0708d671ad2125473940e181c201b430184470c1a143a070c045088e120405680e1087e1a14346827909020f841f7847d24b24b448c18e7b1cc6120c74340e18902011405683e107de03843c286791b6903862408045015624b400f80ad088e0f841f7825308fa486c0fc80e101ae068413940e1808a120430683f101560384496c04509020fbc3048253005205443c2c481008a02ac223847d1b320c6c3898785125a39cc2488e86925b128c2458e7a8f0b39dc92a8e9288fb11f43c28e7709063a0a3c2c497090a39ca23ece591cb6122c72f444789020fc430685fb07de18241298441088e11f40228be500e64b3c875813d027613f406090d7005249840a8d1872436054233cd18d25a1111e22392cb090219e473186f7a1ae19ee30685fb040a472c27e4679888e120425384a90cf219ec1518e5b04a61b1473c8e328cf7396c91a86e71d1648d436486f724c619ea37bd0d709aa366415e8915123e19ec37ac7190eca1cd233dc2051d1119e6223844109021f5c30683f30c0617ec129869d0dee39e48918e331cb60fa41f78db5255649441ac855f074e39247aa8e9c88fb111c96584811ae2358c6cc90d708fa1bdc34f86f51ae61cec61f447d888e))) (q (q (ReplayFast.packedGroup 6 0x110424284971ff11cee220843f0e463fb42458fea8e6b1b2c931472388823fec240868d0d0a1c4421f872320b6121c8344723891a120c82f47078c9e184237bc1991ef51bc632386108dd7110421f86eb1fd612347f846eb890612647fe46cd89423bf2364c84b11c2153a361c4e11fe519ee0d789288cef1d5c28646658fa6192484d44538a96114a1c8c191093222da1c5c3910715160648a891f125e1cd433b879c8aff05740ac8b808afb30145bf815b167515ee03892188ae3016409584a7012111d602d84748a271dc460c44fd8d4a1bfa23ac031039e0a94049440f881235ba1f9c6a912950eb61d68fa30afe40021d6c57d0af63ea20a8c1511f0615147c641518a92151c7fa40e18286447a04dc483115a2f72003c03f08a100167048005040a384c00292350136001433d92b523961bdc003860d0c0603840a883f3075a2d8426543f3800a19ec95a86f70c0617ec33280050cf605443b98d37163a0fc62908d16875b1c8425f855f1a8e35c42708771111e34620a8c0e10e421834301815101ca1e020a8c00501c248d40a886e51fc5054600280e1246a1b1421f87d504a6389437840e1800a19ec95a91cb0dee001c36282531cf212c425a8d5b075a351c6b88d5f09c2103a003c721000a48d404180e1000e1bdc38384cb0dce1e02003c0e1010600146da8337246a1bdc33d92b5075a001c3b483f109961b9c0a843f18dba1b7c3718eaf1d2e394c71f81db1289001e07080050cf64ad41d686f7000e48d4362843f04a60fc404dd2cb01350fc604187d70c1a0fcc30185fb099639e4891873b1d4d001e00386f301c2020c002923508ea132a1d6c0050d8a014c2fd8609273103860029235000e12f407086e9075a472c33d92b50baa157c3b983f109fa0a8c9148e4089fb1dcc6cd8ea309c21f6468c43f18fa6310c62087ed186d0eb600280e10d8a10fc3ea82531c4905463b887691d410386002800709623f8a003c6f7000b1c8c002938b00fe144a002c1510e464b2c0028e0901c2001c73180330d52137422788af11b20eb43b98530875b1c8c96580051c1213f4095812d1b724abc6cd400782a2001470484fd01c21f5c3e987710d3e001c71882a30bd21e1448982e7210a37442708d911cba4abc33f86c31b6639b46ec812b1cd21d843ec831d15cd001e70481510ee21c8c00284fd01c2137495890b3122a17a400382ab1c5e38f42bc86cd1c861bac2c0400781c200140a88e090ee222f495840059c1213f40038253000a1ae49658e59075a39f426e8fe30fae1f5436e8a770d350eb600392cb1cb21ae470484fd01c21f5c3ea87d304a6002c36483ad1b2639fc26f8a770d361b7c3838ce91d0100160038e05000a054627e85711c2500160a880051c1e380403983f12716144e8cc83010a251de60fc80ac8e4b201490e43f19c2a382426e87710d3e0fc46fc45819c8217ec30485691c6a15143ec8d0e87e313f436883f1081f0a8461243f184a61f543eb84410dce1a6c3618e0901c20fc445b911687e3038401e803907e222dc070844b0a86103c2a28da11bae1de409e8930881f39246c28dcc87e301cc25c921b17ca04f46c1400582a2110470484fd01c21f5c3ea82531ae235d46b1869f0ee21b9c21b84dd0d361b0c6bc840f1a8e0fc42bc8915122642cc497852f013e112c0028d4f0f2a19dc1f78d5b05b245dc19b83570f36357c150858087e30fc46b8440f8ee21a7c0c890b3122a1bec1f8c6d11ab60fbe03f919882a3382407081511ae2358c36583ef1a8e20140c843ef8e9613f4957851282a31d2c207867f07de054470043ef80e618345f2847f027638820a8c0e11c12103c36181510d9612e41f880e11c121fdc39286090bf615a426e869f008a1da427e83ef123e42cc8f4819111520af46d08dd704e638cc09e8d851bca03e2392c72524391fde70484dd0d961a7c0708e9b0fee112c402d0b307e11fde26e84370d961a7c3b4871901c2169c48a90b30f2a0014297440f82a2011413b82d9008a09dc15e869f1c1203842078d9109c2169c48b86f4881f011413b82bd0d961a7c70480e109ba1bd448f83f1922a15e20a8c0451c121da438c80e11cc61aa426e815104ee397415e840f1b350546039804508820fc41f7860904a61b0c3fb84b902a22f94014813d02251fde7518e091cc6137427e85fb0c123a4c2b485451a191ec603788408f0b0a8c02e85a88ef339147248e5511524af46e24725a1661e12391c0071c0919e689290a5221d16062c08bf313ea1c9448545818e4e1cc4502890a881f42bc4a540079c1237249628006875b1f5c9c14007881e001c26e84df075a1d8c27e80e10ae23a7c6ce8e5d255e1b0c6dd8c0303410eb627e846b0c1a180c36487791b39001e6e4840f09fa1c8c00386c91d3e1aa407086791c72160495787b11b35001e3918dc909fa11ac07087d70faa0f843e983ef000e339426284c9008a160418383ad00da04ec3b080a70cfe17640fa880504f1001e6e487230cf213f4364800708d6183430187711c760a8c1508d731c9e0eb428747238e46372400384fd08d6183430180e50fee280c49b92af1b160a8c1508d47075a363249bc3f107d236b46bf82a305420b646a58daf22ee04f449b80f8940711ac306860327491fde235860d0c06366c3bcc04b05b21f2428747238ec6) (ReplayFast.packedGroup 6 0x18b49708a0920e9210684093b710811eee3dd87b70d35282666589a91b49281e31e90b4940b032410b882e938b4d8c4e28d5693f311cc2d046498c92108c3f24943928608da2a8c551043527a63169348917b18840af88bc8653066419449c591c2215a4dfc75d0eb61a6a1cac49b0a19028e1ca8eaa813b028c04e802893731b3c35184870df526ce01c8450935f1a8c02e82a3258649aa4d4c0b9009200524cdc49f2549265e01d86ff24f624540ae8fb4800f1ac42a380068bdb07242f6498ba0163dbc0958ede92ef04bc83c821c92df13ec6c78fc292db18ac33449678c7a2a6c33049618dd20c0c1c5829092b71f1c14687c0802b0054841440f802a103a206c0150819256600a91a685630054158488d802a22324abc0151c49245e00a93ce823f005408f47bd802a1ef2420c0151add06de00a81b682f300540bc47d7802a40d206bc01501ad043e00a810e8fab00548a2469b802a1a6a014c01500511f2624d8bdc8f2b1b4402e86a5054a00c43ca92370f92024c1da922d24a51f2635291ae8f2b1b4435282a521891d7e16f87c88eaf01746f684fe8e8f133c86b46738d4219cc91c4723825644aa385c1eb0b2a12c42b085e08def013c81b46eb80f608f41cf90c28d2f011413c4693a75a19d2346c0691bd11a1602384628cef0c0c85b466596860ea414745ed8062016c04945e3828e079c02188348bbb1dac1c845a9861e02aa2bfc1db1dd515f6038921a8a1b32a4897927e89ff01748e944f786024e6a176c2ed00c616a226bc13d23650f660028df2829f052c0a783d920e908660ad8218888b108c2f642c9816a37aa071c25d0591036600a80d901c5035600a91e5005203540c144438afe15f2220c8e1119d0f9e15283e6887f17ec30186688357107c0d543a3877e4392167cfdb20320bb47b7425f859e198211ac3ff228d06ae1df9292804f10746ab4023810e04ca00ec2090f9a107412f401588820054221801d0a1900560d58a9f002a18b4334801d8356191c54f401583562a7c8148a77004e0c640d58a9f138a177431480270d0a007400a843f004603ec2f1877d233209dc11a80cb09ae111426e84ff0745135e00a868504ee1a4c3a3802301f610fc7a484f709ad08d600a868504ee1a4c3a3802301f610fc11a896f12b6256439884f68bc70c7401345dd83563f8454f44ff9e7e3cd414e8f2e89ef13dc27f829d2062137c79944ffa0c6137c7a844f7a08e137c79c44d7802a008c07d868504ee110421f8a071336282450b89f925ee033c7a88f411e66367c7a14445802a1a1413b8fc3087e0e8c22282c31446138c822829d20b9111679b829d1e8d0e8e5038a170e6227e219ac53702b6135c451423592ae008c00a80f512de2584349868512b61d1c06783a28463056c7c241ab8356009c33b8abc83571fb455b410d89be1374793402794c608c43ca87230882009c00e8443087e199432481ab066a11144df89af132e146c10489a90a1e176c2ea85cf01fe25dc4d987d7037a26e411a861d1bba3e843208537021a2152222c1ab0f2a08c439184f70d1a1a1422287730eea1c3480944f78d1a1a1427b8a5f0e161baa27bc9e90cca009c00e85db0baa173c9ea898b150606f4547815b0ded06ae3ca86490cca08c400a8023122e10bc6a686290c5603d427b81ab27aa13fc4b6852314ed13fe5398a831316259c065815b1e2513de3ea89ae888b1a4c342873f066b18ac27b423194c608c43ca875f002a008c7f0862b01f61a4c34287410fa61924222862b066a401a222c6930d0a1d04221843f213613fc70883358eae2abc51a872d14f908c63af86930d0a110c21f8a050f2a199420484230ebe1c8c00a8023088a178c2f285dd046203dc11281f7086908c63ca82310c9e102410684230fa61a4c2208027002a110c34b802306220aec28783f5066a1f249a045e38cca08343e986311b46426c32785e2888b08343ca87d3088a1e54332884114261c8c3468685088210fc2ef864f0e1a1324220844316c1284e3468685088210fc052870d09912106391875f002a008c07b84090d1a1a14220843f0e1a284c26481f504491d7e18b87950e46298c34b84070ca6108c3f28aa9086a2104665875e9553174496f91a894c72aa45318a9e94271a343428441003a005421f8a1294c71fc455b4a2d9fda407c803479595521e5455b4a138e1a3eca19ec3ff067908e684e8238940b1d047784117822e462a475c61b11d51d7e3298441003a110c011875f0a191496583851f0a49280e24a8ef4888b18c490942318c9e110422281af046106ae669908b0355245e107891693eb0a6c7e148eb8cc223ac38e485390a619824a5c419232925160cd90d88cef110422186530ced24de20c9164926341fc85a492f8ca61d8428849178fa64f8245ece610aa34c4c2a848ad88923e0a447c7991f990d1e13f8fd882a305447c3430986120d1a1b3c40506cd2106013801d0732475a0d5c68d0d2e1f1c3e1842f0355201631993588fef122476c4367865a0efc1b347d792ee26e40cc899689f34dfc7e844f78d261a14221843f09ee13e416f87408fab26fc29189568e471a14391868d0e191996106862d0cc91e76793876f1e491e563f58abc8eaf1d5c539873114591d5e394872b14451c8e3918441087e1314531473b88424702391c7230e76)) (q (ReplayFast.packedGroup 6 0xa6c01886b7001a01d403c8fa9200239d480884bd237646b42338f8f2036150c0e481431f290b067d690008173091480a82bf1dbe0a6c018805d0d6e387c16080b9096612f480090111cea3ea42778f8f00a2051c213857524da44ec96d836f1182071c861881b047a194493f859f1e5614e4483846914520612213c245202a0afc76f829b006202e42599001097a404473a8fa9058213bc7c7814700ba386c70f853d102249fc0498f2b038e2c0448391630382109c84f453d848a405415f8edf017212cc80082c11f5913be1229015057e3b7c14d901100ba48ba05cc245202a0afc76f829b058200c402e86b71c36387c56d89ff025a3cac02680b92582119c232802909de14f4308864d21de40047d6881110be024c58090112376157c7c7860b20350b0635b848f094a400493e9010857f01b409d8f92848b1d5c795804d017204e43ff90170ee2091476f806d057e120405542bf80da04e4026829d0da21a9437f89131f5a303c80042458eae3cac09c80b90ffe405c3b8829d0da21a9407f8e191c36387402e8031094e1e542f487851fd22454489891b05ce434c842881911f609a491b809305820afc1918413113e431c4498605070640040c78079086209123abc0ff1c3238746068edf00ba129c09692a90ead3036036813b008e304460984bf1256404414e9001091a30347f481ed0b4a0eb4335865f1865304e02380aa981b0a74368860f1f823032608c047027601b4607c4b5015530367c781e71f513016252900a9807126c8054bfd9fee2f6e241900a8deb1b6c03585e310da22e491b8d672275169e1558ede8003428480c86cb1fd20a9c7e790eb202e1d942d384bf09723fdc800900b000226e22d3c2a71f9e43ac80b8481214240645bf91cb1b32169c8058f2b057a2454270891f0de92dfe80886f31fee2dfc2624b8180e2011448b41cd8d9e0a741508fcf1fd2011487580b11f96405c80d8fa90a8a23e481188b9039a42cc7c783f306ae3cac16c8fc896ff12048058b7f1fb61b4414e82a11f9e3fa487580b1202e1c9480d4b7f80e61a8c850938b20320b9c3b586cb07221bec7958915122624e4859892511521d447c7871903e6405c7f4800b054e3f3a5b0c4dd17ba22bc8ef88d9131614c25a1c50d07ce3cac59dc9a91f1d2c1e03a807907592c060eb81d11f1e26a47d44ae787861f1255ec033093e4882008c011001a070255bc04524cd218e36e86b9243d1aae27086ab04ce218c8f5456d85564ada033c0670ad91eae00287aa8433188410c46f7800a1bda229c03d08a52abe15592c88deb1a7c37a46cd89321b32554c63d1c152a7e00292a09537001493a485b8c52216a3d8c0430f610e8e20f83a2951f130c2be41a1891a0682135c6b104d52a1600291da8d2f1ae434b438788260e1a1bdc41306f52a0e9db91888713104c1c44157807a055a2b6c2a10ad929f622d8bfc94f30b6c7c84a6f880238a2534c0051f550e8615283a0922f0014939483f8852245a06cc7b5107e084c108847b01b200a422e911a947f193c3dd87e4946330fc3f78c469457149c2958c1884b314e42e589f884af095c12c87d308460fd2512c5db0cd5287e2908f2293eb032c4fa49a5934a032450f4a2187f623d250ec4311ebd27d650389ab820e42724c1c1ed03f2168a4bdc5cf0cd5251631e9100911f063c2c2485b8baa444a3e0c7c1146228ac3948a208f831f04555872d14f11f06398872b14dd1bb655986ed14851ea624c92648ddb1e6454241bd84aa006c0128259037a216c0e04249a3ce09247eb829b1f8d0cfe2d88944860f021c7644175867e44440ec90e2824728440ba8123024a0954009825904a600840d480f301ee0834319841f081232141d2909f0f624dfc6fe41a984aa094c78d8f1d05323c7a0bac12302ea36246c387c082eb0494009802101e6083412a801304ae006c12c8253083e10241e183f5014e37cc6fc8d5505362842091ca110186049434382550026006c34c825302464dfc37680a7268205d43d483070352033451f8a6914f2097444741a98d0e1a643d4820d143a289451887991c2e107c204909e8247048c34a868704aa094c0d48fbd189a0b0c7f2877f0e8106a61e181a892e727d47e941a9819a0494009801b014e107c21981a9010e35546a9909e8353030c4b990ad1305048e0928013003606a409183c3014e25ec0438d551aa61f0620f899c8247030c092868704aa004c00d869904a63f4409180a7268205d450e87a9144a28c43cc8fe68353049412a80130036096412981a91fa22f6c05341a9884e06e434782550d3209644d581a921160ebc32b87c09357083c09280130036029c4bd80871aaa2676219909e8ddb1bb44ce80cb14420c1e09280130036094c12a937f018629f409280130036094c12a937f01860a6415383071fad1bb606680c913560494009801b04a609549bf80c30dda29f67dd82a11f8e0c1e7d78f93060e13ea376c0130036094c12a937f01860a6415382c31fae3f647d78f93060f170458041238186049412a80130036094c0108c4d1fa23ebc7c98fdd1ab23f7c09184df060e2c04376497392e603244bd4a7793820324517438386460e0a539c07500fa492a07ac017001a03d2531c64d08e6423252fc1e1278928d63e5861f1141288e325896c942f04641214a138812) (ReplayFast.packedGroup 6 0xee0ba84b100a600bc7f48081202a3e3c01d86a522220a9c869891501c23b7c8c6901b0dfa03a47d48dcf03963f6c96986ef205503a678286e710c503860178fe9010240540708fdb05161e52070c02f1fd23e3c04090152222219c40c81751b563ea4353847480a700bc7f48175010240547c78e1b0d9e1b4436590011fb6406425887ab1b56365c85083031f9e3ea42ba8edf216e444402d81c902860dbc171402f8102405401780358d9e0fbc800402f82ea020480a8f8f1c36387c01a8fdb01d23b7c070802f1f9e014c36292710f56245c72e8277200201dc03d8f2b05a212547b78fa912c2049c0e486aa81c305d401a8fdb01d23b7c04090150d4a0aa41de9199203208f407084b12002402c02f8de8847b020480a817501d208f2070c0351fb605d40748edf077a466480c8081202a0aa40708f2b06aa405c38c87650d4a3e3c01d824b140213f448a90d3121a182c134878320360cdc36087a6877b020480a82a91f1e00ec03b807f1ede4004302900a81d3011c25f81f924cd038601a8fdb02ea3e3c070901b231a3b7c14586770bda48cc7d48f6f26ba13da070c0351fb605d404090151f1e182c42f883b01c203a42408495200242c48fe8d9723c23ea2070cf8f0c16434c48a80811e62405201ac081202a3e3c12680351f9e0a741de80e11dbe0174280804d1e561bec2a4901a8df714040268f2b049a00d47e78081202a0a741de80e11dbe0174289867782ea157c04090150d4a3e3c01d88131032434c48d88fb04ce1bfc15e90170ec6465a2a4c60b10ce2064289d27f2015140612680351f9e020480a829d077a038476f86a51f1e140480d89350c1514060409015053a3e3c01d81750d82157c23384b12016400412286051edd03867c7803b02ea011c25f918d249a07e492280ad09ae280480d8f6f1f52015c795860b016a03821dec1750102405414580e99dbe011c074428b81021a9c80a403582ea020480a8053006a03a411ec6a71dbd03a624081f9015a01cc805848d200100d602993af0d8a09dc0ba8081202a00d41518edf097e449c8d980e921ad00d602986c504ee386c13c8a69275e405c72e8f2b255a406c0ba8081202a3e3c01a8edf097e46cc18d8513201500d6350805d006a1c04145891312360dbc84288190512024c048923305ce071c0e481251ede3ea411e81ba82eb020480a8f8f1c3640441de8edf0952152480081751fd20fbc2808fcf00a64ab43d5901b1fb61a8415192228a03020480a854920020fbc80883bd1dbe12a47c786a5055214049118fda8a03020480a83bd1dbe0aa43528549200205d47f483ef1f1e4044254802f216201fc7d491992716016c80c83012016262c8ad43ef8da21b2c7ed83ef203105d62a490010102405480883bd1dbe12a47c782ab0a023f3c3ca8fc102ea3f6c365836f0cee4062280c081202a40441de8edf0556152480084a91f1e386c3d58fdb0da2140440c891b234219bc80b876305b6402c3b59159203115267c79011077a3b7c04090150952017c2a48fe90556196e8a08c1c8a93020480a86cf1f1e40441de8edf03ae12a40178e1b0cb63f3c02992ad20361a842a4907d204a0a8c7d48fdb00f6245a32dc1d711ad0ef680883bd1f9e1d5c8008081202a1b3c32d86a51f1e1d9c7f487ff117e246c38086fb053a3f6c8508863a03220de3b5900a8fff020480a86cf008e23e47d48fcb02761e1680581a11edd1d9e1538fc08eaf40441de8fcf01024054023865b096a1d5c7f482a718351d5e03980ab027602b460d829d1fb6428494c8d9715ee260a32dc0810b0240521ded011010240541de85818946402a1ded011077a400425a8766877b43ac80b86c51cba3cac3ab804704f20cdc13b82bd0102405434f8f8f0d9e402c3b883bd1fd202c480d85490b02196a1dec7710d9e1a7c0ec86fb122a244c48c891f223a226c8f481a120323dbc1858fdb05420ef23b3d0eb0d8a3974955919b21ad1d5e270900a8e8f44f47ed47238abe4aaa353c4a7201502e63da8d96810302e404086a7250a4a2a355d26920311a9e35b927c8c0b123c39140818172020476f85339c3e386c28a91cc8103404405c8f8f005e075c0408f6f00b2020c805898b094a023c40a88d903fa40048e487630cbe14ca0fec059011e204488e913d24d23f6c8da901881033e3c80881d7005e02e47b78059010602047d4807d00f640047ed84931316450a040cf8f2022075c01780b90106063c0fe8083202205947e784271fb6020414d84b3180a2cf2213cf6f00b2020c03f9001075a262c249920682cb003404190111ede4434795812702ca16941d6813f1591059688693af09664a7c955874721cd02e67c780b900ea01b403c80771f523b7c8008fdb0392050c01784271f9e05948088b0709261814894913a82cb003417b8337238a0af49d79017097a46b495590d710c6406c2a184d520321a9c3b3816523d2248441b40b981723f3c02986ab202212f495590d7275e44348cd46ab9c3e386c05c8fcf0a7a400454f8fdb1f1e0afc76f802f03ae124c9468605a21a3cac02e85e9811e04b4805453d80a612cc877929f0f6a4aaa05ccf8f0172477c7ed40b9857e3b7c14d853d200212cc2859019201602e409c8f2b0d562b1c80b453d8076402c277c6db057e3b7c14d80b9091e4b1a213c2bf1dbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b7c01b900b0d4a00bc028806d048a04ec7ed80a70f6242840f98fa9203200043464053805a3b7c01b900b097e4044240803120021b3c01788f903423ea47b7813b0f6100ee01b848100624004367802d1dbe12fc808803b1f5223e445f891b201615e4102901680771b140168edf006e120401890010d9e00bc0288e1b1c3e051c03781e721b602cc01d8fdb014e09dc13c835d024a1f541a883f5073e1bac7558f6f05ce47e201dc02d1dbe00dc017814703ce00ec80d86a100de1204018900110d60a840298fe88077159c4344031805a3b7c70d8e1f0a2a12d401b9014805b386c70f803b202a00c47e780671f5200b4800807d0a7900b6017803b202a00c47e7929d1fd2386c02880671f522a6c7ed829f00ba09340a391bb2022076c12981531c32387c70e8439092602047b780751352005479580b3017e00b46ef84170afe4b6c40988110aea15dc40e9085237a0dbc1b98371038a082c11f916b256a1354805812d01a2034c1ff82af07ad02060188fcf0076405470d802f00a2019c7d48a9b1fb61b6c94e8fe9053e4434795900b005a1812033c02f007640548dd901100623f3c94e8fe903b6020c70d818f0402019c80089411fb61bdc03b816480cf00bc01d9015237600c47e7929d0106063c10090111fd2076c35b80511c36387c259853d0d5e4a7c844846700323f6c80d8543053e0eec19b8d8f109e060a018c02f0076405435b80511c36387c03390010966119c2b285570a123dbc805802f00a200ec80a8e1f00ce40043578fdb053600c48dd9011094a44d480c877d2391019e018802f007640548dd90110106124c033829b054a3f6c7f491df21e63dbc7d4898b03a2109c0fe4067805e00ec80a91bb2022124c02f846b0062019c7d483ad03a21fe2033c0671fb600bc01d9015237640442498031010643cc03d8fe903b6477c7b7898b03f9019e8058031005e00ec80a91bb202239d436d8fa90c0a3dbc03a84ee807702040338fdb007600dc3798083005e402c26580950ac24ad47e7408180ce3f6c01d9001006e1204041802f08ae402c04a8fcf0102111c03b807b1fd23dbc4c58fa9034244a49d1409580ce3f6c01d90010d9e0aa401886051ede01dc0404067806e028422b8067005e02542238fce812b402c04a881912360a8c368803709021dd427e40a1812a206448d82a3006e120401780a120361a849294095806e120404180951f9e13fc8058245131502560338053005d019e15186d1006e12040178fe90f2a3f3c12980df01723cac16c827b20361a8491c806712263ea488e89a90902020c4c5913d012a40040ed84b12021037e3688037090200bc4088819210a246c0ca92391f52406c0a380a104f6213c94140b980ba1204289403b80fe00ea040c02f00a2386c04082ab05523fa448b8fce810302048cc9018810300ec8008083006e1bcc265805f005e15848058de90da61a7c79584f5202d00ee01b84811c36402c8cc90190d961dac3d58fcf055200c427e891b103215c47b78301271500de01780512112406c01d8081006e3b7c05c8fcf00624a5c869891501be4c7480b86a70cde03863b8900a81bf02e47e78081005e422480d803b006e3b7c018929721a6245443289330682150c2b086730952404205cc0371dbe038412a802f2112406c040803b0d42014470d8e1f2556435c2a185610172404480084a903b61b3c811907d16b23ea4016816b02f601ec795802901be363a01bc0e1005e014403880371f9e1b14955827902f602b201bc0e920220384040803b005e422480d83410326150c01b886521a624cc48a85810ce500de017908920364a5c01b823c832700bc070803b00a24c7480b819304ce08f65e38f2a832700bc028931d202e038401d90d3122a1cd40bad0a1203103a6070857d005d03860179089203602043508fdb01c215849558fcf02ea019c3ca8fa91dbe079c0744175805e03842b092ab1f9e3f6c040803b2112406c0ba8edf092a00c480092970e16217c7d49085032905d67ed802f01c215849558fcf00a24c7480b8081007607d40748fa9032a21b486982671e5604f405740e980a2119c343814700de03a401440e1a02216040704081805e3fa404080531f9d02060408fe881d3014487b8749221102060408edf0d4e038601d8c1a8103092c01d802f00a215ec8f6921903e63f6c7d4805700da01cc0578f6f200210e409e900b1e5612340d080b5006e2cf445c8193236d00ee017803b1fd2014c7e782a9053a3b7c2bd8fda80a71b14223403b805e014415582a705423b7c7e78fdb156e1b14955817b04f100be040901502ea00bc7f480e900760aac15382a11dbe3f3c7ed8047231a2adc36292ab04ee09e403882d70b520f04755403b8076400407480531f5201a4070802f1fd2020480a8f8f047a406c2b68dcf1dbe3f6c85090191bd2402a11ec0e9007640040178fe902ea020480a8f8f231a157c76f92ab092a30744308fce81d300ec800802f1fd205d404090151f1e120425f8edf0556017c32d405380a603860ba8081202a1a943508fcf0e46406a029c03b200200bc7f48175010240547c7856d248a3b7a01dc053005e3fa40ba8081202a3e3c70d8e1f096200ec7e787ab25563f6c2af855b0aa60a8480d86a11b9e3ea478286e70a1240641678f6f00c6402c144876b1239) (ReplayFast.packedGroup 6 0x405c3bf82df063d01660178fdb0daa0a6c0168ff70d6200cc12684370d661ad480b901b0f9213743b48719115622bc45a890b1242201c399879704d100ee808802f1fb600dc7e7900b005a3fdc2e0877d202e1c4c3e484b7058222aa01bd0110d7249f480086b9005e3f6c02e802d1fee4434795900b025a069480c876d11a900c60178fdb00ba00b47fb8033053e00dc018886f103222fc6fd80932022073c7d4917f00bd00c60178fdb053e01740168ff7006600c445588b5103637ec0499011039e3ea48bf82c0806300ec7e7802f1fb60a7c02e802d1fee00cc04180651ede402c4c5809100623ea44878109089e3e3c26e81e9202d00c60178fdb00ba0a7c0168ff700ca00c4800805900763f3c8bf90111b7a406c95e8f8f0d26050435484d5202e0b6c90240658062400401d8fcf005e3f6c14f802d1fee142c80590190daa496c7d4910d22fe3cac80884df07e6050480b81e91f1d00c601d8fcf04a600bc7ed829f00ba00b47fb803311fa36fc8de8fa905ce0dbc03288c1103600c404980911f1e071c092804f028e019c08f81ba80cf020c4c54065805e1d1a01dc02f1fb60a7c02e802d1fee00dc1f38f8f0076204c85990d30a2e0af4029900a80bf44f480040599fb64064167928e80a700b47fb8dc109aa00bc7ed805d006614343e48f2b202e0124902875f203244d47b7403b805e3f6c02e802d1fee00dc1f38f8f053e0ec401980831bf611d4049809120223ea40e3814722fe4004805898b1686004c0de88350aea22e489d4037805a300c7fb403189123072017c02f1f1e00b47fb80371dbe402c24d805300623fa41d08fcf007600f48ef910d1ede3cac02c80b509be023c40990b3103a113c068867102ad014e8ef898a806300dc76f90f31f52016c0168ff7093600ec0178f8f007a023c40990b3013e406c0298f2b112e00c47e74053805a3fdc26f8ca9089a3f3c2a183590f4900ee01b8edf005e3e3c0ea81c91fd243cc7d44037805a3fdc0178f8f007a386c54280711f9e43a417380371e56477c7b780b52016137c09490a1203200ec06982c3202e1c3c24084bb0592400201dc4df0d62208440f8923115e47ac654901709021c3a01bd1df1ede010480580370076400425d8bc680773ea4030802d1fee386c5428fcf0d621b8c459836f00e200bc7c7846b0906014c80884c30ef200ec0564053875a41da01dc02f1f1e1b8c0ff803b0986460c80d4037808200b47fb8e1b150a3f3c35886e3116601c40178f8f25aa4004241893903de404401b8dd2807700b47fb8483013e00de455911d23aa05d2017c6e304aa00b470d8e1f005e15d401b8edf151e01c44598043250e40448748425075a051c0f387b11b6e0e6c014810f21020ae42ff85f50c020fd4060822101aa0d7c8844037a01600b47fb8e1b010600cc24d80371f52016c01d8fcf253a1bdc95e8fe900ee406c0e7898b0d5a023c40990b3089e014626e84df202e002c795403b805a3fdc805849b01061b5c80b877316c100de80586e304aa386c0a390f300f647747f486f705ce01447e78037200245fc80881db007600b47fb849b00660164095839501263cac40880491046485c01440379c3601ec37b8fcf21e63fa437191dd00a2051c0168ff72016126c019808304aa11ac02f839516863cac7b7898b009200dc04884c7102607ac41a402f805a3fdc017929d1f9e402c02990e92716015c03890011dbe122423688b9216600c63e4803080a700b47fb802f253a3f3c01f90f31f52014c76f8a8f0af6404424084bb200201a423688b92166449480d831322bd014e017929d1f9e00ec805812b005a3fdc24d8303203200c426e8bdd0ed202da01bd00b025600b47fb849b00c900be371802d1fee3fa40178edf006e477c7b7900b1316126c029805100cb2b6c18a870f0606306480b87692031014e0168ff709360164019938b23ba40047d481cf240d00de0178edf1fd2120401b9001096e4e2c808805123be00b47fb8edf03b6402c4c5899b071a205a01bc481005a3fdc0178edf00663fa4371805f006e45e48ee8fa9039e262c9034037a3be3fa40178edf00a2120401b40519c36387c1528fcf009e471417b82ff06a2424a01bcedf00be00b47fb803313164804048402f84aa01c402190e905ce00bc2b981470f62120425d8029024a044480080b31ede01948fb846c805f01c487486e31166109470d8a851f9e3ea491383a9005e120425d900b200201a401b403ba3be3dba01bc02d1fee11b445c90b317ba00c636b9016805f010c12a80710dc622cc199802907d643a42128e1b150a3f3c5479011005a3fdc70f8703015a0c3c0179001250e39ac3eb8112805f11ac24285a5182a32ac12e8c56805b00bc80a802d1dbe0afc299402f806240040168edf005e00dc240803b1f9e014c45d882700a23dbc032807d00de079c3d88939024a3cac05a810b045e36dc861857506de019c7ed829d24d9019e01890010d9e00dc24080511ede00b476f802f00fa1ec4092900b00de00ec7e781e712723cac05a91f905ce019435290a10146019a03ec02d1dbe00c4028807d25223f6a03ec031005a3b7c01b84bf20220eb47d48053117e246c460887100763f3c2409001005e0a740ca926d124e3fa41b7901b03e60d6c1e34067a03200046f4405180763f3c0189001005a)) (q (ReplayFast.packedGroup 6 0x3cac0299011249a00ea029c02f1fb6000c80a80511f9e0a9c7f4857b1f1e428480c803120021b3c0168ff7115222ac88e88f923aa3ea47b781ed21f101460189001005e3f6c0228003202a00b47fb90a1178e24ec80c8f2b00773dbc805876b0e0900c60178fdb1b2e15d4377929900e209540168ff7000640543518bc724ae47f49c58f6f06de0474018901100763e3c45488b5100e01440228fcf22223fa48588fa900c241da028c07104aa499c01481af06664d4a01dc0430ae600a40a585a280632f1c9c5811d05fe0b9c8fe836f0dde495c7b78d970aea01c412a8003202a15f42ca8f8f1f52050c03080311fd223c40e58333034600a441e804521a644447e74031978e3cac05a802d1fee00e421b8e1b170246cc7e7812504961ff2017c003202a00b47fb86d1005e3f3c022803105423fa405890eb2036405c01d900100e602b480581f90e4a404201dc02d1fee00bc7e78003202a00c4875901700763cac1f988ab223a01141508fe923da3ea436888f9202249343c2403b805e3f3c001901500620a847f4802d1fee00ec26b813d2002073480840318062405c0178037a1d63f3a018c02f1f9e000c80a86d1005a3fdc35180310dfe245485983f31e5600dc800803b827a2f9201bc02d1fee000c80a86d10d463ec4018c00301c24052017c003202a0a740188915005d00c60168ff7007e000c80a829d2166434c12888fb09aa0af401b80310e8a405a018c003202a00b47fb803f216600c201bc003202a00b47fb803f216600dc3b18003202a0a74368802d1fee1a8c3bd901920164e741768f2b1ee23dba01bd017006314bc805402f805a3c647fb4007805a3fdc0019015053a3cb2001c02d1fee00bc7ed80031dbe00c401b8fcf000e3e3c01d81f300a248640578073027a402c8008f2b227a46ac6544051805e3f6c01b8fcf00063b7c0038f8f007607cc018802d1fee12ec8059001227a22e404d90b3202e370465484d51e5604f42e3403b800e3e3c01b8fcf0062000c76f802f1fb600b47fb8fe905320144808803b0976400430786f51f5100ee01b8fcf005e3f6c7f48299000e3e3c01880031dbe15cc01d4051806e3f3c0178fdb1fd20a640018edf000e3e3c02180310986461c01dcc091f51001e0178fdb006e3f3c01880031dbe00b47fb80071fd20a641be913110be404488e84c30076017a003c02f1fb600dc7e7803100063b7c0168ff700a2404400388ab223a014c25d805e80a700c401b8fcf005a3fdc0289011000e43542a3815300a240440178fdb006e3f3c0168ff70d6200fc018824d086e1c4c3b1877d0efe402c80c90170cd6197c36a871919da14d447b856f01761e0c6964051805e00c40018edf005a3fdc261836d09ae4934389900b0efa0c543bf810d059e13ec64140378062000c76f802d1fee1ae4022920b200200dc80884c300a23e3c02981f9016202b4388901b00da1b7404f8f6f00b3171480c405380063b7c01b901124ba3ea42618031005e3f6c7f483ab06ea3322028c0031dbe00dc80884c325ae07d418b80ae806f000c76f920b20024b5c1298031005e3f6c0168ff70b5601447c7929d257a00dc80d85750b4a1ab42a2913b00de051c3d888b901ae42cc0294051a016000c76f920b200200c40178fdb005a3fdc89e88b9216601440a0405393663caa01bcfe9005e3f6c0018edf2416400436d92d70d2e102c018802d1fee387c95e901b0a8a074c7d486d91b6e497c1954031805a3fdc0189011092e402a018c48100623f3c35c80372406400201bc02d17f900c601b8fe9090200b47fb8031007700b47fb803f005e3f6c14c80031dbe01cc370917f2436460c7d48f8f2036072c0a1854b1f2900de24080031dbe00bc0168ff706da1c4c01b8fcf0efa135c92683150efe0c6c80584fb059e3cac80b84df0586312201bc02d1fee1ae493e803197b64002001c02d1fee300c0178fdb005a3fdc01b800300623e3c01d92c51f9d00ee02e86b105361a4a018c003006e00c47f4802f1fb64a747e7877d00a600ec2e0901680a71ad40d2403b853600b47fb86b10b5601740198e1b1c3e406c2a28dbd157a375445588b5038e074415e82c3210a206c4038fa91e5613fc13481470092049419b818303120c7c110822305ce0c1417e8569050e0fd429d836f2599000e80c8003202e1c640168ff70d5200bc7ed86d5006e00c47f4805d0066093421b8e191c3a00ec94e8fcf0536014c80d85451b7a2af46ea88ab116a0744842890b100e0a2491b878704d20bac87d88910705014e0178fdb00623fa401d929d1f9e406400190170e3200b47fb86a90daa093421b80530f06242c45587c92015014e1ad8d2c807700bc7ed8037005a3fdc00190170d523e3c33a805d0d260a6c7e7910d1e5600cc0eb88b5103617a2001c0370b5600c47f4802f1fb601740168ff7006600ec14d8fcf253a002c90682db1f1e3cac19b83590a8e075c80d856f013e22c445a88391036000c04780c9078a2d1a01dc03700623fa40178fdb00ba00b47fb803b1f9e4a747c786930d5a406c1ac920c807740648058037005e3f6c02e802d1fee1ac43498f8f0efe1b54019850d226a3cac7b782df0272014c50d831e806f00bc7ed805d005a3fdc0199011006e3f3c14d900b0a1a3cac01d9019226a3dbc09c805924fa40041ef809b05ce) (ReplayFast.packedGroup 6 0xdc005801300420c5c01d87c1080a102421980fb007a012610f8041954a1fc4559403d8d1e1a1c12a869904a63f843d186290e1a1bb47a9905720da419481d904f20e60a643ba888a8077002c34a868f04aa094c18883170f82384412b8761002e10fc7f0909f1f3e10c409d8aff141e28543f58a18802f005c34a868f0d0e1a645518aa10fd62a5a01bc00b062e002c34a8687063a1d0201ac6950d1e24bc8464033890209541298df71bde381c6a984ff1026205485988d91b8214c46ff816109661dc4706402f81ce467a016ca2d021a1b0a00bc017157e1fbc55540178fe21fb4558400b80160c6418989690d2a1a3c343825500261a640108035191e00dc091801701e600bc01689a521da2682016cd87005a10c40d4402f824609544e689cf132600cc4e9401792d2002c01a86990d0e1a54189868f191e00dc204802f002e4c1401d810713da27c43f689e2807728e451d87ed146d005e12a82531eba3d6c00b8299143900de18c8313142a27ec4e5820913ee0abc20081070f96048c6d38da913fa0dec4238e4b13321024017909f143210c485f83871ebd00d6508896900160c64210820f0026008401a80f314ee00b201ac421041e0954009840922ce427c30183d91bf243fc14d8fcb1aa900ce064827f1e3900c6205828c805f083420482568017002c552402d9b1226740d4400b80162aca015c7f10299002e0058407081210144b489c1145e28447118a42802f369c6d4909e801f176c889400b92d21fac3f8814d1572095c2fe9214800f3664027856e80071be404584ae8003000c80a802d1fee000424c900a8003000c80a80012016001c40c891b19d5001e0078fe9000600b4003800b0992402c7fb8edf0066000480a8571155e3dbc7d4801700ba3f6c377830123b9005e001800b005a001c26484cd1dbe003c7f48ff7202a2abc7d485950066000480585711ede024c93f81c703aa3cac0de8b3a801f000c005802d000e13248058ff71dbe00cc0009015006200d40078915123642cc40c82512562064404884d5202e3cac29180491315003e001802d00623fdc0008f752029001e000802d1fee000c80a86a3000e405c805877109ba003c37f87a90aba2454489802b007a00fc79590b3210a3e3c7e7813d05b2112c13d8fc920361ec41ab85451f523fa4808819503ea3efc7ed400f8006405436886cb02ea3f6a003d0eb1f9e003c80c90a11fb6001c00190150da200b47fb803f0002002c00b901b0cf2404425c805e802f1dec38d802d1fee000435d87150e7e0af426a83ec801f00b47fb90eb1f9e00fc000800b0006405435186cb001e499437f84d5122a244c85990d3223a249428b82bd201615747958041027a3dc45eb80f71ede00848ea82ed20023f6c25c86ef11663efc8088293084a19e46e982e720363e3c3a886bb03e6178c38b869b0f160ea2007c003106e4052000c00b0006405400b9017000240640078edf106e00da007c02f1fb6000c80a8e1b1c3e0aac1548fe9001e3f3a01bc017202e00bc7ed800b000640540168ff700e200dc7e782a71fd22dfc25c81f92002402c49c8f2b19521c144558f6f223a0c0491880a300d23ea201bc01721d6405a017c003005e4052000c003202a00047ed802f85460a7401b8ede8003000c80a8e1b1c3e000400790a11f9e0aa476f4017801600b47fb8003202a1a8c00b8fdb05460a741508edf1f9e3fa45bf8045016207e425c892b203640048058f6f0ee213740d0870511723cac85982d922ee114c1ab8f8e802f002c0168ff7000640543518001002e00c47e782a91dbe2dfc03890a103f224e480c8f2b20161d941c84017801600040168ff7000640543518e1b002e466480c86cb0eca245c0258f2b116e0fca000c003202a3fa400085a6802f000c80a802d1fee386c70f8017001a01dc038807f1ede3b7c80082ab1fd249c401782d905a23cac4b0805907e500be938827304ee0d3433f868121960a4415d838a801700bc76f803b0016402a007c6bf05b64ebc13a800f001a0d4c1a6829521961a2415d838b051d002e001901505523f3c1518fdb00161dac3b89019202e466400693ae801701448008003202a00c40168ff700661a8c1c889b91e56245400590b30a5e405a028c003202a0aac7f4803105523f3c1518fdb005a3fdc3518e1b1c3e01fc6f8919905c240642ee8f2a807700b47fb8003202a1a8c028900100760fbc380403b80a2400401d802d1fee00bc76f80330006405448a891b2166206412884d500a63cac805852f0ae2405c7b7850b20321b2c3b58049805a3fdc00190150d4600d4957875f24d63f3c02489971f1d014e0019015005a3fdc48a90b30322402a028c02d1fee00bc76f80031ee6405201dc02f1dbe000c80a802d1fee014401d8f7320010146805802d1fee00bc76f80330006405440988192166246c12881910a5e19bc26a8f2b202e1d8c16f87448077402c7f4802d1fee00bc76f8033000640543518571155e3dbc7d4850b20321b2c3b587010722245479590b30076404433a8dfb1f1e3f6c12a89a8807700bc76f8003202a00b47fb85951e0a365c3478fdb135226bc0ea8f8e8017000c80a82a900163f3a01ac05d00b63f6c8588fa88063000c01a9014805f306c0189001005e3f6c0019015005a3fdc0288fcf054e3fa48508bc72032))) (q (q (ReplayFast.packedGroup 6 0x42405c80b50282050c52c89ad0b5e18b4033811113b602cc4c24143825604dc31f80b9016a10dc21e81430412053c46588cf11ce23840b0862d00ce32144ec81530b5e153a0b0c0b9016a10f421c89a7132a16bc4478cca829f042421b843b09ca139c394814e828704ac09b863f0f9a042421b843b01d2050c46584e509ce053e39880c325ca26f418c899e828310dc21d8a7b138e4b9403380c313de139c10480e9119504ae05c861d205229d2084c0b90212187c55a4109816a29840848fe0822302e421b843d08723214204815325be153c46e88e701d2160c10487b313a9042633585ab02120442091c0b912ea25fc0af81ab12f9047e3e587ad017d044631581110c5a048c33585ab025629fc53d86490cfa1f2c3d68161017e257c320811e825718ac088862d024619ac2d5851b0a3a2aec32484230cfa1eb455689651a9a1f2c4f38641017d04460698a9514da146c33e8a8c821318b4315812301a6044431f864314da278428e8108822304ac0c789c3017210f421b843b0f9a17cc470854f02be04dc05f87ad0172150c06981110356291209bc0d3152104ae06980d51521048e10389ad0a3a0502074c43d08761f3431f88a2817302e454380e9157504768148a7e81d318a490a40bf887a10e409140b981a62a4409b80e9017e047454380b51b46298409589eb0172263209bc0bf138503a605f80e8823b034c31f8643136e019c4f040bf817e4c1c54340bf840e1f3406980b514c22a444c681370c7e02fc4f58ccb031e2ad431380de821332644b140d58f9a18fc06f40d381a6326406a40d3821219ac2e8814f01a60354084811d0c4a081c33585c9087a10ec4ee816515161f3432188a3108e372c18b8a26829f042408e8625040e19ac2e4843d0876053c4ee816515161f3432188a3108e4f1454441658cd617242e889870872192488185970b26293c0cb8fa2829f042408e86250cd617442d58437087a153c4728851131a03540848d6b046a0c5c519411f9932276a08ec1090cd61724322896d14d6188421b85ab087a17444c2815b0a9e23944288d6b14f5035606a896a82134c144e140f78c3a139c220854e81ab053c53a80f7023a19ac2e885c90b5610dc21d80d5130e047c46288cd02ae26c497280c30212139a0abc4370876032c31284e681ab19ac2e885ab086e10f430e816511c6153c0a992f9138603540ab416581ee047433585d10b5610dc21d88c911a2047c27380c301964b944ba41618a3a14a4538411d829e04740b0851d14f5058605a8a64823b02d433585c9029e04742e885ab02c2260406c9305134d058605a866b0b92053c08e85d10b5614744c280d9260a26b208ec11d14d5055e310866b0ba216ac21b843d0a9e056c4c7414f8c564c7a0a5c10713bd050e21b843d0876188c39488a48283081c10489551932265206fc43d0872037a09ed18b0a16167201dc4cf22a614e41098211007606b423d930e807700ec014845d0ad504de548812b8b6e2632094c5af1521048e03c92ba823f10dc21c80890959047628e8a5a82232a1c548863f0fba1f3405a8437087a10e421d87c514a61ecc2c188e911be22842a782071cde054c4e192b923fd03863ee836f01c1043e3e28000821b118c230800d2059042e924854e8213188c54440fb886e10f421d861d0b5e1394220854c81ef02d453040f388e6438205ac0b5156903863e287b3000102d633580e1016a27ac074c067138503862ed85d50b562a1c06c898c81bf01e4474858481b3189c21b843d02b61b246b540d7a626451a06ac627086e10f42a780d382b62632068c8df0a9d02ce3208209087a10ec2d88a350165030621e84390f66162a059c8e9016502d633585db016a263205fc641017302cc477885d004d02d62e785d5016a2a442d58641016623bc42e8199016e2a1c3098209087a10ec51a9215179e2b0205bc641016623bc42e820900f20f4c6ab40b58b9e02d43208a90816b23a42d58a91016710f421c81990b0902c604383b903c902b604381e3108a04d2051c0cb135642d203cc43b087a228201bc07921dd00b60168036814332fc69087991a71027e32a84cf0c66012404f83e907c243fc00a9074813f08340a78610813b3e7c334409b813633fc3f88d0a81371fbc3f58cfc812b191c91e409383e20e641e34091826e4ec2005c00b147d023e00580d88103002c4d4407f8016027203ec00b137d01c600587ba80df002c504406980162102033c00b14250056005801480cb002c2074061801635da02fc00b08190176005901c80b7002c279405980162562029c00b05610146005888c809f002c4ab404b801620fa024c00b023d010600587bc807b002c0db403b801605e201ac00b11fd00ce005869a8053002c01440258bea43fa010c66b1fc212e4925401b8c8e3f8425b914a802f47d400b904d05363c2200bc2a9053a3bba009c4c30cd5002e00586950d0e004c00b83170e81005e18e800a8027002c18e804b002600f401d40138096005c21186530fca1f4c00583110042095400d82530092491c09e8139006a472400984550b32476471b80411419004e26a81250d0e004c012869908ce298c2a0803323b10126024804b80421a1c009866d1fc10086005831d004100de0868f20804300dc01090292642012600b85fd04ae00f620280488043) (ReplayFast.packedGroup 6 0x95e043808901362b8a12ac5a108f61f520c4c4771dca0622129c6090f220fd209ec2b5027909462e989f8849731f4648815f17250916254849d1de908fe2df896680bb1c2402e41eb83d62fba11eccc71a5239845dc4223844608f424387f6847b3ff42508ed284473fac7f884951da101f63ae807d0066117c13886c683d707ac5ef42218a560fc2105c30b0415084e5898b230f322be2105c32d075d00ce39e8739006506b683386cd140641620d3c1ad034d060e06d8182840b2dd42dd8d2683ff341c2248d2483fb4c549aa844483d71e645e641e98bee41d20d3c1a70051079e59187f11639076e5f787f117d9075e59281d58fda2c8a0e9cbf10fda2fba0e7c5d3005201fc9ad41cd839a2c9c3f88b20839b1fb43f78b1e818303045b887f116ed03063f687ef16dd02fe05f80c08397006400681888293010c496401f803e052495941bd91b634aa0ddcc7f2641068e00c847e8343359485f418381d600a20bac26304ca01e20a0c3fb0439047629089f4806b34c401a831302ea00d608e90290069024e2ed8662806b068458b8035063231940c18d10806b068408e8035162e050468880cb0126324c5f08107029e147433585db19ed050608e8035034208540a084210c962c5c32493571b02199c3c481430cd64a249e9840701f2068c79441a197564c1408e41318a4604c205cc0b92159050e65d87991a3d01e60a18078823b068408e8d2a836f42d40d7d1c3105d06ae2fa9106823b19f408e41a9a7ce4f020d1c1a3019a032c5c541a398b603245d041a181f634aa0b8c17101d6483a0cac4bd0f01064e414882b0d1621241e588f4806b00d469841918196053a03cc07911ed050e03c8800806b2d940a1803482f7154c44c4133811204ca01ac129205200d20bccdc7263a430201ac03502522eac1898d11162e4f04423907f02f619f40c18be3063205e20c1d3c1109a21f40b58c9482f72c5c06584211996063c18c80f908063f8433586290b56347c0ad90d91e260ec44a8818682f3312c85f8c68806b00d40bac42d028100d658b8bab0252050468880351a5e024e9e0884d11a2032c313852302ea32545f185eb014500d6065864909da1b946d28ccb00ea1084107875b0cd6024c3a280f91e4e00b43ec80351e5105d639484ea805b00b45164093880e10d41cc90cf0686024c86e8a6906d505b630f8799212d05ae1578a6e82cb10540b0c19702af056c8df414fa0f62a020a1d3050251050669987eb1a5d04c60838131105220ac83f88cd25fa42d209ec4d3279104de191880c825304a4695412b8f4a403a094cd31023e19f407d41238202256a08fcd31023b1fb4699411182a64522084cd3101f71fc46974023820e106401140f78fda34c203dd34d051e01ec12140ed835643441d140e99dc2440206fc0f11049001e13992ed000d03663ad800a81ab1eb49b0403b8b9a18bc01d40d388421944069873a81a314e453184cf0e3e020488240b981ba03b4014409f8236027a03cc0d1017201e2068c0d11569034e04090fe81a32aec03c87f10cfa2a9a060d3b5009102fe29f81b302da244205cc7ed156901a6204842100d102de0399276816b10840128c8480f301e454e40b384fe0e1203cc0b90a86034c05a8079016602fc54a89b701a202da05fc0bf016601e408480b90182272431692e5190a030c0a9811d086e10f421d80f6818302e42a180d3016a19ac06080d1a6361782060c109017e19243d680b3017202d421b843d087210ec4d389c70c3e40a433e89ad137a1ca427280fb1196233c3cc88e7118e23844d18589095a153c9ab81c912e902fe0598079017202d42d580b70b5e299c4f489a6816f02cc03c80d3152a27a44db40b38172034c05a80b314ba04a4059807901a62a5405f80b90c4210dc21e80d1016d02fe05c80d302b6057c4c49357148102de05980d300f22a5405a8a5d021210dc21c88c5095619f454686f9141502ce03c80b30c82030405b80bf01aa06644c840d580f202cc06080b70c8202fc0cf8a57083e063c05c8621040e0f0c96f83db1582047c1d440bf8172188410380df0f962b0205bc641017218841038437087a10e432487ad0b0602fc47487cb11be02dc4c7854f26ae057c52340c1817202d42d78a60816702d406089d9264e02ca060c0b90c4201e40848437087a10e421d85af018202cc4f9864913de1eb4814867d13b6279c39484e501f6232c3cc88e713a216249ab819b12f102ce03c81090172108406a80b3205232649a78a7f12e22924065815725de45d206ac0b5027a042421c8ff8818302e403c81090a8602d421b843913d6030452b813d205219f464c8a55149a29444ae8fe120b21ca406584f125723d22060c0b90a86034c05a93030bc219aa059c0b9132203645604079817210dc21e87cd026e18fc05982070c4203a446e811100f216bc06a80bf0a9e15340c787b302a6057c3c98ccb13aa0d9c4e840798c7e1f3403c88e9017202d44ec8ccb031e035406085b114964c0c4c04111826e18fc3e680b901661884103807910aa03a442380b5083a355c08889811c4e3984525932f14790446059841d026e18fc3e680b90c42081c03c88551aae03a446e88c3042a042421b843d087216bc25680d5017e153c041818f033e1eb40a9815f024607ec1e28a44816740a409581370c7e)) (q (ReplayFast.packedGroup 6 0x2ba456840ef90fe03ba019c4cf006503462e580d0800714a400140d981b24cda070c57501c100160928004801f18b4007402b8ec600aa0d2c04300690246036809082cf0ffc5024155838e110a09ec61b0cc104762dd896681df16e45ac403d807a43fa05fc4a1135d010e18c80428157107c5a740a7880e108c53484348087010c0f3407d830e3e32022c27f1fa9010e186800480772dcc3f68b74800b00ec18c80052786298c23982c3008a35ec2e9820503b6020c03e863d098a24dc22b852b01b2010a022c319000a0aec01d93c314c60c2c0538c9d01de116402284fb0e7a170406c91190a56010a053c31905860aec53180ff27861d2c053813d03b614ac5038859110e0bcc13f8cdd2206010a053c31927860aec16080870586298c1858ed51d9a06e4295827f19b901f62e0828c80770c640538d7b007628c404d81db0586149c0458b0c8077029c32683190e2600143e9910303fa00ec15d807d052602fa03ec423080e10d418c8005014e19343e9803b0576108c3f287b70fce440c0fe8713078a1e9403e811d26a202aa08ec64d0fa600ec05fca790491029e18c80bf014e001418c80af017e0694107811d1aaa1ed208ec6590bca0c640ec40bf815e193418c8713080e108c88187e701b207f421a83c704de092415d40a78136149c09e8a30809332943f68ca2808f311c3f68c44808734fc3f68d40800b011c3268167000a0a4c0368473008635ec8b9404382ce0014149847300da011c99b8407014e093c7728043084206e421a83c7017e130c71691b90dbe012205fc167000a01b40538ee5008e093c0dc934d266e0c6412840498f86055484a400582ce011c99b8319009235ec772800523be1c4c2e98a31017e13e410182f702e6047205fc0490632011c99b82211af628c4002816723be3b941e282f7034d00160b380491af611dc7728047266e0c642038a3125be4d34124937d000a0b441e2843104f20474341820d248501260239337063201241678a3080930c6405f816723be011c99b8407084206e40248435078e09b45188221034f25cc76a40bf863202fc08e8167008e4cdc18c8407084206e40248435269a0f1c13682b6817f059c05f8047266e193418c82a504ae0aec23984cb0992172c95a8248817f459c0dc80bf078d059e0238319034e059c38941a7880e06b418c80471c42069c96f82711af6183499b851108e606cc5f28228835b069c0238167015d069e18c82db1af6047416d8319008e38842fc9337080e4b7c115827105b20ada0d2c2c1011201c668087f11a0d011e038850b080e011c6bd8ee5035a0a4c036910b275245540d381ed034a17044da41ed8ba60c6432684c523e245848d284690a72096433d859e834f0f0c1e2843103da069a0d6c071008e35ec772830b0632142c10285250e2607dc129916108ca06b41448c1a84a707dc18c80471af632bc08e41f7863201c42858047040a1c4c2928d7b08ee071c185864d07860f142188ed5200a3f4c0fb82a3146107de3e987e5232607da102c5d3056107de1238ed51c0e40147e9849505ba0a8c7d68f231022377a023c319080e07dc023931119a9011e0fb807106160c64283850b040a02bc03693a9014e093c77280470842459c26285cb04a628c4110826284a7193432c87e50b1e18d415c420580e20c2c285820523e207de038830b0632142c0fb8cd5040a01b41278251844208a688c8a30840b0c6410284cb0992172c95a82b6840b0c6412b41f7886201c418583190c9a101c88187e501b20f1c13781f70b821c4c8f9820500da24ac49c80431d09081632687e50552165c87f82d683ef0c6415d8221223107ce68487ed1a0d002e211800a83d31fb468d40d9884603620b8c2050fda2dcc2dd8d24827b0b240ed407180e20c6416d8d7b023901c618c807122c206948d2864d05b6101c0b8822925be1e84138892904fa09e415d824904ee07cc0f4898280e3193416d81f70fa6108c88187e50eb61edc038813d05c1069e1298250827b0c64203820d02e208a41fa934f027a069c12992cd0f4a0944907871308c60b6416f86c6856f0924518425588e6492c85541f786320f9415b82b505a60b6c6bd82550ec211e4372811d080e05c49078435034e07dc2d2425585b60b4c12a82e19af60c6408ec1db05c21fc45da8ca3023a346a170cd17194204745d94255856a05c49078caf2156069c0fb81690bee095216dc3190e760b5e15d82cf83b60884164c63d0582008c161cca30fe23282160cb6d0fe22dca15fcd250fe2348a15dcc3f0fe2311215cc7d30e0d0ac626584c70d6e4482154c4730c9a132c667937723c50a969c5830b00ee45ca14cc30b1d590a566208b852782308a149d38d1af602ba0d9c64d06321c4c29585270a4a28ac5e98c87007642340838a7927163da2024c64d21fe06cc024409b8cb2026c68187ed1a090a36260806d22aa13ea13bcc4d04ee0a849b442779f8e0a647eb403380663a92131cfc304c60a9c14c904884c7414c14e903e84af098c06041d9815e1964060827704ae3b5a0e1c1c31d863b3c0ec8ed6851719fc29642899fbe3b5414f8fd2850f0a947e1427b8422433207ac0f5015109de2dd85bf19e61fb46784271a16e4d3498a828f26aa4902134c63d10a6281a133d31d217509962ca924a84c7196429280af1daa) (ReplayFast.packedGroup 6 0x44c014813e8537091414d42a1854a0acc15082ab1ddd0ace826829f1e110ac618e821e848b0ac412281228563125c25184a51df10a9682a8ef30546410a14dcef71dfd09065e18241179506f60e391c703790a3631f828c8407215419c90fa814b02942ec8202852b0efc1968f6d0e1a4de436f83a28507327c66d827f18790a0669d87c51842000212fc621065a2f441b281530f261542034c19700d1090612e8bbc844316c486c41f79126203208ac25d1815016e853805a80530454014407985020a0c03c40b3912a02ca0d6c42921ca4a4c0d687e882c7146c0b1418188061e6473090a3030107a61fb8dca83c71e947a541e1942e04645398f9f24ee492a08fc5cf098900f6328803c817f02fc18c8b67017e0c4c5ae831d03c24c145a581e3023e2b2c5968b511b96211c44083ff0c4a106c157823f02621cc459b8da501fe25dc177829b1689078e5a5864315962d4485a8855109221e46e5816b165d0786982867d169a2d4c598829316ed064e15781f682ef1e6445e414fa17e35940b54131819e10446e54123a0ba41a424f8f00817f2d9c5ae80bf0e8a2dcc5b687290fd6048c098933d16e904c607c8f27023f047c06680cb1651048e1888b75267a2d445a5833d1659047e56180cf158902fe5ae8b6d16e6188c18b87290fd602fc9728067267a030c1868123167102fe08f830d017e2ce45668b311b4a148c06580ff029d02fe20384ed084619243a58acb086a48fc59685230e524f04065884d029e20b4468880b01fe04d427487772456020c37980bf16664f1c124411f8e52188c186811f02462b340658b30823f108c5658b51023e2cb2091cb5302622b3208fc1070196064c4ef4069844222540744031806201a40884117876a07846f0405f80be211a088c031021707a468e40b589be136408540a7908e239c3fa405f91ce1f7a029c84704be212a018c111023e0014029803104a21024210820f01fa334c8c585550dca02f40914031a2ce10841078659062e04a431c85b5016a195c07e8cd3236215549db86e5073200c400890c9014e017a05ad1670762185c15881cd146219840438905108602d2029c111023e185c00282a502ee147c3f881e3022e18e42da866112062124029811c822f00d46338bad022e0cf464b41e38fe2147c30b8659025218e42da86611206241442488430b6a0c5c30b8bb503ce37848b68cc302a6098c15d81e319bd05de088811f000a05dc12086390b6a185c08e8bb31b96212448186610a4232640f34241993200d20bbc11f062e0adc32c8005025216d431c86170cc224144218903109219640028111062e04a42da8407054a03f466986e50842083c08f86170572079c091829507d60acc0f18cdd0482012c1318041077e0e947b687b102ed0ac62908c990399044608f82a50562076c0028109033216d431e84090846194c21687e5058610d43d6841907620ca44a18111057d0ade29081e685630a9408f82b1000a042408e81db056e147c21682c30832355c42a88491b962eca15bc1990b6a185c15b89668563001408482b10a420c5c0f342b990922ecc6f08cc0856f106415ac42d05850ac60ed81990b6a185c4b3841905530c3416142a5823e09420f0c15903c10a4e2018731055e08fa08fc67d023d0a360cd87b30fbd0a2612e827d84fe3eea12fc8e1040e0cd208fc319000a185c102811f0b6a18e418e81d7008e148412f890884f32ed43f68bb684e31e6489640f781ee34d2136c40b065500c615a803108b5098e2038041077e2f42105c40700820efc58141e595a6372c57540539b962ed2020c7d308160cac15a8429065a083c940826f04da01040298e9104160f3a0f1c19b02f902d60f281e302a6063c05a425389b6153a0bec087076e078a002c005085a05f2056c65918e602b20bec17d04a30944129420598f21fb463b417d86260012074c4132695001607480050cfa0b0a074c049000b21d400240698cfa095a002c0e9000a010c0be4005800a01a468e40ad98f600ac63a406981d20014102804303ae00ec63c81d30a420abc06684210ca2098c5db916700d243fc1d88171031e02b4023426387fe08fc3988d42840b0014074804303ae2aa463c40e981d2081412bcd1b04ab1fc468b420581d20014102423f9b96033c10b41f788021cc43e58dcb019e211c4268361113a21f416640e9863a03a40eccc9903b5047663b87f118e103a6002831d04a6193c21187e50f5a440c160841901d207dc15e82af0e8a08fc20c8cdf03b234fc0cb8db10a3e047415f423f857a440c32784230fca1eb407484050c7a082487e87d30f961cc420087f11c2233743ad9101032e215411f8849106201c46e5832117660fd417c80bd04a907de0fb831718ed07de3f881f681d318f412b8cc301d2337a12bc63d0fe233740748cc084a735043f88d42800b00140f4423f8a3208fa002c00504a31fbc3f68d3e84430edc05940058fda1f740028221084219440349167063a00ec0b890ff06320ec40eb818f18ee311429080cd015908862ba87ed04a609441104253862e0692002c221000a08a409280f9143d09465f78aa918ed08a606680cb171908863ee831d03ad081633e8d1c83fb440c66e41f7862e31c20f6c67d1a85076669f833d176906ce64c8bc8835b1ba48ee41a7834e032c0668b88834f)))) (q (q (q (ReplayFast.packedGroup 6 0x1c07d802e80b70c8c1288423062e0c4408e838f05860fe40ed820903d200bc9a3864f0e961f9407487ad03ed00be6988007863a001c12840298aea19642ef802f066e0b043d282bf02b23e643cc8d3e800f10b4003805b063a00a4160810b0586010430d894b03b101060208cc080330b04084810b0c36045a003c0bd00321fc418e802908464d3c04c831723a2042c0ed82c31986047420c833d000e346c32984cf27160a64287409988464d3c00c87f119860c741c781770585006618e8251063a108c9a78cc1063a080c96f82c31932076c20c8317023a0aec014810b07b60f0c211934f0c72097400392e31f7a34fc0cd818f0cca0064006809903160402003c31d062e4b7c08e82bb0052042c1ed83c3269e18e41d383a50f5a063c0538237057e215442480ad02a602940388713000e09da101c31d19323284211934f063a33040bbc2bb03b605dc08441e984ba0abc3e5841306460ecc99c87d90691045e2da8116814f029c7304177876605da098c2af0261066e20c87cb040e08dc10191be82ef106415241178336045a09cc53702ed039e64081e918a100a6994831d02720c741288029063a0c442048423062e368c96f82c3269e1d1408e87a502120b2415d92ff04fe039c68d8cc31a7e0974396902081cf1fc40738cc0840317d411541e586460ecc20a82aa82630ffc09840a38a46028a0c6c7f1031906b620981ac83ab18849eb41bd8f1a06f20e7c61f04e103be0778b3480b70cdc02d404f866e013a088c1c7022100c60e38030803f084400f41c58bb211548be814102a6030c0e78e990d7607120e7c5d91d321c7c29d87a280ab16ac1224007a2ee4ba46c7827304ea3f240038055001a19fc9ba40dd844e42b406e81ce82270c4c65140e78fe2345c6918c3f0e6209743cc903a80ff1e6468d402f8b5a348a014c83307ba20140b4822701ce3574089802900fe00ba0c5c20103f617640c5405580aa4b9c11141cda1be4e220e2c607217906de5db87b3173906be0d7921082fb3db43884171a6823df48138bd7038905860f28b0a826704cc19b831300b504e601882c082670cdc02d842d04a1042e5d987f11769042666e87f119bd03661ff821722a103561438fde818312847f740ad87fe186c10d405b80b600ec33e82c081570ffc11f405b880a02ac02d405d880a02aa02dc04f01a200ac12c84191aae215c42181990b6a016c128809b063a075c0be804680b719f4018857504b2066402e862f08461f4c01881bf1bb6194c26793370eba1d6c02d87e480bb108c20c82bf01aa0ca2027c04f000a0c7401a404f821200160278005063a034401581d50cfa010c0eb8aa90409001602784d500ba0012027c04f0416034402e80ad02160c740218f7d0c7a09e410281b703ad02b633e805da69e108c128404f8416017418e804e813733843f68cde811f34943f68d26809f034420c8251000a4ca488182c1011e013c15f408f81b21f4c317808f02723512027c63d009e1fc45d9816119b9013e5da8cdf128a21544248317009d0176068809b000a034420c863d0cfa02b402e81d7007607cc0838132815b19f40eb867d015a186430a8d24815b18f485a8859110e010c0838005083208140b8916f02ce1d2c9e181f28137097c0218005083218f406081cd216a041c0568859055e221c17a874b2786026c099c5270265097e02184190c7a079c08e9347216a041c157888884b307540ed420b8056076c01581d58cfa074a0d6c2af266100be319802f01ce099a0b3c52704d10406389917a81a30b0c33e80488057034401582c281a32a4c068409f813e3252068c02b0091027e3e28001194a1ecc64040418fe2330a015cc9900822be4020809f0cfa330c32c802b1981027e0208051998a1fb466140458caa1024469809f13c901060208045085e4d3a020c045071e0102027c23518ed0106022804f00822a4c1604041820206942da842f0cae4edc8d88043057a2a4c20287d3041e196401884d500a2133c0b383bf0082098c10581b1035a0a542b187b101a244e414b937d1dae3f1484c8fee82cf00c42da91b10cae10bc3e9865915060b9431785df1dae021c15d41019526079a068c5591131013e0228a93063d011662f8c99009e040413c84050cb236c40689167077e05c42ef804700f6011467041018fda2ed43f6840501a2459c01a83bf01ef038466f40d181a20012069c7b315f903463198c8501a608aa027c04f017b0c74128404f809e044401d404f817a075405e82510fda18ec30d8215007610142678319040a0b4c1ff82af01920b3c423884d1092013c39088e710fa240c07b82c50b6a096c330852703e63a946928537051a337c1df825e817b075c01d865901a206940948251040a013e417884d105a03241078421080a040429381f314c64f0c23980ff0ea61d5405e804f025d0406417884d105a032430d894d026a03fc0448a6303e50346267861b0c7216d40688205055e20bc0b3884b1092238448186610a4e1c840f98ea51a86186c3ec93d71a4d034618c825080bb034412c404f8202020c02e804e85a731dc4178bb4859f0abc0b341f783ee2212166c32308260c22164c4090c6d0ae61bc82c6856f3f0c99a896e8567133c31790e722b242ea155c19f06fe42e2152c32304fe389c0cf837e81c7038c8fd821c8053) (ReplayFast.packedGroup 6 0x11432a8a7d002a0892012c059193200d405284210812009400880eb040243fa012cc99006a029442780bf02420164033802500f645a422d803d03b2075c9048116807b102401e8147002a07a4100403d80ce00f4907402588423e74204842100b2009464c8035014a08342e1808100ea32141a185fb05b9019602c8c99006a029421084090022234c12181ab21fd009611580250bea4eda02cc4211f3a326401a80a5036206d48c08c99006a02940d881b5017202fc033806500b2483c0c191850bbe070c1df812a80b306d40328c99006a02940d880b9017e019c08d805902550096112822b21ba009200ac42113ca005487f403d81e2036c21080eb007a32143188125006a029405f80bb0257177c0de80a1025507a621093bb0305079e01180fb1ad6011a0abc6410332055a002c005174d02fe00280be8143001405041e5800a1f8a05dc00501750786002936a83b700145a441d9800a2bea0ebc00515e1074e0028d12838b00143f941b7800a2e6a0d7c00519b106960028b5e833f00145bd419b800a2d520c5c005196506060028b2a82ef00145b44175800a2d9a0b9c00518a905c60028c6c82cf001459f414d800a2fd20a2c005177904f60028c3a826f00145d84133800a26ea091c005172904760028c3c823300145c14117800a2b8208ac005172104460028d36821700145f44109800a34f2082c00518dd040e56a8af916262c3c58e8181164503063228a170232099433440b58c960302029c15b1f0a370c0ad86210b6214dc320820900a602d410c410180e611fa07dc005175d037e0028c550f66318a069c33d1a35034639880aa8183078433440bd800a0ac202ac29b00aa0304091849b20bd02c60028240815b001467d40a7998633143f58cc0814b4c14007831300e1026e0028c388133001466b408f800a31aa027c00517cd003e982800f0086012600280bb1631010e0028cbe801f4c14002800f0aea010c0388a93001d010e3fd8280805700140a6400fa60a003c0028be7000a368c19b804f0f4a028418c80410086026c0028c9b08120cdc2ba867d0f8a026431b802b207a023c0028048813700149e64099800a30aa047c41904120ff43e5819f06461ecc85c823b10aa216442b8831110e224c1748388801f003c038804f19424cf4014c7eb1949003e038800f17da013c3f5933d17e1003e04780711b46013c0148d232052003a014c04f00524b94061933d1b4602643f58d2681331e6430f80990fd631e204cc2af07a900a66d1884f0052348c007d2e50186102408387990c3e345c0078d010b5e112428e858710aa4b7c85c8cdc80534b9442780c3267a106408387eb0c8200a468e408f80e2013c99e8b1d0fd62c92038c00513ad01460028c9a809f4c140114049822a3152023c0051a4101060028b188077001410f402b800a2c6c5f58c9f050630f466d810703c900a629182388047001469c4019810e3b8a003c7b50069001600282510846001c9a78132800f001400c8040800b19f400c8005062600ac0e94005800a19f418c8204800b008c00c8029000e04cc18980d1000a013c117867d057a06bc13c83c5080a05cc9a792df02e207ec1f18330804719f401140298cfa014400cc02900320942014c313005100ce0db8baa8053006402480190066044401d83370052102403883190c6e006496f8047040a026c03d828880530c640198ba5005200640238279040a09741fd93e326c901c600c8033022200a400c804703a600ec503810710aa216442488870632081441781ad04f2026c021c40925bd00ce00c803300860122019c84f0065010e0198045006600a400c8205008e074c1fc825d0086281a02dd17725d208b2021c85510f20da41c0403380520064003827907f6012401981d3008600ec38e884d10fa016c0d28205055e0324162825d008d016e38e884b1086056400c85b50162011a021c01904f20fec1038319040a20bc15788470ff6026c04c833a8067186c00c8007140e215442493650e3a3984102803b011e069430d8019066e281c42a8849038a07cc2d981668063034c59240298032008e00381d6803310b419b80230aaa19f4085800703ce334c07e86e50e96195c10784230fa60b0c0148109127e00c408e8043080e069485387c700321e3c9e983f505764e441a282d1049100c6209832307f6081c41780c9055e211c426833b110221f42f887cf0fa245bc17882c501fe040c082824d050a0f3c0ba818f028900a619b80230aaa19f4085800703ce334c07e86e523a2440c3dc82c1006a00c42da863911d6149c03880291cae00cc39082cf023900a600381e7058216d4085863911d614ac19b81870051008e211867d000e079c0ed805b034a029416080310046197429380710ca610b43f282c30f5a10644a583290216037c15f4023800e079c31e82bb00460aa2052c0070cfa079c0ed805b034a18f421682c3140e02940858caf078605da052c8551092001c0f3861b1cc202940a08a21057e14ac29380c300e2209412a8d18814b41fc48088551092001c0f383370c3604f45108e610b660afc03881c504ad016e33e81db023a0ad400381e7140e041c20c8859110e4e148b7402f876604da003c00700b60c74017804081331f343e58d4280b70c44027402f863a0aec01781090766016a017c2512206)) (q (ReplayFast.packedGroup 6 0x289420283c5086a0f8c07e809327a60c4c9c68fe10cd618a42e880c102fa4d7c11140bd842a045a02ac055099a024a059c51b012501a6691815b1765011e261871280771d8c01d804702361d8c0158041062e05c4028813d08464d3c0bb8c9902164cdc329874b0fca1eb402e8069035d011e08d84230ec600ac0208c99062e02f40288311269e026c0278175011e082420c82af016603ec313833d01b2074c99b865301861d2c15987e5008e079c0ab8847025222043df80e9013102ce047802b0082108c9a78175009e4ca402e874525fe078404c819704fe02cc0df8fb682371d8c0c680228227021c04d40438176010a018c031162d03f66cc8362811b023404940e18992088c04940d58892024a066c0bb016b009408d809a80bf017c8a340ad83420e02049c0ad01264c145cf4093816a3404049831918b1024e06680c91a0e100c31380b51a02024c68480ad0c8e03546738a2317aa0874423907f16d642fc07f87591911035606680c91a0e189c056873101aa2f542108d51024218a46448cef055e4bdc0788cad02b64d3c5ac40d5816a340468380cd012634240d483131911033658480d5016b024c68487eb1a0d024e0668093016a2c2206ac31d1a01024e0708c5901aa024c68040e1815a03346d280ff1996063c276874b0c921eb42178407061a10d464483b10732306c1c98cc8812703840568d07267a2e7c0668da501fe13b43a5913f012503860568d07267a2e7c31383d101c23164064872b01b1038606680ad199619242178407061a10d464483990826332206aca93019b033462c80ad267a2e7c06a80fc819b03845cf80cd01fb19f468040e1a67a02b2066c0cd19ce2f5418b8b090196341c9e0884d105a052c04940d5819a339c19e8092819b40a40564093885a3222002c0050302066c0af81a4800b00140c58122804b009418b8040810b3984851816c80cf189446f8849228e056c2d88537079a094c4504003810a07ac00180a1002a019c0e38187019a024c5d440cd802a04940ae80a6810b000c0508067010a1e649828bb507f6451c423907f022642fc0f640858142024c9828ba880cf02140338b62810b000c3cc808516e5024e04980cc814f0c6451180a6812719f469380a1000634940338b630c4e3784423907f040e106c85f81eb0632288c63081931a19019e0018d250142019c0f5809302c6050a049c125014a2ea4313809280cf289467781251af64c0c03383191446347c6688d0d01f2073428e867d0f8a349c3d98f4c8127035442a8849033a024a06ac641216a03361898c9081270504510936501863434630862b08f90216042831d0425021605080030f32049404980851769024e31680a5261634c2042c1250142289400187990c4239840af884b11c219ac2d585d1006a14dc2a781ff2052346a001c0a1260a000c0498b568007071c0c38cb5172e056c00180a119861f643358fe1205232c404281eb06323264053c1cd01f23c4a042ccb502b6014c7c581430b9e32b427888ac8007330466180a100064cf411340038142000c0f58cc119862e5c0498b57030e0214658862b242a089a042ccb502b63e14029851b028625ec656400380062d5c6618cb50c3e02843d28421002a332c64c8b97030e063c57c840302b6451c423884b11ce210c47080a719a603f43d687d91f161c6c06681430a6e16c4110858903be153c1d88087010a358421a8f89080e40a43a140cd8016165c35e81508127028404990290cd632c42ed8cad0a3a146c109831d0449024e00181eb0142330c32380cd15f2058c0a180a5172e03543208c7d216a041c42a8f6510923b949e08a811962030c049817881ab058c0a18cb50c3e10b466280e1194e0f0c186820118a64d94064884d1e4620b48bb80d50269058e2e8866a819b0c5c18e8c530142330c660872b0cd6176c8148cad0e8a080438986f920d5000e09080a118fa000c8148cb0800700545cb80a1198635ec0a18cb519322be40658a25195a11242d780cd18a60c641008cc100061ca446288cd02c5089e3f58cc4844b330469f87991a4504560db827f022901d68d880752315087e031908503d102ce211864f268e1f943a587ad016603a210dc40104c21cbc16342179a824c0466e421184023112105cbf10fd62fba0c6c18d02210826047872b02210816021820382ea0ee404d4201985e1e6460341f78c56133c37841f383e607dc5fd8c2683ef1cac3948bf283e7345c5fb8731188107a636a923a83b303e40e68f2283af05640ae8ba8838718a48a941bda29a3f820ddc319011d062e0ad818a83730abc04740cd819a1cc4453816a836b0a843b787731e02412414f9052836312f438941ab9f4e3b6c0e48f8a82773e940e48f88816f04ec92580b71f3d069e9c59199229906762fc8cf4818319fc0ce40b5815a02d4060866a830740a405f414788320ca206dcc790fd631da028c05101b60c4c015412b81320ecc021411b811e09740214117809e005407d40db81b60142078c3ff265a0b2a075c3130056036e1888040810318ac0dd8dc680cb069c0648b8e80b318ac9904045808a313c3988c8a808b1cac3948c48802b00540338c990081009618c802a802b009400a8d7b03720f1c8b3403d88e613243be8e2c804b019c05d4015993200d4052805922d2116c01280650812) (ReplayFast.packedGroup 6 0x13c0838ebf1b523d5c00f827b03a21cdc1ce8f67032a1342010c2030085006600c81071ebd00660a280b10031001e002815302fe05bc0038043066e0014008820508aa150c18c84090c66016c00a8051063a32e405c804f00ae10640838021010602447df807303ba3d847ad8f5d1ec60664358803f035e1b6c455911d0349008622a811303ba066401a84cf0079001e010831d015e054c0028043066e004400a820d00a208140278419020e07740cc8d55000d001604d8005008609740dd40058046010c1fe833700a2004418c831d1a923f0c0248ecb0b3634540578e511efe2094002402581920092024c12d00920464012814c8093021c0ed8181004b0e048fd8e4a8043022c044816680271cc407840118022019401283190026188c0288229011e0abc39880d901f5004e01180118026108418c802500ca08a418e80f90c96332c9db80211aa219ac3148049012e029c12d80bb12f6289405e8f290f4a2a6402e802d002243c205ec7930422101402e81c1254e0cba05dc18d011202fc9a780e4814f0c640128065063a03e411480eb06320094032831d01f2004c114843f199636944bd8a251e363664016933f266a0bec04fc011080a0caa04bc2291d610126009802506320c7403280f90452008405d8eb080430c74665866b03de491405784b9037a1dec01640138632004c010804901e6027c05e80a7012e03047e440f380260c64012806504520c7407c80f3005a366478d40f380260c640128065063a0c4c11480f9128e3b9499f8f1a8093008418c802500ca08a418e80f901763ac418c804900423f2404f80c181e60c6406040f3863a093c039812e8093008405d8013063200940328229063a03e47598049013f0c4c18e9387144a4e32024c0130632019418e80f9160a3f0a010c013063200940328229063a03e418980510042012478d92e325ce3f2478e8f2505463ac2010c11902620532009c67d0026019401283190042014408c814d028a047431293e726c900860108013063200940328229063a03e4323809f031a3ae404480bf25e60304072c21103c5027e18c8065063a03e442d809f128d029e2e780f2813f004c18c802500ca08a418e80f906263b9423b809f12f6289405f81851e2605540e4805d037e3c5a04fc31d06320094032822901f23ac2010c01306320094032822906260c7404180a7017a008451293868043004c05e831900ca0094010809f020e2de45dd82af01561cc45e0409f8632019401282290106029c1898c01025e11cc04f40bd8632019401282290106029c18e8001800202ba010c31900ca009411480130106029c18e80f91e2200840c640a780a204640a680a70289004e18c802500ca08a418e80f9019a02ec07b80bd004a0c74189831900ca03e411480cd017603dc009810901ca4e1c010412f833a44ca072c6471d760a7475a819d27160392084c313063a042475d829d1d6a4e2c0de4109a70e144425c91ee802702ec18c802500ca08a418e80f90efe02f40098eb91d7a137475b84bd0cd503de0668065000102f6057818d1d7102ee043808b144a02fa032d30500a202ec05f8da300c902ee18e93050092014401283190626071c05d8107017a03dc043814d0cfa04740a7813c81ef005409780c3241e32e40a48189128d02f6028810708320c7418c8829105641fc43c90bf1aae08cc01a8197017a440c082816b021102f6011816b02e502ee98280bc80cb0c6405d80250046028449e808e804b074c032831300a200949828b8e804b085401240a787fe041c09789771052179c4984065a60a19f47f0862900ca029c00080be814f347468d8d0d06320c7407c815b1ad6211c83f90bf039a2f6461280a71e46332c04387b1197a4e02032d305174500ce5888aef15ae2bd41498b26804b009405f83190626019418e80f900a200cc4bd867d194a027e04f8025017d027e0e383190626019418e80f90fba0144019809f0cd601742ea818704963c4a019c1c7015e0224758402580020142001cb23161e2b5458992f715d9000618c8313063a2894001867d0c8e40a433581cd01f2174479180252606108494480011e3d009656c818d17b1000e0b1867d0626191c9799029063a28940128319039a03e478f800100ba1e9479480030425000679187c50e9a000478e803106ee06346664025806a0f1401283c315ce1e9404f8001083200cc0188003020e402476e812d1ce221544248a8101ee08f208fc473023d079e0ad80f080770c7401d41e181262b92075c18d1e4500960fc866b0786009205ac151200500961e280251f9202d404c809b01d60144755827c816b0f1405a41af890211420d4c481089d069624084708343120423740938df2024a0cdc4a10125064e24e80928117022c049418d8a3a024a0c5c529012505f624d809282f312640494177894a024a0b8c495012505b6248809282bf123c0494151891a024a0a1c48b012505062448092826b121c049412b8906024a094c4a90125048e25380928243128c0494065824a019207ec4bd01f9046e19b812a80c7018c0f4400f85ce003a071c3f901c5045e20082b88223125c049410b8b7a024a01dc03b022103f605f85d721e90226044809280cb01941148c48818302ec20283c5086a0f8c09280c1024a02ec84780f90cd6251c0fa83308183))) (q (q (ReplayFast.packedGroup 6 0xee20e8156806f062c0c68d16806703e40e68f2680631ca4686402982fa3b6a010c123005243d483740078042001c76881791db1001e0918006805f401409d815f0b2a3ff2003cff102fa001a014c17d02ee4182012c217021d008e0b88ed48043001c76a401f996e056c5cc401d803a007c7f8812b1ff9007e0bc81511fd500767fc8fed026a401200dc18302e900567a28eb902523d1a009cf3b1e8e064c7a24011814a00d2003d00503363fb2001c0150036004c00380030fd63472001c03b267a001c00d8015003a1cac00182af003e0c7418b80130e8a0c445d18627002232c412e81170f32464468640118846017497f83471999001e00d8015003a1cac00182af0fd6001c01080ab176d001e01d933d00360054311801d0e56000c157801f063a0c5c00987451932464400880bf004625ec0038b7d17be033c0f3400789da1d2c32487ad267a0abc0558ba9175619040cc80070fbe2e5c476805d110e03a45ce40238e26024c059906a802300ec3358fe1267a13b4324801f063a0c5c00987450021007600f831d062e004c3a2801b002a3264001803b01b62f1462e864909da4cf420c8b8d1fc246443358c61004602fc008c01d144a174405b801080471ca40ab900718ca25ec0594021a60a00ea00fc31717f2000c15783170076007c99e831d002607cc5c380ab1849007e00d80150fd6311a00ec31d00762894389801506223f84539866b034e07c40f781b480370054001803b062e191c4b686690c5a31dc0698bb48033404c3b9900480230054049831d0e260c5c01d864712da1d143358669003218a404680bf0ba2004407090f708c207ec1e190a680333c043b98f08802b004c18e8d170076000c18b8c71055e4c1469f80d11765004e814803a80231b9c285847f222a04fa007cf9f1fc1001e200825d077205743cc880f039d000e188831d1942003c014800f000e0c7401d8311062e40a43a280450022173c3898ca10006404a008c31103660c4418e8317001e00ec8148045267a2ffc6468c511726325431180cf01c6039c02e8c7c801f0c4465140078cd600ea001c09317fd000618e83130632001c020867d260a0004512885b001e00443a580151b4a354407f897b0c262bcc57680bf055e000c56b8b111ed62c9c58a815b0025000e58b863f083645bc443894f0fc200c402e8002802b0c7400380410002289400780bf10b64c1433e8319062600642e78015162d006618e80070cd6010200ac03315da2b6401388551092058411a8ad480230c7400380410cd60c7400080070082004400d87808023003c18e80070082000442d831300221af423480151aa24534258866a802b003432391731dca12c48f740118efe0c740038041002a00443354015863a001c0208001144a0c4c8a6851101c235449c34011863a001c02080010b9e003c42d8a25260a0c640088da519960bec21f8a99002a0064001c00315f10066210820f080a0cac5a0834f065e17ba00ad335013e4cfa008c31d000e0104323809d000212e4189938b063a001c02085cf162e1dfc512800f017e216c982831908ee3b940c2933f15b209245678add00a62b7a007c001063a001c0208647260a0c641898a230cc6133c007877b012a23cc25890c0801f18ac04093210962463a000c31d000e0104814831d000e0104982831901f200043bf8ae50022005458780bf011a02bc00780191dea138477d401989be138c781400f817e0234057800f1d72137475b401580021df418e80070082191c18990f50d6e1194314800d1aa2473c8b940118efa0c7400380411fc219ac0de8f9f0ba200da007c0af017e023475e4001863a001c572831d000e0104000878106323bb400780af06263f8433581bd1f3e4e2c7828ccb1dca4cfc124400f863a001c02083191fc219ac0de8f9f1dda17449af4001863a001c591831d000e2c3c18c831d000e2bb43bd8319063a001c020930501f21cc4000800f039a3d240918ebc801f1cc407c8f51019e2b52000c31d000e01049828000800f00148148010800b014418c81b9013603340028043066e01440088319063a001c1e187fb1a920054319800f1b4632140b48035009e03743d280a10172041c0458f7700da3ba200ac319011e008c021809b000a001c3fd80cd07fa01440128133033e005433e8136802b041c20c83fd015a00745b580c7018a0c9c192885510b221e4443821b058e0bbc3938078800f026c06680050046010c19b80110632001c00a8d490632004402880230086033404d8313063a0cdc00c828f00ee410458282b680330ff400c802501f5006613e8172802b014400a83fd0f9618cc6d18c85215a054c061801902360b341a5887b02e5006619b80a0802b0cdc0f286330812368c02d87a5014238aa003c09b0626005403d8007040e04546fa4007800a35ec04d802300860ff43e58051063200640b9800708260c8c999802e8033005404d80cd0046010c1fe87cb00a20c4c00c8115036e104c19183b3067643ec439887711060ab41c0812703590066021802307fa01443e580cd01920b1443b833b0131001e3d680df21220412002c011000a18cc64281750086001c00c833701de02843d285e5201d006618e8005002a010c19b8313000e06240e5814906321024008863300b601440108019086242b446980b922ae) (ReplayFast.packedGroup 6 0x9b40484003812a000c038809e800700240058083001e02fc02b800501323a5401b8ed51fda000c06a8f2300862ea2002c00b0106003c04a805100e20024002802d0006001a002c00b0106003c05f8057006e026405b90f721ea00147628f010ede005a005c09d008e016c01b809900a601c4004800b00aa3a5495c8005002a010c01f80328017016c029800900e2008c23d803701321a1402c804d002602fc02180ad17510006000800d00150046008800a802f000400b406380021a42024c0010091000e00180f4806f000401b800a80c3064400540578112002a026c0030151012e051800a808f0004389404581020a5a021c0cb00150106291800a8077000469f403980022fb201ac001198100ce0008bb28063002c0018001001e2db42168d3f19424f040838419108e41fc6ab803903fa00d2013c00100061d14019401f80022fb46918bb300423502005c003003e000c59280810002000c04a8b0f1646188c58e872901362b5487e874b001e02fc005810315f2025c6f0884d101600040018095008a2c740f0877680170004001809b15aa10b45798095161e2c7419e8aed080e2c8c2018de7001e02fc00587bf00960efc1968b1704de0d943c9879f00322c4a005c0810006000457e842d15e643f46f386e515ca0a4413f800b1fae1c4c04e8026801700040408003012a003c05f8ae5076e10b4579827f21fa1d6c591809b15aa100c5878b1d0e521bcc0f0809716260cfc01a8775001602ac35e904a804b000401240078002001a015c00f01d9009e0009370803b0204039807700f60072006c02b066e009c00687a5001e061c7c6807f044a148c7c2402b804e3492008c0870021009e19b87a5001e061c013803b02b200ac018800901961ca478a8003185a468c1834031866e00c4112402b8c4e3784426882d07fa0cdc0158009044a032c3f58d27085a32440a589df0e9e2f7a01dcba9004f1e640ae83370f4a003c03e40218076009a00ec00f0bc1006606b81d4802f01a45b64009801e02fc0008d1700062c3c0048019086201dc02380170e264e4461281b11bce020c25b869d0d72429c0438ecb1da20e5c7698ed51c063b3200cc01900062c3c02180011a2e007401080f918ba032479187731e4d00860008d1723e2005a00cc00900020102004c0011a2e003c05f80170fa64cdc211801d009a0af461280190ede024c3ba80091a36401c16a92250d7e1af404b8fc31a1a0a9c0ad8085004232c4828834f1f2d00660008d170032003c05f8003161e01346128087080e000468b80171bce4cdc3e987210d220b5491286bf00123b643728003001e42840578277013a10ac3e3404d80062c3c00e80011a2e010c3a280f918ba03243ce401d80062c3c0218ba2802f34743f58d1a8023148c06593db22d9003e000805900ee01e40088003002e001c0f79169000e1c4c9c6801d02021b9c007401780ee023403c81c7012a005a003c713000d005e05380b70116005a008c059009a0c44008404d812a0c44186800100ee01e4059403f8e522ed201ecbb50fd62eda017cd270fd63492015c6270079004e00980b10242044479f40238046019405a402380ce3fea00bc023002e057c0918ffc80473fe401190048053000c01a402196b642a4135401f807e2c8a00bced902a23b4a006c1d7003d00160028edb02be401a002cfff000a00340148f02801b00140be9006800b384405d8017001a016c00284cf010201b40bd85910171003605d800d002f3a7c73286b700c100367f98081001a02ec70880170056029487b90f520d605dc010802f011500ae708810d005601ec835861102ee154c8374017a1ae003405d85050a0601346cb810d005641ac00b817720de157c95190391ef241c482690731f36018c843860a809b17e400680bb08f2014c782808f2546022c87a8f9b03923ee2006c0bb1df63c2435b804d08c2119403d800d21de023c029404d8d6e35cc708805701420134233855300b502ee05e8efb01763c1c0908f02817702ec2ca80c1254606ac04540c1817616346b98e11014102ee6b986f31c2202ec6cb8eef1ae6384486b92a3021a3b9c00b8ec700f6157c2a980810a123c343088ec10c16140c42f821f1e1502f60919006817702e42a980a08173015c050804d08ce1a0c33f81a30a81022e05f808d0116043205bc4bf0d0902d605a900c816701140ec40b19e7a05e47a740ad81aa042c82d4059811601da002c059000902ae08f8004801f003c00240a781fa0012052c1c3000902860fb8004813f4c7c002409d92f6001204dd33d000902668c88004812f216c002406f80de001204ad029000902468d48004811f1724002408d8bae0012045c5d10009020e2e780048103191c002407b8c52001203cc5db000901de335800480e719a400240718c5a0012036c62b0009019e7fc81211ff901960a1816d2009016e8a7800480af371c0024053a2260012028cfe10009013e9828004808b00dc0228b0e80830a2c67c4005800a000c020402ba1de00347ac4005800a00aa024c20b17d9010e09293050085011605980371639010e0008070807f1fac0008b1c807b25243ed4039882a399a013c5b10c42056c29b863f040e066420e8027232a0ca44e2885510ae1ebc42488df1086202410c854f03be161403386ad007205040d488030f35)) (q (ReplayFast.packedGroup 3 0x1a006c02500ba00d2005c0030052026400f8007007a000c01485b10092190400580210f5a350c09c840302ca331400c8ce10f2600ac1b34007813200ba002c01b000a001c04a80088017066432083290792017a003c003005210b46f387ad00160264003800d17be056c0088bbe801b000c01480990c8206640258c911946100c02f400b81322e4c5d4814716f9001e01980310071001600d809922d201dc04a818f0b5600040028033002e00ec01a8a5f080a0ec49884005812a00242e180ff0006007421680751bce011499b87d30fba01047e982470db601ac0d088bb12a607143948061200e009c5cb806305f6) (ReplayFast.packedGroup 1 0x1e013c001801b01320014005809500120004006803d0082010c791806f0462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28828 : (runProg 6 (evenMask 217) (s28828,get4 s28828 0) p28828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h64 h80 h84 h88 h96 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R (R Z7459 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R Z4275 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5339 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z139,Z3536,Z139,Z139⟩,⟨Z942,Z4649,Z942,Z942⟩,⟨Z1818,(R (R Z5529 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z302,Z3758,Z302,Z302⟩,⟨(R u88 Z1180 88),Z4861,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1976 u104 104),(R (R Z5783 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2652 u60 60),(R Z6857 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z504,Z4083,Z504,Z504⟩,⟨Z1382,(R Z5081 u84 84),Z1382,Z1382⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7191 u16 16) u80 80),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z7496,(R u65 Z29 65)⟩,⟨Z714,Z4334,Z714,Z714⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5385 u84 84),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3593,Z180,Z180⟩,⟨Z998,(R Z4702 u126 126),Z998,Z998⟩,⟨Z1834,(R (R Z5581 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3813,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z4900,Z1254,Z1254⟩,⟨Z2045,(R (R Z5844 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2734,(R (R Z6936 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z533,Z4134,Z533,Z533⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨Z2237,Z6092,Z2237,Z2237⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7297 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,Z7582,(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z4447,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5413 u84 84) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),Z6440,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨Z1113,(R Z4731 u126 126),Z1113,Z1113⟩,⟨Z1860,(R (R Z5647 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6743,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1322,(R Z4948 u84 84),Z1322,Z1322⟩,⟨Z2133,(R (R Z5870 u60 60) u124 124),Z2133,Z2133⟩,⟨(R Z2782 u126 126),Z6996,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z562,(R (R Z4178 u60 60) u124 124),Z562,Z562⟩,⟨Z1442,(R (R Z5206 u84 84) u126 126),Z1442,Z1442⟩,⟨(R Z2263 u60 60),(R (R Z6174 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3046 u124 124),(R (R Z7402 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,Z7749,(R u1 Z99 1)⟩,⟨Z896,(R (R Z4579 u60 60) u124 124),Z896,Z896⟩,⟨Z1759,(R (R Z5491 u60 60) u124 124),Z1759,Z1759⟩,⟨(R Z2457 u16 16),Z6546,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨Z1138,(R Z4794 u84 84),Z1138,Z1138⟩,⟨Z1940,(R (R Z5706 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z481,Z4016,Z481,Z481⟩,⟨Z1353,Z5038,Z1353,Z1353⟩,⟨Z2177,Z5990,Z2177,Z2177⟩,⟨Z2835,(R (R Z7072 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R Z588 u16 16),Z4231,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),Z5299,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2292 u124 124),Z6254,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3237,(R (R Z7437 u16 16) u80 80),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4288 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5353 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2323 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z159,Z3542,Z159,Z159⟩,⟨Z959,(R Z4667 u126 126),Z959,Z959⟩,⟨Z1822,(R (R Z5548 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z6612 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3764,Z314,Z314⟩,⟨Z1190,(R (R Z4865 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u103 Z2021 103),(R (R Z5787 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨Z509,Z4099,Z509,Z509⟩,⟨Z1386,Z5088,Z1386,Z1386⟩,⟨Z2213,(R (R Z6044 u16 16) u80 80),Z2213,Z2213⟩,⟨(R u113 Z2921 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z7517,(R u65 Z34 65)⟩,⟨(R Z720 u80 80),Z4345,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),(R Z5389 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z189,Z3620,Z189,Z189⟩,⟨Z1005,(R (R Z4712 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1838,Z5610,Z1838,Z1838⟩,⟨(R u49 Z2528 49),Z6680,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z3829,Z357,Z357⟩,⟨(R u29 Z1266 29),Z4906,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2049,(R Z5852 u126 126),Z2049,Z2049⟩,⟨Z2748,(R (R Z6943 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z544,Z4152,Z544,Z544⟩,⟨Z1409,(R (R Z5175 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2241,(R (R Z6112 u16 16) u80 80),Z2241,Z2241⟩,⟨(R Z2997 u126 126),(R (R Z7305 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7606 u104 104),(R u65 Z66 65)⟩,⟨Z776,Z4467,Z776,Z776⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨(R u109 Z2411 109),Z6508,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨(R Z1118 u24 24),Z4745,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z5669 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2575,Z6761,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z4961,Z1329,Z1329⟩,⟨Z2152,Z5958,Z2152,Z2152⟩,⟨(R Z2786 u126 126),(R Z7011 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z567,Z4187,Z567,Z567⟩,⟨(R u29 Z1468 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,(R Z6204 u104 104),Z2269,Z2269⟩,⟨(R Z3050 u124 124),(R (R Z7406 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,(R Z7797 u104 104),(R u1 Z103 1)⟩,⟨Z907,Z4594,Z907,Z907⟩,⟨Z1763,Z5498,Z1763,Z1763⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6556,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,⟨Z1161,Z4799,Z1161,Z1161⟩,⟨Z1947,Z5760,Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z486,(R (R Z4038 u60 60) u124 124),Z486,Z486⟩,⟨Z1357,(R Z5049 u126 126),Z1357,Z1357⟩,⟨Z2183,(R Z6000 u104 104),Z2183,Z2183⟩,⟨Z2843,(R (R Z7076 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z594,Z4240,Z594,Z594⟩,⟨(R u93 Z1492 93),(R Z5305 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6282,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R (R Z7442 u16 16) u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R (R Z7472 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5373 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2328 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z164,Z3574,Z164,Z164⟩,⟨(R Z984 u84 84),(R (R Z4683 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,(R (R Z5569 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6630,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z3774,Z329,Z329⟩,⟨(R u96 (R u88 Z1235 88) 96),Z4875,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5804 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6893 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,⟨Z1391,Z5110,Z1391,Z1391⟩,⟨Z2220,Z6064,Z2220,Z2220⟩,⟨(R u113 Z2939 113),Z7204,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3401,Z7526,(R u1 Z38 1)⟩,⟨Z741,(R Z4362 u126 126),Z741,Z741⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z5401 u84 84) u126 126),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u109 Z2362 109),Z6412,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3637,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1057 29),Z4718,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R (R Z5622 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2532 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3845,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z4920,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u39 39),(R (R (R Z5860 u60 60) u124 124) u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2754,Z6952,Z2754,Z2754⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2246,Z6130,Z2246,Z2246⟩,⟨Z3012,Z7314,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R Z7689 u104 104),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4499,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5428 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z6518,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z269,Z3675,Z269,Z269⟩,⟨(R u88 Z1122 88),Z4754,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1905 109),(R (R Z5690 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1341,(R (R Z4976 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2159,Z5966,Z2159,Z2159⟩,⟨(R Z2810 u39 39),Z7022,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z574,Z4203,Z574,Z574⟩,⟨(R u29 Z1474 29),Z5271,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,Z6216,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7412 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7833,(R u65 Z117 65)⟩,⟨Z928,Z4607,Z928,Z928⟩,⟨Z1789,(R (R Z5503 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2494 49),Z6562,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z293,Z3725,Z293,Z293⟩,⟨(R Z1170 u24 24),Z4821,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1967,(R Z5772 u126 126),Z1967,Z1967⟩,⟨Z2626,Z6833,Z2626,Z2626⟩⟩,⟨⟨Z496,Z4047,Z496,Z496⟩,⟨Z1362,Z5053,Z1362,Z1362⟩,⟨Z2187,Z6008,Z2187,Z2187⟩,⟨Z2852,Z7082,Z2852,Z2852⟩⟩,⟨⟨Z601,Z4250,Z601,Z601⟩,⟨(R u93 Z1497 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2307 45),(R (R Z6295 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3278 64),(R (R Z7447 u16 16) u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R (R Z7484 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R Z4310 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5378 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3582,Z172,Z172⟩,⟨Z991,Z4696,Z991,Z991⟩,⟨Z1830,Z5577,Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z6642,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3797,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R Z4895 u60 60) u124 124),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2041,(R Z5812 u126 126),Z2041,Z2041⟩,⟨(R u49 Z2682 49),Z6918,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,(R Z4126 u84 84),Z519,Z519⟩,⟨Z1396,(R Z5125 u126 126),Z1396,Z1396⟩,⟨Z2229,Z6078,Z2229,Z2229⟩,⟨Z2965,Z7275,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,Z7552,(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R Z4414 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6723 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1310,Z4936,Z1310,Z1310⟩,⟨(R u109 Z2110 109),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2770,Z6966,Z2770,Z2770⟩⟩,⟨⟨Z557,Z4168,Z557,Z557⟩,⟨Z1427,(R Z5192 u126 126),Z1427,Z1427⟩,⟨Z2253,Z6148,Z2253,Z2253⟩,⟨Z3038,Z7383,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,(R Z7733 u104 104),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4555,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R (R Z5470 u60 60) u124 124),Z1751,Z1751⟩,⟨Z2435,Z6536,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3691,Z277,Z277⟩,⟨(R u88 Z1133 88),(R (R Z4781 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1928,(R Z5700 u126 126),Z1928,Z1928⟩,⟨(R u49 Z2590 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,(R Z3988 u84 84),Z471,Z471⟩,⟨Z1348,(R (R Z5018 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2172,Z5978,Z2172,Z2172⟩,⟨(R u103 Z2823 103),Z7054,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z581,Z4215,Z581,Z581⟩,⟨(R u93 Z1484 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2283,Z6226,Z2283,Z2283⟩,⟨(R u64 Z3169 64),(R (R Z7418 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z933 u84 84),(R Z4614 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1808 103),(R (R Z5507 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2500 49),Z6578,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z297,Z3735,Z297,Z297⟩,⟨(R u88 Z1175 88),(R (R Z4835 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1972 u104 104),(R (R Z5776 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2647,Z6842,Z2647,Z2647⟩⟩,⟨⟨Z500,Z4055,Z500,Z500⟩,⟨Z1370,(R Z5057 u84 84),Z1370,Z1370⟩,⟨Z2193,Z6020,Z2193,Z2193⟩,⟨Z2867,Z7158,Z2867,Z2867⟩⟩,⟨⟨Z611,(R Z4256 u84 84),Z611,Z611⟩,⟨(R u29 Z1505 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),(R Z4276 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5342 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z141,Z3538,Z141,Z141⟩,⟨Z943,Z4660,Z943,Z943⟩,⟨Z1819,Z5542,Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R Z6604 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z303,Z3759,Z303,Z303⟩,⟨(R u88 Z1181 88),Z4862,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2015 103),(R Z5784 u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2653 u60 60),(R Z6858 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z506,Z4086,Z506,Z506⟩,⟨Z1383,(R Z5083 u84 84),Z1383,Z1383⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,⟨Z2893,(R (R Z7192 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,Z7512,(R u65 Z30 65)⟩,⟨Z715,Z4336,Z715,Z715⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5386 u84 84),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u45 Z2337 45),Z6358,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3594,Z182,Z182⟩,⟨Z999,Z4706,Z999,Z999⟩,⟨Z1835,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z347,Z3816,Z347,Z347⟩,⟨(R u29 Z1255 29),(R (R (R Z4901 u60 60) u124 124) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,(R (R Z5847 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2736,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2736,Z2736⟩⟩,⟨⟨Z536,Z4139,Z536,Z536⟩,⟨Z1406,(R (R Z5162 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2238,Z6094,Z2238,Z2238⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7298 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7583,(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z4458 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5414 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),Z6444,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨Z1114,Z4733,Z1114,Z1114⟩,⟨Z1864,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1323,Z1323⟩,⟨Z2136,(R (R (R Z5872 u60 60) u124 124) u126 126),Z2136,Z2136⟩,⟨Z2783,Z7004,Z2783,Z2783⟩⟩,⟨⟨Z563,(R (R Z4179 u60 60) u124 124),Z563,Z563⟩,⟨(R u96 Z1445 96),Z5217,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2266 u60 60),(R (R Z6175 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3047 u124 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z7754,(R u1 Z100 1)⟩,⟨Z900,(R (R Z4580 u60 60) u124 124),Z900,Z900⟩,⟨Z1760,Z5494,Z1760,Z1760⟩,⟨(R (R Z2482 u104 104) u128 128),Z6548,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z286,Z3712,Z286,Z286⟩,⟨Z1140,(R Z4795 u84 84),Z1140,Z1140⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z482,Z4027,Z482,Z482⟩,⟨Z1354,(R (R Z5039 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2178,Z5992,Z2178,Z2178⟩,⟨Z2840,(R (R Z7073 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z590 u16 16),Z4234,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2293 u124 124),(R Z6264 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3259 u128 128),(R (R Z7438 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4291 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5358 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z160,Z3566,Z160,Z160⟩,⟨Z960,Z4671,Z960,Z960⟩,⟨Z1823,Z5555,Z1823,Z1823⟩,⟨(R u113 Z2512 113),(R Z6616 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3765,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1193,Z4869,Z1193,Z1193⟩,⟨(R u103 Z2022 103),(R Z5788 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2675 u124 124),Z6874,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z510,Z4108,Z510,Z510⟩,⟨Z1388,Z5096,Z1388,Z1388⟩,⟨Z2215,Z6052,Z2215,Z2215⟩,⟨(R u113 Z2928 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z7522,Z35⟩,⟨(R Z721 u80 80),Z4354,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5398 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6389,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3632,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1009,(R Z4714 u126 126),Z1009,Z1009⟩,⟨Z1839,Z5611,Z1839,Z1839⟩,⟨(R u49 Z2529 49),Z6690,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨(R u29 Z1267 29),Z4916,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2050,(R (R Z5854 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2749,(R (R Z6944 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,⟨Z1410,(R (R Z5180 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R (R Z2998 u124 124) u126 126),Z7307,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R Z7607 u104 104),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4475,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5425,Z1733,Z1733⟩,⟨(R u109 Z2412 109),Z6510,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z262,Z3671,Z262,Z262⟩,⟨(R Z1119 u24 24),(R (R Z4748 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u104 104),Z5675,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2576 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,(R (R Z4963 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨Z2787,(R Z7013 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z568,(R Z4190 u84 84),Z568,Z568⟩,⟨(R u29 Z1470 29),Z5242,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2270,Z6206,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7407 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R Z7803 u104 104),(R u1 Z104 1)⟩,⟨Z908,Z4595,Z908,Z908⟩,⟨Z1765,(R (R Z5500 u60 60) u124 124),Z1765,Z1765⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6558,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨Z1166,Z4806,Z1166,Z1166⟩,⟨Z1948,Z5768,Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6807,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z489,(R (R Z4039 u60 60) u124 124),Z489,Z489⟩,⟨Z1358,Z5050,Z1358,Z1358⟩,⟨Z2184,Z6002,Z2184,Z2184⟩,⟨Z2846,(R (R Z7077 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z595,(R (R Z4243 u60 60) u124 124),Z595,Z595⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6286,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3266 64),(R (R Z7444 u16 16) u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7474 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5375 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,(R (R Z6332 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z165,Z3575,Z165,Z165⟩,⟨(R Z985 u84 84),Z4689,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,Z5573,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z6632,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3793,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u96 (R u88 Z1236 88) 96),(R (R Z4886 u60 60) u124 124),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5808 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6902 u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,⟨Z1393,(R (R Z5112 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2223,Z6068,Z2223,Z2223⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3408,Z7532,(R u1 Z39 1)⟩,⟨(R Z745 u16 16),(R Z4363 u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5403 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u109 Z2364 109),(R Z6420 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3639,Z194,Z194⟩,⟨(R u93 Z1070 93),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5633,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6717,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3847,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z4921 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2055 u39 39),(R (R Z5861 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2755,Z6954,Z2755,Z2755⟩⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,⟨Z1415,(R (R Z5187 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2247,Z6132,Z2247,Z2247⟩,⟨Z3018,Z7317,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7706 u104 104),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4503 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R (R Z5440 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6520,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z270,Z3677,Z270,Z270⟩,⟨(R u88 Z1124 88),Z4761,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5695 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2587 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3889,Z459,Z459⟩,⟨Z1344,Z4978,Z1344,Z1344⟩,⟨Z2164,(R (R Z5970 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u103 Z2816 103),Z7028,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z575,Z4206,Z575,Z575⟩,⟨(R u29 Z1476 29),Z5273,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2277,Z6218,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,Z7834,(R u65 Z118 65)⟩,⟨(R Z930 u84 84),Z4608,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1796 103),(R Z5504 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2496 49),(R Z6572 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z294,Z3729,Z294,Z294⟩,⟨(R Z1171 u24 24),(R (R Z4823 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1968,Z5773,Z1968,Z1968⟩,⟨Z2628,Z6834,Z2628,Z2628⟩⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,⟨Z1365,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1365,Z1365⟩,⟨Z2188,Z6012,Z2188,Z2188⟩,⟨(R u64 Z2854 64),Z7084,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z605,Z4251,Z605,Z605⟩,⟨(R u93 Z1498 93),(R Z5318 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),(R (R Z7448 u16 16) u80 80),(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R (R Z7486 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),Z4314,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z174,Z3585,Z174,Z174⟩,⟨Z992,(R (R Z4698 u60 60) u124 124),Z992,Z992⟩,⟨Z1831,(R (R Z5578 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z6644,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3799,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1243 88),Z4897,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2042,(R (R (R Z5814 u60 60) u124 124) u126 126),Z2042,Z2042⟩,⟨(R u113 Z2708 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,(R Z4128 u84 84),Z522,Z522⟩,⟨Z1400,Z5133,Z1400,Z1400⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R Z2968 u60 60),Z7278,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,Z7558,(R u1 Z43 1)⟩,⟨Z750,Z4418,Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5410 u84 84) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),Z6432,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1091,(R (R Z4727 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1854,(R (R Z5640 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6725,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3855,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1316,(R Z4939 u84 84),Z1316,Z1316⟩,⟨(R u109 Z2115 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,(R Z6993 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z559,Z4169,Z559,Z559⟩,⟨(R Z1437 u60 60),(R Z5193 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2255,Z6152,Z2255,Z2255⟩,⟨Z3042,(R (R Z7398 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R Z7741 u104 104),(R u1 Z90 1)⟩,⟨Z883,Z4563,Z883,Z883⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨Z2440,(R Z6540 u104 104),Z2440,Z2440⟩⟩,⟨⟨Z281,Z3694,Z281,Z281⟩,⟨(R u88 Z1134 88),(R Z4789 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1931,Z5701,Z1931,Z1931⟩,⟨(R u49 Z2591 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z472,Z3992,Z472,Z472⟩,⟨Z1349,Z5024,Z1349,Z1349⟩,⟨Z2173,Z5980,Z2173,Z2173⟩,⟨(R u103 Z2827 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z585,Z4219,Z585,Z585⟩,⟨(R u93 Z1485 93),Z5292,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2286,(R (R Z6234 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3183,(R (R Z7421 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3530,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R Z4615 u126 126),Z934,Z934⟩,⟨(R u103 Z1809 103),(R Z5508 u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2502 49),Z6580,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z298,Z3737,Z298,Z298⟩,⟨(R u88 Z1177 88),Z4844,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1973 u104 104),(R (R Z5780 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2649 u60 60),Z6843,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z501,Z4062,Z501,Z501⟩,⟨Z1374,Z5068,Z1374,Z1374⟩,⟨Z2197,Z6022,Z2197,Z2197⟩,⟨(R u88 Z2870 88),(R (R Z7173 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4258 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5325 u84 84) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R (R Z7454 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z6 1)⟩,⟨Z618,(R Z4277 u84 84),Z618,Z618⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5345 u84 84),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2321 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z146,Z3539,Z146,Z146⟩,⟨Z954,(R (R Z4662 u60 60) u124 124),Z954,Z954⟩,⟨Z1820,Z5545,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z6606 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z306,Z3760,Z306,Z306⟩,⟨(R u88 Z1183 88),Z4863,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2016 103),Z5785,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2654 u60 60),Z6863,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z507,Z4087,Z507,Z507⟩,⟨Z1384,(R Z5084 u84 84),Z1384,Z1384⟩,⟨Z2211,Z6040,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z7515,(R u65 Z31 65)⟩,⟨(R Z718 u80 80),Z4342,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6362,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z185,Z3595,Z185,Z185⟩,⟨Z1003,(R (R Z4710 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1836,(R (R Z5585 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2526 49),Z6666,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3818,Z353,Z353⟩,⟨(R u29 Z1260 29),(R (R Z4902 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2047,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2047,Z2047⟩,⟨Z2742,(R (R Z6940 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z537,Z4142,Z537,Z537⟩,⟨Z1407,(R Z5163 u126 126),Z1407,Z1407⟩,⟨Z2239,Z6102,Z2239,Z2239⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7301 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R Z7589 u104 104),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),(R (R Z4459 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5415 u60 60) u84 84) u124 124) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z250,Z3653,Z250,Z250⟩,⟨(R Z1116 u24 24),Z4736,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2558 113),(R Z6756 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨Z1327,(R (R Z4950 u84 84) u126 126),Z1327,Z1327⟩,⟨Z2150,Z5954,Z2150,Z2150⟩,⟨(R Z2784 u126 126),(R Z7009 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z564,(R (R Z4180 u60 60) u124 124),Z564,Z564⟩,⟨(R u96 Z1451 96),(R (R Z5219 u60 60) u124 124),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2267 u60 60),Z6192,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3048 u124 124),(R (R Z7404 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,Z7760,(R u1 Z101 1)⟩,⟨Z901,(R Z4583 u126 126),Z901,Z901⟩,⟨Z1761,(R (R Z5496 u60 60) u124 124),Z1761,Z1761⟩,⟨(R (R Z2483 u80 80) u104 104),Z6552,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z287,Z3715,Z287,Z287⟩,⟨Z1146,(R (R (R Z4796 u60 60) u84 84) u124 124),Z1146,Z1146⟩,⟨Z1945,Z5757,Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,Z4035,Z483,Z483⟩,⟨Z1355,(R (R Z5044 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2180,Z5994,Z2180,Z2180⟩,⟨Z2841,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z591 u16 16),Z4235,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z5303,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2294 u124 124),Z6266,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3260 u128 128),(R (R Z7439 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R (R Z7468 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5359 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z161,Z3570,Z161,Z161⟩,⟨Z962,Z4679,Z962,Z962⟩,⟨Z1824,(R (R Z5556 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2513 113),(R Z6620 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z4872,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5799 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6875,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z511,(R (R Z4111 u60 60) u124 124),Z511,Z511⟩,⟨Z1389,(R (R Z5099 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2217,Z6060,Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z7524,(R u1 Z36 1)⟩,⟨Z722,Z4356,Z722,Z722⟩,⟨(R u93 Z1594 93),(R Z5399 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),Z6406,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3633,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1010 u24 24),(R Z4715 u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1840,(R (R Z5614 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3842,Z366,Z366⟩,⟨(R u93 Z1281 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2051 u39 39),Z5856,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2750,Z6948,Z2750,Z2750⟩⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,⟨Z1411,(R Z5181 u126 126),Z1411,Z1411⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨Z2999,Z7309,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7618,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4479,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6512,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨Z1120,Z4750,Z1120,Z1120⟩,⟨(R Z1870 u104 104),(R (R Z5677 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2577 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z4965,Z1335,Z1335⟩,⟨Z2157,Z5962,Z2157,Z2157⟩,⟨Z2802,(R Z7014 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z569,Z4194,Z569,Z569⟩,⟨(R u29 Z1472 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2272,Z6208,Z2272,Z2272⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7408 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R Z7809 u104 104),(R u65 Z115 65)⟩,⟨Z926,Z4599,Z926,Z926⟩,⟨(R Z1787 u39 39),(R Z5501 u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6560,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z291,Z3721,Z291,Z291⟩,⟨Z1167,(R (R Z4810 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1950,Z5769,Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,(R (R Z4040 u60 60) u124 124),Z491,Z491⟩,⟨Z1359,(R (R Z5051 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2185,Z6004,Z2185,Z2185⟩,⟨(R u64 Z2848 64),(R (R Z7079 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z599,(R Z4246 u126 126),Z599,Z599⟩,⟨(R u93 Z1494 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3267 64),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R (R Z7477 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z671,(R (R Z4306 u84 84) u126 126),Z671,Z671⟩,⟨(R u29 Z1565 29),(R Z5376 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z166,Z3577,Z166,Z166⟩,⟨(R Z986 u84 84),Z4691,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R (R Z5574 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6638,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3794,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1237 88),Z4888,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5810,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6914,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨Z2224,(R Z6072 u104 104),Z2224,Z2224⟩,⟨Z2952,Z7213,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7533,(R u1 Z40 1)⟩,⟨(R Z746 u16 16),(R Z4364 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R (R Z5405 u60 60) u84 84) u124 124),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R Z2381 u126 126),Z6424,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R Z5635 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z6718,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3848,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1304,Z4932,Z1304,Z1304⟩,⟨Z2056,(R Z5862 u126 126),Z2056,Z2056⟩,⟨Z2757,Z6961,Z2757,Z2757⟩⟩,⟨⟨Z555,Z4165,Z555,Z555⟩,⟨Z1416,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1416,Z1416⟩,⟨Z2249,Z6142,Z2249,Z2249⟩,⟨(R Z3023 u60 60),Z7318,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z7718,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4507 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6524,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z275,Z3689,Z275,Z275⟩,⟨(R u88 Z1125 88),(R (R Z4765 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z465,Z3979,Z465,Z465⟩,⟨Z1345,Z4986,Z1345,Z1345⟩,⟨Z2166,(R (R Z5972 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u103 Z2819 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z579,Z4207,Z579,Z579⟩,⟨(R u29 Z1477 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,Z6222,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3514,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z931 u84 84),(R (R Z4611 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1797 103),Z5505,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2497 49),Z6574,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z295,Z3732,Z295,Z295⟩,⟨(R Z1172 u24 24),Z4825,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,Z5774,Z1969,Z1969⟩,⟨Z2640,(R Z6840 u104 104),Z2640,Z2640⟩⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,⟨Z1368,(R (R Z5055 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨(R u64 Z2857 64),Z7089,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z606,(R Z4253 u84 84),Z606,Z606⟩,⟨(R u93 Z1499 93),(R Z5322 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R (R Z6297 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R (R Z7450 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z7490,(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4318,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5380 u84 84) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2334 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z176,Z3589,Z176,Z176⟩,⟨Z993,(R (R Z4699 u60 60) u124 124),Z993,Z993⟩,⟨Z1832,(R Z5579 u126 126),Z1832,Z1832⟩,⟨Z2522,Z6648,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z342 103),Z3800,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (R Z4898 u60 60) u124 124),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2043,(R (R Z5815 u60 60) u124 124),Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z4130,Z524,Z524⟩,⟨Z1401,(R (R Z5135 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨(R Z2970 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,Z7564,(R u1 Z44 1)⟩,⟨Z767,Z4431,Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5411 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),Z6434,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z4728 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1858,Z5643,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6726,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3861,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1317,(R Z4942 u84 84),Z1317,Z1317⟩,⟨(R u109 Z2116 109),(R Z5868 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z6994,Z2779,Z2779⟩⟩,⟨⟨Z560,Z4175,Z560,Z560⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5203 u84 84),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2257,Z6158,Z2257,Z2257⟩,⟨Z3043,(R (R Z7400 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7742 u104 104),(R u1 Z91 1)⟩,⟨Z894,Z4567,Z894,Z894⟩,⟨Z1756,(R (R Z5478 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u64 Z2449 64),Z6542,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z282,Z3707,Z282,Z282⟩,⟨(R u88 Z1135 88),(R Z4790 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1936,(R (R Z5702 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2602 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,Z4003,Z475,Z475⟩,⟨Z1350,(R (R Z5026 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨(R u103 Z2830 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z586 u16 16),Z4227,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),Z5293,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2289 u124 124),(R (R Z6235 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3211,(R (R Z7434 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R Z4616 u126 126),Z936,Z936⟩,⟨(R u103 Z1810 103),(R (R Z5518 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2505 49),Z6584,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z299,Z3738,Z299,Z299⟩,⟨(R u88 Z1178 88),(R (R Z4846 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1974 u104 104),(R Z5781 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2650 u60 60),(R Z6848 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z502,Z4071,Z502,Z502⟩,⟨Z1380,(R (R Z5070 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2198,Z6024,Z2198,Z2198⟩,⟨(R u88 Z2873 88),Z7174,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4266 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5335 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R (R Z7455 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4280 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2322 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z158,Z3540,Z158,Z158⟩,⟨Z957,(R (R Z4663 u60 60) u124 124),Z957,Z957⟩,⟨Z1821,Z5547,Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R Z6608 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,⟨(R u88 Z1184 88),Z4864,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2019 103),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2660,Z6864,Z2660,Z2660⟩⟩,⟨⟨Z508,Z4095,Z508,Z508⟩,⟨Z1385,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1385,Z1385⟩,⟨Z2212,(R (R Z6042 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u49 Z2902 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7516,(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z4343,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5388 u84 84) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),Z6378,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3613,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1004,(R (R Z4711 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1837,(R (R Z5595 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6668,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨(R u29 Z1261 29),(R Z4903 u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2048,(R (R Z5851 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2743,(R (R Z6941 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z542,Z4151,Z542,Z542⟩,⟨Z1408,Z5173,Z1408,Z1408⟩,⟨Z2240,(R (R Z6110 u16 16) u80 80),Z2240,Z2240⟩,⟨(R Z2996 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7592,(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R Z4463 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1712,Z1712⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z259,Z3654,Z259,Z259⟩,⟨(R Z1117 u24 24),Z4744,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u104 104),(R Z5652 u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2574,Z6759,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z4959,Z1328,Z1328⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨(R Z2785 u126 126),(R Z7010 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z565,(R Z4183 u126 126),Z565,Z565⟩,⟨(R (R Z1463 u84 84) u124 124),Z5230,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2268 u60 60),Z6194,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3049 u124 124),(R (R Z7405 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R Z7770 u104 104),(R u1 Z102 1)⟩,⟨Z906,Z4587,Z906,Z906⟩,⟨Z1762,(R Z5497 u126 126),Z1762,Z1762⟩,⟨(R (R Z2484 u80 80) u128 128),Z6554,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,⟨Z1148,(R (R Z4797 u84 84) u126 126),Z1148,Z1148⟩,⟨Z1946,(R (R Z5758 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z485,Z4036,Z485,Z485⟩,⟨Z1356,(R (R Z5048 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2182,Z5996,Z2182,Z2182⟩,⟨(R u64 Z2842 64),(R (R Z7075 u16 16) u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z593,Z4239,Z593,Z593⟩,⟨(R u93 Z1491 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z6270,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3261 u128 128),(R (R Z7441 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R (R Z7471 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4298 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z163,Z3572,Z163,Z163⟩,⟨(R Z983 u84 84),Z4680,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,Z5567,Z1825,Z1825⟩,⟨(R u113 Z2514 113),(R Z6624 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3773,Z328,Z328⟩,⟨(R u88 Z1230 88),(R (R Z4873 u60 60) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5800 u126 126),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2677 u84 84),(R (R Z6886 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z512,(R Z4115 u126 126),Z512,Z512⟩,⟨Z1390,Z5106,Z1390,Z1390⟩,⟨Z2218,Z6062,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,Z7525,(R u1 Z37 1)⟩,⟨Z724,(R (R Z4358 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1595 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3635,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1044 29),(R Z4716 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1844,Z5620,Z1844,Z1844⟩,⟨(R u49 Z2531 49),Z6696,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3843,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R Z4919 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u39 39),(R (R Z5857 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2752,Z6949,Z2752,Z2752⟩⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,⟨Z1412,(R (R Z5184 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2244,Z6128,Z2244,Z2244⟩,⟨Z3011,Z7310,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7624,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4487,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5427,Z1735,Z1735⟩,⟨(R u109 Z2420 109),Z6516,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z267,Z3674,Z267,Z267⟩,⟨(R Z1121 u24 24),(R Z4752 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5688,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2578 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z4974,Z1336,Z1336⟩,⟨Z2158,Z5964,Z2158,Z2158⟩,⟨Z2805,Z7016,Z2805,Z2805⟩⟩,⟨⟨Z573,Z4198,Z573,Z573⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,Z6210,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7409 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z7818,(R u65 Z116 65)⟩,⟨Z927,Z4606,Z927,Z927⟩,⟨(R Z1788 u39 39),Z5502,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2490 49),Z6561,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,⟨(R Z1169 u24 24),Z4812,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,(R (R Z5771 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,(R Z4044 u126 126),Z492,Z492⟩,⟨Z1360,(R Z5052 u126 126),Z1360,Z1360⟩,⟨Z2186,Z6006,Z2186,Z2186⟩,⟨(R u64 Z2851 64),(R (R Z7080 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z600,(R Z4247 u126 126),Z600,Z600⟩,⟨(R u93 Z1495 93),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3272 64),(R (R Z7446 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R (R Z7481 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R (R Z4308 u84 84) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5377 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z167,Z3581,Z167,Z167⟩,⟨Z988,Z4694,Z988,Z988⟩,⟨Z1829,(R Z5575 u126 126),Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z6640,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨(R u96 (R u88 Z1241 88) 96),(R (R Z4891 u60 60) u124 124),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u103 Z2029 103),(R (R Z5811 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2681,(R (R Z6917 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,⟨Z1395,(R (R Z5124 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨Z2953,(R Z7249 u104 104),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,Z7546,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),Z4402,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5408 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z6426,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5636 u126 126),Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z6721,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z380,Z3850,Z380,Z380⟩,⟨Z1307,(R Z4935 u126 126),Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2763,(R Z6963 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,⟨Z1421,(R (R Z5191 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2251,Z6146,Z2251,Z2251⟩,⟨Z3037,Z7327,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z7724,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4511,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z6534,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z276,Z3690,Z276,Z276⟩,⟨(R u88 Z1132 88),Z4767,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1925,(R (R Z5699 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2589 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,⟨Z1347,(R (R Z4988 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨(R u103 Z2821 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z580,Z4213,Z580,Z580⟩,⟨(R u29 Z1483 29),Z5280,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2281,Z6224,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z932 u84 84),(R (R Z4612 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1799,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2499 49),Z6576,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨(R Z1173 u24 24),Z4828,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1971 u104 104),Z5775,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2644,Z6841,Z2644,Z2644⟩⟩,⟨⟨Z499,Z4052,Z499,Z499⟩,⟨Z1369,(R Z5056 u126 126),Z1369,Z1369⟩,⟨Z2191,Z6018,Z2191,Z2191⟩,⟨(R Z2863 u24 24),Z7092,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z607,(R Z4254 u84 84),Z607,Z607⟩,⟨Z1500,(R Z5323 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R (R Z7451 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,Z7495,(R u65 Z28 65)⟩,⟨Z696,Z4322,Z696,Z696⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5383 u84 84),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2335 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z178,Z3591,Z178,Z178⟩,⟨Z997,(R (R Z4700 u60 60) u124 124),Z997,Z997⟩,⟨Z1833,Z5580,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6656,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3811,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z4899 u126 126),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z2044,(R (R Z5840 u60 60) u124 124),Z2044,Z2044⟩,⟨(R u113 Z2720 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,⟨Z1403,(R (R Z5154 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨Z2992,(R (R Z7294 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R Z7580 u104 104),(R u1 Z45 1)⟩,⟨Z768,Z4434,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),Z6436,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,(R Z4730 u126 126),Z1102,Z1102⟩,⟨Z1859,(R (R Z5644 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3866,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,(R Z4947 u84 84),Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2781 u126 126),Z6995,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z561,Z4176,Z561,Z561⟩,⟨(R u96 Z1440 96),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2260,Z6170,Z2260,Z2260⟩,⟨Z3044,(R (R Z7401 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7748,(R u1 Z92 1)⟩,⟨Z895,Z4576,Z895,Z895⟩,⟨Z1757,Z5489,Z1757,Z1757⟩,⟨(R u64 Z2452 64),Z6544,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z283,Z3708,Z283,Z283⟩,⟨(R u88 Z1137 88),(R Z4792 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1937,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1937,Z1937⟩,⟨(R u113 Z2603 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,⟨Z1352,Z5037,Z1352,Z1352⟩,⟨Z2176,Z5988,Z2176,Z2176⟩,⟨(R u103 Z2833 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z587 u16 16),Z4229,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2291 u124 124),Z6238,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 Z3216 64),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,Z4619,Z941,Z941⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u88 Z1179 88),Z4859,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,⟨Z2651,(R Z6856 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,⟨Z1381,(R Z5075 u84 84),Z1381,Z1381⟩,⟨Z2199,Z6032,Z2199,Z2199⟩,⟨(R u88 Z2879 88),(R (R Z7188 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4274 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,(R (R Z7456 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28828 ok28828)
