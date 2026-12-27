import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s20546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044931) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 810743595539005486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1630279) (lf 141303419363561)) (node (node (lf 92919001325701) (lf 8855193843688383250456) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (lf 14295916691) (lf 3227907)) (node (node (lf 1140973577) (lf 819740899189112860) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 82472901722126) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 3244369)) (node (node (lf 100615985488007) (lf 1080950779504328734) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 107764488110136) (lf 4094009373) (lf 4094009373)) (lf 15638257863) (lf 1008892084880957468))) (node (node (node (lf 7158066364012550996100) (lf 6346391609265000529936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1080959575597350958) (lf 1368103) (lf 1368103)) (lf 5973286981) (lf 2007157)) (node (node (lf 13624254603) (lf 7896071238244798824472) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 117660629778496) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9002984002601856041108) (lf 3408153)) (node (node (lf 46731190509587) (lf 10469605404) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 1228822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376054815) (lf 3440993)) (node (node (lf 10330428896601853558792) (lf 98967321215016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228309023) (lf 1080992019110461640) (lf 10603749406))) (node (node (node (lf 13221601413) (lf 7084369458605781860368) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1044953874296258696) (lf 16577781975)) (node (node (lf 95117487743109) (lf 6346391615862070296604) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 15033172044) (lf 1466419) (lf 1466419)) (lf 118211661586583) (lf 3309861)) (node (node (lf 117108525703317) (lf 8264916051025648255006) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974313) (lf 130853024677926) (lf 101717107974313) (lf 101717107974313)) (lf 1876131) (lf 3449251)) (node (node (lf 972878684850651272) (lf 8264925065921484406828) (lf 972878684850651272) (lf 972878684850651272)) (lf 1441222253865320508) (lf 16175177963) (lf 864791188308672547))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 131953475846196) (lf 828755251310133384) (lf 828755251310133384)) (lf 15973531790) (lf 17181884654)) (node (node (lf 87420906365063) (lf 8855211860285916020764) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 101164197019656) (lf 134702322573461) (lf 134702322573461)) (lf 119311441764505) (lf 3473729)) (node (node (lf 47830836387863) (lf 8264961087021922041886) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 130854232637496) (lf 499755) (lf 499755)) (lf 15638241445) (lf 734173610880778264)) (node (node (lf 104464276177038) (lf 105564659515436) (lf 104464276177038) (lf 104464276177038)) (lf 1663171) (lf 16175194287) (lf 123151745384515)))) (node (node (node (node (lf 1138821) (lf 6715299469142098378768) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 7084369475098456277038) (lf 125905692598437) (lf 125905692598437)) (lf 14430052551) (lf 132507124990184)) (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856059404) (lf 109964048269376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 48933972254741) (lf 3482023)) (node (node (lf 79724123619464) (lf 864776895462899740) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 127552879132686) (lf 101717107957911) (lf 101717107957911)) (lf 6510321741) (lf 3473749)) (node (node (lf 6715326495144419672198) (lf 8855392005370522796062) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581245) (lf 134152767569976) (lf 1581245) (lf 1581245)) (lf 16040911015) (lf 10469531676))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 116559910174766) (lf 96218610196615) (lf 96218610196615)) (lf 48933166948361) (lf 16443662549)) (node (node (lf 1155085) (lf 954846689524023320) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 954873077803089992) (lf 61026049777679) (lf 61026049777679)) (lf 48934106488855) (lf 3440925)) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 140747555733526) (lf 1515577) (lf 1515577)) (lf 8657838169) (lf 3178857)) (node (node (lf 84122774184073) (lf 105564391079976) (lf 84122774184073) (lf 84122774184073)) (lf 12953575583) (lf 1080992018976014504) (lf 819749701120606252))) (node (node (node (lf 1543577607) (lf 864770298393133072) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 954862082686812212) (lf 57727112241189) (lf 57727112241189)) (lf 42336231399437) (lf 17248985325)) (node (node (lf 702640716170477700) (lf 7822131141761518780444) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308936883) (lf 131955623329876) (lf 16308936883) (lf 16308936883)) (lf 1108004270018969750) (lf 3457325)) (node (node (lf 99516339626117) (lf 783713201681711134) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107875993) (lf 1769560) (lf 101717107875993) (lf 101717107875993)) (lf 1990891) (lf 3383707)) (node (node (lf 1279072875734867988) (lf 8264952087519248678956) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 106115624304824) (lf 132507057823917) (lf 12214362166))) (node (node (node (lf 7305658333200028598407) (lf 6198808653873847435288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 105565330604086) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 7584096333) (lf 16510730430)) (node (node (lf 10671497359) (lf 783712102170083356) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 7969876220142187741192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622395033) (lf 3178821)) (node (node (lf 87421443301523) (lf 7822284265248361283614) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 127556503011396) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 89620398833688)) (node (node (lf 303139) (lf 1008900880974053420) (lf 303139) (lf 303139)) (lf 46734412128261) (lf 1958119) (lf 1335372)))) (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 100067235512366) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497927) (lf 1990771)) (node (node (lf 7379382255801213173892) (lf 95667712540696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 1080969471202000960) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726248130400632852) (lf 3211529)) (node (node (lf 9731932296) (lf 8855301932278463594524) (lf 9731932296) (lf 9731932296)) (node (lf 100617327796375) (lf 91269397528596) (lf 100617327796375) (lf 100617327796375)) (lf 6241755165) (lf 3424599)) (node (node (lf 7896026205551489900678) (lf 117658348077086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12684992669) (lf 62129453998121) (lf 819741998096760862))) (node (node (node (lf 4630683653) (lf 774698305845559312) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 123156980039726) (lf 127004935774343) (lf 127004935774343)) (lf 128106595147913) (lf 16443416757)) (node (node (lf 42334217707533) (lf 7896161310237346398232) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 117661166649416) (lf 131403384971407) (lf 131403384971407)) (lf 103366625961301253300994070) (lf 3359007)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 101166076067876) (lf 35737953558569) (lf 35737953558569)) (lf 17181712600) (lf 3285391)) (node (node (lf 101715094446217) (lf 11274911784) (lf 101715094446217) (lf 101715094446217)) (lf 1564855) (lf 15906726059) (lf 819750800632234030))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 12080218164) (lf 31338833158153) (lf 31338833158153)) (lf 100344827939107644646129676) (lf 140753864851676)) (node (node (lf 774704907479523460) (lf 7084306414808068325404) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (lf 48934106603545) (lf 3359031)) (node (node (lf 6641530511650192507012) (lf 7084360459103108497438) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288604825) (lf 1998964) (lf 106115288604825) (lf 106115288604825)) (lf 7047258181) (lf 819744752043212816)) (node (node (lf 120958896808084) (lf 819749695282135084) (lf 120958896808084) (lf 120958896808084)) (lf 140750441922744) (lf 1957999) (lf 12885450816))) (node (node (node (lf 79791760605869319544422404) (lf 6198817661073102192664) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 963870381587398710) (lf 11745468587) (lf 11745468587)) (lf 6510157841) (lf 2105585)) (node (node (lf 11745222795) (lf 7084360458003596869660) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 1146892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008925627771322520) (lf 3162439)) (node (node (lf 100615985504407) (lf 105563719991326) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564843) (lf 127557845188696) (lf 1564843) (lf 1564843)) (lf 1892455) (lf 711654507528044572)) (node (node (lf 1351843) (lf 116559775957036) (lf 1351843) (lf 1351843)) (lf 125908377215173) (lf 1974385) (lf 14228414548)))) (node (node (node (node (lf 1204363) (lf 702640711807500304) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 8265006131814288850990) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1646665) (lf 16443662515)) (node (node (lf 7379454317793767399556) (lf 8264961083723387158552) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877763674276) (lf 8855392024062220468288) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 134704470204565) (lf 3178773)) (node (node (lf 12013723795) (lf 954848888547278876) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 118757188632596) (lf 135802505322663) (lf 135802505322663)) (lf 14832803997) (lf 3539291)) (node (node (lf 31337759301653) (lf 6420241649148895789096) (lf 31337759301653) (lf 31337759301653)) (lf 4362592311) (lf 132506789388489) (lf 954849988058832926))) (node (node (node (lf 11074084997) (lf 95667175669776) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 864790089602433076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1044953874296258756) (lf 1684411688424226870)) (node (node (lf 86321394720907) (lf 8855401009271242670104) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 1008922871206674508) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 119311441748119) (lf 3522847)) (node (node (lf 117108525670547) (lf 92369580261406) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 101166210285606) (lf 35737953542169) (lf 35737953542169)) (lf 942187) (lf 3309941)) (node (node (lf 828746454143238280) (lf 131952670539816) (lf 828746454143238280) (lf 828746454143238280)) (lf 1581121) (lf 1941613) (lf 864790095440904244))) (node (node (node (lf 11208302727) (lf 954842291477512208) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 8855401024664405458996) (lf 101716168335497) (lf 101716168335497)) (lf 16040648847) (lf 134156258083004)) (node (node (lf 9961448974183116652550) (lf 6715389547731715719196) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 82472499068936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287332377) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 98966650126366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864792845495894168) (lf 108863999754296) (lf 864792845495894168) (lf 864792845495894168)) (lf 6778560549) (lf 9663963152)) (node (node (lf 1288063580368977934) (lf 7822284272944942678060) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 614467) (lf 16175194343) (lf 116553870311459))) (node (node (node (lf 92919001325703) (lf 6346436649659320827928) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016811) (lf 116560447045686) (lf 15772016811) (lf 15772016811)) (lf 1728595) (lf 17248952545)) (node (node (lf 11745353871) (lf 8264952078723155656732) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 90169349013516) (lf 31339772698647) (lf 31339772698647)) (lf 680011) (lf 3375437)) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575917) (lf 101166076067876) (lf 4362575917) (lf 4362575917)) (lf 7986798663) (lf 864780749122306076)) (node (node (lf 1351717) (lf 8855446056262632734764) (lf 1351717) (lf 1351717)) (lf 954873085387358340) (lf 7584194665) (lf 15033720928))))) (node (node (node (node (node (lf 548871) (lf 16107724912) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 8264952088618760306734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12027736550504451858498) (lf 141303419347177)) (node (node (lf 110511187370117) (lf 92369177608216) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068316684945203691532) (lf 131953610063926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 16309215443) (lf 3260675)) (node (node (lf 1140957193) (lf 7822239228152575868956) (lf 1140957193) (lf 1140957193)) (node (lf 93694038668630720082395158) (lf 90169483231246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14765670602) (lf 3375445)) (node (node (lf 118208171532423) (lf 10603823134) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 127555697705016) (lf 12953559221) (lf 12953559221)) (lf 15638257831) (lf 1008913529384468508))) (node (node (node (lf 1089541) (lf 7084261372214724771856) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 11677564974) (lf 30239724216359) (lf 30239724216359)) (lf 7047028805) (lf 1675403390463279156)) (node (node (lf 11476787339) (lf 8265006119719660945432) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 8855446067257749012544) (lf 1433647) (lf 1433647)) (lf 9003002017000365523092) (lf 3424537)) (node (node (lf 29139004497941) (lf 7896161312436369653788) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 101165136543766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3490145)) (node (node (lf 10330573011789929414664) (lf 8264961092519480180776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4228243487) (lf 1080992019110461608) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 819734302119346192) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 900818886621462580) (lf 1384489) (lf 1384489)) (lf 1925323) (lf 16577781943)) (node (node (lf 95118293082253) (lf 6641539521041959993372) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 16107044940) (lf 3691421747) (lf 3691421747)) (lf 1108004270019068102) (lf 3162407)) (node (node (lf 99516071190661) (lf 8855211861385427648542) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 1507384) (lf 101717107974297) (lf 101717107974297)) (lf 1925351) (lf 3187075)) (node (node (lf 1286173) (lf 95669054717996) (lf 1286173) (lf 1286173)) (lf 1441222253865320504) (lf 132507057873069) (lf 864791194952532022))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468516) (lf 864791189114060854) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 130855441318030) (lf 140753999085758)) (node (node (lf 96216999387271) (lf 94568469331996) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 118756383326216) (lf 101716973625493) (lf 101716973625493)) (lf 123709622509721) (lf 3506497)) (node (node (lf 47832447000599) (lf 8855256897381701435422) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 140749837434936) (lf 516139) (lf 516139)) (lf 16443613413) (lf 774708756306296856)) (node (node (lf 10671538318) (lf 8855337969871575646252) (lf 10671538318) (lf 10671538318)) (lf 1728707) (lf 1958123) (lf 131948912148515)))) (node (node (node (node (lf 1204357) (lf 684626313297985552) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 819750794793762862) (lf 99517145063557) (lf 99517145063557)) (lf 15503794375) (lf 140753663541484)) (node (node (lf 110512261177481) (lf 7084333434206809341976) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856010252) (lf 954868679756578880) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 64327135043605) (lf 3514795)) (node (node (lf 79724123619464) (lf 7822284264148849655836) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669491) (lf 101164599672846) (lf 135802102669491) (lf 135802102669491)) (lf 6510321693) (lf 3539285)) (node (node (lf 7895918115861830975622) (lf 116558836432926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 7969876246530466807864) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 783715955963707422))) (node (node (node (lf 2483134469) (lf 8264898028930557345808) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 8855401021365870575662) (lf 127005338443943) (lf 127005338443943)) (lf 57729259970569) (lf 16443662517)) (node (node (lf 24740957888523) (lf 963853888912982040) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142112669538808283150) (lf 1080973869248512072) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 65426915254295) (lf 3473693)) (node (node (lf 46731190509573) (lf 8265105201110486532124) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558581) (lf 9445705825730765193238) (lf 35737953558581) (lf 35737953558581)) (lf 12987084341976450695256) (lf 3195245)) (node (node (lf 101715094462613) (lf 8265042157312772997160) (lf 101715094462613) (lf 101715094462613)) (lf 1581247) (lf 7449976939) (lf 900814488306475052))) (node (node (node (lf 4764803079) (lf 7822284257551779889168) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 963869282075770932) (lf 31338833174537) (lf 31338833174537)) (lf 7315497029) (lf 17248919773)) (node (node (lf 774698310208405636) (lf 8264852999531353325596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 8855446079352376918102) (lf 12282388627) (lf 12282388627)) (lf 1108003719927611542) (lf 3359023)) (node (node (lf 117108525670533) (lf 8264925058224903012382) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703145) (lf 1900648) (lf 106115288703145) (lf 106115288703145)) (lf 1925283) (lf 3211649)) (node (node (lf 1279072875734867980) (lf 8855247897879028072492) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1153027620231151800) (lf 16175177901) (lf 963875879145439267))) (node (node (node (lf 1122313) (lf 702645109854011416) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 8855337975369133785142) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6510190609) (lf 2105473)) (node (node (lf 11745239183) (lf 8264925057125391384604) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 8560172030501967134728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008925627905638600) (lf 3195205)) (node (node (lf 100615582834835) (lf 7896071241543333707806) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 140750642741316) (lf 1548467) (lf 1548467)) (lf 16443547813) (lf 10939990040)) (node (node (lf 319523) (lf 1080958476085723180) (lf 319523) (lf 319523)) (lf 97926090784102505085681668) (lf 16040911023) (lf 622659)))) (node (node (node (node (lf 1204359) (lf 5829873768000938803216) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 864786791067549742) (lf 125905692565637) (lf 125905692565637)) (lf 15503909063) (lf 7986913395)) (node (node (lf 7379454313395251101828) (lf 810731500911099928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 12885524544) (lf 130304812884133) (lf 130304812884133)) (lf 134704738771141) (lf 3178765)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 1212436) (lf 135801968418983) (lf 135801968418983)) (lf 1843421) (lf 3359067)) (node (node (lf 7896026205551422750854) (lf 8855446048566051340318) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548461) (lf 13282128667113555558440) (lf 864780749256523806))) (node (node (node (lf 4630814725) (lf 7822194185559232315408) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 131953073193006) (lf 100617059360903) (lf 100617059360903)) (lf 119310502109321) (lf 1103514964915290292)) (node (node (lf 24740957888517) (lf 8855392002071987912728) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384938639) (lf 123158724870216) (lf 131403384938639) (lf 131403384938639)) (lf 103367511432038939215151126) (lf 3408159)) (node (node (lf 99516071190675) (lf 131951865233436) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 118758262374436) (lf 35737953558553) (lf 35737953558553)) (lf 843877) (lf 3457393)) (node (node (lf 119307280490633) (lf 8265105207707556298792) (lf 119307280490633) (lf 119307280490633)) (lf 12819226783) (lf 16040943819) (lf 864786796906020910))) (node (node (node (lf 4765048839) (lf 900799095412162576) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 7896161325630509187124) (lf 57728185999397) (lf 57728185999397)) (lf 16040681671) (lf 140753864851644)) (node (node (lf 1171471) (lf 8264898035527627112476) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 76974940848136) (lf 29140480991253) (lf 29140480991253)) (lf 53332287348809) (lf 3424567)) (node (node (lf 7822122132367603810436) (lf 810734799445983262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864792845495992488) (lf 2015350) (lf 864792845495992488) (lf 864792845495992488)) (lf 7315693637) (lf 864780748316999696)) (node (node (lf 120958896808076) (lf 8264961094718503436332) (lf 120958896808076) (lf 120958896808076)) (lf 140750441906360) (lf 1648379043718709350) (lf 109956263641155))) (node (node (node (lf 84122371432583) (lf 7895918115857467949080) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 1008906378532192310) (lf 11611234443) (lf 11611234443)) (lf 7583899665) (lf 2105569)) (node (node (lf 96217938911367) (lf 810733699934355484) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 107761535320076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778333) (lf 3211591)) (node (node (lf 118208171548823) (lf 900806791993557022) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 140751984918616) (lf 1466539) (lf 1466539)) (lf 7047274567) (lf 774708756574732316)) (node (node (lf 1368227) (lf 8265105209906579554348) (lf 1368227) (lf 1368227)) (lf 117111478853765) (lf 62129856946281) (lf 14227767363)))) (node (node (node (node (lf 1335435) (lf 7822122127965194256400) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 8855301942174068244526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4899528773) (lf 16577880275)) (node (node (lf 1006739467) (lf 8855256894083166552088) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 116561118134336) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9003002018649834406084) (lf 3277077)) (node (node (lf 945853788350218387) (lf 963856087936237596) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968320663) (lf 101165002326036) (lf 135801968320663) (lf 135801968320663)) (lf 1810589) (lf 3318163)) (node (node (lf 48929945346069) (lf 94569274638376) (lf 48929945346069) (lf 48929945346069)) (lf 4362592303) (lf 132506789388457) (lf 1008893184392585246))) (node (node (node (lf 13221568645) (lf 7084360451406527102992) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 7896071253637961613364) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 972888033719779464) (lf 13798700558169410289718)) (node (node (lf 95117487743115) (lf 117657945423896) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 14227767372) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 135804250415303) (lf 3178789)) (node (node (lf 117110136283283) (lf 6641602572536254922782) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638497305) (lf 118758396592166) (lf 31339638497305) (lf 31339638497305)) (lf 1892581) (lf 3162487)) (node (node (lf 972861642219094152) (lf 6641611587432091074604) (lf 972861642219094152) (lf 972861642219094152)) (lf 70922862567481) (lf 62129722466349) (lf 98966985867316))) (node (node (node (lf 13355786375) (lf 1008885487811264528) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 117659824472116) (lf 128105521160359) (lf 128105521160359)) (lf 15973564614) (lf 17249001711)) (node (node (lf 87420906365067) (lf 7084324429206577840156) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 90169080578056) (lf 101716973740197) (lf 101716973740197)) (lf 48933972287513) (lf 3375425)) (node (node (lf 7822230220957885309060) (lf 7084369466302363254814) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864792845361676440) (lf 118759604551736) (lf 864792845361676440) (lf 864792845361676440)) (lf 15906709733) (lf 10939924496)) (node (node (lf 1288081172555022350) (lf 7896071249239915102252) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 680003) (lf 16175194343) (lf 116559171977292))) (node (node (node (lf 110511187370119) (lf 7084306412609045069848) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 8265105215404137693238) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5839167571) (lf 17248952513)) (node (node (lf 6420178585566483398790) (lf 8855247889082935050268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 91268860657676) (lf 65424767508519) (lf 65424767508519)) (lf 1558297154291384394) (lf 3457357)) (node (node (lf 100615985488019) (lf 954849988058906654) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 127554355527716) (lf 4362575901) (lf 4362575901)) (lf 6912794663) (lf 89620667269148)) (node (node (lf 29140078370853) (lf 123156845821996) (lf 29140078370853) (lf 29140078370853)) (lf 1026930679425286276) (lf 13577380161132323242088) (lf 15033172035))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 5756068777307456864272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 8855247898978539700270) (lf 99517413531813) (lf 99517413531813)) (lf 12027736542807803314182) (lf 1153054011731837160)) (node (node (lf 110512261111941) (lf 6715389545532692463640) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856059428) (lf 900825483691229248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14430134419) (lf 3318163)) (node (node (lf 79724190736521) (lf 8264961085922410414108) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 91268994875406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810525) (lf 3391829)) (node (node (lf 118209782210711) (lf 7896161313535881281566) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 129754720993336) (lf 12953559213) (lf 12953559213)) (lf 16577847527) (lf 1080949679992627228))) (node (node (node (lf 1409359877) (lf 711647911062257680) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 8265096203806836424750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 4899512329) (lf 1675403390463148084)) (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 123158187999296) (lf 25841409253391) (lf 25841409253391)) (lf 9003002018649834291348) (lf 3375389)) (node (node (lf 46731190542357) (lf 8265096193911231774748) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 118757322850326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338137) (lf 3514795)) (node (node (lf 10330573028832560988180) (lf 864783492532666408) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12953575607) (lf 1049465172316979368) (lf 810742494416699427))) (node (node (node (lf 13221666949) (lf 8855256889685120040976) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 8855337974269622157364) (lf 31338833174565) (lf 31338833174565)) (lf 1663115) (lf 16577650871)) (node (node (lf 95118293049477) (lf 7084261378811794538524) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 117661971955796) (lf 12282405043) (lf 12282405043)) (lf 972895731106496662) (lf 3326247)) (node (node (lf 117108257235077) (lf 94568603549726) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719529) (lf 1605700) (lf 106115288719529) (lf 106115288719529)) (lf 1990887) (lf 3219847)) (node (node (lf 1279055281468375052) (lf 7084360466799689891884) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1441222253865304120) (lf 15906726061) (lf 1008906383028650038))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (node (lf 1044928033423917192) (lf 7896071254737473241142) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510190665) (lf 17181884606)) (node (node (lf 9731956871) (lf 6715398554930970476572) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025317) (lf 127552476479496) (lf 134702591025317) (lf 134702591025317)) (lf 119311441666201) (lf 3522881)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 108864805060676) (lf 417835) (lf 417835)) (lf 15906676933) (lf 783715955561054232)) (node (node (lf 12751986838) (lf 109962706092076) (lf 12751986838) (lf 12751986838)) (lf 1613893) (lf 16040943791) (lf 131952334995532)))) (node (node (node (node (lf 1335429) (lf 7822104113566684741648) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 8264961095818015064110) (lf 125906229469349) (lf 125906229469349)) (lf 13490512007) (lf 140753663541480)) (node (node (lf 110512261243017) (lf 8264925054926368129048) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 963875879145537600) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632900) (lf 3547567)) (node (node (lf 9731948684) (lf 7896071240443822080028) (lf 9731948684) (lf 9731948684)) (node (lf 101717107859607) (lf 118756785979406) (lf 101717107859607) (lf 101717107859607)) (lf 6241820749) (lf 3359063)) (node (node (lf 7896026205551489900690) (lf 8265105202209998159902) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 8560262128882793775160) (lf 12685058205) (lf 12685058205)) (lf 16577781927) (lf 810737553727979550))) (node (node (node (lf 4630618117) (lf 6715389541134645952528) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 117659421818926) (lf 100616656707719) (lf 100616656707719)) (lf 7047159881) (lf 16443547861)) (node (node (lf 24740957921293) (lf 1008889885857775640) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 13422395464) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 65426780905495) (lf 3490077)) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 91270471270436) (lf 31339772813353) (lf 31339772813353)) (lf 15101296856) (lf 3244397)) (node (node (lf 101715094462601) (lf 109962437656616) (lf 101715094462601) (lf 101715094462601)) (lf 12819292335) (lf 16040960235) (lf 954857684640227372))) (node (node (node (lf 1543626759) (lf 8265006115321614434320) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999399) (lf 1008905279020564532) (lf 57728185999399) (lf 57728185999399)) (lf 5167947789) (lf 17248919741)) (node (node (lf 774704907479523466) (lf 8855148809891132719132) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308953267) (lf 123159664394326) (lf 16308953267) (lf 16308953267)) (lf 1777753) (lf 3457327)) (node (node (lf 117110136348821) (lf 8855220868584682405918) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288703129) (lf 1933420) (lf 106115288703129) (lf 106115288703129)) (lf 1990819) (lf 734173610343907344)) (node (node (lf 103364630315148) (lf 98967589650476) (lf 103364630315148) (lf 103364630315148)) (lf 1153027620231151800) (lf 15906676909) (lf 1080969474624847936))) (node (node (node (lf 22541666230281) (lf 7895909108658213191704) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (lf 7583932433) (lf 70926084087873)) (node (node (lf 96217938911371) (lf 8855220867485170778140) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 8560262102494514708488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1008925627905638552) (lf 3227973)) (node (node (lf 118207768879251) (lf 8265006123018195828766) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 118760544075846) (lf 1548459) (lf 1548459)) (lf 15369543845) (lf 10201096216)) (node (node (lf 352291) (lf 11543347244) (lf 352291) (lf 352291)) (lf 97926681079912863791333380) (lf 16040911023) (lf 1597516)))) (node (node (node (node (lf 1335431) (lf 6641530507245635469328) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 7822284274044454305838) (lf 125906229436549) (lf 125906229436549)) (lf 14430036103) (lf 16577896691)) (node (node (lf 7379454317793297612932) (lf 98966247473176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 7896161332227578953792) (lf 130303739076749) (lf 130303739076749)) (lf 119311307415701) (lf 3162383)) (node (node (lf 10134659219) (lf 900805692481929244) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 101165002326036) (lf 135801968418967) (lf 135801968418967)) (lf 15101304989) (lf 3391835)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (lf 1548445) (lf 132506789404841) (lf 900806791725080606))) (node (node (node (lf 9463472261) (lf 94567664025616) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 8264961099116549947444) (lf 127005875364007) (lf 127005875364007)) (lf 128106595131529) (lf 2023543)) (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 131954818023496) (lf 855780147877691534) (lf 855780147877691534)) (lf 103367511432038939215052822) (lf 3440927)) (node (node (lf 117108257235091) (lf 756691603917439006) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 127554355527716) (lf 31339772715033) (lf 31339772715033)) (lf 942181) (lf 3482023)) (node (node (lf 119309428007061) (lf 8855446054063609479208) (lf 119309428007061) (lf 119309428007061)) (lf 1564847) (lf 16040943787) (lf 1008901984982138926))) (node (node (node (lf 9597689991) (lf 8855337954478412857360) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 8855392017465150701620) (lf 57727112224777) (lf 57727112224777)) (lf 13624729743) (lf 140753864720572)) (node (node (lf 25840603766799) (lf 92369446043676) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 76974940848136) (lf 64324987412517) (lf 64324987412517)) (lf 53332287348761) (lf 3359035)) (node (node (lf 7822230220957885309074) (lf 8264952079822667284510) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864792845495992472) (lf 2097280) (lf 864792845495992472) (lf 864792845495992472)) (lf 7315693605) (lf 1008895936393117712)) (node (node (lf 990895282651824268) (lf 100067101294636) (lf 990895282651824268) (lf 990895282651824268)) (lf 565315) (lf 16175194347) (lf 13422362659))) (node (node (node (lf 92918464454791) (lf 8264852997332330070040) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 12214435894) (lf 15772000427) (lf 15772000427)) (lf 7584096273) (lf 2105537)) (node (node (lf 10671480967) (lf 7822230220953321111580) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 129751768203276) (lf 1499191) (lf 1499191)) (lf 761939) (lf 3260743)) (node (node (lf 100615582834823) (lf 7822320294045380313118) (lf 100615582834823) (lf 100615582834823)) (node (lf 104466222563498) (lf 140753058660456) (lf 104466222563498) (lf 104466222563498)) (lf 7047274535) (lf 819744752848519196)) (node (node (lf 1400995) (lf 8855401020266358947884) (lf 1400995) (lf 1400995)) (lf 125907571875973) (lf 7584211053) (lf 14362001443)))) (node (node (node (node (lf 1597579) (lf 8264843985735028801552) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 105564793733166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7047028807) (lf 16577880243)) (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 8265105220901695832128) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 8117540287063797563540) (lf 3293461)) (node (node (lf 1220629) (lf 1008892084881031196) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9445705824631253565460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338135) (lf 3375457)) (node (node (lf 48932092846103) (lf 8264925063722461151272) (lf 48932092846103) (lf 48932092846103)) (lf 4362592287) (lf 128108474212521) (lf 1080950779504255006))) (node (node (node (lf 10000375941) (lf 7822230214356251344912) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 8265006135112823734324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044945627757707400) (lf 16577880279)) (node (node (lf 95118293049483) (lf 123155503644696) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 14362001484) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804250415255) (lf 3195173)) (node (node (lf 86321931657349) (lf 7084324430306089467934) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 127554489745446) (lf 35737953443865) (lf 35737953443865)) (lf 1925349) (lf 3252619)) (node (node (lf 972878684850667668) (lf 6715398563727063498796) (lf 972878684850667668) (lf 972878684850667668)) (lf 1441187619047702584) (lf 59930162339885) (lf 12080930868))) (node (node (node (lf 10134610055) (lf 1080943082922934288) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 8855446060660679245876) (lf 128105521160357) (lf 128105521160357)) (lf 13557612686) (lf 17249001663)) (node (node (lf 96216999387275) (lf 774704902915325980) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 91268592222216) (lf 101716973740181) (lf 101716973740181)) (lf 53332287234073) (lf 3408193)) (node (node (lf 1237015) (lf 819741998700740638) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 127555697705016) (lf 516157) (lf 516157)) (lf 16443580645) (lf 9664225296)) (node (node (lf 1288081174635470870) (lf 8265006130714777223212) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1614019) (lf 1974511) (lf 116553870311491))) (node (node (node (lf 84122371432581) (lf 756688305382555672) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 8855401025763917086774) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 17248821441)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 101164465455116) (lf 30239992635415) (lf 30239992635415)) (lf 1810643) (lf 3178833)) (node (node (lf 118208171532435) (lf 963857187447865374) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 101166210285606) (lf 4094074925) (lf 4094074925)) (lf 16040927463) (lf 85767007789084)) (node (node (lf 55528894341157) (lf 131952938975276) (lf 55528894341157) (lf 55528894341157)) (lf 8412670170696942895236) (lf 132507192107241) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 6641512492847125954576) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 98967723868206) (lf 95119098552453) (lf 95119098552453)) (lf 98531217821732469624815622) (lf 1153054011731837160)) (node (node (lf 92919001391241) (lf 7895981166252251250712) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532857727317475340) (lf 7896107289032050409536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1744981) (lf 3449251)) (node (node (lf 79724123619464) (lf 100066027552796) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 1163278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321749) (lf 3424597)) (node (node (lf 118209782145159) (lf 8265096195010743402526) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 130854232637496) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 10940022812))) (node (node (node (lf 2483101701) (lf 8855148803294062952464) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 8855392014166615818286) (lf 100617059377319) (lf 100617059377319)) (lf 57730333745221) (lf 1675403389523623988)) (node (node (lf 909820592747806859) (lf 8855337958876459368472) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049810471) (lf 131954281152576) (lf 61026049810471) (lf 61026049810471)) (lf 1761367) (lf 3391773)) (node (node (lf 46732801155093) (lf 8855392004271011168284) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 130851950936086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8657838173) (lf 3539297)) (node (node (lf 10330573028832560988168) (lf 8265006128515753967656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12953575599) (lf 1080992019110232232) (lf 810742501865848876))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (lf 5167996997) (lf 1112522164304265398)) (node (node (lf 6346382602072256233604) (lf 711654508132024348) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (lf 1108004270019068054) (lf 3391789)) (node (node (lf 117110136316053) (lf 7084333437505344225310) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719513) (lf 1622086) (lf 106115288719513) (lf 106115288719513)) (lf 1892515) (lf 3416479)) (node (node (lf 1279072873654419468) (lf 810742496027377708) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 141300197744825) (lf 16175177957) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 8265006136212335362102) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7583932489) (lf 17181819070)) (node (node (lf 96217938927759) (lf 7084333436405832597532) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 101164197019656) (lf 134702591025301) (lf 134702591025301)) (lf 119311307448473) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 864777994974527518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371881738282) (lf 118760409858116) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15906676901) (lf 864780748853870616)) (node (node (lf 12751986830) (lf 954857684640301100) (lf 12751986830) (lf 12751986830)) (lf 46734412161093) (lf 16040943791) (lf 622627)))) (node (node (node (node (lf 1597573) (lf 8855121781696298680336) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 8855256906177794457646) (lf 99517413499013) (lf 99517413499013)) (lf 127008023060679) (lf 140753663525096)) (node (node (lf 6198790635083801870468) (lf 8855220865286147522584) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 1008911876090331200) (lf 130303739125925) (lf 130303739125925)) (lf 102762089264516544363790356) (lf 3178761)) (node (node (lf 9731948680) (lf 8265006121918684200988) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669479) (lf 135249460641806) (lf 135802102669479) (lf 135802102669479)) (lf 6241820701) (lf 3408215)) (node (node (lf 7896026202252887867526) (lf 8855401012569777553438) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548469) (lf 8560262135479863541828) (lf 1548469) (lf 1548469)) (lf 15503777959) (lf 819744752982736926))) (node (node (node (lf 2483200005) (lf 7084324422609508073488) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 8855446057362144362542) (lf 127005875314855) (lf 127005875314855)) (lf 5973286921) (lf 16443547829)) (node (node (lf 42333143965709) (lf 10201169944) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 116561655005256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 103367511432038939215151174) (lf 3522845)) (node (node (lf 83418980840614172431630340) (lf 8855446047466539712540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 1343524) (lf 31339772813337) (lf 31339772813337)) (lf 17181712604) (lf 3162479)) (node (node (lf 119309428007063) (lf 1008898681950797864) (lf 119309428007063) (lf 119309428007063)) (lf 12819292319) (lf 15906726091) (lf 11544059948))) (node (node (node (lf 2617368583) (lf 8855301925681393827856) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 1080962874132234292) (lf 57727112241161) (lf 57727112241161)) (lf 59928551661581) (lf 16443613405)) (node (node (lf 774704907278172292) (lf 86871887822876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 131955757547606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287348821) (lf 3391797)) (node (node (lf 117110136283269) (lf 95668115193886) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973658265) (lf 1949806) (lf 101716973658265) (lf 101716973658265)) (lf 8929278100447367282850) (lf 783715955024183312)) (node (node (lf 120956816359564) (lf 7084369473998944649260) (lf 120956816359564) (lf 120956816359564)) (lf 140750441922748) (lf 1080994218402152620) (lf 12886237248))) (node (node (node (lf 79791760605864921497911300) (lf 85772107743256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485291) (lf 954863182198439990) (lf 3154485291) (lf 3154485291)) (lf 7584096329) (lf 211114890494048)) (node (node (lf 10671480971) (lf 95667980976156) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 78074720927756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1008925627905540248) (lf 3293509)) (node (node (lf 87421443301511) (lf 8855301933377975222302) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564851) (lf 140750776959046) (lf 1564851) (lf 1564851)) (lf 9003074085041038983332) (lf 734173611149213724)) (node (node (lf 417827) (lf 8855392013067104190508) (lf 417827) (lf 417827)) (lf 97926681115941660810297348) (lf 1958063) (lf 1008922871206674499)))) (node (node (node (node (lf 1597575) (lf 7084252365015470014480) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 7896071250339426730030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486466154191170060422) (lf 16443662547)) (node (node (lf 7379454317793767399558) (lf 7084369463003828371480) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 846771849111306380) (lf 8265096213702441074752) (lf 846771849111306380) (lf 846771849111306380)) (lf 134704738771093) (lf 3244303)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 108861583835156) (lf 105015642742935) (lf 105015642742935)) (lf 1810645) (lf 3440987)) (node (node (lf 13745439023113) (lf 131951999451166) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 128108608430249) (lf 86866519416862))) (node (node (node (lf 10000343173) (lf 7084333429808762830864) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 100067638165556) (lf 127005875298439) (lf 127005875298439)) (lf 128107668906121) (lf 1684411689229533238)) (node (node (lf 81000834017446539126980612) (lf 8265105198911463276568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 963886874261880908) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 119311441748167) (lf 3473695)) (node (node (lf 99516339626131) (lf 8264898036627138740254) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 1359910) (lf 35737953542185) (lf 35737953542185)) (lf 942183) (lf 3277173)) (node (node (lf 119309428007049) (lf 123156577386536) (lf 119309428007049) (lf 119309428007049)) (lf 1564831) (lf 1071986469458493610) (lf 11678277678))) (node (node (node (lf 10134560903) (lf 109960827043856) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 116560312827956) (lf 57728185999369) (lf 57728185999369)) (lf 16040681615) (lf 140753327849660)) (node (node (lf 25840603750411) (lf 6641602571436743295004) (lf 25840603750411) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 78074452492296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332287332425) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 8855247890182446678046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 833265998702641304) (lf 107764488110136) (lf 833265998702641304) (lf 833265998702641304)) (lf 7852564517) (lf 1080953530431176720)) (node (node (lf 1302559) (lf 864785691555921964) (lf 1302559) (lf 1302559)) (lf 581699) (lf 16175194347) (lf 13422362691))) (node (node (node (lf 110510650499207) (lf 86871619387416) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 8265096208204882935862) (lf 11745452171) (lf 11745452171)) (lf 1513271052548505616) (lf 17248952513)) (node (node (lf 11745222791) (lf 7896017197248293535772) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 140746884644876) (lf 31339772796967) (lf 31339772796967)) (lf 761931) (lf 3342663)) (node (node (lf 118207768879239) (lf 8855337962174994251806) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575925) (lf 91270471270436) (lf 4362575925) (lf 4362575925)) (lf 7449927751) (lf 819740898585133084)) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (lf 1026937276696404162) (lf 70926084202601) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1008901980485681198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4899528713) (lf 1108019665060905138)) (node (node (lf 11476770955) (lf 7822284261949826400280) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 8855401031261475225664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003002018649834406036) (lf 3162391)) (node (node (lf 29139004465171) (lf 1080949679992700956) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 91269531746326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338079) (lf 3408225)) (node (node (lf 48932092846101) (lf 8264952085320225423400) (lf 48932092846101) (lf 48932092846101)) (lf 4228309039) (lf 132506789159081) (lf 10940039198))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 8855301945472603127860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560262138234951729288) (lf 16577880247)) (node (node (lf 86321394720901) (lf 131951596797976) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1080987063388209228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804116164807) (lf 3260709)) (node (node (lf 99516339658901) (lf 774706002426953758) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719541) (lf 129753513033766) (lf 106115288719541) (lf 106115288719541)) (lf 1990885) (lf 3277175)) (node (node (lf 972878684850667656) (lf 7822203208151649861676) (lf 972878684850667656) (lf 972878684850667656)) (lf 11806492703664705601592) (lf 13429734148749317144652) (lf 12080144436))) (node (node (node (lf 11208351879) (lf 9664299024) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 123157382692916) (lf 128105521160329) (lf 128105521160329)) (lf 15973564558) (lf 17248936127)) (node (node (lf 9731956875) (lf 8264916049926136627228) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573477) (lf 1114120) (lf 134702322573477) (lf 134702322573477)) (lf 119311441764553) (lf 3440961)) (node (node (lf 30238650343447) (lf 7896026205547059920926) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 129754720993336) (lf 499763) (lf 499763)) (lf 15638241477) (lf 734172511369134104)) (node (node (lf 1288081174635470862) (lf 8855301941074556616748) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1630403) (lf 16175194287) (lf 123156241842252))) (node (node (node (lf 110510650499205) (lf 8264898033328603856920) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (lf 16309199059) (lf 3162371)) (node (node (lf 1140973581) (lf 7084369465202851627036) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258023) (lf 127552744914956) (lf 65424633258023) (lf 65424633258023)) (lf 1810635) (lf 3211601)) (node (node (lf 118209782145171) (lf 1008893184392658974) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 127554489745446) (lf 4094074909) (lf 4094074909)) (lf 16577798375) (lf 1008895937198424092)) (node (node (lf 88255274414894044227608610) (lf 7084360467899201519662) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1026937276495052932) (lf 141303419363565) (lf 16107462768))))))
set_option maxRecDepth 524288 in
private def p20546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb423b4b7788d2219a3a4c3b106e91d1e34783588e871a9c5cb473f8cb61182184c309031d1cf609d811a85e70bcc06c4725870e0742380c3af03c10be617c86c48d0318042d045518e4a2de2179c2f30d0100b601685730aa2311c20346ed8e021bb2192c49906490fae5e683ea880b10141f64551889a154239bc50108b91cd605c80208e63111422e472596f609345bb47238b1208f238cc3b703cd105e2c7841682cf066c0b341ff83e62f820f4c1e903fd080e0f48202840307a410043eb87aa0faa373c32b1755101e1eb84068d731b9c35c46af8dce1aba38bc7250e451bee39a86fa8d071d1c34143678e8e0d9a36bc7490dad1b463a486d08e2b1cc439f47018e7a1c0233fc7430cfd13ee38c84fa8e271c5c27d46d78e2613ea341c71509f50d9e36b8366800b1a0c00246818d02001233fc67f0009025e0db809680a7014c39b472f874e2f1a1eec3dd0e5d09ee0fa827a847b07cc11e423b83e608ea10fc1f1043d08760f8821c843307c410c421b83e2086a11cc1f304710fe61ee83f887ff0f741ff441787be105a167c1f7059d085e0f8821687ef0f741fb431b80c60c6a5fcc3b117f1164e1b98371063d15d623e84c2854305a4010422581b600820f5c57503d6164c112429b85360db41504bdf89fe117a5d8c5e10c111bae27f845c87f715941fd468f875a2ec212cc05904b21baa2c9c68f0b250c6e0f9831b17bd31560f9830f0b1a08ea375c1f30dd51c163a3870498a72eec1de43ef87aa0fba120c06303e60c6c1204c5181e200825e5c0a10a051bae2c686ea8e8b17bc5f5472b8e8a1caa34ac7430d291b563a486d506cd1bde1d58677079d14ce2ad85ad0bfa173a202c53308091b661c782e88d8b014c36286f6894b07cc5e54497892e13c2250c4a109fa1292362c6d90d890ff61ee83fc8dd315fc2d1469f8a02130a0b3c0310912044c1f781670dd21d0c34f43fb87ba01041fd4c4f8abe168a626c4bf0a050c66289852c86270c4c18c8374847f07cc11f473b8e861cea625c5ad0b9d1bae187823e8af715ec03746918d4e1aca31cc27906e918de34886ea8a6f18e429b86368def07ac2bd82248db31b6437b873698930edc0f24c47979a1bca622c4b90a05310e2708c4188fa131a372c4f1081213b2192c3dd0dc90c8e191836f06491a5e01a8105183d0bce39e869684bf002c0038188812f097c21b80968417082c0a782ef85e60dac1774c3f8812130a5e5c067179530f60a08519093d2cd62ee86608e5b0ed43964191876219920c6c19100260632598cc3d16622cd41288b5c9663095412b8b30987b2b94570825315b530ee1ce8c398a3e2fca61bc895067a290261ac11502a130ce2898c318cf214ba364c7350d9130be230845b014a03ea616c0ef004130ae1d6831c831704540c54c2991be309e058891c984b04540ab4c23829a0bb2610c09d01f5307e04e80ca983b18543194c1b83e609062c6824098330e9c5e8474189fe116a369c7410da5305e14c82a104e603225e7c3b3179d305604e80c8982711fc30f4c1183ea09cc010406f809601ba607c3a70791303600a854e8e6f15ec202c3d708091ca639887368de30b141ba46c383e616242a746918e8a1a42347c6c30e5101be1eb840500de1bc43a1868e981709c415a47078e821c1a604c57d0b450fb61ea83ec88070f5c2014c078e861bc2602cb2f1696092459b4c0383e616242a78017047d15461ea855108460fb2600c6170a052ffe13880a301f52ff6318865497f704540a940d1876e199a066c0cd001203425d4c3af17512fce5f9852a97f319143324bf78742057c0ee4bf58c5a18a42a74bf387822fc639187250dc52fbe1d5866697db12cc1e9c6870d690f4622185e30cce0dc42db415b8caa195c30a85630a9d05560aa800b02b502661e9836907a1025e04c8007012d1a8e3a086a297d70ed43344be98762198a34ec49709d91a16342869c97cf0b341ba4be59732248405888e28e5f15941fb471b8e861cba377c71b0ddd1af63a286bc97ab185432346b197aa1ac25f1c5670b9d2f8612085890b1a19a25efc58d047d2f760f9824097b704640c44bd9822a06225ebc0f905752f563a4871c828b052c09c8020826b04d40a2802097a703e45e8c27105750f1628c83c4979f03e40f3472d8bde199a34dc387079d154e1c483ce80071cc434d4001800600042a983ed0e5a16fa5e6c7450dd52f2e2c7823e8e5b1cb439e86ec8e1b1d2438647118d4e1c7a363c7470d8d1a1e34387109793146c1ca81d28b5309c415b45a78b4e14ec2d4473380da2b7a344c6890e652f1e1c283c8978b0d345cd4bc386be0c1a5e0c373057d2efe0fa81f706e92ef6138829c97570e645d54bbb8dba1a9e3a386a697730d545a14bb7840a0e2c14b46cf8e8e1b3a1f1c3e107c6140a5dac47b09652ece16d8bae97630b145d7c27107160dd25d6c38d027e07425d5c2c3060d2ea60b881e48dcb15a41fe46c38e861b0a346c68d0dc91b3639a86cc8d971d243654ba7822a00825d2c47d093d2e8e1ce83c11743077c5cfc6db173b1d243584b9b87060f22356c38b05311a2e1cd837b078202b437181cb0d161ab25cccb9913da02bc41a4b99815a02d442f43c5828207421e1c3c506ba0f0a5cbc50b06f607225cac51f073a07725c9c33307320f0a5c8c44308b5) (ReplayFast.packedGroup 6 0x2c1a6cec3991419366e0818af09b330b241ba4925924a34ec55c4d97946203544ca4d958a7e14ec3234d699ad20bc26c9c375177e09d42a74d81871636026c8c06d11791c6e69a8bf68ba71c6c2e94d8f973e0ef26c6c04107fd362e00c818e9b132b7c59b8d8780b208e26c2c66b0e592ece138838b17660a5a6c1c0a304f5360614c82db06e935fe1db86689afb05340ea4d7b8bd6153a6bcc63f0a9d357e28c8d5e9aef14840ef4d7581aa057c0ec4d738db60ef26b8c3af06e9320e1c68c829adf059429081dc9adb10342304d6b867a0f0a6b4c373053d332e2eb85db0a9d329e102826a89ef09c414c44479996329a20ec4f7088d00b620e802c9acf15a41fb4d438a3a350a668c3b119a113e603c84f899c711f467141db8a42076a643c37f190d326e1c58c9a861304641844d37870234921f6c03307d9333e1c48cce98fb0e4463e4c838a32320a67cc2e11a6d12662b4849898c7011c63144178a3633e2033c067082d08ae1da85eb045616a2692c5111a4935962888c531a49358e28883bf177634926b0c1d31a2e032a6afc1d103a602740a24d5d829607526adc38f028e18c41764c2b844e30aa6acc3790779355e2878cfe9a77144469d40f9876603e40f04ccb8186332a6aac15f1729354e28e850b0a5535460c2870097db2fb40ee4d4f86e20da414c4d4d86620f0a6a5c38d07893526290816103b92f0e5ce86db0d6a1b4c1998bc30779351e33d85529a8b03a40f34d43899e2ed263cc3ad18f135061db86649a7f17740684d3d86e60dac1028298991b0adc15d809d1919306e02f8c1a9a7702bc0e54d39876a177c33142f786ca0e641de82f7055534de08b86188933011424c4c0d82c2058c4b240918122024c0db8262802f005c6064805900a201c0928814900b04b40938804852b00fc14a4d318ab634c214ac567052a086a69acb9f077d08f6033823c9a671b243704b999732207a224c4490dad34c630185a29a5f10dc2d24d2d869e098261ac5830b4515de2bb806e880f011461a404b8096101a361c5ad0d8534ae10782969a53147c3584d27873a0efa0edc16103b52ff628b838f17f9349605a81ca9a47089c1a482689a43135c42b4d1f8aca158c24d4d1d8da61b7a2d9c5b30a05346e0fa81f30569029628c80a50a0534662858c869a2f2f2401e8cd8830705f40c180209a2b1324265847d09e1344e23e84df0939344613b82ba9a1f171c2e0854e9a1b18ac317854e9a170ebc0c281e48a8b151429d86329a13142c67f4d07875e05c40f04d0582e60792681c3af03020782680c50b19fe1c4429546b183be0a2e358852a850f0a2c1b0828699c713846714cff870202b40e54cfd844e0ae267dc0e5082a118225bc4b708b933e61ca865499ef11ec26884909983146c6604cd98a36336267ac13f05dd33ce1bc8cc299e3021c0884cef8ad6087a676c51b175913e61a4822d845a0982223c4f9088e123a675c41508c50af62f782b9857a0dc415c4ccb871a332a674c5e10575339e113832299cb177c66e4cd18c8a3342536ca47065629b2671c141093933861138593056d337e0bb81be99bb0ed43334cdb8a2a2eb2297c5130ce614ba66cc39503a1335e1608374879b0e0c1a683cc99ab017c11c4cd38a2614ba668c1790641333e1d58675079933365c286491711029e22280a6999704fc0e64bc5874e2f12244c5630912173a664c61d18e5331e28a852e998b15ac2b38658998709bc1444cc1872a195a65fc395078932f62f080eb08bd32d62228cb4997708cc61545c98c7e190c2e1c5c90b86153a62ec3a518b9329e1c880c3039a04c409e8073010e30446534cb7818232da65cc27101d617bc1da82ba996f02ec0104cb581be029a659c20504c132c616282ec87fb15941fe4caf8da61ad2656c589047532ae2ef83b5056e017c15d4ca98bc20ada385c6af0e1514c633c8530994f030c0e6829d052e04f4652c5670439328e1d58ca1870a19d41e74c9f840a326c64ec6490531326e10282ea99030e146404c9988fa131264bc0c317913256209854e9927030c0e64c9186de0bb2271c4e30a59323e0a382ec991b017c0104c8b8b96195a644cc010c65321e09181c8990b0bc41b98298990705340e84c81874e0f3a1a8c351013131fe2c1823a98fb030c0e94b9b874a0cfc5cd4c7b928602d44664c79844e0ad263bc56104310d1e1d28347079931d601c821a974f01745d34c73822e0b3a159c05f05651c8e02f8722891315243194429804a10a42444c71800e087230cc619059d15b62b6804707fd31be13d83748d2716d413d458f8a9214f431944b7896e140a192c0450649115622a850287db15641f6423d8b1e08f205bc693016d31b6383871298d715ac10e4c6987162ef25d2c1471749046e0b6811a98cf11f4281448989120fba260c4c10a051a062be868098cb15b410e4c638ada086a0d6c057035a023a218c039042d016e02d84310125318601d84350125317e4318865099e2182159c2b3044b16245ee418b822a08940c5472385661c8a62ec3470791316e1488be18b622f821e5c3a507952f3629586ff8d061c7a202c4770dfe1bf45e68c07080931661668c1298af09e42a74c478a02117a24cc49907fd14de37a87150a6d2f8604f827a978f0eac1e74bab917e13545674b7b8afa156c2fe85a28ddb)) (q (ReplayFast.packedGroup 6 0x15b435e87339bee2d0a35ec05701fa269c4518a671bc225b22b6c05704022a921e3c1751975095e12b8adb168608046f742df86e60b7c14c434b9a8203442c2815a85c737bc552425780ae2d0c1d88257040237da12bc9a71432299c12b8d8680af0e2c02b834b07920d2c1c5836f06e2327c04c4057936e333c02b83a704e236042e285cd190219ec19f8baf05b60b241718c0918063012171cccf00ae0e9c1388bb3069a03f415b8c1900be38546c88ade80af26dc667833f069a0b8c3998ccf078e0b8c19f834d071615b435e80570c920b6c01b8df51c191cce66a823900c6078444c46bd999e0b8c19f834d0ada015c10785f7806a0a6a2b6cadf0e6601b44464057999e0cfc1a680fd035a023c0f28056878f0b8c70542db87160b6c43f42e3999e0cfc1c5837107520f1c5fe8df91bda172c5aa856d05c632b466a8c35169e2c1c5a585f71b710b8e59b82e30efd15b61ff856d00820a5a171c27d05a22d141718b2f180a00cc2d385a30b02106435e42e385ca0b8c5a8848b162537b61c58ded0ca538361c5820f1c19387600981529c2338445404e1b8cce19942f18d789c2f17a46864df9871618bc2e686529bc301b40af8335164637e4570440b881611826d6c5c31b5a153a4a5c38b1c2a252a506c4590991252e695808e91332a0445e8d97132a057c580487f851e0dd202bc05710fe28344468dfb129521fe43f8055160e378406a8d8712c1015e02b805d113121fe399887f134637ec49b48999c2e1ccc6f08b068e67361c39988989c33079402e81e682930e2c0a480c503991af659b8b2f168a2d1c02985590de61af410142a9966e2c1c1548b4e9c2f2674399888c9c2b00d40474e1389fe118a6c4c05703112cf660485a3165b15fc3344ae597fe308414e4add8812116a12bc221047636242c1825716952b6e1c583c91549198e036833515c109462d18c090afe198a125cadb04a2092c5964adb95ba091456d424d967a09341258ae4967b2cf412b8adc9c230cd445e4e0f84ea36b26fcc38b00ae023c1078df8822b045402b818e9c1b00d414b4e0b87160f3a704c05d17fd162615d82b50b12016411f422580b20892703c11d05e108be117831e85fb0ed417e4e0582ba078a5ebc27107662f5a5dac4d11769380e0af83069c0305740f244db9566136c5634d7d8a3235f26f8c3b10c8a37c26ffc737098937f61cc8333077d37ee0af8b209bf300dc1744bc38cde2f0a6fbcdf7067a0ccc4d14df791320cc443f4db7876e36da08ac2c7022a0ba26fac37305e137ce32286689be317743344def917a0cf44db4ded85ca0a626f5c6db07852f5e2f08bd69bcb172c69e4dcb92622b041bd8a7686c30d841de4dc9828e0bba6d4c20505350bf62f585e505f9359613c8dac9ab336a42624c7f8886178c2db420199da0802616cd59185334cc6794b41881210ea59fc8d3015e26ba55fc1711a75264e5178acb13262afc6e886911a75056e1f1815a962302b45784b058c620bc2581c3b50bd60adc2c68d7e94ef314c69d4a258c6a1d123c1cd97160d1dfe512822314ed0806100874b95a2174e2368ac0840308041a1874a84030fa410083291b3a174c6f786dd0d4e19c407e8bfd019a37b46148af08ba708041a78671071609f46ce83290be20b442e586570ca6141417282e71a7e35943c1877f11a624144758c2d04462c0c66a8b3f165a2c442ee83d10aaa00bc5a08d0d040616ac2b885d30d752c0e5818c7f160935961bd83bd0dba1a9c0e580a90b7a0dc414f4af38c6a2cd23a5c671040219be1d885bd8bba199a100c20107d319c439643bb86f63592100cdeb0cd617c416880fd16860eec6e58dc9126228c4337874b071e2ff435e8ac71bca2b0435580af0d9237c44fd80cd04de33cc14185b90b7a0804329802307d218bc1ff8af29be30e3c10285cb182e34f40a182e89bdf0ef46ac837b11bd37b61bd89251a76355c4f44deb9b3a24c41bd8de987821b743538de49bcf0dec69d4de59262378e69d8ac09bc3267406a89369bbf015402e81ba9bbb10242304ddb82ee10442644dd983ee36aa30dc271076a177c69c861b0b1a16a26ebc5df01a12f4e2f78bd29bab09d41ba42ab973a1b2c15586d4854305bc1504db99b7228ba616c8cb01aa23aa07ac0f5185930f6270847d1879374e1d181de98a303dc62840f3858e2eba076c0f301d9374606a83a31aed373e6798dcd8d921aaa6e5c9b71b930cc45404d75920a34ec5394bc39b3a2cd431a8a31150222f44ca815f178635d26e3cc21000e307a6e2c137029200826e1ca81066622f20b8cbbb078103e60b880f89b832e7c1e04c23871a308a6dfc165164536f61cd839d129536ee2d682989b7303544c94db783fe017c0f34db584460cc45be48b786e60db462b4875916e059443a4db386e60db417540ed81da008253dc89914f605844b04db18592187a6d7c2eb05da010c10d4bd3876a2f4a6d6c4430b6d36ae163802085fb0e2c5d78bbf0592153a155c2ab05fa076214ac29505e135e63218d789b53140422d461b856e368c15d44bf97d6140c2c5861b097e191a6d3c3b50c8618fc62bcbbf18ae0dd26d2c39d073225826cec39b1b39368e02f823e9b432eec1e145c98bba0ec42e486689b0f088c59b4b09840a0992581cb03161209541248ad71b0e2c126cfcaf101fe) (q (ReplayFast.packedGroup 6 0x35d2692c5ef1a4934761618399180634741824dcd881e2f4c12e4dc38e5a09726dec37706f623e26d7c32b1b1d264e0b28b208dcf0e4c1ba425d936e103c1c9825c8ba70cac373425d926236bc4c98dbd06f6097433583c10dba1a9c6f1425d932632846d7840f001e174c2de85dd0b960dc41d886070532325412e8b428ba736f40078dc306f6174a4c9cdaf14620dec1cd89930cd637a24c9cd3f0e95174e5fc85d31325372e00d801501f5370e64a8dca9b7317142e68d789b5f32845524d9187560f3a650c3ab1942103a6c3c54f1af217a43344c438c8a310a6bdc5cb04a6194a6b8c66b190132565528c95150135be08e82d6863f0b3418f4d25844e0eb42d44cf58032002c0644abf86f62afa677c4090881115628b847d09c211542624cd5867208f46434207840e02041354cbb83e207cc1314caf806a0322656c2cb0641327e1d483cf870a0f3a0f4c4cd03d132561958a5e98f319143a24c6582c2069260cc263183209a261ac123162530b61d88df2985719c469f42d399863734692428385a60a0a614c3b11845309e5f6892a9843308463c4c238cd616f2610c3731855188e31186a885630b2c61540a38562028a60cc03919dd19de33b8d3e982f0b2c1ba46e78dce34741de4c0786fe143c09681c898070e641df4bed874235ba5e3c6a7039115ce0238c64897f05942908307195e0772196c32d146a0cdc533432d865a0cc451e4253853a0a6401f8c6a80bf006c00680c8801f03f4007805f071e12fc16283ad04a6146c5e3440f8ae603f420746ef8ce2375a25fc00f097e1bba349c6911a6d12fe02f86931a2e146c00780fd0196307c05085ef097d2f860808ade978f0dd413b8d608c4f19d439646258c4e14d43124bc386f20a125d9c37905112dfe2d784628aaf0e3c2ab865896bb004400380ca967f0e3c31885170cb12cb610d803905d1136e26d88bc95c3370c5524adb87320ef24c6c5610aba0bba4a5c4091bfd24960b1815f131922b62a485430c8d22662c68646814f09dc053487f83ea07cc15b47838886319a10dc2e90afa086a3bfc5e71af5060613682ba82f706040bd80208bdb17b43a3c063056912fe25f84628bdb17b415d405f801e1bbc007805f0e760e3c19480a90d26146c66c82e705ba19642dc8be106ea0e5c5528a31185a27ea39dc38f0cea2f1a394c4451ac11bbe5e486ee8d27003c34946ef8ae62bc2349c0fd0199095e12b84168147028c34945738ae627ea374cc290d7d0d2e28d8cc1069616b406846c18b72194a2b9c0ad184d0f8e2cf860c80bf094c1c6851b00be0edc1f18bbf19b2345c2b9871885f311f4251849f09be0fea100c4850a05017e12980fd04022f243608b4305c61e0c1218b4318420154030805d00be2b7c5a38b21166e107c17c46c199da094a35fc3790781080633a82008d7718c461146638ace0baa327c6b50c471a8c0d2457188be11842218c9484030264007857104a6105c660838d17922f84311820119b22d0c17087491b85188e551846d151d15c669f85708afb0ba42b582ec8ae315c41008bc28ae704dc07a457181322a922b6c2c51ae1155e17585671b5d0166131826b00b22f722aacdcd051112b602e818888530eac6a342539262003c07e8253015a103e0668af087db112c1f6430d9b9a0a0a129c00f13f509361298b7e845f158c2ae8604840709345708b39049e2d720f4c15d0349003e1c582030a3608bc32c8417001e0c34102824304fa0b4466c8bc916a22cbc16e82910aae07a41ba86bf0cba1ca45a986130c450c36101822f001e081467a8c9b058a0c34007822f19360dbc56d422f8406095c20782030a36003c1c583b1177e0f8c117440f8efe15b4186cdc3168508be162838b045e0ec46ea42e58afa2cb212bc2e719b1080e10185cb0e95080e0078205071613dc101422f87620b143178d0d1af208ba101c00f0efe080c19483411b3a372a11ecbbb077d080e07e800f0e9608141c58de51b520ba401e8c1680db11ec02bc52117d9012e2f18e16805f143c331402b9842001c60a400f801e15b412b80570e8d003e2b6825700ae0e2c007802b19b22f2416e829106ea0ec41ac402b801e172c2e680570ada095c1c5827d05a203f40178b5106b20b141d8837505b60a4459782f115e2155c01582030d761cec036804b167d01b617a823d18aa0c3461a8b4716a62c845a58573095a184c31d404b965e2cdc60282470dd22b7c1938037035900be00785c500ae15b412b8329071619243278359005e0ec45df834b1b7a372a017c8a31132243a007c2570716003c28d8cd905ce1962007c56d04ae0ca41c5806d001e194c32c866b0a0a145c1e186dd0d4e21fc498400f84ae15b45a6838b04fa0b4407e82e705ca2c4c14c8b2f053600bc0fa82750aaa080c35d86c1180e1bbc60b8631001e00d40208d0d15be2d142b88429169213c42768419094e103c0258b4680db15b412b8057071603f44d388a3121e01b456f88990cb22a3c28b80af152e2bc40928e15006a3874589489985ce18c45898125152d22360b781e290ff0dec49281c91a76049445647339bee38444d346bd8a1e0dec331c1250391095e12b868f01fa095c35e856d10fe015c39989a71146198c533487f84e2252c02a8059056917b62f6823f05691dfe02b8aa48d7b095c1b783b3075a) (ReplayFast.packedGroup 6 0x228e44f88a2952f0f7c2b386c291472a5c54e84d1114524be46f85bb125d395e19b83c29a0f039c68347438e861c7a72ac37706720efa729cbfd09d92fbe06982a895f30e9c2d4455181860a5a184c66b17dd00be1c0802e849b0c241ba42458aa22be4122824c9ca319d45f74c5d870e3172088c0890221393e3358cd295f32df41248b82883b11ec092841d0dad0f2e1c183ca8ffb07ec57c43df8a5e0f7c3fe4e4d889a112c57a4e4b873a1afa724c39b0781391e044810e9c8b047405481c685a70e0416943c9870e0f22721c0e70e3139067138b9f1a4d21560b2806c90a72154234885299d30ed46744bf197e20efa71fc6710b7938f6338866e9c770e8c5764e398246069271bc3950ded346664b8d188e17146c1ca870b198138d61c985cb0ca5322e1c98c8a9c6707ec5bc470b8b963582248cc070e161242718c6750aa538a62e584f69acb19ec5fe4d198b9e33021e5c33f079534161db8d049817022421e4803871e0bb23f6c0890381127628b849c88b70eac1e643e182ba2e521b3c3a7181507be1c286f683db07b40f7836687bf0f7c1f087ed08d2200c2ee845a8a8714ec2a185ce847f18c411f459187120f221f7c9b715a21644559403380660fba647c46b158529b65368a8895570e1c0e64a5d873a0ddc16183bd03561b6a4dac171172d21764da8a5c90ab2aac42a846510b92aae238846b1555214e237847510a532360af83a1051531c634881dc95db321c3488d48847f0b141a18c8e847708ec11c853b18e1086610b8219000e14ec11f42b186920ac2078c37f1a31029e07880a68bcf179c6b2487f90fe3232202c41b0809062e02e818a82cf0f540b346e58dca10f427849199236133c48c4ae986f638a2211cae908462bb2717c381039538b61cb83749c5737345ca49cf9a6e273a714c23d0395046e099811a98ab035462a4e27873a3522712cd3710bd374e06a8dd287f318042304047808e0fe26d6c54f04ea36b2711c381039138862278b449c2f07c470b4e038a3619626bec38d1af9215e70188568e7b120439e4e1f8a16142440c4d638702358a0e8cdc503a1382e5878e0a9c3b0dec0e54e1783ea0a6270ac5090a0e2a2a708cd011189307e0ae84c88237121408d4a959792345c60f489f9c22227c26a8a949c23136426788a09bcb142c28485071231011e0238de485bf0e2c16f4e0d871e343432c4ded83e237b2409c835102634dc41248c1815e2302705c85708ca217a701c4dd10211cf6163873c98eb159c63a411b858e046a6fbc36f182537d6004800701f52a162358a849b270e2c6c9424b84962d0a6f9c52b0e3e1a9c6f7ca9313c234dc4894ded83e609826c6c0cf022132163538d3698fb0e8c5094be18716321256bc5651b192b4e4b88c7d12710c7e1d8863f063d040e081810181fe0404569410395de040c56b4b0797c22c1a145c51f051607726f5c39d17411d2616287489bd3273c4208d0111fd37961c58041008a35a25bdcb7b1176133c45a4de382c22c926f0c37306da0bc26cdcd9b15bd307660e8aa09b9b2e746f54dc38266050c6284dab82e613942624d97848a2cba6c5cbbf1b560dd2690cd2110c134b62918c5e99c72644267898a994b08146964ca19536135c5444c7d8662259262ac3a31a5130762678a9a8d63147c1ce86b097b714042314b7b89aa13645624b0f88e211ac5564b0d89aa2a82585c0111b1529ee28c8c7c90eb301c3488bec83570e8c0d545d39a6e2eec35f44ab8a2e0f44328865717ea0da42f48666878b0ebc6a243a981d21c62169c0b50b760b4a181c29d00863292152c51717ea195212acb9d1a922b3210ec3a91a8906ae5ce86d10daa07641528302802f154c10e85d310ea33b412a85530ba621d410e84171982158c28d872d01fa325453d86610bc617a400b8b0b1b2e105c6608563072a2c3c66c83c5035606d43198b01161a185c25584c715992c2e12a8d971615005e22b8c01002d29ee43a8563072a1854492c3c50c6521d6570800f1771174e10e83b10cca199c32185e3072a146c5df815a862b0c5453d44ad8a36056a207c3a119410d2e28c8ce2802f372c00b854e865b004c2564315924a21d212cc32d1346267c19589a684ab0874128c3b7072a094209ec0c5027a0732128cbbf0695093e1aa8b6282330c5408c42218732174a10ec40f001e08841218c1d14be0e4c3968dbd168608741d88352843b090c333866504a22d2c62a8255166e0874127803915bd09565a58c05165e096412a8ade84a309445bd8bda843b31ac10e85670ca530766c8840e8027006400980fa803b30743324017802e007407d4aff88b210e257dc3690ca92b5657d8ad5049e2bfa2a9c3ab0aa5046608c861d059d12fe16183a1097d03de07b82b89a4b33640988d251a0d0ac60b582b09b7b0cdc5524d5d8a320e440628d5c97b71574329406380c62f6a4fcc13119b126d64da81fb13f115262a485ce9aeb0ddc1bc89c89a4b345c0764d1d9792345c6b08c1f1a21335e28c8c66911b03d4446802099431ad43698304946b09bc1be8366860b0b0c1978e0284bb1b1c1b382d5050908864db825d1942103c6e18dcd001e349464a8aa50bde0ed413885a904421d14335800f1b7a36941df86db0da20e4c31a8d1d146a335c1824d1d8c6a19ac0078dbd1b4a0efc36e86a71a3a)))) (q (q (ReplayFast.packedGroup 6 0xbce026809b05e50fb622583ed0bea1bb25f8c3951c052e962ae855b0ca122de0058007031d0ad61d68d1b0569126e07887111cd10ad61d68271056a08cc1c9849b182e2fd224dc393075a09c45f3849a8e6b0dec5f9419b86f61b6c36e8b9d0d4e2e540cd81c88d871384361450f86ee1cd20e3c50f038d13fe0bc8c4283ef19c427f409d83ee0272374c3b5174908fe1c7823e86bf0dc445b425d86fa097217bc35f05ed0e361cd86e8808f0f7402341d1871a07425f7cccb1b5908861bb822097430ec46c3430587420c12580c3b11af11f6e73586648f8b0e946a347b187120eac3d847b588fa137c54b47b18cea39c4728478f97e214aa2a9c5530ecb0e4c3ed455383ea07dc0b386e68aa31ebc6cb87af0aa2172c0b3455183ea07dc37343018f7a0ce43b542ff876a0dd217dc51509c50a9e1c8855082cf0edc73f87cf16fa154c0b381f3166e0ed41d8865d0ce61e2c3d88b530f6a0bec1808e2a82cf07cc59b8b7d16020e5c2a9805f07621974339865f16a62fbc5a782a70f4607cc59b8015003e26d419483c30db6059c3c782ff06021b54590837703120d3c3c6416787861b6c5ce816703b2147c18087c48ec71d8c3b24ae98a222ba25bec55316a92c060f881f3048637ac60249b58a8e150465d8ded011616823ffc3ab06e9154e3ff866b0aa61f3a3ffc7ff0cda393c3fc4925873a36bc5f6454b80be152c2a08d1880bf1d6c019c05f00651f96676863280bf1f9402f83950a3603f400d8d610fb7172c70b40ff86f60e7428f83c101fe2e823e6ce310f9d017e019805f0fc900ce01987f88f8f07cc0fa87da8db30e4c714429f86560eea02fc0fd00be15640fa81f10726172c14f467d86f626d2289c50108a6130a06ac1f703e21b62019c0330ee60ed433e85130ed6007c289801500661dcc1d8818901fa372c3e3879f0f6e057c06a8b008ec71e2c0af87b08cfb2c44019451380660e542898e828a5b0b9c1aa45138a82153466d892489d302c467940918f0e1dac3b187ae80671fa40488cd30cfa19ac6198033071e1e1c274846d0f9900ce335803289d307d40fb8e2d157d00ce3c3876b0f9e1ef4057837b006502465be8c330a2614b407e85470a8207cc006801503e213a42d080911b350e7e3e1839f0f652df607e805e96230edc3b947e588d611d43f241af835e0d6257ac37b0a2207223edc3b519511ea61f084c68eeb1dac19987c68ea3003400d80c70eea1d4458887a88127025c57a809315e11eee1cc839b16fa1eec3d847699aaa1f1a3b1c37b07760ef436e86a70d7a1f6a3afc7630ed21d7a11ec37b047a1af2742c51f0a160efc57486db01522e740ef80d302152df61ce83990f1d1da61dd87688f7707cc0fa83b316f91dee3bd876901e21eea741c673082d3a061db8bbe839f146c0e74e7f875607d40fb838906e937ae2a385410b452df607382b495cf2de4573824716f9365e1c98e1699ab0e641cd87b098c314840b0864e8f4f0dfc66a477383ea07dc1ca83748ab303f4006801b1cfe032c57844a98f4e1d8c0918772835b365c5a141679bd60f0a04bcb4d01270a04597405b83e62cdc0f88b2f03e63014121800d002a091c56f81ad012e024c047805b18c22c845a4841903622d1c5a2805109522c4c2ac81669b2f07cc0f88d97166d39fe0548bc90b6f1e1c05687ae897f0cac25f44ff8b82199c1b483710cae13fc2db4be99abe2fa214bc6410cc102f61d6827105760e441ba82cb059a0a5c05e80c5004139f61bb833707792e962ef86688d8718c45d240c985761b0c15a40118022001c0644d359a6a077273dc39b0ba537061ce8dc11ba539e60b084d5051539de07481e283c30ecc07381e09ceb05740ec4e7389aa14aa738c6370cc939be0f38e191a1939b628e8e5e9cd7190431e80489cd313546a94e678a3e374a5e8c0ad0aaa342254bc40909890a5e1388296893709c45e88297856a2ef454b8296880f127c203849a9ccb2e745ca4e638e5a283a327c39d0c9e0772730c40908b91246287812d09210a4e2f485e300910a3e147829306e902762bf861d009101ee041807b004100f604e803d07bd074e0f3836903a536866d08cfe8c6f161432b85ad02b500ce09183391b420712013c559004e18dc01945878b5a161c0244e5f8a0e14aa72ec66d0515386e22185e308bd38363a48646974f010456b83ff0ad219621efc3df174d07461ef81d09b270f7c6c94dad87be36b26ecc3df1c1937161ef8dd89b870f7c6e14d8b87be362a152c3df054936e61ef8dc489570f7c2554da787be36e20bdc3df02f522361ef888c85430f7c1504d8787be361a692c3df1a491dfe1ef877e80970f7c025457187be15c2665c3df199535e61ef8e1a98a30f7c62840f587be03d2076c3df01d90bf61ef82fc98af0f7c62b48b787be22da6afc3df1af1343e1ef8da68b930f7c2e44d0d87be357a43fc3df10fd1b0e1ef86c28b870f7c2e1418387be060a09ac3df026932de1ef8d0e98230f7c686414587be05125fac3df196d111e1ef844683170f7c0c5454f87be3042038c3df17e901261ef854e80430f7c0104027804e01240384e5b8656300a72cca350db938861ce837b0a1626860b881ca8e6b0ce472041c7824a071a174c37306da0ba2143c1fb050d02fe1ef80bf0e69220e44189a1067226a254ece2115e1) (q (ReplayFast.packedGroup 6 0x38429085590df21c0c38e83d507b60f645e48cd90152047424787dd08a214b429545598a4214361ed83d90dad0386290852f07aa0f6c1ec87ef0fc23364286811d0c99036e07080db00290f4e1ed83d707a5149e3e8866d10010c1e183876c892b038468143af87b60f645e64307860e058424a877102c61ddc1d78e00892b0c1c0b085b70fe61e840b1815d0f921c041ca8cd9018e01841ea83d716ca12545b643078ea2149c3a642f785ee0c1a293c51d0a4e15623a8c74d0a3a0f5c1ed84b10d0e1c84295874f8a121faa37fc329199d12661ca851b174e073c022849907fe15945f845b78b6e1bfc29787810b6e1dc43be846918561e123a6c52f0ff51bfe38985070a3a0f541ed83d70dfe105c66082510c42158c24687030e1a12c40b181450f211bfe28383db07b219ac37f8e5e8e2714bc3cd870f98922f2466c803d0e3116de29783db07b214842db86870e26141c376c50d0fc115661ed83d70ab10f4e0b28bed07a612c233cc33d16691936636848e835b04c40d6463786f60ce46298c868c031fac2368800898b0b141a18cd0890b10242628d591bfe120c242860115fe05441fa80f48ab3156438784b08bfb0f6c1ec84fb0d7207722e4c33d093e15a468945c3811204222dbc3db07ae05842584295967e18c414a4587858a200a2b8c5cb0ce233022acc3d907b61a0a2a9c3ad19c115461ca851b1a3915362a6832f066629022a6c895065622922a5cab109ae2b122a3c131017d150628b84348a5b16e43358cc0895b17742e5860a89570dbc5e044a98b5a2dfa114c5630b5e006a006c00d045110d600687b087db00343ed403d801a00f21efc00d17d101ee006807a873f00342c34293801a0a4a19ec00d1cd50c660068636817b003405e4301801a39ba05fc00d017d0a9600683de83a300340e842a1801a2fba131c00d1bb1091e0068dc2848b003415241f5801a36e20f9c00d095907c600684aa83d700346d3417b801a05ea0d6c00d1119062e00682a0831300345d04183801a34920b3c00d0efd012e006804a82b700342b84151801a332a0a2c00d160104d60068c5081eb003407a40ed801a03b2082c00d1abd035600685c8818f00346864093801a170a048c00d0305023e006813480e3003465b405f801a304202dc00d028901260068bf4806700340c54021801a01c200fc00d02b5006e0068048802b0084006c01f001a005417a805b00be00cc00f82430a8e34c40f885410b4a10646f5860101fa2cbc06a8b4d169e10d41f68b44802b003473f801b003e090c1ac400d8a8e15040f9801f03e2091412185a5083200cc2d186010c06006c006801501221bb45bc8b85170e023c21a80fd07da2e02048c01b0ed6007c19e87cc8037007c0d68033003e090c02f85471a62041404881f103ea1ab4006801b02a2031c2a085a501aa10d45a68af101262a742db883082a3151c2a0801f0486017c2d2808901a9041667680919cfe1f3c04880d5803e07cc0f88b2f166e091c56f40918772007c121835305ea054402d403396fa39fc3e78091006603541c7875b0eca39fc00f824303e21ebc3de833703f62de40a8835a81ab035404887650066007c08287af0eb60de474083190f3e1fe40a8876b067a0ef436d8b9d18861da20a8c01f0486151c2a081f303e202242d28c04820b0e6c1ce87c71d021e2a06ace7f003e024406a824303e607c412281b706b207d41ad838f0e91035600f82430a8e1504697409181aa007c3e680910dda0cf43b54091801a1d9473f80d5003e090c1ad838f03ea005400d8d8b072e2ff419487cd04ae024206ac0330eb615042a680d5197e1f9420b40d58eca003400d8d8c812f1454618405f803e07c40f98c04803f017c58887a300be39fc0f98015003e07c404b81510ee62f2466c80d50ce20ed41d88cc1082e06242968b2104c609843b185fd020a0aa2049c1f1012505460a88673198d054673f815102ce1f1c06a41679b96059c019874e82cf07cc15480330ea61d5433685dd0ead054606a867116a9025e3d1805f012e19c406a4097812e152a06ac1670ee5025e1ca851b0aa615040f9854d03e2006c65f8ced0c662fc420b86031ac2021c132405f9cfe1e1c3e787a303d6017c04b80d50aa205441c78bbf02ce2d541808d630fd10c060f981f106521dd413186030fbd0546180855106f60efc6b186dd0d4e1dea06ac7cf03d6017c335800d003e154c0a88bfd02a60354194875f0fe204945894151801a007c0a88b130f7a048c3b54097801a006c2a980cf1c9e025c33c8b54812f154c006801f03e2059c5df838f16aa2bc40a8864d012e12a4589405f8f460e7c678805e873f154c006801b019d07ae3d1855303d60e7c1cc87bb0ea10e7e73f839f0f860e8468c8792873f33541cf41eb9cfe15640f587530e9a1f1c3d983a307521e4a3a6ce7f0ab21d4c3bc800d003e26d41a483410ece1ee40a88c3483d71564006801f073a1edc3b781eb0e9a1f1c4da834906821d840a88c350f191ede1cd87b71a33390c02f4cd397ee2e7c5c9492586ee249265dc337077532a605a8dcf1a6d1f7e006801f167e0d040a980d48ef71dec3ef41eb87360e743c5404f809e07aa621c3b1177d305e1c587488ddb07cc0f88ae689ef082427b4229826a2f6207bc22901ed0c5e18b831106e917d6089804d0cfd) (ReplayFast.packedGroup 6 0x1dae3b588608edb0b14193476b89b22042238c47115091da601b81ce8ecf1a0c5f84765882a37fa3b1c483187d1d861bb8e5a8ea305dc3a8475f8b962ef2165c2cb0dcd1d76283850915751d6e10286d88eaf21dc72a89588eab141c284897a8ea713946ed475182da00523a7c41108751d365bb885e8e37139400a807b19bd1c4e61781771ab11c4645d80f114b51c261748c9d05dd1c0e1028bb7053619246d9470198b61ffa2a4cd61013e0dd429fccf918e62fc429f85488df733e43ff4117820a34e200cc019022e31ba33fcb7b159917d63638cf285ef17d461982f686c32e741bb83391ae50bde33f8ace83b30e6c0af82f706c2076233fc67f15790d8635b8b9d0c6a1b3436d83610cc117d62fa8acc8aa3105c5f885ff0aa11be65bd839e8ddb0dec4d046d789b22fca141c6c706ee0e6c137828314691b4e35c8aa08443057411046b98cda2b3a2fac5f510c51a7634e8b728d5f049c0d24289816216ec144422b84561a0e2e685c5003519fe23688628cf30c54591431387260d041628c9b1baa18bc315818883cf0c4c30e889881db0ecc09e867901da079a33cc16903c919461bf81ca8c9b1c446f346018b3601e4691413d872204f22fec51f132115866e986911a11092e1258561040517d62358abc8ac3158459e43618ba20d8217bc39d0666057c0ec86b70d6a2e7436686d30db60bda2d9c5bb07190f561ce83d4810302042fa42f381020bca002c081000916a6040867e8a4f0ccc53f44fb82460494529440f84e20ecc37485df16060dd42d4861d0626191a1edcca716120d046db436186c20aba0c7c0f30d1e063a1ecc3330e350f561cc895e81ff03fc71043c996f613b45a44345874a0d141e4425784ae02621e9c40f17ed0c1e1c785b90c920c1a1cfc4ed16e50c2633a8250860f0bc40fc8bc2835b19c46454081810206b43008306835b30ac040c0810f41052e043810a810302043a6850b061206b4293814b08fa145c26683d307ae347c1ea86550c520e7c330829708a10e7e18c839f09850f5e23e85170ca2195c31683d586d20fb42d9866687a719c4326414b81020f541e9814b06f60f5a1e9c3d5073a0f5a0a5c74d0a3e020428585fd07aa0f4c1eb84cd0e9a147c040850b07b60f640ae84fb0652052c33c81bc89f71d3428f83090102142c1ed83d9077e1b5c36d43d78cea1f421eac74d0612020428581ad06120f5c5b7830907aa2dac293840909f5052e0a5874c89f702043a6850b0a3e0f641ed84fb0d5e0f743418d370e9a1f4c26b87dc87bb0e4c1fb83dd0ad2194a341c74d0f5a135c3d54679823a072436b86a48a4f1d3428f80810a160f6c1ec84fb0fee1ae45f687c907621d343f584691c7e20021e9c0810e9a142c0d6830986120f4c2ee880087a7149c3a6430986120f4a326c74d1002149e23487ea87a70f4c3a68c230a4d14a628b80210ca10f4e3a685270cd60da41db83b10fd61e843e4851f0a5211941e987d70fee177459a8409052e07dc3a0801e8b6f0dec0b285211a6915663388afb0b79128e1d8863f0cd1114e2418db088a3199c1b4801f0a0616bc32b43af8726190419e805f0b9a08446b443258baa07da158c4430a0503866bf847d08a6078a052c39b157d020629780a50ff501e604082b100f20052052c0a50f1102fe28685a2814b038405280be83a70c946b383af039d02fe266814b03a634143d0851b086a1f441ce851f072a156422884a30b6e102420a80bf161e348205fc0bf179116de1ed83d90d061acc0ef80d317b6144c60f85fc8a27196c18c44a388a2126426681d30296146c28184450886128c2048c3f00f60cf421f850d8aba156c5f844a3899a052c0e984510a36140c5e484a3098e144c0bb8661017e137633888528947074c228851b0a062f2422183950c82007c338865b03a6214c67d80be88a327e40a540a581c232fc28c84cd19061db426e84d50fae1efc3fb8cd9179211f421a850d014a140c3e887a101420ddc19c851f073a016c69a841102ba32620a5c14b0ed9074e3fb84cf0fe5052e26c87f2814b11f409c814b03a602940488015082232620e9c47d0a32078c0e98bcb01210ff61c88c92864b011419283fd17e110366338cfb088a016a1fdc47d0a3210343188b3f029a35f41fd84a2875f2b5c5f840e181c21d3217cc1cf0a360be45f840e18f12038428d84350fa211443f9870f0f420ebc400852d8ce233042e085c70cf10ebe28f85070cda0eba228c78908a21c3c3d044518a3611f4281850d086a1f442968c3d0eda16dc3e48645185a19340ae84508c9b0e743a7828a8b6f1d3c646452d8a3610d43e8839d0a3e143431886290c5a1efc1bb8293185a1f241958d3502be32fc3b6450d8a3210d429386711982105c2e0802108b3176414b445388b2132a228c4530995103628d847d0c62053426f849e81c303843fb43f98a3610d2183c3a90eb906b61ed83d90a3e2f32070c7890e9a0c1c0708cd90a3a0f541ed811d028214b43ee848f0a1a1c0a070c0e108d61d72070c307197e0c1c07084990a5a1c4c0d6870f0f3106b666c8bc90a8e01cc08e80a907aa0f6c1ec848f0e121bec0d6879708a211a423285b90f3a1e540728cc1081a0fe421e41ad99b22f2405c8d17035914b629785590dda1fba06dc0db03c50386070852d0ab3141c28487dc8a5b))) (q (ReplayFast.packedGroup 6 0x33aa01bcb350c7a0c8a016cb350c7a177414b85bd06d201c4191822f0ca5004e33884dd006e014419687b500022a546f28df50026054c6e384090cd6129c0428055185e196c15984c9086610dc01640859b361dac56f8b131642125c0cb8469101501463ba84dd081203d40008051019a367c3a64051806e137420480010972079201bc671006d00b659b8b4716962c845788b4500a200b201bc7190eea137400083b71b6e1274066817d087a05f40118c49081210641fa82e50402021401b8243931a168a100cd9b0402090c12543f5871e10240c384bd1afe028c22b804b1b323114149864b042a0fd42b7443d8046102420c8359048602146cd8201966e2d1c2bd8ade81eb118437585db0bfe175c13140198a360e5429b869701ea073c10084430031087e204843c8087087c021803f039d14de01a876889ef10e464444b9979233645ae8bd8893b000454a40e1830a19140704497901e21146468826892714342d044858b061a0a22cc60d0c1611842ad84090826169217ec75105f9115626c8aba859f09d46dd4001859e364400043678cae194c28b8544817b0d9c11980bc8873145c633442788fa127220ac2c90d05101e220843b0abe3022202c40908822d041728c4e85d30ba45db43f7985a191450643eb840a1c221eec41100d10796230873703c90c5e230845d0cb61a7a0f2c65b099505f60f2817d01e90b3e33a8000859b08146d98bb682e7153c18b4001800219ac167817305990c8e192833d0036176433042fd89ca2a5a167c001059a19ac71a8c8b0a2e163c59a85dd045e0cf20b6c39d02d90b3600086070543214412fc66d10cd09062f4829682db363c733400180022144000816c842703446a0863d052507de28b86c2830f10e401d8440800300045aa417f8b8a173417e833d17d505ce71a832508b2017a077c25f17f5000633880010e99024e2c5857f0881011e1fb8569008d019623e84c300ca3102000c17301de024c000838b01fe0dec4c18d3b0d4e1d1463c86dd0c8218f434185e7067a13dc56983c282e7024c07f80ef06f605cc724894e82e703bc04980ff0dba1a9c6f3898281df30ac30340938ee2014e23589208063245c26b89288057191419140098a16141c48540018056000404984df0ee2014c004847d00622a5a004c4df08fa2a5c2048dab030a061c1aa854d01de217c00483f3168210e45ab8caf0c063932029c02b0002024c26f847d152e1dc402980318b96145c1c986590c5a18a401840538126000426f847d0812130c54b802b0832121c5eb8dab030a09040c383550a9a2ce4077846b16b2014c01183f30de60fac5ab400180020b3401540018002024c0158771099a172c28b83930cb218b431482a1082600c464c415b8a16142449040318542104c0a8815b059e0174617400182fe024c01585f10a46172c28b83930cb218b431482a102a2104c23081731a161df41aa854d161e125c2498b5916be2d8458a8b570b56106c2258031000210120b9c17308a905fe266809308fa2c3c42b81731932104c20a817e812700ac166802b03ee084c2668092859f0e4c2e585e10db22ef4230803f182907de01581f7059b1774338866119162dcc25d874083ef00ac2ee8df10ce207dc3308e3507ba2dac2cd833d06a615745b18b75084e29b2127c671049d084e615802a830f342c1aa854d16c505b62358a9281f7139438940938bba2b74222850108122e442308c3f1ab218f4320833d00ba024c2cc8bb101f503be2048485012203bc398402b8ee205b4015417f8a2e023c281416d88fa04640b684e1187e214a047c51708861114010808f093d05b608c817702da13343bb41778726145c61685e30bd2008432c8c590d0504661c9851708fa18f43208683056204620b6c51708fa131c261840708260ac4010411980421962081c4830d0500ae015877916aa214c204802b020605e432284c88207214c20481030992196c6ac41038056040c1da87450bde04640b64103805605cc0bb84090206196c617416d8c7a1904341817302ee05b41c984090dce37545ff82730a9e0cf4709807b07ea19642ae843e820700ac0b9817702da102461f8483059e1cdc6178e090cbe1b9a01cc475132d00ae3b88155094e1dd417a864516a6214c20c8409007200ac3c04039962e15e429b840280571dc43bd877510a60e4c2048645185a17a46858c790072132c27e848305261a0c32c856b053600ac39b4039872630b42f483b11a1631e40c380391c122f9c3418ae4807300e421b8b06807305fc0c38523081200e43988014807312e45fc8645185a084c166861f0c92040c37280390bed040e02084330205084e2f482930d060fd410985f70dc91dee3ba88530726102461685e90c8a30fc27e848305261a0c32c855d0ad210e239fc4090e7e10243bd4781900a206c406812310790bfe13882fe8ee315c43b8874c85f3008417c477f8a9a2d0a3bec3550a9a2d6a3bdc73709951de627288528eef15341aa8b5b09be214a3bac54d17711dce2e2858f17e11dc62b8860685c3336409b8d17179209c41da8baf05c22fc42e6876d85fa21fa127cbf9049e15363b6854d14d11c4e20487128edb15343b6460788ea323a2cdc5dd166a0a5c31e80930542166c303424f97f2093a3b6c89d067228da391c7230ed91dbe23a846b1521) (q (ReplayFast.packedGroup 6 0xbe63188586850f1354632428586fa0cec0fd8287050a02a41b282f8859b08141668e4505dd10ce46d837d0ade23420eac747031d04e607385ed03c101de6ae81d5027201dc02d854f196901de0728077021505fe072817e833723bc4968035119d043610e8aa0806b0e8c73c400d806a22bc2aa8035001a15ec219819b006a04344c18a750a3e334a1ecc9ed06f20f622cec399073a25721ecc98314ea147c1ce83d88337155401a8a9283330dec285851f073a066c295878f03320a2a2bdc66b19ca03860708a928aef231c64389528adf07ec14245579242321c52844f78cda22fa261c5171a3e0f5a256c32f0d5d0e0e2dd838288672f3c0064035801a2f3c01a438386f2174c1b18382833b150c698417f80ee043a01ac035033a10cc01a819d02fd021628d83b517d60aec042864106e609e41ac845980be155a042c395076a02145f5417f801a1194234817f114d110e2218d60806b11ac01a800d08d20fa44334267844e099a221c0a108bd03de1d686f0806b003401a80f70cd60ed466e86650bca17ac00c40f7801a03dc1f484f685f335bc0e741f581c6005207bc0350aaa14240ce810d08d22a0c55383a10985021615d8d110c7a190407b837304f20d7c0fa805f01090ace28f871d173a0aca0cfc51b1982150c221419d87d200320cdc37b033e066c69386a5033a39920cfcb9706f6066c0cf8d26806b00d400684ad02ff17bc2b7410d98f20032067ce4b11ad0306393868d0e3e1a9c38e8b9d0a12080417c8b94812b0ed407983b504e205fc63486ad018208443b64035806a00340758cbd021a043c22280ce806b025401a8555001a09c41da85df0dd233a415b86411b461d6c3bf4095801a19c422c4035801a03ac2f0810f021a15bc67e8cfb006a02521adc35b16c6220c1a2c33b186d0a9e5cd834504e20a9a2b7c0eb1bb9116607585e108b20ae412d860c88b303ac2f084588ab7321c69b89cc8aab189c006453988d2265a29bcc871a6e24ea27bc46508d203ac2f78ddd12ed033e01a80ce82a313dc6008503088605442098bda8a6b1a445fb45258c56054430543839a6e02d42aa430387061bda153c38701860a9c1818aaa815f02c405788e28a27280464388e889fb30940e644df8162230226ec15d1295136650280f111d913264728d37137912b62328469156910f6394845e8873250c69b88cc801b38c4006443789b228a449489f105a62b22219c46908d6203a201c98108de25ca0ccc1990e850c8e48f846f122905de32281768633181c3a64311874216da14ac38f0529066e285819a843f19c419141f3899e39b20cbc6710959018e1888062830f0e4c3af418580020bda0bec32b14b9031e1ce8d3481230e045e84051873a397201bc41f0aed00661ca81f2801b00342648197001b003401b8013955a11bc561400d802613240064013806e10dc070800d8812106401b84a7001a2d545a3801305ea19146168b530bc615e420186f30dea1cac38a863b0a7214d4308861303122d442ae856316962d342fc85be801b00640c38037086e003428d839500a211f426f80c70a2630fa028c3950a3605f44c18abb0eba1364048400d8032061c01b8437030a11f426f8c3f0f6a05740be864506320034292898312420dec69a400d88fa137c61f86450a2e2dcc21c878300a21114006418582fa37944c189211576147c1bd86d682fb0e6c1ce8948803330ac01b8437003203863368ac280330ea40be825100320384009417d830e00dc21b817d1a160c6200cc3b7000210241288499002606146a88645185a006410f84cb0bc61434241818882fb0edc1d480010e320334685817d002636dc21e8b6286330ccc53a4187806e22ba048c433063100de2348465030e19ac01b802d156900de21b846b08d2061c0488037099319ac01640378cd622fc12f899717f22a0c6aa86b30d4e00dc23e84df0a2e07c461f8d1f0c8218f41498450806f2b2435e80371265024621b818708d619ac69f866b0122097a25ccd3f117d12761cd839d129d061e0cb846908ca2ad40c3849d08d210dc10989970812142425c893309862a0c3228bf90866133426c869f08722b22261c51f191a0f6426c837715920fec53044b98a3e28cc284837b1cf627f41ec8a830c8a2fe40bb843309b22b22109c39b073a25320c3cc2b097102461098d41076e1024074845d03c6111425e8091030e01fc2ce8404897311a423583a910cd12762348197117d125e23488be852f19c4192829688af13646464297871e110c02f84fd0ca6171c038833d1b61054e285837b0f1d01761998152801b10243da84df00ba00342e484c2818f0e5467d80c7052d0c66694828b01a6057418c4443871e017c32a4437881a19c401644338cd60a2c694815d01a61cfa206c317154d0fd63c18020863310246ee87370632132a196c50914450be61bd8b970332349a14bc51b0f061184206841305f1065e2ee83250ce2198414b863d067a01c40cb400597262592001c00300090c5e2348a9285672fdc534424f918a321c4a8424b8a12217a117c39b03a20efc19989d4840334dc64389c483cb273c47f41d187361afa0cbc0f5049d054e1bd8c0281eb0e3c3178652810b0834178405580be194a028c409062d00de5e480b9192e146c66084170ac600dc2e784430bc61e0c2c781d101ca) (ReplayFast.packedGroup 6 0x1c7c35384d50332142429185370aaa19c429c41d5899226ec4df838f1ad618c44cc83411961066e57a811d0d7a34dc1bd850907360efc117855b13e20ca417c4127824e30ac0bdc469159d049e0cc899081b700cc0068469024e142426a851d0a561c745ce8e270e4e1a3438f87050d4e04544cb83b717a605ec26c80db11d905ee26a851d0a561c9c346817b06f624ca0bdc39b1caa35ac6fe89b914c20c4c541412788d2045456740db86f6379c1b28af51bfa047409380db0d1e2112093c393144e283c31882c5041e0bc206dc3b701b504563388c8b0a2e043203bcb0b03c500ce2358033001a049c03b81150e1e14240bd4077824e066c03b89710a120034586851d013b14ac38e8b9d17da29a203bc00d013a049c03b819b161a25c4284851d0a561c740a6870d02c207543a28635176a2a6a0eac5090bad0536162814d1afa1aec1a08294834f19c42aa419b801a049c5504077824e00cc284800d00ee05ee28e844880ef24344b589db0a3e34dc23486a70e3e01da0a4c81b1a6e20ca093c09d0cea2ff4006810d8a461be204ec09d0e1e043208ac3a910c5043604e83f912e21424019809d07f2043428e84d50a561c84351871d0e1a2e740ed80d30bd6058428d839509aa14743a285ef0c6a12d42008463088a358466c811d050e0d142a680c11105043604e83f901e7003455040c181d6030204ec00d013a38c4086409d8752027205ec3b71c32312438c83891ca2333c051824c813b00cc284800d013a02f4101851d09aa0c24295871d0e3e2e7435386c7049e080473c81db191a23c446d891106c6034c0f285bb0866030611382bc817b148c2848671017a13541848b730bbe13bc1f1835a817b17c4486896b0a3e030403b409d806610a42a0800d013a19d426a8523073d027633a872d0a82055404e8523086e176a04ec4fb11ee049c49140778a1216942954033817a01dc651809d10a20e2c00680c301e6312438c88b700660732079c00d018635f444f80f30406142428e852b056625c2079c509029203cc0bd409d817a01dc651838b0a12003404e82f71082205c28e84d5191a39a4411871d0e3e0edc38c8c491c321a9c3828b0b116e37141b282a5109618c459f82f105b60bb204ec19b076e003404e80db84e2039c0ea81e2813b0034586824303360edc1c585091b6e2a8428e852b0e421a8c06d8205054e312408a8329034e0694035811d07b60b9404e82cf00be09845f0409d876e0b946bf8bd5115a365404e82f0854f057473b40db8a12147429587210d460d64534816313520cd40d381a500d6047406d4261882a0bc2121cc2b0335045608a8260842319c471a83251a8203442c2805e8337003465c819a81e70ed40798271071633a465580dd009234ac6c5419b8a12066c10184d502f705ec6468970840711a454f419b831a14240a4817b02c619c459441498a1229944b58b0d1919036e10182e5048501de05e8509001a328c06d839100ee147426a852b0e421a8c0a488411076058c64684ad1046212c1db83008293052465c85ea82f7282401a895a80ef036c43180770293030c1c88c4914f622dc27e407794ca1424291896b191a11944518077150d043617b8817093620ea06dc5ab154102f605e868f017a1424006810d01b62a8428e84d50a561c7c39086a310a21c14162838b0762142406181491afa08440e7811d19ee18845f8828f05d60ca42f340db821a02f4162838b0a120034550851d09aa14ac38e871f0d4e1c1406d8817106e0d9401a884b104615b41078c4904e605ec0a78b0481b7142426a851d0a561c7c38286a70e3a0e2c0cd856d041e09cc06d8a9b06ca244a06dc2c50c62036c178419b8a12135428e852b0e3e1c14353871d03360d9410886310b922cfa108c969006a2852107c205041d036e0a7813b02f6036a107c38b0ada09cc1d882c51baa0844107810502f635fc39181e28337239c01a88c4821b2e6c05ec509001a04340cd80bd192e214205ec2a7017a218c069851d09aa14ac38e8b9d03b62f4c414419b821a1424006830b0336147426a852b0e3e1a9c2f2850909aa1474295871f0d4e1c745ce82b501a6039c0ed824e861704341c282ff0e5e0c2c3a2419b9972218a086c509001a043424a83f90e1e1782086c19b021a1bfc2d5456f8b9a19242df43098a3a1354295871f0d4e093c2fb803501e2239a086c00d021a15ba0cdc00d03360c242f68aa08bef254401a89fe8bdb1c3c2f5c5090bc1179e14389708bc325c42ebc03514390c2664b85090612003424a8829006a20e20cdc509001a066c086851d09aa14ac38f86a70bae17842f2c817190e20ea2f0c4d50a4619d42a081550f02176e2768b1c8baf066c10e85aa86cb11ec0e3812506c917262e685bf8b8a16de0f58c59031116ae284851d09aa14ac38f86a7148203c4489410d821a218a0cdc56f0336142428e84d50a561c7c35388cf190e25620cdc5090a3a135429587210d4600d41438a070246066a2b7c56f0bfa142429584690b4b2c342148baa8adf1c7c353856e8af724346438a3a8adf1c44496451984ee03da24acc9710c5052606183910292073424a81370a9e15b21b6c37306da0bb2183c26f060d01de28c80c3072201da2aacbfd073d112626a8df282af3094656815686fb079c15b43658892123a19dc69d19b1))))) (q (q (q (ReplayFast.packedGroup 6 0x3c601b83b7006600140378e191892003417b84d50a3a00d40118a631202210c1bd8e691a021c9c4e8868d031e3924505406f875200de0198023000a003401b80f112421354285806e81e3298c480819912b900de107891a80670fe40068675017a00d433a8bfd1bca008c002800d0a460634019803709aa015c2768b2a806f00dc4be40339bca29c44808a6f12ba00cc0928e790e3e0d745e3406f991a260a01ac0350e1e03c201ac03507f20014011800d0a9a01bc5288a930a1e260a037ca7112fa292c546815f0a3e0ddc063405782c605844ae4023824e1c3c02b8023024e0014006814d1306115455e806f0eba058428f852b1cf21c741ce870d151628945da406f84862e7438e875d0065016e29d820280af2e6c011c005130638f418c800d000a079455e8161040213d426a80230e8a18d402b839d1525008e0068005024e079471e8abd02c2080427a84d50a3a0ec417a82430d661adc35a8b9d0d8e1b3c36686a30d0e1b6c25984b10c6a15e401186690ba217a42f1805b0a1e392c4e3405b94722a445098e1513ae11bc1d1802104de2fc415685b9050a1b12011c0fd02c213541d880c3039e047414381a306520d14035841f0216037c072806f00b6008c0ab42439c4e31f46a44201801a001455e8033001a00140f282011579088e314862d031107961fc8127800a00340f280f112422af4734871f0e4e1a9c3468223172e1af408e82f5024e0d046b589b08447088c549422f8c7e041403880f484470e3c2b686751ca20cfc6a085b50c86041402f80f50ace36ca078c005001a248428580f083cb001401a8b9b12420014006820f040239a201ac005001a079448d88c711e6143c48480350a0a10d201ac8f30a1e242433a80350e5a23a2101c5d907bd0796002800d0a16080c10780330e3a1c7c5ce86a7190e0792107ca8d033225f2101c50b000a003433a8abd00661c7c3538577006a1cb428942018e3a2e745498e271305079651c8e270aed03c60788abc83c7217c55d89ed1aae24820eacb3f0c6216c4175828f17c5049e53a82f9157503c6019871f0d4e155a01bc457156d0016002866b01e20944078800d000a00dc0f2866d159e1354336866b132e330420b8e270ac62e7418c86db1b0a05145198a83066631840ed811d07fa27f2078c005006e0794336812703c603c426a851d0cd6350431a866d12662ff4564847b0d7a1a9438684b302ba39dc18c40f189aa24cc53080f10d520c6435180e91c0a07520f1c005001a00dc0f286b8824f0034002803703ca19b43358509159e147426a81e317fa24cc56481270d79078e28489971266078c53041e5833600dc002800d077219ac29185bd1a7e0e5c1d8818d03ca1354606807e83cb24b42938197077627da0f1c39d15d9076e1bc839b0779075619c8e38806f11a40ea81c7006e0ea40ed41d5801a00140e3866b017b327c05e41278d4a049c35441c7838e0fe44b88037038e0fe4002866b1982105c2b1851b001a07542e785af0b5a11a454f84d502c2199c3308503072e18d423c805683ab11a401b81c707f207540edc46b109d075664b81c7806e07544b88037000a19ac00684690a12244454f84d50e5a286c1d18e3b1a9228fc3598bfd0d4e1c1454c81c708f60494226848e83ab0014335800d194607542348509119a250c4c7843918f60e0426a86ab0d521b24383872d0a8225344c4847b024a123c2258cc283ab11a40028ca303ca058426a851f0cd6076c0f18b9b03aa1acc3538d3713f9078e37f81e283cb00340028ca3159e19ac4fb892d05a61cb451641db875619ac39685410cca23bc0ed892683c7078c35286a9173a1a8c6a482870746048c3968a0483c7058426a83ab0a12321c39685410cca281452a81db8c6a0e8c03641d597ee35241d18e6282f7048c3114037800a19ac69f803680ef03442ea8dd71a820edc30a861d1c6a0dd413d8d8300ed00de002866b001a148c01b842905ee13542de83b1031a076c03fcb251ca6078a01bc0050cd61cb4006800500fe05ec0ea84d51c6e19ac4b881610b7a177459a83b1006d075671b8aa082f70034002807f1c6e07546148e370a3a19ac5208a6902f625c20eac66b12d628ec28f8c2914ca05ee57983d280ff0014335800d02f606340ea830303ca13540ed85dd0e5a2cd401bc635031a2c9c592851d01fa148c27684ef143a29a44b8873d17da1ad434384b50802118406f80e51836005458f802300fe088c01b8ad883cb25ac6fd8a6483ab00340bd818d0a1210a40ea81db03c715341aa8b2283b7058c0b0895a83ab25ac532857b0a3e14d20bdcc290009049e383841c81b71a446f740338a3a39ca002c0db0e1e036c0198509001a148c093817b0a3a1354295871d0e4e2e743468e2703aa25144cb81d11ad6253c00284751272030441441d58a3619c419d855882f705ec0cdc3950a3619c42ee85590cae2cd430a80710afe1832093c3950a1215c40bd851d09aa14ac38e8727173a1a34713812704e20ed417f87450bde0df2093cd6b127212743ab800507620c4a08bc3250ce2045c2e3865681b7049c06d80330a120034471892d0a3a1354295871d0e4e2e743468e2703a2233c5e788ee824f00cc1bd80db0a1200340938e690e3e1c9c353868d1a6e321c57a86bd1bfa04740cd81db179e07520edc1271cd2) (ReplayFast.packedGroup 6 0x41a027c66b13f62654387893105a61cb4518401995a20ee4023819500322b84027839d00d619ac39689fb14be2a0451883bb071e076449880d30a36330420b819f0a8618ac02582290b6212a43308c4d1c1901ae4fd806b0772011c0ca801915c2013c1bc83831c8224c42f780eb008e065452f8085159901ae4fd838312620e741dc80470d7e1b7c351819500322b841bc8e41009e297c5668a8114620fec0af85b3093202a40e7811d034a068426684db00d62d0200cc0a30cd60ec40d381450cca14ec29e80191261028e568839d0772011c0ca80a3018231e417183c304aa1b6a051c3b9014605c449880b513f5028e4fd8395009e0e741dc80470b761afc36d86dd0dc22e7436386891a92297c3a4826d178607e45668c2d0ba2012c2f180a30bf636cc13d8341088a39841f7404f8772011c1ce810b0772011c027866b05a2052c49882410a36105c1fa828e809f013c0be83b9008e0e741bb8339077e1b6c36887450c6a0c14540417d8772011c027817d1462058c540417d9382274c0af817c809f0e741dc8047009e14443d3866b034d052e1ce8acd06c23522027c14b009d010e1ca851b198a010a0a5c3770772011c19c839d0e5a030463c866b077e143c36e89b3159624ac4f986c70d9e16ec142404f873a0ee4023804f0217144431b404f94620bd41dc804706720e74568893113f616ec0ed826f0db61b743708b9d0d961b1c36786891a920a145e18acd03fa2fe4616866b0ba217ec15682af08ce013a074c0e5021501f60a5807d01d10786023819702e507061b982c90191068e0dc84bd038105ce02383e9008e28c40b989fa83170c94338818a82e738f46ce819b02e624c20c8c671166a311c5ef84610b1611420b9c67102e632a41c785b901ea1494329418b850e087c1f6833d0c5237da0b9cc95077501c619286710a5200842e3817300e106063388241052d05be19286710322190c1174047808e2b0203fc27100fd05ae072801482d303ac723414b9a8a39dc1b8816902de062c0248cb4820f0f144ca40e99cee03a40b4816f0092041a0a1c5110dd904e64a085d31195011e0238aa4824f145c32c822301cf09d463f407f83c2341c1d980e702d205bc09c80490295019e6de89b6808f2b440a18cb905620dec0ab83a900ce01fc6d28a3114be2a04023819907820ef44db866b0652021c6fc8ca7194a160c0c08bdc808f0ea44ca86db0dba2e743538bed15ea049c566811d015207dc1268177158e011c55985a707de05aa0bbc08909ca102409284070c820802092c08909ca102434f812482d70f9c5b4407f87520dec4ca8a5f093a0d0c11f84c5159a01fc1e0866b023337e40a2407f8a421b6c36e8b9d0d4e35dc0ee812715ea034c0ae80a9023a170c27581bc80cf0ea41bd82d1132a12740338a81192a24941de8243159a1b743538af5023a0462033ca310752265424e82d100fe26dc6de8e7d04861b6c0bb8b9d159a14840ee815d00ce05142e681f080ff0ec41d4899506f60e4c0438349041219ac1e086db0dba2e74353812715ea02a408e81a3054e06e428b807f02d508261c981450b9a0824329855d04d50ac664b8930830305fc2d0417587ee1cfa0a1cad102862f3c0a1817513f61cb43358382811f023c22f417593f61cb433585ef076a05d4725899482eb16ec07586dd0d8e24c45e480a903022eca0a1c17502850a9e04485c309ce034c73a81ba82870a9c0ab41338266050c00a42a79262146c5e48bad197e02a4153866b051d0a9e51885b313f50a5628d8bad197e0a3e6608489082d0a1e270847d098509a61a48c2084c3178c0258293049f0cf4229424d840a0d3c174424386f6068c6298af4841f0e4c1eb85c50489081e1398cb4840318f41d786831c1d0466270851708fa0464213849f040215a431484130562006a101c66500963242100c4e10ae90796272894a834f1cb4568817593f60b4c518416187260d3c0b04173820a31620b5c16b02ea081c0b9826880ff0b9403f85a080cf19ac1bd839b07821b743538af5023a1b6c5ce8acd1aee034c03384671565019e27380668347297c0968ac682e3068c28881a713ba27041bd8e1d073605c20d3c1a714320e0c51741a785a639ec55141a3921e24bc46f838d11d5019e70d82230a2e0ec424f84a108fe311c39b82930cb60fc42b280670cb20dac193419987360cc41de418f9a7e21da0bdc0b5061a34da0b1c39b06560b0c72c81da82c31c0c72283ea82af14bc45e40e381c617bc6b6414d86560c42093c5111c3904962038adc817b0e4c32c8b3f04a501fe1c985cd0aba196203bc8a510de0294408406f84e20eb4165405787220bfa01bc19b0067008c002803301c2008c3358d3f0066008c3358005001a148c71e818d157a135402b807e806b350403b864680670034011866b017a001429189210a162af426a898302c200cc0c6803514a22ff427684d51bc6260a01ac03514e900ce006800500462af433580bd13061354490850b00662e6c528403382c21bfc0194035865e00ce0bd8c86804700d401b8033004600140068523157a135403781a701e3217c23a8ac280df135428e870f00ae29d4549806f01860f62037c333039e04743278982806f001401b806f01e2206423a8c2b123d03c6078800d0066001403782f71cd21c9c346805d1525)) (q (ReplayFast.packedGroup 6 0x147c006817706f60f0423486db173a077c5ca80d302ba0794009417788d2248202ec04b1322012c0858319033e06844cb81a50736003446781f70eaa0dec33e83c1023a1b74353805d1c3a02a42348177080506964a288cf1cf6260a0d0c04b12e1067e0b58ced004622ac23488b88323141c5f9837913ed05c601188a082d733b4006416189be260a08cc0410196028466b410b940e01d603a8109010e042c0c08a2d099e03a4514410b810e012c085894f023219ac5fe8a1d145a28a41ce816f1422050e0b28af300d9046650e8a2d065a0e74145816502de2842085c181010f28cc2348a2280bb0d3c0438161059a32cc653805d0c56121203ac04b00ea22441dc81c7144503be1bc8507187501d603a80371121034624e83c080eb01d406880e10cda001444740d191160014509404b80960874077404b81a220fc068804b08ea2982025c04b01a219dc52040ef81a2012c52040d1876e351406880ef02130d34667410397fa051c1c5834f07d503be0258c2b01c903a63388bfc81cb1dbc42840d19c62012c38780331149025655084d31511024626789288117008c4524077899e295a025c3a90095018e4448e7b115d012e02588390096018a03ac0231121018e61584751465012e02580630cd619b469f8a6080c7012c031870f11f9018e41f80a514a1012e02580631856097a031c04b00ea018c1cd8ced103e2e640a1885e80eb012c01188108097012c031c2110631012e03a80770cda19ac676838f185627f449980d100c6012c360407780ea33b40ad8475185601da042c9f109ae279203bc9330d1627f203ac07500ee19ac1284077804601a203ac0750cd619b401984b880eb0ee40118077115d01a623588ae80cb1c5c0f9406384de0242024c50b0e69011e0b58108801700d421140078016001c0c94035884210b42178aea80330ea401a8ca3003100d60858119006a011c0ca801904e20e4c1da809515c201241ac8d811b3208aa01ac047032a046401a873306b22d0a024c18d0cf100d600c810b006a012402ecdf9040a0e4c3298d3d1a9e18ac6ea86670cca161400d4049808e00640858119006a325c5fe85c500c605c402f8241032a06340c840358232011c0ca8ae10032042c3358035009208141c9896d119625fc4b08da500ba08f457486dd130e02a43538631176e2bd41b98e06809300640858205072602143188b3f00ca0bc41b7837305920b1c5db8683009208c403a82e504c9019600c810b010a2cfc3188047032a00d408c8ae1040a04740a7813b01160b7407480bb0522012437380750cbe19746098683046209942c0859700d2345403282a50d420aa43538a19143e2bd44754069832a0634072806881d3042c09d814f00322edc2a7807501d1022e59f86310e06326c02482c900ea1a0c1188cb2810b046400c810b040a021432482df0c5618bc6a78d9301de0b9404540ef846207fa042c047032a00d4335811915c20064085820500c636a45f080a901de37ec5338da50109022e00c810b040a011c0ca8265011613c40cf40638032042c1028119008e06541c985c50b9a05c4081818d01de0cf422982f10d060dbc163806305ca36241324103808e040c0c8c191158d040e00c85c5008e06540814191832a13b459284d10cfd05c60ae80190232011c0ca81030629046608580190d1e2e6c08580190232042c00c819104ea05c43188b3f0b9a16da0b8c047032a042c1d88019006a0c4c171866b02e224c20c8cc17003105c65528ac7093a08f20abc51b17e2098c1738643046e164a085c0191946042c65c801880cb11f403281e90995040e2e6833d02ae13c468a84c70826040a0abc40909961404241829315b9042e552804700322b0452f8a310736325c085893082470dc41b983490639041e272874e817b06f40dc80b7811213aa042c90515d229ca038c5170179011e02381970031007614d829d0ad60dc400e40479c62011a02cc081016d00d664b8019803227ea017c67b08b5006602c80190302016401a80190cf6095c22d8157079619dc6b289951262041c0174035954a02140ca805900e2048c00c8171071e03440c085d90069057e06981398bba0642091caa50246016400c815702e22b840d0813907d228c209ccda506f20a8c0ed815f0db60eec5ce88cb030204e20d0c19b003105ce2bf860481bb037468840599c620162091c195010b05cc560405980b2065456081e11549016600c842913f6297c552805902e222f45408339024624c202cc9fb02e2010c02c8a5f15c20d540d0405980320fa400c817106aa01640388417198218b431485c1003616540428c19044a183202cc019008605c41aa8071082e151402c859f09b613c43be40718ce2006202dc671064a016c03841a19c6626da0cfc4db169105c671e8018805f00bc69b8ab8803300647188aa482470e641bc83bd0dba048c161817082bf367448e897f143e29cc199815f077a1b6c36e8b9d0d4e1b1c5fb86bd09e62ae40e481ab167e2ff408e82c1060d05f63538283038905c636786a7038a0b5c16c828104fe09720a5c3b9014504e66138904820f1a945ce8a8117da2b32051c06714bd01ae32a86570ac6051200cc0191581013e13781d11a662f0a00ccad100d6006402780a30752369409c40a380321c3c4ca408586aa010c135406b8032) (q (ReplayFast.packedGroup 6 0x540fb8008800f00243188015028e001c1a7820b1ab637241b6836f05920b1c1068167026a0aea099c50b11c5002600a8ced00120fa44fe812b88d227b2090cbed13ed00261f4800882371a9c69b898280772f144b84009801200ec5e788ce807700ec5e78009014d03de4128383104d03665e780a7932e0e0c4c1403b979e002401d897080130fa4004409d81fe142c1ce851f0d7e19f436d86dd173a1a9c5ca81df1c5e013408980b3015604bc06c86950d310026004809182ee24ca01dcbc500290026004803b159203fc1ce850b0a3e0a8c35f83830cfa1b6c36e8b9d0d4e2e540ef8e2f022602cc3ec82f28077002415180150076133c26b80ff073a142c28f86bf0cfa1b6c36e812b02422e743538b9503be38bc0ae82f301a61f540f287f480770e042858c3a804b34dc5614009802a2f142064007802a001c1c780250012051c59f863118ea0bbc6f082f1036e0dbc16384a10b1200ec09a4009800e0054291800919da024469080a718bd02460048015000e0e3c0128bcf0546387c414851f0a561c7c3538861103e1d6441a884703fe38bc1d0812102560272004c01519da00541c78133001101ee048892c80cb34243528475173a2b3c5f68a82806303dc4fb4009802a0194004805d0236001c018807b194100c600a800700ca002402e811b01fe01ec018405d983a0bdc07f8090801301941c78bcf002a338c02e8009026625c2032c01519da00545e281370a3e0054003838f004a04ec6808de5120e235448983a10662019209dc13711c603fc4f04137802a001c1c78025179e04cc00a8ad3168606dc5a44025858a0d0c0124133869a303a07bc4cf13e1029e08d807b814e01ea04ec28b05e634a2012c0f7165900261dc8149098a2b4a003c015000e0d340048851002a001c1a6800907d21dba004c01519da001c19483430012009404e84cd076a060409b409d8a3e0e7400a81f71bca01960a9852b0f1e1c9c1bc868d1336353446c4025802a00240fb8ced000e0d341948bcf00ba0522004c015000e0d0c1a68329179e0bdc1c78ced001213340128065028e2cfc31885170376128424f8c630aca1204178819306de377c0e04065899e024460e831114f10096467850b0291002600a8ced069a0bdc1a18329001218c40a38487069a0d0c0ca82d116a22d245898adf035e00945908113025e1a1439c86248013147409d806500120272032c51d073a04cc1e181530dc60194481413b80ba14ac393868d078604ea0a4c8cf105225c46d08944827724f47088822826f101442941339b9a2fb2053c0cd014d03de16283c70a3204ca003c015179e03dc1da838f0bde1d14003824705720aec252858d06e609e47098458800f0ed40dc81a30636001c6ca81fd043503de00a82c5078e0e3c28c81330b0e18ac1628015078e1464099857d075a03dc62b82350c86164a092c4d3099e2aba086c14910b1005600a82d1028632e402ac01505a2050c34782d10286005408680551ae2076c335875b0c3501561688143002a1a3c1688143076a38fc0868015030a0784168814305c2082402a871d173a21dc5f6880908ea226a086c1e9004619ac00a82d11902050a00ac2d102860fa400a40558a3a00340e34015802a0b446c28142802b0e3c00681e105a2050c2918023042201541d682c50276320c68b8cd901ee18e45bd84ed021a04dc13b80150466055c59d86490b9e14342b38b711b662ccc1a08249024a21c209dc21100aa0b141688143075a008c1c7817117fa2cfc31880f70c7209dc0ea85cf068206742b3814f05e204ec00a8233180a21f443d886911020e0c43c4171801a0762092c023111200345bd808b06f230ec28381c480ab0784006818d0422008c02a8125034e21da02ac1e1190600345bd802300aa21dc3ae81ab073a0e8444b40558046003402a81711162147c1ea8190842319d4168872d0285053e0a782151bc10826285850910d508165e3871e824b008c0068125117205c44368383110d08062158b6683ff0e0428581c883fb0dcc1648167056d07861688bcf028738c40a141c78a5607845d541438082042c02581c703d207f41cd81ff0cd6129c43b816f17fa22745bd8143116907fe02081c701d2129c338810c83fb22940f4c037038f071c45f81c703c311a445741db89ee22920e3c1c70045076629183c8838f001407041c5804622cc23488a883571474295828b0e4e059434688971c9622120d3c9931139067e4cb866d12e1049601988aa80831cec020403d807a06fa020c1250082042c025819f034e06ac4c88ced02de24b453f81bd032e27da0dec37b073609bc69b86a50272034c15541ab800a22ea0d3c125154106861d1815f82be077a0cfc125157905ae55d84d7155904960c0804080bb142c28388c880ab008c439404182160104369866b00ba2a9c0b5893301c2090402a85b9195227f46fc85c50d06017c1274055871e0f4402a40df8a3e213c2b08910812711ac070405d8cd619b40b5891301c20b4c4f082411bf20984330863d067a1a0c073404180822b3c02084691579011623e8409011210ec1f982fd088a037c22e404180ba042c18c819f081a06840d384cd126600340fb8ac3159239ec26b89fd156a102404484410876157c1ff8041008a093409280930b45069e1d1851f009224ca0d0c10b0746) (ReplayFast.packedGroup 6 0x5dc28583831c961b7423786a71c3a02a42e18aac808b029c00180c900a2023c4fe84cd013a03040678065008a13fc567404594fa011453540658832019427f8a82819f0e741958d63158503060038a4f14b211940228a44813b001c530839d1586027469b8cbb0d4a26e45ce83e104d102760a68a8280cb0194567408f9266014605380c902ee121c095837b0a160a8c1ce851f01fa065404e8e4b0cfa1b6c36e8129023e2e743538b9503be38740f682f2809b02f44c14025817a2512001c0c90006023c02680250a16142448f40258a3e0144295871f0d4e00944fe404d82b6121c026408f817a036c04789430426174c4c0408f817a023c234893e811f02f406d812107060302001c0c90006142c284832309ce17bc0718c470816023a028c0d90265000e028851f0a561c9c346871f0d4e0e7414586b1090e065435f800280a302f400380dd01b601444a189811a6e1a9c36e871f0ec2354c4b184ff131d014605e894501b6001c05e80dd07060144060c6e30e2e354c4be84030137138402240518d7e395c2ce80c11269013628f81950d620144295871f0e4e1a9c3468e4b00070364001402983a2253a001c04d000e033c3d28b971c3a00a4089812f0136000a064c139019104de05e89708213231449e896f12ce0b4c4a340c9881a04e406440ef800e2732064c0ef0192379409b81090276051c4f589ef180e1a943538b9d0e3e2e540f9846502ba27d44a589e2828f051c23489e6827703240778de5026e04ec5648de5026e04240a3c39d025a19f209dc10906f60e7472583830dba19f4353846f025a072c55480a90b8504260038109138e11a44e541098a3e001c084852b14c2392c1c1846f0db629245218b9d099e2e5426e8a4a826f04dc46e846911c104de6f2813301b224cc72584690db624641918b9d07c2252a099c00711f611a44794109873a1c9c34686be81df04e4053c0db017a029c4a240dd92ae24ec4a983831185032605e8007099a379406480dd12e2147c295871f0d4e037e06f89d9180e271206fcd3703fe2a2c0968a3881bb244c064c1391bca133406e851f073a036426680bd0092032206ec4cd017a03bc06d80dd1aa6037c60386a70dba0424090893f08d2250a090c1d112920e0c4a641098bde1d1423084bb132103be0038957019224ec1c1895281bf26244c2846f09ca25d206ec71f0d4e301c4c540db817a233a06cc3771875032600388f511ae03bc46140bd98560ea418c407597ca2e62032c4d3156901761d98cd90a36060c1ca81311ac209dc1ba86190aa214fa027c34919cd0026074818109d5001e00480151a96002402782d1000e012c03a81a5130625c42348d65132d013e168800700ea0e8c0048041002a18c459f823f0b7201746a58065017a074402786db03f22e746e48bed0652241c6b18a74817b005411f8a690167036c5f64065801227b4074846913f9017600a8009069a356c1b78590801300546768de505a2001c02084a700120054676807b016601d428e852b0e4e1a3402e81d112250176004801519da238a004c2d1000e0104253804b0012338c6a987270d1a01d403281d1016625c2004c2d1000e01d402084a700ba002426780b3183a39ec55d40b382120052004c38f05a20054004834300ba142c00380411aa61c7c3538e23023a0b142be807507460a2c0ae8d2901a60ec4064400980ba0b44003804100ea005400484cf021229e454d8bed173e0742004c05d05a2001c03a83a30012142c02084a7002a148c6a9828b0e3e1c9c0ae81650d4e1a3469b8e2303a20474531834d017901761688015000e0104253803100ea0e8c28e81090092278201dc28b02ca211a004c03b02de070c16880070082129c025800919c6354c38f86a7102634244a240098a16070c168800700821474253807507460024059805d1a5a354c145872702ca1a340e88de880bb142c0e1805d18a902ce214803b83860b4400380410a3a129c025803b19c6354c38f86a701660b44003804b104211d44a1403b85a2001c020851d094e01d41d180d90076037407f8d2d0091037628581c3183a037c62a82d3109103261908e1b020900ee00a80c900750366168800700ea142c02084a70062315441a40c98686333a01dc1c305a2001c020851d094e012c03a803b19c6354c38f86a700ca02ce680881280cb0b44003804b128900ee28584a70746002401d8065108d00ee28584a70a460594145806518bd00261d184a70062315414581651059001e003801500122f3c6a588cf001203a45e78007007603644a2403b800e00545e7803a800f00240748015001208fc003839d026e00540048d4b0a3e051c28b8631167e032426684e701661afc37187170a56142c28483228167147c05981330a5503261da84a1093e159423f81670cd222b42e740b38e3a2e7409089d4800f0054004823f002a00246a58bc51226142c00a8bc500122cfc318838f0a2e04dc4f080071a96147c0a380b30a561334250849f18c611fc2a18de11c1a1d12059c71d173a02cc47f8bed121902ce38f86a70e3a2e7428f848705a200540ca83810396072405980ab01ba077c0ee804d022604bc34c85a90f8205943e54007802a0024064800681bb0e8453440c9869e051c3188b3f1ab6082c6e4836d06de0b24163820d02ce032406e81f4826f)))) (q (q (ReplayFast.packedGroup 6 0x16c28b80e912ca06b44ac839900a50026396849d0012262c02d851701d225940d6895900a70a7c4a24009929e148c23d807f128a38d400d862100121244029407f8a1634dc65486a90b721c1c225848d0b7a18841b4865280fb30ac4674075985625c2031c3f900c6066c0024063833619ac028cc970529012657984be800b038400281da808f332466c40299c6200940458025004622bc012802907d2011a014c0250052008c45780478046125a014c047004600940cd8028808f008c01288af008e008c0128496808f0094006811480532244031886e804b02440b48091008e142c03e851f00ea0e8c03f80251c8e044406980a91a52077c26686b300521a9c1a6865114c211a45284025804a011603f840c804b0094023837b00fe01f403a83a30a3e014423483c10092294436d8041173a01145f6823f14e901461bd850b000629840208083099e2b2411f805106222a0a041c3a31871014611f810315060cc44dc4025808e0dec03e80750746147c0eb850b010603f4012846901a219f43f386db0dba04a45ce86a7172a077c0288e1c804b011c1bd807f00fa01d41d18091000600945418761029a1b7456786a70136301c564402580d62b240128027099e13340ae8acf02ea2fe203ac087000601d40f78a1c80eb000c0858091008e01f4044839d00ea0cac04a8a1080fb000c03e807f0a72260a04ac5dd01aa128c07386090b320622048c09100fe2ad42348aac812301fc009405380a62562004c009169101fe0cb800280271194009401b8726172c19286710ca6182c307855d0bb2167c02f801b04a618541b88664808f000c0cb80910006030c1c881cd026204f4223807f008d01ae1c9851700d615bc1c98126811f0e040bd40678772019a01bc195006d02160858a02810709f4001408185a2050a020c2d10081008e0ca802280ff02ec1034033832a00ca03ac37b1d0901ce1c98d7a80c30dcc0f3405988a21982029c07f009501361bf8024807b105c1a3809f0df50096283812d004900e640a846b11e500a6044803d0fd9009e28f8c71180d009628f82050a55000e7188002803f0fa450e4003803e000c012846b10a1000e0018cd91792151c012801f08ca05fc5444025803e2a4a010c51d0a3e25aa00fc01f13da008400f846b106900860018021073a147c00f8007008632fc66c8bc90a8e01cc4f68509004a0ddc0148027010a1e3c19483370656266c11689d4805301cc01886b101a6043a012c01f01dd0086012801f804211ac2348029003e000c29688668053000c010801f06f2001c0218cd91a2e2f2405c85470ea200a40138039073a147c2848465009a349c3c786db099a2e740ef80d30ec9013619b8a6d09f226b201cc465148d00a6001801f004202f4013846512f1009e66c8bc90a8e01cc65f8499020d008600f80030042009c0a0834b0232073a013c04d003e000c013875d000e0e741bc8053099a0c943388cc1082e171c1e08633067a1b6c30b8b9d0f51009e0788021809a001c0018043003e32fc66c8d17179202e42a3875100e6066c24c839d0a3e0de40ca8a51004206fc19480c71a4e1b6c5ce81df01a600a4283802702d61d4c20883dd087e190412d80be804f2ccc5718b6703f6109401340298f1e1d3c0b54021899a016200fc003197e00e428f837900061264030850908d2007c17b8acf0ce200a4010401f80c214241bc803908d2000c1ca80070a3601d41928671082e151400f8b3480eb30ec032c4cf1591018601c8abd008a01663ae805386f230ea022c4cf157500e605e8991017a000c67187550a3a14ac393868d017a001c28d8043072a00e44ac876103a220a44a7896508ea045c4cb403999b22f242a389591cae1d8449c84f912c900a6266854b179233642a380730876018472340218a46008405b8b7280430e7429186b105161e3c069815d0652391c27581be8007000c02280cd0ce201d457b40038006034c0148039008a03ac02c80530a3e145c0c5805b064a19c42ac89e1166a0084032858b0afe133404a80890881014e28f800700a6037a032c50b1a5214ac1d0871f190a298a022c0390052000c06980bd01ca03ac084851f00ca0e8c0ef86b30d4e0114014831680cb284c2348a1a80b300a409b40538d4a2e740ef83a3143900e648980298006034c02980290072147c1ce80ff03be1acc3538e2500a600e407f8029106900e605e8029007224fc2358820807302f4029802906f6142c01c80590d4e1b741f480d080b333fc4094039817a00e407b402980a60dec00180d30052147c5d14029804a02f4029800301d600a408d86dc80a7000c06980db0a3e0e740ef8b9d0db6392c471400380060164029882f08d6275a029c00300b2014c066800710a202b4577847108d6040451c808d0106269410b87fc80b3000c0298059010203fc05e8161019a0192040c059017a014c01cc0ff007101660018059106901963388af680b3000c02c8053073a174c42f4059817a000c414405380a6207c001c13900062a9c001831680a3035c02c404593be34dc548400380a227f40648003014e01140288933073a133403280c1010239ec5614081944228ac6b184ff0656283a032c37b073a147c07e800709a628cc73d81d10cfa293c3f186db0dba11dc0948b9d02fa1bf45ca81df01560202028c12b014e) (q (ReplayFast.packedGroup 6 0x451840218a5e0004003899506ee1484006801d8002005c3358dc0802b0004563400d80022192003c0070cd600341c38347082e33045e48cd919f21c02006c00d000e19ac20b8cc10ac60b445e4870b014232fc28d8c88801b001c335852f0002005c4264007800e15c400683871792336468b867b007a032a006c0970009001e003800d0cea0a52006c007000a19cc14a4007994600143398b54800b000455240038cf600bc0164001801a000c002801d000e00541c5802500020084207804a804300341f480030216008c002801d000e00340108027130615c405288ce804f001400e8007002a00940c2800d08d6399c5ce871d03e603a455d40218006042c011839b0042001400e8015004a20a4002801d000e00540128001030a003429180e90496317c01d4023800a007471880450029008671e800c803b0034001801d0dde012a00ec0050052000c00e80050046009a00ec1850a3a003400180050ae219c419281ad0b9638d41c98367048a0fa403b8505021614ac01c871d0e3e2e743538021003a3872010c0031c6220ec733895080371d142f78052801b008418c4003800a008c0028029000630ac18c4003801a145c00181ad06310036718800d05ee01240268003008200cc00d8e0a8067219c499806500650136002891312e22a6c60e804c80931dc400140418be20c62001c005000601a440840378e8a18fc32185ef072a1dcc17f806f03d61d9c0828053026a15ac062829a8067001407f8d530c9a2602006c005001a00040014031870a1d142f78af900c20bfa013c005000e000c449846b100d00860148005804e00140108031105211ac4c14021804e19ac19280211c6a172c0198037009100ce33580210b9638d41928033006f017c2ec81730cc10086335872d00a20084335810b006e399c35986c700822ff40408055027e33040e785b9015211ac5498cf313d9015673386b30d4e001423581e28083012401bc02102160144002866b006605bc020808100aa2fb435986c7006e04fc66081cf0b7202a4428800519e620d201bc02102160e8c019816f008200140c0866b17fa34b402a8af3006d0156002884680a701842554051800a0eac028866b079a0152028c033009300842358a50806f2fb40b286b300da1a9c08640338042001441f4031804219ac6eb804a805b0f3c1a8837100e5008601080279c62024c00282a0804310a43358d3f0cd619bc010800510a2008433580270e5a2872013c5dd05460084002802705ee03cc07d8470804f19ac2de8369006e2cd431a83970bba0a8c010832505a20014253851d002625c46e988a50d661a9c01382450b1637bc0a081cf1b8e1182013c4a7183a2a6c036846b02ca29d2010c66b1a7e0084002866b004e19bc4234027800a0084414839d0cd60cac59a8635097e217c17b81850a5a20d41dd881e804319ac69f80050cd616f43968b35072e0ec431a80211422253c511832b097e0bdc0c2852d13860eec47740218cd616f41b483b1072e2cd41bb800500420614013832b02da058c4a240218cd60b442538013004e0cac4928021130625142dc83bb1982233a013c46b14e9008619589250012260c4a286dd016217d2009ce350b9618541b3864680130ddc56d40059c620084016866d001200c4016866d004219ac0028051126600245678d05033e2fe454183990482004c28b847d07ae0a1c1078c4b00b1004e28f8ac9004e301c0ae86a5173a077c06981e500262ad2018ca611b0a0102016c02101c211a45534021801219ac010802d0062296a010c021001219ac0168037157a22ec01989910bba1cb40cd819700a628b449689f7037a29fa019cd41175218d453f822118910086004866b005a008200ec0a900390086546819b121a0ea43968197004225ac50b89db0d260682018c72d0081007e65d81fb06c6023a004cd851c62007c0048004803f007c336800900c619ac519893307520e6c4cb803315060ec40a28665006218d45308049159207c403585b913fa32a407040498a161474267847b180e04b435286a9173a1c3438381df095e123c069840107ca106c3758ab5174a302a019c009003e19b41d4899700c624cc1bd8a330cd62fb43598b9d0d4e1b6c5cb8199023a26e40198ac917fa2494530403397da1ad4343816510ea350c5308635071e0d3c1018660803f007c004846901c100c61a182c5071e03d43178662803f2a9c004ce3100c619ac0048031003e01ec01981d7002a129c024805b0a9a0d540c68dbf1139012600a88950a4613b45bd8155116a04b458c40318cd6018c0048033031d0026031866b001201d403d80310e5a03a402d866b00fa016c03f810b0092284203fc517035a03a402d8b3503e218d42dc8ca913aa12fc4e6407d94ea24945284031801201d4335806300f6142c1ce851d094e01f42678125003600c403f8e1d0d4a2e740af407f816a2aea03ec66b0cde19ac031807b0a160e7428e819702722cd4069863503be1acc3538e1d00fa02d455d885514e901f64f8885513a901ee03d805b01d2241c49288fc80f70e74253807b1252177459a80530c6a215448340758012018c335801f80fa01d400f407d80b6145c53481ad016501d61d184a7183a2a6c2ee8b3500a618d442a8a6880a70ec433340098cd6018c03a807d094e30ac4c1800919c6) (ReplayFast.packedGroup 5 0x148400e802300661b6c5ce8d7703ba034c0ae801a80eb009c03a4025800a0ce4012800f00f7006400640418cd6005c00c8040800300040a540198002006203cc00110b9005e000801680ef000412c407580023252039c00115c1003e000800e80df0004560406d8002216a035c00114e501a6000895480cf0004547406580022722031c001149901860008a3c80bf000445e405d8002274a02dc00113d1016600089dc80af00044cf405580022672029c001126d014600089a2809f00044d3404d8002243a025c0011239012600088f8808f000440e40458002234a021c001135d0106000882a807b000450f403b80022b4201ac001126100ce00080170cd60f02018c00705ee0bec005c00b0042001c17b851b1792143465f80310066105c2a2858f0072124a019c00b0a1a00c4340802117920e5428d8a95088500c600382f7197e002c286802100622fc41ca851b152a14cc21e403189ca163c319833d0ec500ae0bc802a8017336401881b1036a32fc01981d30002002c5594031997e336400382f70062105c6608563006a06cc0d4803c80731c2c54a80a102a100c60198671001a00ec0184035800232fc01981d30042010c00382f7006a06fc0bc8c9504d600e40204035800e0bdc01080348083000459889aa806b2f241ca851b152a358405084b68067001c17b84e519b200d400382f70082023401940419792345c66c81310e360284272851b037e13042204035836233ba019c0331685002e0058035040210945c7403d8c66120c30a84c6807700042398ad08073002c01a8b8d08562e2a01bc0011ae900ce00080a28063000455940218042145400384e305ed008600085710e960032003c00719b6009a00dc3ad044e013c091801a800f14bc003401b8cb60afa003c00114be006c71b80310066001c00d83a700423362018c0070036129c018403398ba006a017c001136d00a62ef83b5044e0d242a9831f056e190c13b860106bd006e003801b01da017200dc00d0052006c00383b519b20fa4010401b8086001400d802d8002265200dc001000e0e5428d811715a200040038745073a14841bb83950a36045c00b866b076a129c5d183c101a61b6c00d8d0f06ea14341368277005a0d2403c8266805b00042f78745073a0ddc03382bd061e2e1c5c18b790be61b5416a8ccc805300a40038057008e1d12014c007094e01ac01b40078a5e001c01280278002003c43240258002297a010cbc9072a146c2a440078e1e00840008a31000e00866198020800f0084003800d0002265428d83770a4237046e8866b0d66330464586c70b72000456084e913f50086010852f0047))) (q (ReplayFast.packedGroup 4 0x4467a800d0db20a6411c8273195e0d4c573400d80ee172c2b9803f051a31ac038815906a62c6c5c08b8909160052003c35315f9000600780fd005e001c0188077002e0004066800d00321ff42188c7704322b5200cc05900ba016c471839914ed001e00780190cf6001c04c400180c600040324017806e01341bf8060802700ec214807b01fa003c01880170ce216f41b48b350b36004a006c0fd00190016002807a8033006400b4005800a065400780731771005e0668af1001b02bc006805a800b10a401d4001800209f407e8031000a01840248d3707760de428886ab06c60e741cd8da10d92023c03480850cd60a246eb8078800b03f40188001000a00d4288801f1b420eec020839d0736014c3778054800303f4000400d801a01b405a8046801b02c4056804a8017019c01e8db500d500265dd8008800f001c3e28356800f0e1c28d867b0cae170432a85630016001c5e4803905ed002e33d851b00321a6c3928531074a06d41ab4001804a017c013801700ea0014000800b005200d4011837b0036392436d86710019006e00b8c2900e9003603a8bf905ee005c002800d000200a40118b9d1ba22ea40164017865201d40028027001a00040058017006a19ac1bd806f014a008c113802b01f20bdc0028075001a00040168017073a) (q (ReplayFast.packedGroup 2 0x17c03d803b00260004001807b01fa00ec009800f00020084003800900c20dec024400986ee0dfc0264007802600ec03d800f01fa0004010800700ee015c0288043008a013c0048d3a800f004c01d807b001e01dc07e80010042172c006829b030e001c2b9823b06a62e145c0844f0015003603b85cb0726) (ReplayFast.packedGroup 0 0x52f00f60004001803a800317c471e8000800711b40374001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20546 : (runProg 6 (evenMask 217) (s20546,get4 s20546 0) p20546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have good : Claims4 f s20546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4711 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R Z5512 u102 102),Z907,Z907⟩,Z1765,Z2871⟩,⟨⟨Z181,Z4948,Z181,Z181⟩,⟨Z1114,(R (R Z5699 u60 60) u124 124),Z1114,Z1114⟩,(R u109 Z2116 109),Z3321⟩,⟨⟨(R u40 Z360 40),(R Z5129 u102 102),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1380,(R (R Z7056 u24 24) u88 88),Z1380,Z1380⟩,(R u109 Z2322 109),Z3691⟩,⟨⟨Z555,(R Z5281 u102 102),Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R Z7633 u24 24) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2604 113),Z4171⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z5555 u102 102),Z936,Z936⟩,(R u40 Z1829 40),Z2946⟩,⟨⟨(R u65 Z227 65),Z5006,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2186,Z3433⟩,⟨⟨Z466,(R (R (R Z5162 u60 60) u102 102) u124 124),Z466,Z466⟩,⟨Z1409,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1409,Z1409⟩,(R u45 Z2395 45),Z3760⟩,⟨⟨(R Z586 u16 16),(R (R Z5349 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u29 Z1565 29),(R Z2675 u124 124),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4838,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5605 u60 60) u124 124),Z988,Z988⟩,(R Z1869 u104 104),(R u127 Z3042 127)⟩,⟨⟨Z285,Z5058,Z285,Z285⟩,⟨Z1254,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1254,Z1254⟩,Z2230,Z3495⟩,⟨⟨Z498,Z5217,Z498,Z498⟩,⟨Z1441,(R (R Z7419 u16 16) u80 80),Z1441,Z1441⟩,(R u113 Z2510 113),Z3861⟩,⟨⟨(R Z617 u80 80),Z5426,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1630 u16 16) u24 24),(R u126 Z2762 126),Z4469⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4886 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),(R (R Z5647 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R (R u103 Z2028 103) u104 104) u111 111),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z331,Z5098,Z331,Z331⟩,⟨Z1343,(R (R Z6782 u16 16) u80 80),Z1343,Z1343⟩,Z2272,Z3617⟩,⟨⟨Z519,Z5253,Z519,Z519⟩,⟨(R u29 Z1470 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2552 113),Z4054⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5461 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u113 (R u65 Z1704 65) 113),(R u103 Z2823 103),(R Z4603 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5521,Z922,Z922⟩,(R u103 Z1796 103),(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z185,(R (R Z4963 u60 60) u124 124),Z185,Z185⟩,⟨(R Z1119 u24 24),(R (R Z5714 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2151,Z3335⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5139 u102 102),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1389,(R (R Z7076 u16 16) u80 80),Z1389,Z1389⟩,(R u45 Z2331 45),Z3712⟩,⟨⟨Z559,Z5294,Z559,Z559⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z7640 u24 24) u88 88),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2614 113),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4781 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R (R Z5569 u60 60) u124 124),Z968,Z968⟩,Z1833,(R u126 Z2978 126)⟩,⟨⟨Z247,(R Z5022 u102 102),Z247,Z247⟩,⟨Z1167,(R Z5754 u102 102),Z1167,Z1167⟩,Z2198,Z3454⟩,⟨⟨Z476,(R (R Z5175 u60 60) u124 124),Z476,Z476⟩,⟨Z1413,(R (R Z7306 u16 16) u80 80),Z1413,Z1413⟩,(R u40 Z2452 40),Z3793⟩,⟨⟨Z593,(R (R Z5370 u60 60) u124 124),Z593,Z593⟩,(R u93 Z1582 93),(R Z2680 u124 124),Z4322⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4850 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R Z5618 u102 102),Z993,Z993⟩,Z1931,(R u126 Z3195 126)⟩,⟨⟨(R Z295 u102 102),Z5066,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1287 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2240 u111 111),Z3531⟩,⟨⟨Z502,(R Z5226 u102 102),Z502,Z502⟩,⟨Z1447,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1447,Z1447⟩,(R u113 Z2515 113),Z3881⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5438,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R (R Z1653 u80 80) u88 88),Z2773,(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,Z4905,Z139,Z139⟩,⟨(R Z1040 u88 88),(R (R Z5660 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u40 Z2044 40),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z335 103),(R Z5106 u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1354,Z6841,Z1354,Z1354⟩,Z2286,Z3632⟩,⟨⟨Z539,Z5261,Z539,Z539⟩,⟨(R u93 Z1484 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2556 113),(R Z4086 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5476 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1730,(R u127 (R u103 Z2830 103) 127),(R (R (R Z4610 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4748 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R Z5529 u60 60) u124 124),Z927,Z927⟩,Z1800,Z2893⟩,⟨⟨Z189,(R (R Z4976 u60 60) u124 124),Z189,Z189⟩,⟨Z1131,(R Z5721 u102 102),Z1131,Z1131⟩,Z2159,Z3352⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5144,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R (R Z7189 u16 16) u80 80),Z1400,Z1400⟩,(R u45 Z2338 45),Z3719⟩,⟨⟨Z563,(R (R Z5300 u60 60) u124 124),Z563,Z563⟩,(R u93 Z1534 93),Z2647,Z4207⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4804 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R (R Z5578 u60 60) u124 124),Z972,Z972⟩,Z1854,(R u126 Z2991 126)⟩,⟨⟨Z263,Z5036,Z263,Z263⟩,⟨Z1190,(R (R Z5776 u60 60) u124 124),Z1190,Z1190⟩,Z2211,Z3460⟩,⟨⟨Z486,(R (R Z5184 u60 60) u124 124),Z486,Z486⟩,⟨Z1418,(R (R Z7400 u16 16) u80 80),Z1418,Z1418⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z3823⟩,⟨⟨Z605,(R (R (R Z5387 u60 60) u102 102) u124 124),Z605,Z605⟩,(R u127 (R u93 Z1592 93) 127),(R u113 Z2714 113),Z4374⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4856 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1003,Z1003⟩,Z1949,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R Z299 u102 102),Z5077,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1307,(R (R Z5863 u60 60) u124 124),Z1307,Z1307⟩,Z2246,Z3572⟩,⟨⟨Z506,Z5236,Z506,Z506⟩,⟨Z1456,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1456,Z1456⟩,(R u49 Z2525 49),Z4002⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5445 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R (R Z1657 u80 80) u88 88),Z2787,(R (R Z4543 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,Z4921,Z165,Z165⟩,⟨(R u93 Z1070 93),(R Z5674 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u40 Z2048 40),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u103 Z342 103),Z5116,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1358,Z1358⟩,(R Z2294 u124 124),Z3642⟩,⟨⟨Z544,(R (R Z5265 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 Z1490 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2575,Z4123⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1752,Z2840,(R (R Z4662 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4759 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,Z5537,Z931,Z931⟩,Z1818,(R u113 Z2928 113)⟩,⟨⟨Z193,Z4997,Z193,Z193⟩,⟨(R Z1143 u88 88),Z5734,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2182,Z3412⟩,⟨⟨(R u65 Z446 65),(R Z5158 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z7195 u16 16) u80 80),Z1404,Z1404⟩,(R u109 Z2362 109),Z3741⟩,⟨⟨Z568,Z5313,Z568,Z568⟩,(R u29 Z1554 29),Z2666,Z4227⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4823 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z5599 u102 102),Z983,Z983⟩,(R Z1865 u104 104),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z275,Z5043,Z275,Z275⟩,⟨(R Z1197 u88 88),(R Z5797 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2219,Z3467⟩,⟨⟨Z492,(R (R Z5205 u60 60) u124 124),Z492,Z492⟩,⟨Z1425,(R (R Z7412 u16 16) u80 80),Z1425,Z1425⟩,(R u49 Z2499 49),Z3848⟩,⟨⟨(R Z612 u80 80),(R (R Z5412 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1606,Z2734,Z4426⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4869 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5639,Z1023,Z1023⟩,(R u103 Z2022 103),(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z323 u39 39),Z5090,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,(R (R Z6764 u16 16) u80 80),Z1330,Z1330⟩,Z2255,Z3613⟩,⟨⟨Z510,(R (R Z5244 u60 60) u124 124),Z510,Z510⟩,⟨(R Z1464 u124 124),(R (R Z7435 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2532 49),(R (R Z4037 u60 60) u124 124)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5457,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z2818 127),(R Z4593 u102 102)⟩⟩,⟨⟨⟨Z175,Z4937,Z175,Z175⟩,⟨(R u93 Z1083 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2083,(R u126 Z3304 126)⟩,⟨⟨(R u103 Z346 103),Z5122,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,(R (R Z6947 u24 24) u88 88),Z1368,Z1368⟩,(R u45 Z2306 45),Z3671⟩,⟨⟨Z548,(R (R Z5274 u60 60) u124 124),Z548,Z548⟩,⟨(R u29 Z1502 29),(R (R Z7501 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2589 49),Z4146⟩,⟨⟨Z883,Z5499,Z883,Z883⟩,(R Z1760 u102 102),(R u40 Z2852 40),(R (R Z4698 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4712 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z5516,Z908,Z908⟩,(R Z1786 u39 39),Z2877⟩,⟨⟨Z182,(R (R Z4949 u60 60) u124 124),Z182,Z182⟩,⟨(R Z1116 u24 24),(R (R Z5702 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u109 Z2121 109),Z3323⟩,⟨⟨(R u40 Z366 40),Z5131,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1381,(R (R Z7068 u16 16) u80 80),Z1381,Z1381⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3707⟩,⟨⟨Z556,(R (R (R Z5282 u60 60) u102 102) u124 124),Z556,Z556⟩,⟨(R u93 Z1527 93),(R (R Z7637 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2605 113),Z4172⟩⟩,⟨⟨⟨Z35,Z4773,Z35,Z35⟩,⟨Z941,(R (R (R Z5556 u60 60) u102 102) u124 124),Z941,Z941⟩,(R u40 Z1830 40),(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u65 Z232 65),Z5007,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5743,Z1148,Z1148⟩,Z2187,Z3434⟩,⟨⟨Z471,Z5172,Z471,Z471⟩,⟨Z1410,(R (R Z7296 u16 16) u80 80),Z1410,Z1410⟩,Z2435,Z3762⟩,⟨⟨(R Z587 u16 16),Z5358,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u29 Z1567 29),(R Z2676 u124 124),(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4840 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R Z5608 u102 102),Z989,Z989⟩,(R u109 (R u103 Z1911 103) 109),(R u127 Z3043 127)⟩,⟨⟨Z287,Z5060,Z287,Z287⟩,⟨(R u29 Z1255 29),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2236 u111 111),Z3498⟩,⟨⟨Z499,Z5218,Z499,Z499⟩,⟨Z1442,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1442,Z1442⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨Z671,(R (R Z5428 u60 60) u124 124),Z671,Z671⟩,(R (R Z1631 u16 16) u24 24),Z2764,Z4470⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4891 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1037 u88 88),(R Z5654 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R u103 Z2029 103) u111 111),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z332,(R (R Z5099 u60 60) u124 124),Z332,Z332⟩,⟨Z1347,(R (R Z6786 u16 16) u80 80),Z1347,Z1347⟩,Z2275,Z3618⟩,⟨⟨Z522,Z5254,Z522,Z522⟩,⟨(R u29 Z1474 29),(R (R Z7443 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2553 113),Z4062⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5469,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 (R u103 Z2827 103) 127),(R Z4605 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4742 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R Z5523 u102 102),Z923,Z923⟩,(R u103 Z1797 103),(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z186,Z4968,Z186,Z186⟩,⟨(R Z1121 u24 24),(R Z5718 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2156,Z3337⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5141,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1390,(R (R Z7107 u24 24) u88 88),Z1390,Z1390⟩,(R u45 Z2333 45),Z3715⟩,⟨⟨Z560,(R (R Z5295 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1531 93),Z7690,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),Z4198⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5573,Z969,Z969⟩,Z1834,(R u126 Z2979 126)⟩,⟨⟨Z255,(R Z5023 u102 102),Z255,Z255⟩,⟨(R Z1169 u24 24),(R Z5757 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2199,Z3455⟩,⟨⟨Z477,Z5178,Z477,Z477⟩,⟨Z1414,Z7382,Z1414,Z1414⟩,(R Z2458 u16 16),Z3811⟩,⟨⟨Z594,Z5377,Z594,Z594⟩,(R u127 (R u93 Z1583 93) 127),(R u49 Z2682 49),Z4331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4852,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z997,(R Z5619 u102 102),Z997,Z997⟩,(R u40 Z1936 40),(R u126 Z3198 126)⟩,⟨⟨(R Z296 u102 102),Z5068,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1292 93),Z5853,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2241 u111 111),Z3536⟩,⟨⟨Z503,Z5230,Z503,Z503⟩,⟨Z1450,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1450,Z1450⟩,(R u113 Z2517 113),Z3888⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5439,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R Z1654 u88 88),(R u126 Z2775 126),Z4529⟩⟩,⟨⟨⟨Z141,(R Z4912 u102 102),Z141,Z141⟩,⟨(R Z1041 u88 88),Z5668,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u40 Z2045 40),Z3264⟩,⟨⟨(R u103 Z336 103),Z5110,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,Z6842,Z1355,Z1355⟩,(R Z2289 u124 124),Z3633⟩,⟨⟨Z541,Z5262,Z541,Z541⟩,⟨(R u93 Z1485 93),(R (R Z7452 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2557 113),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5477 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1734,(R u127 Z2831 127),(R (R (R Z4611 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4751,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5533 u102 102),Z928,Z928⟩,(R u103 Z1808 103),(R u49 Z2895 49)⟩,⟨⟨Z190,(R Z4982 u102 102),Z190,Z190⟩,⟨Z1139,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1139,Z1139⟩,Z2176,Z3372⟩,⟨⟨(R u1 Z408 1),(R (R Z5145 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1401,Z1401⟩,(R u126 (R u109 Z2358 109) 126),Z3733⟩,⟨⟨Z564,Z5303,Z564,Z564⟩,(R u126 (R u93 Z1535 93) 126),(R Z2652 u60 60),Z4210⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,(R (R Z5581 u60 60) u124 124),Z979,Z979⟩,Z1859,(R Z2996 u124 124)⟩,⟨⟨Z264,Z5038,Z264,Z264⟩,⟨Z1193,(R (R Z5780 u60 60) u124 124),Z1193,Z1193⟩,Z2212,Z3462⟩,⟨⟨Z488,(R (R Z5187 u60 60) u124 124),Z488,Z488⟩,⟨Z1419,(R (R Z7404 u16 16) u80 80),Z1419,Z1419⟩,(R u49 Z2490 49),Z3829⟩,⟨⟨Z606,Z5403,Z606,Z606⟩,(R u93 Z1593 93),(R u113 Z2719 113),Z4378⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4859 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,Z5632,Z1004,Z1004⟩,(R u103 Z2015 103),(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z300,Z5083,Z300,Z300⟩,⟨Z1315,(R (R Z6716 u16 16) u80 80),Z1315,Z1315⟩,Z2247,Z3575⟩,⟨⟨Z507,(R Z5238 u102 102),Z507,Z507⟩,⟨(R Z1461 u124 124),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2528 49),Z4006⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5449,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R (R Z1658 u80 80) u88 88),(R (R Z2808 u39 39) u63 63),(R Z4555 u102 102)⟩⟩,⟨⟨⟨Z172,Z4931,Z172,Z172⟩,⟨(R u93 Z1076 93),(R Z5675 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u40 Z2049 40),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z343,(R Z5118 u102 102),Z343,Z343⟩,⟨Z1359,(R (R Z6936 u16 16) u80 80),Z1359,Z1359⟩,(R u45 Z2297 45),Z3644⟩,⟨⟨Z545,(R Z5268 u102 102),Z545,Z545⟩,⟨(R u93 Z1493 93),(R (R Z7473 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2578 49),Z4130⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1753,Z2841,(R (R Z4663 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,Z5538,Z932,Z932⟩,(R u40 Z1819 40),(R u113 Z2933 113)⟩,⟨⟨(R u1 Z195 1),Z4998,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R Z5735 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2183,Z3417⟩,⟨⟨(R Z455 u77 77),(R Z5159 u102 102),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1406,(R (R Z7227 u24 24) u88 88),Z1406,Z1406⟩,(R u126 (R u109 Z2365 109) 126),Z3756⟩,⟨⟨Z569,(R (R Z5324 u60 60) u124 124),Z569,Z569⟩,(R u29 Z1555 29),Z2667,Z4235⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,Z5602,Z984,Z984⟩,(R Z1866 u104 104),(R Z3025 u63 63)⟩,⟨⟨Z276,(R (R Z5044 u60 60) u124 124),Z276,Z276⟩,⟨(R Z1198 u88 88),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2223,Z3488⟩,⟨⟨Z495,Z5209,Z495,Z495⟩,⟨Z1427,(R (R Z7416 u16 16) u80 80),Z1427,Z1427⟩,(R u113 Z2506 113),Z3850⟩,⟨⟨(R Z613 u80 80),Z5418,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1619,Z2750,(R Z4434 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4871 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,(R (R Z5640 u60 60) u124 124),Z1024,Z1024⟩,(R (R (R u103 Z2024 103) u104 104) u111 111),(R u127 Z3242 127)⟩,⟨⟨Z328,Z5091,Z328,Z328⟩,⟨Z1335,(R (R Z6779 u16 16) u80 80),Z1335,Z1335⟩,Z2257,Z3614⟩,⟨⟨Z511,Z5247,Z511,Z511⟩,⟨(R Z1465 u124 124),(R (R Z7437 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2549 113),(R (R Z4038 u60 60) u124 124)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5458,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u49 (R u1 Z1679 1) 49),(R u103 Z2819 103),(R Z4594 u102 102)⟩⟩,⟨⟨⟨Z176,Z4941,Z176,Z176⟩,⟨Z1091,Z5693,Z1091,Z1091⟩,(R u45 Z2084 45),(R u126 Z3305 126)⟩,⟨⟨Z347,Z5123,Z347,Z347⟩,⟨Z1369,(R (R Z6959 u24 24) u88 88),Z1369,Z1369⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3675⟩,⟨⟨Z550,(R Z5278 u102 102),Z550,Z550⟩,⟨(R u29 Z1503 29),(R (R Z7506 u24 24) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2591 49),(R Z4154 u102 102)⟩,⟨⟨Z894,(R (R Z5500 u60 60) u124 124),Z894,Z894⟩,(R Z1761 u102 102),(R Z2862 u24 24),(R (R Z4699 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z5517,Z920,Z920⟩,(R Z1788 u39 39),(R Z2887 u104 104)⟩,⟨⟨Z183,Z4954,Z183,Z183⟩,⟨(R Z1117 u24 24),(R Z5708 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2122 109),Z3326⟩,⟨⟨Z380,Z5133,Z380,Z380⟩,⟨Z1382,(R (R Z7069 u16 16) u80 80),Z1382,Z1382⟩,Z2329,Z3708⟩,⟨⟨Z557,Z5292,Z557,Z557⟩,⟨(R u93 Z1528 93),(R (R Z7638 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2612 113),Z4175⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4775 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5567,Z960,Z960⟩,(R u40 Z1831 40),(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z5009 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z5744 u60 60) u124 124),Z1160,Z1160⟩,Z2188,Z3451⟩,⟨⟨Z472,Z5173,Z472,Z472⟩,⟨Z1411,(R (R Z7300 u16 16) u80 80),Z1411,Z1411⟩,(R u40 Z2440 40),Z3763⟩,⟨⟨(R Z588 u16 16),(R Z5364 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1580 93),(R Z2678 u124 124),Z4317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4845,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,Z5613,Z991,Z991⟩,(R u109 (R u103 Z1912 103) 109),(R u127 Z3044 127)⟩,⟨⟨Z290,Z5062,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2237 u111 111),Z3506⟩,⟨⟨Z500,(R (R Z5219 u60 60) u124 124),Z500,Z500⟩,⟨Z1444,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1444,Z1444⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5432,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R (R Z1632 u16 16) u24 24),(R u126 Z2769 126),Z4494⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4895 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1038 u88 88),Z5657,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u40 Z2041 40),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z333 103),Z5103,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1348,(R (R Z6787 u16 16) u80 80),Z1348,Z1348⟩,Z2277,Z3619⟩,⟨⟨Z531,(R (R Z5255 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1477 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2554 113),Z4066⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R Z5470 u60 60) u124 124),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z1712,(R u127 Z2828 127),(R Z4606 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4744,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z5527,Z924,Z924⟩,(R u103 Z1798 103),(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z187,Z4974,Z187,Z187⟩,⟨Z1127,(R Z5719 u102 102),Z1127,Z1127⟩,Z2157,Z3339⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5142,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R (R Z7111 u24 24) u88 88),Z1394,Z1394⟩,(R u45 Z2334 45),Z3716⟩,⟨⟨Z561,Z5298,Z561,Z561⟩,⟨(R u93 Z1532 93),Z7712,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2616 113),Z4202⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R (R Z5574 u60 60) u124 124),Z970,Z970⟩,(R u40 Z1835 40),(R u126 Z2989 126)⟩,⟨⟨Z261,(R Z5024 u102 102),Z261,Z261⟩,⟨(R Z1170 u24 24),(R (R (R Z5758 u60 60) u102 102) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2209,Z3456⟩,⟨⟨Z478,(R (R Z5180 u60 60) u124 124),Z478,Z478⟩,⟨Z1415,(R (R Z7398 u16 16) u80 80),Z1415,Z1415⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3813⟩,⟨⟨Z599,(R (R Z5379 u60 60) u124 124),Z599,Z599⟩,(R u93 Z1590 93),(R u113 Z2708 113),Z4343⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z998,(R Z5620 u102 102),Z998,Z998⟩,(R u40 Z1937 40),(R u126 Z3199 126)⟩,⟨⟨(R Z297 u102 102),Z5069,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2242,Z3540⟩,⟨⟨Z504,Z5231,Z504,Z504⟩,⟨Z1451,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z1451,Z1451⟩,(R u113 Z2519 113),Z3982⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5440 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R Z1655 u80 80),(R u126 Z2778 126),Z4538⟩⟩,⟨⟨⟨Z158,Z4915,Z158,Z158⟩,⟨Z1042,(R (R Z5669 u60 60) u124 124),Z1042,Z1042⟩,(R u40 Z2046 40),Z3284⟩,⟨⟨Z340,Z5111,Z340,Z340⟩,⟨Z1356,Z6863,Z1356,Z1356⟩,(R Z2291 u124 124),Z3635⟩,⟨⟨Z542,Z5263,Z542,Z542⟩,⟨(R u93 Z1486 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2558 113),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1735,(R u103 Z2832 103),(R (R (R Z4612 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4755,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z5535,Z929,Z929⟩,(R u103 Z1809 103),(R u113 Z2921 113)⟩,⟨⟨Z191,(R (R Z4988 u60 60) u124 124),Z191,Z191⟩,⟨Z1140,Z5732,Z1140,Z1140⟩,Z2177,Z3382⟩,⟨⟨(R u65 Z434 65),(R Z5148 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R Z7191 u16 16) u80 80),Z1402,Z1402⟩,(R u109 Z2359 109),Z3735⟩,⟨⟨Z565,(R (R Z5304 u60 60) u124 124),Z565,Z565⟩,(R u126 (R u93 Z1536 93) 126),Z2661,Z4215⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4810 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5593,Z980,Z980⟩,Z1860,Z2999⟩,⟨⟨Z267,(R (R Z5039 u60 60) u124 124),Z267,Z267⟩,⟨(R Z1195 u88 88),(R (R Z5783 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2214,Z3463⟩,⟨⟨Z489,(R Z5199 u102 102),Z489,Z489⟩,⟨Z1421,(R (R Z7405 u16 16) u80 80),Z1421,Z1421⟩,(R u49 Z2492 49),Z3830⟩,⟨⟨Z607,Z5408,Z607,Z607⟩,(R u127 (R u93 Z1594 93) 127),(R u113 Z2720 113),Z4402⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z5634,Z1005,Z1005⟩,(R u103 Z2016 103),(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z308,(R (R Z5085 u60 60) u124 124),Z308,Z308⟩,⟨Z1316,(R (R Z6719 u24 24) u88 88),Z1316,Z1316⟩,Z2249,Z3589⟩,⟨⟨Z508,Z5242,Z508,Z508⟩,⟨(R Z1462 u124 124),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2529 49),Z4030⟩,⟨⟨(R Z722 u77 77),(R (R Z5451 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z2815 127),(R (R Z4577 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,Z4932,Z173,Z173⟩,⟨(R u93 Z1077 93),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u40 Z2050 40),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u103 Z344 103),Z5120,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,(R (R Z6941 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2298 45),Z3647⟩,⟨⟨Z546,Z5270,Z546,Z546⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7478 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2579 49),Z4142⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1754,(R u40 Z2843 40),(R (R Z4681 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,(R (R Z5539 u60 60) u124 124),Z933,Z933⟩,(R u40 Z1824 40),(R u113 Z2934 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4999 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),Z5738,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2184,Z3418⟩,⟨⟨Z459,(R Z5160 u102 102),Z459,Z459⟩,⟨Z1407,Z7277,Z1407,Z1407⟩,(R u45 Z2383 45),Z3758⟩,⟨⟨Z575,Z5335,Z575,Z575⟩,(R u29 Z1556 29),Z2670,Z4239⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z5603,Z985,Z985⟩,(R Z1867 u104 104),(R u127 Z3037 127)⟩,⟨⟨Z281,(R (R Z5048 u60 60) u124 124),Z281,Z281⟩,⟨(R Z1199 u88 88),(R (R (R Z5804 u60 60) u102 102) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2225,Z3489⟩,⟨⟨Z496,Z5211,Z496,Z496⟩,⟨Z1430,(R (R Z7417 u16 16) u80 80),Z1430,Z1430⟩,(R u113 Z2507 113),Z3854⟩,⟨⟨(R Z614 u80 80),Z5419,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1627 u16 16) u24 24),Z2753,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4872 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,Z5643,Z1030,Z1030⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),(R u127 Z3244 127)⟩,⟨⟨Z329,(R Z5093 u102 102),Z329,Z329⟩,⟨Z1336,(R (R Z6780 u16 16) u80 80),Z1336,Z1336⟩,Z2260,Z3615⟩,⟨⟨Z512,(R Z5249 u102 102),Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2550 113),(R (R Z4039 u60 60) u124 124)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5459,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 (R u103 Z2821 103) 127),(R Z4595 u102 102)⟩⟩,⟨⟨⟨Z178,(R Z4943 u102 102),Z178,Z178⟩,⟨Z1095,Z5694,Z1095,Z1095⟩,(R u109 Z2110 109),(R u126 Z3306 126)⟩,⟨⟨Z353,(R (R Z5124 u60 60) u124 124),Z353,Z353⟩,⟨Z1374,(R (R Z6971 u24 24) u88 88),Z1374,Z1374⟩,(R u109 Z2314 109),Z3689⟩,⟨⟨Z551,(R Z5279 u102 102),Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z7567 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2602 113),(R Z4155 u102 102)⟩,⟨⟨Z901,(R (R Z5503 u60 60) u124 124),Z901,Z901⟩,Z1762,Z2867,(R (R Z4700 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z5518 u60 60) u124 124),Z921,Z921⟩,Z1789,(R Z2888 u88 88)⟩,⟨⟨Z184,Z4960,Z184,Z184⟩,⟨(R Z1118 u24 24),Z5711,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2136,Z3333⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5135 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1383,Z1383⟩,(R u45 Z2330 45),Z3710⟩,⟨⟨Z558,Z5293,Z558,Z558⟩,⟨(R u93 Z1529 93),(R (R Z7639 u24 24) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2613 113),(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z5568,Z967,Z967⟩,Z1832,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z244 u77 77),Z5017,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1161,(R (R Z5747 u60 60) u124 124),Z1161,Z1161⟩,Z2189,Z3452⟩,⟨⟨Z475,Z5174,Z475,Z475⟩,⟨Z1412,(R (R Z7303 u16 16) u80 80),Z1412,Z1412⟩,(R u40 Z2449 40),Z3764⟩,⟨⟨(R Z590 u16 16),Z5368,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u93 Z1581 93),(R Z2679 u124 124),Z4318⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4846 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R (R Z5614 u60 60) u124 124),Z992,Z992⟩,(R u40 Z1925 40),(R Z3049 u124 124)⟩,⟨⟨Z294,(R Z5064 u102 102),Z294,Z294⟩,⟨(R u93 Z1286 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2238 u111 111),Z3528⟩,⟨⟨Z501,Z5224,Z501,Z501⟩,⟨Z1445,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1445,Z1445⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5434 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z1639,(R u126 Z2771 126),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4898 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5658,Z1039,Z1039⟩,(R u40 Z2042 40),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z334,Z5104,Z334,Z334⟩,⟨Z1349,(R (R Z6818 u24 24) u88 88),Z1349,Z1349⟩,Z2283,Z3620⟩,⟨⟨Z536,(R Z5259 u102 102),Z536,Z536⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7446 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2555 113),Z4078⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z5474 u102 102),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z1723,(R u103 Z2829 103),(R (R (R Z4609 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4747,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5528,Z926,Z926⟩,Z1799,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z188,Z4975,Z188,Z188⟩,⟨Z1128,(R Z5720 u102 102),Z1128,Z1128⟩,Z2158,Z3351⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5143,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R (R Z7116 u24 24) u88 88),Z1395,Z1395⟩,(R u45 Z2336 45),Z3718⟩,⟨⟨Z562,Z5299,Z562,Z562⟩,⟨(R u126 (R u93 Z1533 93) 126),Z7748,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2617 113),Z4206⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4802,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z5577,Z971,Z971⟩,(R u40 Z1836 40),(R u126 Z2990 126)⟩,⟨⟨Z262,(R (R (R Z5026 u60 60) u102 102) u124 124),Z262,Z262⟩,⟨(R Z1172 u24 24),(R (R Z5771 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2210,Z3458⟩,⟨⟨Z483,Z5183,Z483,Z483⟩,⟨Z1416,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1416,Z1416⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3818⟩,⟨⟨Z601,(R Z5385 u102 102),Z601,Z601⟩,(R u93 Z1591 93),(R u113 Z2713 113),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4855,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z5621 u102 102),Z999,Z999⟩,Z1943,(R u126 Z3201 126)⟩,⟨⟨(R Z298 u102 102),(R (R Z5070 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1304,(R (R Z5857 u60 60) u124 124),Z1304,Z1304⟩,Z2243,Z3564⟩,⟨⟨Z505,(R (R Z5232 u60 60) u124 124),Z505,Z505⟩,⟨Z1453,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z1453,Z1453⟩,(R u113 Z2521 113),Z3994⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5443,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R (R Z1656 u80 80) u88 88),(R Z2783 u102 102),(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4918 u60 60) u124 124),Z164,Z164⟩,⟨(R u29 Z1044 29),(R Z5673 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u40 Z2047 40),(R (R (R Z3285 u60 60) u62 62) u63 63)⟩,⟨⟨(R u103 Z341 103),(R (R Z5112 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,(R (R Z6886 u16 16) u80 80),Z1357,Z1357⟩,(R Z2293 u124 124),Z3639⟩,⟨⟨Z543,Z5264,Z543,Z543⟩,⟨(R u93 Z1489 93),(R (R Z7460 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2574,Z4122⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1736,(R u127 (R u103 Z2833 103) 127),Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,Z5536,Z930,Z930⟩,Z1815,(R u113 Z2927 113)⟩,⟨⟨Z192,Z4991,Z192,Z192⟩,⟨(R Z1142 u88 88),Z5733,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2178,Z3385⟩,⟨⟨(R u65 Z440 65),(R (R Z5154 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z7193 u16 16) u80 80),Z1403,Z1403⟩,(R u126 (R u109 Z2361 109) 126),Z3737⟩,⟨⟨Z567,(R (R Z5307 u60 60) u124 124),Z567,Z567⟩,Z1553,Z2664,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4815,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5595 u60 60) u124 124),Z982,Z982⟩,Z1864,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z270,Z5042,Z270,Z270⟩,⟨(R Z1196 u88 88),(R Z5796 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2217,Z3464⟩,⟨⟨Z491,Z5203,Z491,Z491⟩,⟨Z1424,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1424,Z1424⟩,(R u49 Z2496 49),Z3847⟩,⟨⟨Z611,(R (R Z5409 u60 60) u124 124),Z611,Z611⟩,(R u127 (R u93 Z1595 93) 127),(R Z2731 u125 125),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4865 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R (R Z5635 u60 60) u124 124),Z1009,Z1009⟩,(R u103 Z2019 103),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z314,Z5089,Z314,Z314⟩,⟨Z1328,(R (R Z6733 u16 16) u80 80),Z1328,Z1328⟩,Z2253,Z3591⟩,⟨⟨Z509,Z5243,Z509,Z509⟩,⟨(R Z1463 u124 124),(R (R Z7434 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2531 49),Z4034⟩,⟨⟨Z724,(R Z5455 u102 102),Z724,Z724⟩,(R u49 (R u1 Z1675 1) 49),(R u103 Z2816 103),(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,(R (R Z4934 u60 60) u124 124),Z174,Z174⟩,⟨(R u93 Z1082 93),Z5688,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u40 (R Z2053 u39 39) 40),(R u127 Z3299 127)⟩,⟨⟨(R u103 Z345 103),Z5121,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1362,(R (R Z6945 u16 16) u80 80),Z1362,Z1362⟩,(R u45 Z2299 45),Z3651⟩,⟨⟨Z547,Z5273,Z547,Z547⟩,⟨(R u29 Z1501 29),(R (R Z7489 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2587 49),Z4143⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1759 u102 102),Z2845,(R (R Z4683 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4765 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z5554 u102 102),Z934,Z934⟩,(R u40 Z1825 40),(R Z2942 u125 125)⟩,⟨⟨(R u65 Z226 65),Z5005,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,Z5739,Z1146,Z1146⟩,Z2185,Z3422⟩,⟨⟨Z465,(R Z5161 u102 102),Z465,Z465⟩,⟨Z1408,(R (R Z7294 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2386 45),Z3759⟩,⟨⟨Z581,Z5347,Z581,Z581⟩,(R u29 Z1564 29),Z2673,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4835 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5604,Z986,Z986⟩,Z1868,(R u127 Z3038 127)⟩,⟨⟨Z284,(R (R Z5051 u60 60) u124 124),Z284,Z284⟩,⟨Z1200,(R Z5807 u102 102),Z1200,Z1200⟩,Z2229,Z3493⟩,⟨⟨Z497,(R Z5213 u102 102),Z497,Z497⟩,⟨Z1440,(R (R Z7418 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2508 113),Z3855⟩,⟨⟨(R Z616 u80 80),Z5424,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1629 u16 16),(R Z2755 u62 62),(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R (R Z5644 u60 60) u124 124),Z1035,Z1035⟩,(R (R (R u103 Z2027 103) u104 104) u111 111),(R u127 Z3246 127)⟩,⟨⟨(R u103 Z330 103),Z5097,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1342,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1342,Z1342⟩,Z2270,Z3616⟩,⟨⟨Z518,Z5252,Z518,Z518⟩,⟨(R u29 Z1469 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2551 113),Z4050⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5460,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z2822 127),(R Z4602 u102 102)⟩⟩,⟨⟨⟨Z180,Z4947,Z180,Z180⟩,⟨Z1101,(R (R Z5695 u60 60) u124 124),Z1101,Z1101⟩,(R u109 Z2115 109),Z3317⟩,⟨⟨(R u40 Z357 40),Z5127,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1375,(R (R Z6976 u24 24) u88 88),Z1375,Z1375⟩,(R u109 Z2315 109),Z3690⟩,⟨⟨Z554,(R Z5280 u102 102),Z554,Z554⟩,⟨(R u29 Z1506 29),(R (R Z7572 u24 24) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2603 113),Z4170⟩,⟨⟨Z905,Z5510,Z905,Z905⟩,(R Z1763 u102 102),Z2868,(R (R Z4710 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20546 ok20546)
