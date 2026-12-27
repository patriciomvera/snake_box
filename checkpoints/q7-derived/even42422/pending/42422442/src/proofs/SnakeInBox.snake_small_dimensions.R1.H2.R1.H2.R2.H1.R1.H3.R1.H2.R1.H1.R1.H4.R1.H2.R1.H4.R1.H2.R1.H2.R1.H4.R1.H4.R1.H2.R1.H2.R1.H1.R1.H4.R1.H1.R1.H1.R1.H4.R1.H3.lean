import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s39086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523620417) (lf 8559955857719852957704) (lf 57349)) (node (lf 1261056275853262856) (lf 774708756574732316) (lf 792724799788285990) (lf 1261056275853262856)) (node (lf 499755) (lf 105563317338136) (lf 499755) (lf 499755)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931))) (node (node (lf 7305658333200028598407) (lf 3326245) (lf 8707908112678497615880) (lf 7305658333200028598407)) (node (lf 1368103) (lf 1597480) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 94568603549726) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 137998642118676) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 25840603766799) (lf 3244369) (lf 8560181040999756775438) (lf 25840603766799)) (node (lf 130303739076749) (lf 1135012667535679552) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 105564659515436) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1130500274499485732) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3383707) (lf 135250937036836) (lf 46732801155093)) (node (lf 105564995960976) (lf 963849490866176016) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309215443) (lf 7896161332227578953792) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101521842143284) (lf 936857584546742342) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1204363) (lf 3514795) (lf 108860778528776) (lf 1204363)) (node (lf 51129237020685) (lf 1008892084880957468) (lf 7674737344151785357360) (lf 51129237020685)) (node (lf 2056383) (lf 123155503644696) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869319544422404) (lf 3506479) (lf 8560036924712169029644) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 900815593925050414) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910847266882) (lf 7896107270340352737310) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876163) (lf 882790749182656534) (lf 1876163) (lf 1876163))) (node (node (lf 783713206245908618) (lf 3342681) (lf 107762072190996) (lf 783713206245908618)) (node (lf 91276186993368266130636814) (lf 14227767363) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906463941) (lf 7822284274044454305838) (lf 15906463941) (lf 15906463941)) (node (lf 128108541542600) (lf 936839992360697894) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 810737552788455440) (lf 130853695766576) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 117657408552976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 138551887888456) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390102) (lf 1044949473161969744) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 8560036922513145774088) (lf 4630814725)) (node (lf 10551960982613777399822) (lf 864777994370547742) (lf 1044942872669519940) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 7822203199355556839452) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013))) (node (node (lf 1006739467) (lf 3359035) (lf 8559964868217642598414) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 1008905279020490804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 954858784151683112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 11140382747) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750796) (lf 3309923) (lf 10067050518) (lf 10035389090457605750796)) (node (lf 131403384971431) (lf 1144031966183538774) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436432455) (lf 7822284277342989189172) (lf 5436432455) (lf 5436432455)) (node (lf 16980484325) (lf 891809493645049904) (lf 16980484325) (lf 16980484325))) (node (node (lf 47832447000599) (lf 734173610880778264) (lf 127557308317776) (lf 47832447000599)) (node (lf 34638307581975) (lf 6420178589958019465240) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 1071984265065775208) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 8560172030501967134728) (lf 4764803079)) (node (lf 1466531) (lf 1144001175226966046) (lf 1071986461069115480) (lf 1466531)) (node (lf 4362592287) (lf 7896161312436369653788) (lf 4362592287) (lf 4362592287)) (node (lf 1040479) (lf 1130538755930636302) (lf 1040479) (lf 1040479))) (node (node (lf 86321394720901) (lf 3227973) (lf 6493992582353198022670) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 1008913531129298998) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 1135023662652096552) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1007704) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248256140) (lf 3195253) (lf 9076590800270807924758) (lf 936845489248256140)) (node (lf 35737416622121) (lf 6420151563962208682000) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436416017) (lf 9298023804341949300790) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 891820488761327684) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 954846689523949592) (lf 747687704002871332) (lf 118208171532423)) (node (lf 135801968418967) (lf 6715389545532692463640) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 7674476113383164837896) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 6124994647185017716744) (lf 548871)) (node (lf 10268893321) (lf 819744752848519196) (lf 891803991590617126) (lf 10268893321)) (node (lf 1007679) (lf 7896107267041817853976) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 10403020812) (lf 680011) (lf 680011))) (node (node (lf 40133315338247) (lf 3260711) (lf 5460875833932270125068) (lf 40133315338247)) (node (lf 88859811084653856798556166) (lf 810742501865848876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575601) (lf 95668115193886) (lf 12953575601) (lf 12953575601)) (node (lf 942181) (lf 1071941933398343700) (lf 942181) (lf 942181))) (node (node (lf 3154370575) (lf 3473749) (lf 9076734911060837531662) (lf 3154370575)) (node (lf 8707709976289488486540) (lf 963880277192015939) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 7896161321232462676012) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 90170356072484) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371454885892) (lf 3211649) (lf 114360350015526) (lf 83418980840616371454885892)) (node (lf 12282405043) (lf 7822203192758487072784) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610195) (lf 8265105220901695832128) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549861) (lf 1044943975603830854) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 3211529) (lf 129751499767816) (lf 1597587)) (node (lf 103914386137229) (lf 10469531676) (lf 8781541988576371720240) (lf 103914386137229)) (node (lf 1400987) (lf 6420178592157042720796) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1098963530625744908) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3244337) (lf 936825694213242892) (lf 110510650499207)) (node (lf 26940786647049) (lf 11677491246) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295834821) (lf 117658348077086) (lf 14295834821) (lf 14295834821)) (node (lf 1892547) (lf 936833944711200790) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3473755) (lf 134150351650836) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 1135023667417153620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906513093) (lf 9371846805035894243374) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 1044926383417786406) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 963859940119330832) (lf 13154058308) (lf 117110136283269)) (node (lf 16443154611) (lf 9372080975723843518480) (lf 16443154611) (lf 16443154611)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 1130534362313244752) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 7231916385199915925512) (lf 13221568645)) (node (lf 855771350710796430) (lf 963857187447529502) (lf 9003074065242245660740) (lf 855771350710796430)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 936833944174329870) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476787339) (lf 3506491) (lf 91268994875406) (lf 11476787339)) (node (lf 59926672416811) (lf 13087703092) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575395639430) (lf 954862082686615592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 11812167728) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 3260777) (lf 6125057705276382412822) (lf 97316511015053)) (node (lf 131403384938639) (lf 1135030259721961539) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 7822320306140008218676) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930598572) (lf 96767425839152) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546404981246148614) (lf 107212584583192) (lf 15838576728) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 7822131139562495524888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215052822) (lf 1130484879457419272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16510779624) (lf 1130538761970434152) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 7674737322161552801800) (lf 4764917767)) (node (lf 55528894341157) (lf 107214061027368) (lf 9003074085033454960744) (lf 55528894341157)) (node (lf 8523341879) (lf 117658213859356) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 16845537300) (lf 17114603743) (lf 17114603743))) (node (node (lf 10537279629) (lf 3162439) (lf 9002749776382260445198) (lf 10537279629)) (node (lf 97318390292621) (lf 1135007172595253302) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166948361) (lf 15033172008) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 15838961772) (lf 7047274567) (lf 7047274567))) (node (node (lf 82814444134824463330082835) (lf 3211639) (lf 1062931982679998486) (lf 82814444134824463330082835)) (node (lf 26941055115281) (lf 7895891089861657165840) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 116560447045686) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 107762542116932) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 963877532842246168) (lf 8560081973902582349860) (lf 7896026205551489900690)) (node (lf 12953510069) (lf 7084333434206809341976) (lf 12953510069) (lf 12953510069)) (node (lf 53332287348809) (lf 1130517864806744072) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548160517701820) (lf 6051171642093026263048) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 675614716802023432) (lf 1138821)) (node (lf 237595) (lf 954852741669879836) (lf 1071947978161979430) (lf 237595)) (node (lf 1564861) (lf 7896161310237346398232) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 792718755963994124) (lf 1827037) (lf 1827037))) (node (node (lf 40134925950981) (lf 3375405) (lf 81373255860236) (lf 40134925950981)) (node (lf 127005875364007) (lf 11544059948) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 7379517371482252951582) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1107970730417373204) (lf 843811) (lf 843811))) (node (node (lf 87420906365063) (lf 3408215) (lf 8707908115977032499214) (lf 87420906365063)) (node (lf 26941189349415) (lf 1144024267454660680) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249747592) (lf 9298167914032467279916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621353597059760200) (lf 1098968479434702884) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108257235091) (lf 734172510832263184) (lf 130853024677926) (lf 117108257235091)) (node (lf 16308953267) (lf 98965710602256) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 9298167925027583557696) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547829) (lf 1071965573368102982) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 738665111585325064) (lf 1409359877)) (node (lf 990895282651873428) (lf 1144000075715338268) (lf 8560226095687728234544) (lf 990895282651873428)) (node (lf 1548349) (lf 86871887822876) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 698140415144149006) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3424565) (lf 8707908114877520871436) (lf 110511187435657)) (node (lf 10920688686960707141640) (lf 1144009971319988270) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15369674949) (lf 138549069316126) (lf 15369674949) (lf 15369674949)) (node (lf 1925283) (lf 1130531059885998102) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3375457) (lf 792714904183635988) (lf 44531361898505)) (node (lf 131403519221931) (lf 14362632278) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906414733) (lf 9371900848231422787630) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 1071947981182058534) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230218758660702340) (lf 9664225296) (lf 135253084520516) (lf 7822230218758660702340)) (node (lf 12148056213) (lf 6641530511643681980440) (lf 12148056213) (lf 12148056213)) (node (lf 1098995421161226388) (lf 138552827412566) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783927) (lf 138004547862616) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 8560081958509419560968) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 1008893184392585246) (lf 1062958370959065158) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 100066027552796) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1044920335231418382) (lf 1826911) (lf 1826911))) (node (node (lf 24740957921293) (lf 3408193) (lf 114358739402766) (lf 24740957921293)) (node (lf 26941055082509) (lf 864791194952532022) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 12885426216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 13154345028) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559503) (lf 3178861) (lf 8560027923010472411158) (lf 114910844559503)) (node (lf 8781442908838841073806) (lf 17046986878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407054918) (lf 116560312827956) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140203773485231) (lf 1062946279485440048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 878300893584719896) (lf 130857453863016) (lf 87421443301511)) (node (lf 12282388647) (lf 819738698689347608) (lf 12282388647) (lf 12282388647)) (node (lf 135804653068487) (lf 16845438984) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007731) (lf 1130537662861443182) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 936823495189987336) (lf 11208302727)) (node (lf 99517413499013) (lf 107214597963816) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 138548935098396) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 792718756500865044) (lf 17114587295) (lf 17114587295))) (node (node (lf 11610988677) (lf 3342663) (lf 8560081961807954444302) (lf 11610988677)) (node (lf 103915728511141) (lf 954868679756505152) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 1144052852273938472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 16846323828) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3342711) (lf 91270471270436) (lf 12013723795)) (node (lf 11215908654132547092496) (lf 7822122127965194256400) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1062957274601717828) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 9076689887159191650340) (lf 1253401)) (node (lf 1581239) (lf 7379508360984463310872) (lf 1581239) (lf 1581239)) (node (lf 53332287332377) (lf 1130531058946473992) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457101795695841518534718) (lf 7305550239107557474312) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 90169080578056) (lf 1138823)) (node (lf 1302683) (lf 963859940924637212) (lf 882802289893998640) (lf 1302683)) (node (lf 2056381) (lf 9371900836136794882072) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3506477) (lf 9395961868) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 1135001672419401772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 7896071241543333707806) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 747682760361295894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3539287) (lf 6493929535256949604372) (lf 96217938911367)) (node (lf 61026184060943) (lf 963886881576763476) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 98967723868206) (lf 1925323) (lf 1925323)) (node (lf 1621353597059530792) (lf 882796796832153638) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 86321931657349) (lf 89619861667856) (lf 114361021104176) (lf 86321931657349)) (node (lf 64324987297813) (lf 9371810759746200797200) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 116561655005256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1107994370387132486) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 9076536749378697986056) (lf 2483134469)) (node (lf 34636696838159) (lf 819744752982736926) (lf 891820484265033796) (lf 34636696838159)) (node (lf 8389140541) (lf 10469310492) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803497552822404) (lf 3424567) (lf 6493929531958414721038) (lf 900803497552822404)) (node (lf 11611234443) (lf 900818886352986164) (lf 11611234443) (lf 11611234443)) (node (lf 5839069255) (lf 900814488306286632) (lf 5839069255) (lf 5839069255)) (node (lf 7315726437) (lf 1098963531296833558) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398541) (lf 3514795) (lf 90170020102166) (lf 44533509398541)) (node (lf 105015240155279) (lf 1135024762163740739) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963874826322060) (lf 138550143057966) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1639370194860933164) (lf 1107976778201088038) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 17044108140563) (lf 1144003925214478352) (lf 129755660517446) (lf 17044108140563)) (node (lf 134702322458773) (lf 8264843990133075312664) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 139654889193596) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421719) (lf 138005084799064) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1105927) (lf 3408153) (lf 9076590792574226530312) (lf 1105927)) (node (lf 417827) (lf 13087522846) (lf 1044949469739286608) (lf 417827)) (node (lf 9298023808193998979228) (lf 9298023790048298139676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743115) (lf 3522881) (lf 130851414065166) (lf 95117487743115)) (node (lf 59926403915789) (lf 954870335600754742) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1135017065582231592) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 13959913552) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559497) (lf 3309933) (lf 8560036930209727168534) (lf 114910844559497)) (node (lf 1450033) (lf 1144052852273938499) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407022094) (lf 9298167918430513791028) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 131407344877742) (lf 1098975076504469552) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 864774695835664408) (lf 134156391448686) (lf 118209782161559)) (node (lf 12282290327) (lf 1008889885857480728) (lf 12282290327) (lf 12282290327)) (node (lf 999917328870719638) (lf 1130494775062216712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 76974940848136) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 1044909887320686600) (lf 13355835527)) (node (lf 1026919682631049378) (lf 117660831105064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 963857187447570462) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 891797948303196180) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25839664226315) (lf 3408207) (lf 882783598196326414) (lf 25839664226315)) (node (lf 130304812916909) (lf 12885426211) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 9297969755648862617644) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 16846340214) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 3391869) (lf 11006574628) (lf 15944596496403)) (node (lf 106114751766673) (lf 86871082516496) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 9372080996614564446262) (lf 5839151123) (lf 5839151123)) (node (lf 13724936101522781798484) (lf 1098986071620747332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48929945329673) (lf 711654507528044572) (lf 8707908128071660404772) (lf 48929945329673)) (node (lf 1482905) (lf 7822239225953552613400) (lf 1482905) (lf 1482905)) (node (lf 12691760790363645214744) (lf 1098963530357309448) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555359906676926) (lf 81372987424776) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 155653) (lf 8389402689) (lf 8707529810309797806088) (lf 155653)) (node (lf 1261056275853246472) (lf 783715955829489692) (lf 8560081975002093977638) (lf 1261056275853246472)) (node (lf 1007677) (lf 9298023787849274884120) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 698139315498287116) (lf 1007709) (lf 1007709))) (node (node (lf 1122313) (lf 3162407) (lf 9003056017858387312648) (lf 1122313)) (node (lf 30239724216359) (lf 138549404860456) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 7084333437505344225310) (lf 17114325151) (lf 17114325151)) (node (lf 15101313232) (lf 1044920335634071572) (lf 15101313232) (lf 15101313232))) (node (node (lf 2080514063) (lf 3375445) (lf 9076689875064563744782) (lf 2080514063)) (node (lf 6936768500368374268044) (lf 1144019866924638272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 9298023798844391161900) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3408255) (lf 96768163708966) (lf 46732801187861)) (node (lf 105564995944592) (lf 9664004112) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 116561118134336) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 1130517868967493702) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1335435) (lf 3547567) (lf 114358336749576) (lf 1335435)) (node (lf 10478020865789331144716) (lf 1008913529384468508) (lf 891809489148756016) (lf 10478020865789331144716)) (node (lf 1466539) (lf 138548666662936) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209030) (lf 3522863) (lf 792710506137124876) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 1008901984982138926) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 109961766567966) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131))) (node (node (lf 783713206245908614) (lf 3359067) (lf 114359142055956) (lf 783713206245908614)) (node (lf 91277957943850287122169894) (lf 14228676692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624713357) (lf 105564793733166) (lf 13624713357) (lf 13624713357)) (node (lf 1925227) (lf 1130517866820010022) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 819744752043212816) (lf 135251742343216) (lf 99516339626117)) (node (lf 11363716799950764670996) (lf 123154966773776) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 117112149942421) (lf 139651399532616) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 1130531063778312272) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 8707610875103090622472) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 900806791725080606) (lf 1062957271447437380) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 95667980976156) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1130511268139532302) (lf 15101304989) (lf 15101304989))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 8781325797102559870990) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 1008913530995081268) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 963865983540641832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 11141341222) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 3178857) (lf 130851950936086) (lf 10035389090457605750792)) (node (lf 131403384971407) (lf 15033720928) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436432399) (lf 7896071253637961613364) (lf 5436432399) (lf 5436432399)) (node (lf 139104127590573) (lf 1130512369932877872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650327059) (lf 711652308504789016) (lf 134154378182736) (lf 30238650327059)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 698136016694919176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1130534363923857512) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 8707745983091911983112) (lf 1543626759)) (node (lf 1351717) (lf 94568939094056) (lf 1099008059235991640) (lf 1351717)) (node (lf 8523358271) (lf 8265096193911231774748) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 698140415546802196) (lf 778271) (lf 778271))) (node (node (lf 95117487743109) (lf 3260741) (lf 7305649321597894688782) (lf 95117487743109)) (node (lf 90673421238057828838834188) (lf 12215148598) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 1144030862041055272) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 2056280) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 3228021) (lf 8707745990788493377558) (lf 936845489248239752)) (node (lf 26941189333009) (lf 6641512492847125954576) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510223377) (lf 7896107283534492270646) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 1130512371275055172) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782210711) (lf 954870333587488792) (lf 8707610890496253411364) (lf 118209782210711)) (node (lf 105015642742935) (lf 7822194189957278826520) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 891797947497889800) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703836) (lf 630578720528236552) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 6493929528659879837704) (lf 155659)) (node (lf 10268876937) (lf 878301993364799516) (lf 8560226090190170095654) (lf 10268876937)) (node (lf 417835) (lf 8265042148516679974936) (lf 417835) (lf 417835)) (node (lf 1007699) (lf 738675560435449868) (lf 1007699) (lf 1007699))) (node (node (lf 40133852209159) (lf 3309863) (lf 78074720927756) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 819749701120606252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559217) (lf 98966650126366) (lf 12953559217) (lf 12953559217)) (node (lf 827459) (lf 1130534358286712852) (lf 827459) (lf 827459))) (node (node (lf 81604190059559036492267526) (lf 3490133) (lf 1044913185855569934) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 13422362691) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 116559775957036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237060) (lf 3244417) (lf 11140792358) (lf 83418980840616371656237060)) (node (lf 12148170899) (lf 7895990169053459496976) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 117660629778496) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549845) (lf 1130531063107223622) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 130851011411976) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 13087506460) (lf 9002902917461288992816) (lf 121506572181645)) (node (lf 2056363) (lf 6715326497336932417564) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3309873) (lf 8560226075896518934540) (lf 110511187370119)) (node (lf 57727649128485) (lf 1135002774548742190) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369576645) (lf 123155906297886) (lf 15369576645) (lf 15369576645)) (node (lf 1892515) (lf 85222218203158) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854093) (lf 3490139) (lf 135249863294996) (lf 26939175854093)) (node (lf 91277957943849737030778894) (lf 1144030864524427348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027366541) (lf 7896161322331974303790) (lf 14027366541) (lf 14027366541)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091))) (node (node (lf 6641530511650192507012) (lf 963849490866397200) (lf 127556503011396) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 5829873772398985314328) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 138552693194836) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 1130537660848177232) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 7305703361494888349704) (lf 10000375941)) (node (lf 999886538786652302) (lf 963859941058854942) (lf 936857580050448454) (lf 999886538786652302)) (node (lf 16980123837) (lf 98966515908636) (lf 16980123837) (lf 16980123837)) (node (lf 2072797) (lf 1130517865209397262) (lf 2072797) (lf 2072797))) (node (node (lf 13624270987) (lf 3522875) (lf 96766553096206) (lf 13624270987)) (node (lf 24741897609229) (lf 1135006073083625524) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 12080021544) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 16845766704) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3309929) (lf 6493992586751244533782) (lf 114908697059469)) (node (lf 131404458745999) (lf 16912769148) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747471) (lf 109963242962996) (lf 7449747471) (lf 7449747471)) (node (lf 1957999) (lf 138000521166896) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 774708756306296856) (lf 15972810840) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 86871619387416) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038389123694614) (lf 698140414741495816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056315) (lf 1130534364192292972) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 891787498916200456) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 98966985670696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 9298122869240100470812) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 738675560972320788) (lf 15101321375) (lf 15101321375))) (node (node (lf 11611021453) (lf 3211591) (lf 6494001589552452780046) (lf 11611021453)) (node (lf 130304007577771) (lf 1135007169977540662) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 1135030259721961512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 15973179502) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3252619) (lf 1098960780235833366) (lf 10134659219)) (node (lf 35737416605713) (lf 83572547584016) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 8265105215404137693238) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 138001863344196) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 9002803831672416895012) (lf 7896026202252887867526)) (node (lf 12282405017) (lf 7822203197156533583896) (lf 12282405017) (lf 12282405017)) (node (lf 53332287348761) (lf 85221278679048) (lf 53332287348761) (lf 53332287348761)) (node (lf 9335178535360133824700) (lf 6124958618387998687240) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 8559964864919107715080) (lf 1204357)) (node (lf 253979) (lf 954848888547205148) (lf 8707908129171172032550) (lf 253979)) (node (lf 1548467) (lf 8265096191712208519192) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130500272888872972) (lf 1810643) (lf 1810643))) (node (node (lf 22541666230281) (lf 3391789) (lf 90169349013516) (lf 22541666230281)) (node (lf 819750800901554310) (lf 11543273516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614467) (lf 7822239229252087496734) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1130538756333289492) (lf 942187) (lf 942187))) (node (node (lf 96216999387271) (lf 3424599) (lf 9076842997451894620174) (lf 96216999387271)) (node (lf 26941189349391) (lf 1144024264971190339) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044949476249731208) (lf 138550008840236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760168) (lf 1107975678689460260) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 99516339626131) (lf 702640711203520528) (lf 135251071254566) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 100065222246416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 138551351017536) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 1130534361642156102) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483101701) (lf 3457291) (lf 8560027915313891016712) (lf 2483101701)) (node (lf 990895282651873420) (lf 107212987236382) (lf 1044931877553242160) (lf 990895282651873420)) (node (lf 4362575925) (lf 783712100156768284) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 10403037198) (lf 8389402717) (lf 8389402717))) (node (node (lf 684626317392527492) (lf 3506485) (lf 81373390077966) (lf 684626317392527492)) (node (lf 1400875) (lf 819754099167117364) (lf 1400875) (lf 1400875)) (node (lf 14295801989) (lf 139648580960286) (lf 14295801989) (lf 14295801989)) (node (lf 1990851) (lf 1130533258909286422) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398543) (lf 3408225) (lf 936830092259754004) (lf 44533509398543)) (node (lf 105015240155303) (lf 14362001475) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906611341) (lf 117659421818926) (lf 15906611341) (lf 15906611341)) (node (lf 9224444023324234301610) (lf 1130534359494672422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957683957892) (lf 13087408144) (lf 114362497499206) (lf 7822230220957683957892)) (node (lf 16443154597) (lf 6715317487938654404632) (lf 16443154597) (lf 16443154597)) (node (lf 9003002017000365523092) (lf 139652339056726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 130852286480472) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 8707655911099364409352) (lf 13221666949)) (node (lf 303139) (lf 1008913529518686238) (lf 1071965570348023878) (lf 303139)) (node (lf 12684992669) (lf 7822284264148849655836) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1130531059349127182) (lf 6510338135) (lf 6510338135))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 9530179598) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 900819985864613942) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 954873077803057192) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 16845930564) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316510998665) (lf 3195245) (lf 8707601875600417259542) (lf 97316510998665)) (node (lf 8781505959783715651726) (lf 17046683715) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322848423588385046542) (lf 8265105214304626065460) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140203773452463) (lf 1130533260654116912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985504407) (lf 819744752580083736) (lf 135255500439656) (lf 100615985504407)) (node (lf 12282388631) (lf 900803493189976088) (lf 12282388631) (lf 12282388631)) (node (lf 122609976533143) (lf 738675560167014408) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007723) (lf 1108016360619688046) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 8560226073697495678984) (lf 13355786375)) (node (lf 125906229502117) (lf 109962102112296) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 139648446742556) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297))) (node (node (lf 11611119757) (lf 3408201) (lf 9076590795872761413646) (lf 11611119757)) (node (lf 97318390243469) (lf 963875884313002048) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745161) (lf 95669054717996) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 16509747227) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3449251) (lf 96768029491236) (lf 14161207443)) (node (lf 106114751783085) (lf 85771570872336) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 9298167919530025418806) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1130533261996294212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 1134990677303123992) (lf 1044925280483475492) (lf 13745439023113)) (node (lf 1499289) (lf 98966247473176) (lf 1499289) (lf 1499289)) (node (lf 48933972287513) (lf 1130533257969762312) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443678942) (lf 7674485120582419595272) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 91268592222216) (lf 1204359)) (node (lf 1269907) (lf 963856087936163868) (lf 8560172052492199690288) (lf 1269907)) (node (lf 1564851) (lf 117657945423896) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 936833944040112140) (lf 1827027) (lf 1827027))) (node (node (lf 79790579942186610048679940) (lf 3359023) (lf 129751768203276) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 1144008874291871788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 3178841) (lf 7674521155976508391444) (lf 6420178585566483398790)) (node (lf 25841409253391) (lf 1008922875703066708) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 7084369475098456277038) (lf 1663115) (lf 1663115)) (node (lf 1621353596925313064) (lf 1130511269750145062) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 99516339658901) (lf 107212047712272) (lf 11811881008) (lf 99516339658901)) (node (lf 11363464594523139899412) (lf 7896107262643771342864) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974708232082422267924) (lf 9298113886230101524552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826975260727) (lf 1130538759688732742) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 6494001586253917896712) (lf 4630618117)) (node (lf 10551816850382935736334) (lf 819741998096760862) (lf 8781541999571487998020) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 1134992876326158364) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1130494775464869902) (lf 8389369885) (lf 8389369885))) (node (node (lf 900803498022609030) (lf 3473719) (lf 7305586271203111387150) (lf 900803498022609030)) (node (lf 15772000427) (lf 954862087988478004) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 11543085096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130537656955863062) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398537) (lf 3162467) (lf 91269531746326) (lf 44533509398537)) (node (lf 131404458762415) (lf 1144031961552699427) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472298791052) (lf 139649654702126) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484331) (lf 1130538757541249062) (lf 16980484331) (lf 16980484331))) (node (node (lf 30238247673875) (lf 1143993478645571600) (lf 130855172161606) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 85772107743256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 137997836312584) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 135250333057112) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 7305793433487435923464) (lf 1006706695)) (node (lf 1351843) (lf 1134996726899245086) (lf 1062963868517204048) (lf 1351843)) (node (lf 1564735) (lf 9371810766343270563868) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1098963530759962638) (lf 778327) (lf 778327))) (node (node (lf 9731940491) (lf 3547567) (lf 134149948997646) (lf 9731940491)) (node (lf 90671650296583557193433100) (lf 963870386754863158) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 963886874261880872) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 16846028880) (lf 16443547845) (lf 16443547845))) (node (node (lf 792713258540826760) (lf 3162479) (lf 7231916392896497319958) (lf 792713258540826760)) (node (lf 26941189365801) (lf 5756068777307456864272) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322920488879004368910) (lf 138550545711156) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017663150) (lf 1130537658700693552) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 100615985488019) (lf 900809545872900120) (lf 135255903092846) (lf 100615985488019)) (node (lf 16577388711) (lf 10200875032) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568553951382) (lf 792718755695558664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 6124949611188743929864) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 1062924286098604040) (lf 11208417415)) (node (lf 1026915284114751620) (lf 123156241842216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 10603528222) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 1130512368053829652) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1140973579) (lf 3457359) (lf 8560172033800502018062) (lf 1140973579)) (node (lf 130304007577741) (lf 12886237248) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 9371756731943835041836) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 747687708499165220) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 3416479) (lf 127554355527716) (lf 29139004465171)) (node (lf 105564995961004) (lf 774698303698042896) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 109964048269376) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101522781798452) (lf 1130537660042870852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1261021641035644936) (lf 878288799225069596) (lf 9076843009546522525732) (lf 1261021641035644936)) (node (lf 1581209) (lf 7896026202248525037592) (lf 1581209) (lf 1581209)) (node (lf 12691792317210438467608) (lf 1130537656016338952) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9408965512754617893054) (lf 6051198663690790535176) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 211114689265760) (lf 82472499068936) (lf 90119)) (node (lf 84122774184073) (lf 810737553593761820) (lf 9002803832771928522790) (lf 84122774184073)) (node (lf 516147) (lf 9371810764144247308312) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 1130484879725854732) (lf 1007711) (lf 1007711))) (node (node (lf 13745036271623) (lf 3211559) (lf 9076842994153359736840) (lf 13745036271623)) (node (lf 56628540203047) (lf 139648916504616) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 7379481342685233922078) (lf 1581121) (lf 1581121)) (node (lf 15101296848) (lf 1130531059751780372) (lf 15101296848) (lf 15101296848))) (node (node (lf 3154255887) (lf 3391829) (lf 936826793724870670) (lf 3154255887)) (node (lf 8707709976289488486564) (lf 954873077803057219) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 9371810775139363586092) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840616371656237074) (lf 3506559) (lf 107763280150566) (lf 83418980840616371656237074)) (node (lf 1466419) (lf 94567664025616) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 108862053744710) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 3383707) (lf 9127526408) (lf 1597579)) (node (lf 10478164998020038606868) (lf 10469269532) (lf 8560181059691454447664) (lf 10478164998020038606868)) (node (lf 1466523) (lf 139648178307096) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1071941932861472780) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869320014209028) (lf 3178801) (lf 7305793435686459179020) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 1008913530592428078) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 7896161313535881281566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351))) (node (node (lf 783713206178758790) (lf 3391835) (lf 9932832788) (lf 783713206178758790)) (node (lf 91277957880799342247591950) (lf 1135023665269669972) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906463885) (lf 9371810776238875213870) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 91269867700262) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 864770297789153296) (lf 108864805060676) (lf 117108525670533)) (node (lf 12148170917) (lf 138548129792016) (lf 12148170917) (lf 12148170917)) (node (lf 134705007206597) (lf 117661971955796) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213249465437307715638) (lf 1130533262801600592) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 9002758780282980319240) (lf 10000343173)) (node (lf 105014031999119) (lf 954852741804097566) (lf 1071964470836396100) (lf 105014031999119)) (node (lf 12953559221) (lf 7379508363183486566428) (lf 12953559221) (lf 12953559221)) (node (lf 1810645) (lf 891797947900542990) (lf 1810645) (lf 1810645))) (node (node (lf 9597722763) (lf 3440955) (lf 9076473702282449567758) (lf 9597722763)) (node (lf 26941055131685) (lf 12080930868) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035937878814244998) (lf 11677319208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 16845684774) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605734408) (lf 3211625) (lf 134150485868566) (lf 10035389090457605734408)) (node (lf 105015105872015) (lf 15033172035) (lf 105015105872015) (lf 105015105872015)) (node (lf 6376005703) (lf 8265006135112823734324) (lf 6376005703) (lf 6376005703)) (node (lf 15906676909) (lf 936845489918836784) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832446984211) (lf 878288798956634136) (lf 135253889826896) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 7084261376612771282968) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103366625961301253300994070) (lf 1130481580922486792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023657) (lf 1130537662458789992) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 8781532959386884407304) (lf 2617368583)) (node (lf 29140078370853) (lf 107213926793256) (lf 1108019656671527000) (lf 29140078370853)) (node (lf 4228309039) (lf 116558702215196) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 1130485979774369812) (lf 8523603999) (lf 8523603999))) (node (node (lf 9731940485) (lf 3293509) (lf 8560027918612425900046) (lf 9731940485)) (node (lf 90673421238059478307602444) (lf 12214362166) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 1008923970718318632) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 15570526312) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3277173) (lf 9002902903167637831702) (lf 1204243)) (node (lf 35737416622097) (lf 7379382255796850196496) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513262256791027728) (lf 109963377180726) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7852679219) (lf 936856485035114564) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 963859940656201752) (lf 9002758795676143108132) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 7895981166252251250712) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054703804) (lf 8559919828922833928200) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 7231799291609604079624) (lf 77978150488493595035746308)) (node (lf 84122707067016) (lf 864776894858919964) (lf 1044926379995103270) (lf 84122707067016)) (node (lf 1007667) (lf 109961363914776) (lf 1007667) (lf 1007667)) (node (lf 614427) (lf 747682759690207244) (lf 614427) (lf 614427))) (node (node (lf 13745036271621) (lf 3326247) (lf 7305550241306580729868) (lf 13745036271621)) (node (lf 88859811120685952352403462) (lf 954857689941966892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304816) (lf 9371756724247253647390) (lf 106115624304816) (lf 106115624304816)) (node (lf 942183) (lf 1098963531162615828) (lf 942183) (lf 942183))) (node (node (lf 87420906365067) (lf 3539285) (lf 1062927584633487374) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 13423370312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936859236700815496) (lf 117659287601196) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 1062939682415673380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 734170311808974864) (lf 127554489745446) (lf 86321931657363)) (node (lf 16308936883) (lf 95667175669776) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 9298122889031309770816) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549813) (lf 1062958374113345606) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1089541) (lf 3260681) (lf 135249057988616) (lf 1089541)) (node (lf 846763051944411276) (lf 1134996726765027356) (lf 9076689893756261417008) (lf 846763051944411276)) (node (lf 2056347) (lf 7084261378811794538524) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1107970729880502284) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432581) (lf 3375413) (lf 9076734909961325903884) (lf 84122371432581)) (node (lf 57727112224777) (lf 1135002771931029550) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495621) (lf 9298167906335885885470) (lf 13490495621) (lf 13490495621)) (node (lf 1990891) (lf 137998776336406) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3539291) (lf 6125057704176870785044) (lf 44531361898509)) (node (lf 97318524510375) (lf 1144030862041055299) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906513037) (lf 116559910174766) (lf 15906513037) (lf 15906513037)) (node (lf 15906726059) (lf 1062940781927301158) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822122132367603810436) (lf 1008885487811190800) (lf 130855037943876) (lf 7822122132367603810436)) (node (lf 134702322573461) (lf 702645107438092312) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 139652204838996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783975) (lf 127553751547992) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 7674638242969750470664) (lf 11074117765)) (node (lf 999903581552459926) (lf 963857187447791646) (lf 8560226107782356140102) (lf 999903581552459926)) (node (lf 12685058221) (lf 7084369465202851627036) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 85221681332238) (lf 1810589) (lf 1810589))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 107761669537806) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 1135006070465912884) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 963870381587218472) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 13153894427) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3342697) (lf 7305649325995941199894) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 16912449603) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5033746447) (lf 9298059832039456702516) (lf 5033746447) (lf 5033746447)) (node (lf 8523735087) (lf 1044931880975925296) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 783715955561054232) (lf 16375513176) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 783709901133512728) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164807) (lf 1130485978969063432) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 1130537662727225452) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 8560181037701221892104) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 107214463729704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 123155772080156) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 747682760227078164) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 3260743) (lf 8560036925811680657422) (lf 95118293049477)) (node (lf 95119232770189) (lf 1144014371850010678) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333810761) (lf 16912449576) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 16846274670) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3277175) (lf 8707908120375079010326) (lf 12013707411)) (node (lf 35737416572945) (lf 6420169578360718196752) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 117659958689846) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 1044942876092203076) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 10201096216) (lf 8707745998485074772004) (lf 7896026205551489900678)) (node (lf 1499317) (lf 95667712540696) (lf 1499317) (lf 1499317)) (node (lf 48934106505241) (lf 137997836812296) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 6493893499862860808200) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8707538817509052563464) (lf 1335429)) (node (lf 221203) (lf 954870333855924252) (lf 9076843010646034153510) (lf 221203)) (node (lf 1548459) (lf 116558433779736) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635))) (node (node (lf 40133852274697) (lf 3440941) (lf 96766418878476) (lf 40133852274697)) (node (lf 1035927981531652258) (lf 13087637548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 8264961087021922041886) (lf 680003) (lf 680003)) (node (lf 876611) (lf 10403102742) (lf 876611) (lf 876611))) (node (node (lf 96217938927759) (lf 3473751) (lf 82473304375316) (lf 96217938927759)) (node (lf 26941189316623) (lf 963886874261880867) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 139649520484396) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 792724804284579878) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670547) (lf 734173610343907344) (lf 107763951239216) (lf 117108525670547)) (node (lf 1482805) (lf 105562780467216) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 139650862661696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 1098987171132375110) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 8707601867903835865096) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 774708756708950046) (lf 1107982273275953200) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 810733698323644444) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 16845488142) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 6051198666989325418510) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 878301994975412276) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 9372080983420424912926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819))) (node (node (lf 26939175837705) (lf 3440993) (lf 1062930883168370708) (lf 26939175837705)) (node (lf 97318524477583) (lf 14362894422) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298791108) (lf 123156980039726) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1941613) (lf 1098969578946330662) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309060) (lf 1134996725959720976) (lf 13288276038) (lf 7822230220957885309060)) (node (lf 16443154581) (lf 7084252369413516525592) (lf 16443154581) (lf 16443154581)) (node (lf 1098999269653250196) (lf 138553498501216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 138004682096728) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 8781442887394336833544) (lf 13221798021)) (node (lf 319523) (lf 10940039198) (lf 1098987168514900038) (lf 319523)) (node (lf 16980091053) (lf 7896071240443822080028) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1062934733740933134) (lf 794719) (lf 794719))) (node (node (lf 9887652990688889487364) (lf 3473729) (lf 127552879132686) (lf 9887652990688889487364)) (node (lf 59926672416781) (lf 954863187500105782) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852103) (lf 963880277192015912) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 13288824902) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 3244397) (lf 9076536757075279380502) (lf 114908697043081)) (node (lf 8781505959783715618958) (lf 17047249022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182422974478) (lf 117659824472116) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139654017663206) (lf 1071953478740197424) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118208171548823) (lf 878301993096364056) (lf 130857722298476) (lf 118208171548823)) (node (lf 12819292327) (lf 954846689523728408) (lf 12819292327) (lf 12819292327)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 1130538762373087342) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 8707800026287440527368) (lf 10134610055)) (node (lf 125905692565637) (lf 109955995164712) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 9372080982320913285148) (lf 12953575583) (lf 12953575583)) (node (lf 6510338137) (lf 882790749048438804) (lf 6510338137) (lf 6510338137))) (node (node (lf 6346382602072256233604) (lf 3457353) (lf 7305793436785970806798) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 963875879145463872) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 7822230229749414133804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 16510050422) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 108862657576996) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 711647908646338576) (lf 97318524526737) (lf 97318524526737)) (node (lf 7718215763) (lf 138550679928886) (lf 7718215763) (lf 7718215763)) (node (lf 2007157) (lf 1071964473856475204) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 1144003925751349272) (lf 1062939679261392932) (lf 48929945346069)) (node (lf 12953493657) (lf 9371756720948718764056) (lf 12953493657) (lf 12953493657)) (node (lf 53332287234073) (lf 1071941932593037320) (lf 53332287234073) (lf 53332287234073)) (node (lf 1148555360443678910) (lf 639585919782993928) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 96766150443016) (lf 1335431)) (node (lf 1269899) (lf 963877533110681628) (lf 9002893910262034235440) (lf 1269899)) (node (lf 1564843) (lf 9298122867041077215256) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 85221547114508) (lf 1827019) (lf 1827019))) (node (node (lf 79791760533807327459983364) (lf 3408175) (lf 130851279847436) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 810743601377476654) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 105563719991326) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 792718756635082774) (lf 1925349) (lf 1925349))) (node (node (lf 711647915559436422) (lf 3211609) (lf 90169885884436) (lf 711647915559436422)) (node (lf 61027123585063) (lf 1008922871206674499) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027415749) (lf 7896026214343152943150) (lf 14027415749) (lf 14027415749)) (node (lf 15638257865) (lf 891803996086911014) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525703317) (lf 783715955024183312) (lf 127555160834096) (lf 117108525703317)) (node (lf 11363716799950764785700) (lf 109960827043856) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102762974726246480931749908) (lf 117661166649416) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975162423) (lf 114359611883600) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 7674593206973476683784) (lf 2483200005)) (node (lf 10551960965571011592206) (lf 878301993499017246) (lf 936856480538820676) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 94568469331996) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 792718756098211854) (lf 15101305045) (lf 15101305045))) (node (node (lf 900803498022609028) (lf 3506487) (lf 7674521152677973508110) (lf 900803498022609028)) (node (lf 11745452171) (lf 963869282075697204) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 810743593928343592) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1107970730551590934) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035244958226898321416) (lf 3195235) (lf 96767089967126) (lf 10035244958226898321416)) (node (lf 131403519221903) (lf 1144031964036055126) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970471896088716) (lf 100067638165556) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104127639725) (lf 882802294390292528) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650343447) (lf 734172511369134104) (lf 135253218738246) (lf 30238650343447)) (node (lf 1499191) (lf 711652306692849688) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 138004682096667) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 138005219033176) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 7674728314962298044424) (lf 1543577607)) (node (lf 1368227) (lf 1134993975838007326) (lf 8707908152260916215888) (lf 1368227)) (node (lf 4362592311) (lf 7822320292945868685340) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1130537656418992142) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3178821) (lf 135249460641806) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 963870381587324982) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 1008922871206674472) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 720923) (lf 16443547813) (lf 16443547813))) (node (node (lf 936828446616682632) (lf 3285391) (lf 7305703369191469744150) (lf 936828446616682632)) (node (lf 35737416622125) (lf 5829855753602429288464) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 139650057355316) (lf 1712209) (lf 1712209)) (node (lf 139654017630382) (lf 1107982275759226928) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118208171532435) (lf 900803493190197272) (lf 135256305746036) (lf 118208171532435)) (node (lf 16577388695) (lf 1143997876691861528) (lf 16577388695) (lf 16577388695)) (node (lf 1108003719927611542) (lf 1130500272620437512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 7231754255613330292744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 1071931485487562760) (lf 13355901063)) (node (lf 1026919682161262724) (lf 1335336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325175) (lf 1144001175226744862) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 936833944576983060) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 25839664226311) (lf 3490127) (lf 7674737325460087685134) (lf 25839664226311)) (node (lf 103915460010125) (lf 12885450816) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 7896026213243641315372) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1130494776941264932) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3441021) (lf 129753378816036) (lf 29139004497941)) (node (lf 97318457409680) (lf 783705503087001616) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309199059) (lf 9298059838636526469184) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101522781667380) (lf 1107993270875504708) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10330573011789929414664) (lf 89620666974236) (lf 7231916401692590342182) (lf 10330573011789929414664)) (node (lf 105565331554456) (lf 100065759117336) (lf 105565331554456) (lf 105565331554456)) (node (lf 12691792317210304249880) (lf 1107970729612066824) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523849825) (lf 6493920521460625080328) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 286727) (lf 211114689265728) (lf 6051207670890045292552) (lf 286727)) (node (lf 10268893333) (lf 878300893853155356) (lf 8707745999584586399782) (lf 10268893333)) (node (lf 516139) (lf 7822320290746845429784) (lf 516139) (lf 516139)) (node (lf 778267) (lf 698140415009931276) (lf 778267) (lf 778267))) (node (node (lf 22541129293831) (lf 3227943) (lf 9003074032256896827400) (lf 22541129293831)) (node (lf 88858040197222780681601030) (lf 783720904101576748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702576) (lf 8264925058224903012382) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 1130533258775068692) (lf 843877) (lf 843877))) (node (node (lf 2080497675) (lf 3424597) (lf 8560226076996030562318) (lf 2080497675)) (node (lf 8707655931444491223180) (lf 963880282359513160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 108862791794726) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 7379481334988652527632) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 138001997561926) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3178761) (lf 127552476479496) (lf 1335443)) (node (lf 10478164998020038606860) (lf 10940022812) (lf 8707755012281399296048) (lf 10478164998020038606860)) (node (lf 2056371) (lf 9372080980121890029592) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1130534357749841932) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3211569) (lf 8560172032700990390284) (lf 84122371432583)) (node (lf 57727112241161) (lf 11678277678) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 116558836432926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3440987) (lf 130851816718356) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 1135023662652096579) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832771269) (lf 109962840309806) (lf 14832771269) (lf 14832771269)) (node (lf 109412288176133265261412394) (lf 137999850078246) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117110136348821) (lf 900799095143686160) (lf 114362363281476) (lf 117110136348821)) (node (lf 12148170901) (lf 139647641436176) (lf 12148170901) (lf 12148170901)) (node (lf 121510330671253) (lf 9298122900026426048596) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783987) (lf 1071971070926241872) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 9076545756577952743432) (lf 11074084997)) (node (lf 122606218043535) (lf 954849988058832926) (lf 8707908145663846449220) (lf 122606218043535)) (node (lf 12953559213) (lf 7896017197248293535772) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 3473723) (lf 90169483231246) (lf 13624254603)) (node (lf 26941055131661) (lf 12080144436) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 900818886352863272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 11812429872) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3228009) (lf 135249997512726) (lf 79724190736521)) (node (lf 131404458746023) (lf 15033983072) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747527) (lf 105565196386356) (lf 7449747527) (lf 7449747527)) (node (lf 16980484269) (lf 1130517867491098672) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447049751) (lf 89620398538776) (lf 15570108504) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 7379409281792660979736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 698139315229851656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007273) (lf 1108013062084804712) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 9076680864566774104072) (lf 2617434119)) (node (lf 29140078338053) (lf 95668450738216) (lf 8781713156148537688168) (lf 29140078338053)) (node (lf 4228309023) (lf 8265105201110486532124) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 10403086356) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293082253) (lf 3342661) (lf 8781388847497343172622) (lf 95118293082253)) (node (lf 97318390292645) (lf 13087719478) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745221) (lf 14362001448) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 16846225512) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3309941) (lf 936831191771381782) (lf 1543675923)) (node (lf 35737416605737) (lf 7822104113566684741648) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 9371846809433940754486) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1130517868833275972) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 963853888912908312) (lf 792723700276658212) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 94568200896536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 936833943771676680) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548161054572732) (lf 78074452492296) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 7674521149379438624776) (lf 1106053)) (node (lf 1269787) (lf 900805692213452828) (lf 1062940778773020710) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 9371846792941266337816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 40133852209157) (lf 3457321) (lf 639588118806249484) (lf 40133852209157)) (node (lf 100617059360903) (lf 963864884028997667) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7084369466302363254814) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1130537656821645332) (lf 843843) (lf 843843))) (node (node (lf 96216999387275) (lf 3359063) (lf 1107963581578280974) (lf 96216999387275)) (node (lf 1433647) (lf 1135017065582231619) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 123156845821996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 1071946881670430756) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 684626312694005776) (lf 129753513033766) (lf 99516071190675)) (node (lf 12282388627) (lf 7822230214356251344912) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 123158187999296) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 1130533262130511942) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 872488965) (lf 3293449) (lf 6493992579054663139336) (lf 872488965)) (node (lf 990878240020267148) (lf 1134992876326379548) (lf 936845485422542896) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 8264852999531353325596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 698139315632504846) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3391797) (lf 1062926485121859596) (lf 110511187370117)) (node (lf 57727649128457) (lf 1144009973803499566) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 9371954882630858309662) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1044920335768289302) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3318163) (lf 6493992585651732906004) (lf 26939175854089)) (node (lf 97318524510351) (lf 1008923977362178134) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832672909) (lf 9298113871936450363438) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309074) (lf 10939924496) (lf 134153572876356) (lf 7822230220957885309074)) (node (lf 12685058213) (lf 6420169582758764707864) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269653364884) (lf 123159664394326) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783959) (lf 138004279394392) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 792708307113869320) (lf 13221601413)) (node (lf 999903581552459918) (lf 963877533244899358) (lf 1044943972181147718) (lf 999903581552459918)) (node (lf 12685058205) (lf 7822239228152575868956) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 137998239465486) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3375425) (lf 108861181181966) (lf 1155085)) (node (lf 33538393350181) (lf 1144013272338382900) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933166964805) (lf 12214255656) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 13154607172) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 3457387) (lf 738672808166719510) (lf 114908697059465)) (node (lf 8781505959783715651750) (lf 16913031292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449665551) (lf 7896161325630509187124) (lf 7449665551) (lf 7449665551)) (node (lf 13503584176538450182190) (lf 1130531061630828592) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118207768879251) (lf 810737553325326360) (lf 16509747288) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 810731499300388888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 10402988040) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1099009161364930670) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 8781541966586139164680) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 100066497314856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9298167905236374257692) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111))) (node (node (lf 10537246853) (lf 3293511) (lf 792711605648752654) (lf 10537246853)) (node (lf 130303739125925) (lf 1144014369366499382) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 17046683688) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 16375832692) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3309943) (lf 9076897045045469675542) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 6641530507245635469328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159329702032) (lf 9371909859828724056118) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880243) (lf 1130531062973005892) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 13087473688) (lf 891802892078989348) (lf 7896026205551422750854)) (node (lf 12953510041) (lf 7084360455804573614104) (lf 12953510041) (lf 12953510041)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800687) (lf 7231763262812585050120) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9076473698983914684424) (lf 1597573)) (node (lf 1286299) (lf 963856087935901724) (lf 7305793455477668479024) (lf 1286299)) (node (lf 1548443) (lf 9298113859841822457880) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413))) (node (node (lf 40134926016521) (lf 3457325) (lf 114358605185036) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 1135001675037114412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 100066161770526) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 738675561106538518) (lf 942147) (lf 942147))) (node (node (lf 96217938911371) (lf 3490135) (lf 6124994653782087483412) (lf 96217938911371)) (node (lf 61026184060967) (lf 963886874261880899) (lf 61026184060967) (lf 61026184060967)) (node (lf 614411) (lf 9372080991117006307372) (lf 614411) (lf 614411)) (node (lf 13282128667113555558440) (lf 1130500274633703462) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283283) (lf 711647910458277904) (lf 108863462883376) (lf 117110136283283)) (node (lf 64324987412517) (lf 9298023783451228373008) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 7896161336625625464904) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1130537660177088582) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 9002749773083725561864) (lf 1409392645)) (node (lf 1302559) (lf 810734798842003486) (lf 8707908134668730171440) (lf 1302559)) (node (lf 4362575901) (lf 954848888546983964) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 738675560569667598) (lf 8389369941) (lf 8389369941))) (node (node (lf 900799099506311300) (lf 3408183) (lf 82472901722126) (lf 900799099506311300)) (node (lf 11745468587) (lf 864790088998453300) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 783720896249823272) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130534358420930582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361882121) (lf 3490145) (lf 8707908119275567382548) (lf 44531361882121)) (node (lf 131403519221927) (lf 1135024764781297750) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280788394124) (lf 9298167915131978907694) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1639378441399517284) (lf 1130537658029604902) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1237015) (lf 1134986279256612880) (lf 127556637229126) (lf 1237015)) (node (lf 134702859460757) (lf 7379400274593406222360) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 139653010145376) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 134150821412952) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7231862348606289805445) (lf 3375385) (lf 9002803816279254106120) (lf 7231862348606289805445)) (node (lf 352291) (lf 10603749406) (lf 9076897071433748742214) (lf 352291)) (node (lf 16980091037) (lf 105563585773596) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 1071941932995690510) (lf 8523620447) (lf 8523620447))) (node (node (lf 86321394720907) (lf 3506497) (lf 129751902421006) (lf 86321394720907)) (node (lf 59927477723173) (lf 954863182198366262) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 13422362664) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 16845946950) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559501) (lf 3260781) (lf 6494001593950499291158) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407054862) (lf 123157382692916) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1144045712696983726) (lf 1130534360165761072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879239) (lf 864780748853870616) (lf 135255768875116) (lf 118207768879239)) (node (lf 12819292311) (lf 963853888912687128) (lf 12819292311) (lf 12819292311)) (node (lf 1108007568553951430) (lf 747682759421771784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 1130538762775740532) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 9076734907762302648328) (lf 11208351879)) (node (lf 810742502000967812) (lf 117658683621416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114341567) (lf 900806791724859422) (lf 17114341567) (lf 17114341567)) (node (lf 6510288977) (lf 1130511268542185492) (lf 6510288977) (lf 6510288977))) (node (node (lf 1171471) (lf 3359055) (lf 7674728318260832927758) (lf 1171471)) (node (lf 103915728511117) (lf 1008911876090257472) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 98967589650476) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 16509788278) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3219847) (lf 114360215797796) (lf 1220629)) (node (lf 106114751783057) (lf 6420178585559972954128) (lf 106114751783057) (lf 106114751783057)) (node (lf 5704933395) (lf 139650191573046) (lf 5704933395) (lf 5704933395)) (node (lf 68727329169461) (lf 1130534361507938372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 1143997876692082712) (lf 1107975676206186532) (lf 48929945346057)) (node (lf 1581237) (lf 7379517368183718068248) (lf 1581237) (lf 1581237)) (node (lf 12691792317210438565912) (lf 1130534357481406472) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1148555360443547838) (lf 8559928836122088685576) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 107761266884616) (lf 1597575)) (node (lf 1286173) (lf 1008895937198424092) (lf 9076680886557006659632) (lf 1286173)) (node (lf 1564827) (lf 9371909843336049639448) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605864921497911300) (lf 3457327) (lf 135249326424076) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 819750800632234030) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 7822320294045380313118) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130500273559961622) (lf 1990885) (lf 1990885))) (node (node (lf 783705509597364358) (lf 3277145) (lf 96766955749396) (lf 783705509597364358)) (node (lf 61026049777679) (lf 14228414548) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415693) (lf 100067235512366) (lf 14027415693) (lf 14027415693)) (node (lf 15638241481) (lf 1130512369261789222) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235077) (lf 878297594512916496) (lf 129754184122416) (lf 117108257235077)) (node (lf 11363716799950764785684) (lf 116557896908816) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400518164) (lf 123158724870216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 138002668650576) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 747672310840082440) (lf 4630683653)) (node (lf 10551960982613777399830) (lf 864780749256523806) (lf 8560226106682844512324) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 9297933718055750565916) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1130500273023090702) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3522871) (lf 675618015336906766) (lf 1138699)) (node (lf 15772016811) (lf 1008905283517022260) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 900815587817930792) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 11007123492) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389073414974177288) (lf 3228003) (lf 108861718052886) (lf 10035389073414974177288)) (node (lf 96218744414351) (lf 1144031961552699459) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472298741900) (lf 9371765743541136310324) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726061) (lf 1130511270421233712) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836387863) (lf 878287699444989976) (lf 13959364688) (lf 47830836387863)) (node (lf 30239992635415) (lf 6346391613663047041048) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 698134917183275016) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372058511608756486326) (lf 1130533264412213352) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 882780299661443080) (lf 2617319431)) (node (lf 1400995) (lf 1144003926154002462) (lf 1062977062656868440) (lf 1400995)) (node (lf 4362592303) (lf 109961632350236) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1107970730014720014) (lf 6376054815) (lf 6376054815))) (node (node (lf 10537246859) (lf 3195205) (lf 6125057700878335901710) (lf 10537246859)) (node (lf 90673421184014633310388236) (lf 963877534855512118) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 14227767336) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1269848) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 3482023) (lf 792716003695263766) (lf 7674638247921714299016)) (node (lf 26941189365777) (lf 684626310882066448) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223433) (lf 105565330604086) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 1130538758212337712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 954852741401444376) (lf 6494001601647080685604) (lf 100615985488007)) (node (lf 100617327796375) (lf 6641602569237720039448) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 882790748243132424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566573) (lf 7305541231908302716936) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1107960283043397640) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 548904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 15101313244) (lf 85222083985428) (lf 15101313244) (lf 15101313244))) (node (node (lf 1140973575) (lf 3539279) (lf 891790797451083790) (lf 1140973575)) (node (lf 130304812884133) (lf 13087801408) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 100067101294636) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 792723704772952100) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3359103) (lf 130852890460196) (lf 46731190542357)) (node (lf 864788446912544912) (lf 900799095143464976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 9371846814931498893376) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 1130538759554515012) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261056275853262868) (lf 107212853018652) (lf 7674638259462424887334) (lf 1261056275853262868)) (node (lf 499763) (lf 7822284261949826400280) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1130538755527983112) (lf 761939) (lf 761939)) (node (lf 8523849793) (lf 7674512142180183867400) (lf 8523849793) (lf 8523849793)))))))
set_option maxRecDepth 524288 in
private def p39086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c3d387f6849b08641264bdd8cd22f363eb84770ff125262e3891f903a21c242dcd8f1b6e1ffc6da47e98c961fa2409c7d50fce1fa43b381b58daa1ada0d7c1af002606d205ec25b008e1b741d9827c817702f400780ba901f01bc05d480d8042006c337811c8ff70034407880c87c701f41f144c98fae1e9c3fb861b0ee5130e4b9885a87c712642ea87070991048e2409336810f1b4c3904085a64e20b2003c05d00be018402d8127010a021c09a8007219e44fc8cb918700b20cd412e8ed709861c2438291bb05260f8c09145fb8d7e09aa091c123048e074c3fd8bcd0e9a2f72261c0590111001e09a812700ba017c02d80590932001c74a90b7227644f419a870b0246132497b866f08f60932044c25d2699001e24c8135026e049c02f805b00b2001c044919921a246242fd870b10264bda044c007026a021c044812700be016c02c84c30bf6247c8c88703262a4c8c27b9184923f0164385934925ee247c1f290d521ba1b9c99184f725a243322fdc5fb21920cf48c845fb866e0cd486c44c3a196460c8d08349123d001e09a813700be016c02c8007233243448c4833507b24bda003c087010a0224093805f00b601648ca80070bf6130c9a4891f21a917ee994918c89870974385833521aa13f49999340800f12640038087010a0224093805f00b601642fd894921924c54091918509ee130c0f181d517ed252609380590e164bac48fd2f70e161264409c12303c613222fdd195093204d404380850112049c02f805b00b24ce498a918b262613dc29484c3231e16dc35c871b1292204c48f85fb0ce615ba9a6c3d905314ce619a870b00b24bae9759322a6674ce414c52eb89ee4bac8665195826a017c02c91830e164c8c27b933323294d2e23e87f48b4b16842d2862ca693097437f8296a68f1b9438c5345872210ba9a1c6450a754d0624c84fd0dfa131a99fc97512854cf6409891f0bf14cee0b581eaa67307645e953378fae1fea003c13500ba017c02d8059077a4cdc00390b7227644f419a92f6a66f0ef409a805f00c2016c02c90cf232e461c19a933584ba0a4a003c137010e0224093805f00b6016424c933523123b0c8648ec5000e048c08f824701964c548c284f70986173c293862c800f4cd402f8059026e462402d90c92652463409a9183010e0224187833d23224c5498984f7264614a4383918f000e464a98ac0592652463424c933709921c1c98a533780b24ca48c685d5262b4c548c95335877a016412e92dea6671c2c24c8135010e022402c9329099246742ea93152345259e24b825b00aa00aa4adc57b0c5924ee27c88808013002438b484d92ee213240bc97512b5202e40b89668f37396472b862c80134cb44a240078dda002400386b90e4a1c5c4a1880b1276256c34c879b0e9d4cc649788e4a65f2474996c97710f54cae2db85f8a65313f4440c6fd2645206e02883b903610cce40d8880819b0874066432d86660cb4217532792ba247a992c49909854c8e24c84c4a6431c0c98fc70b069d4c0e12e9302a61f1264987531d8ffa344a98dd2cb1c794c0e14c86ff0e16143a436d30310d94c662a99317903e21ca98ac6e725a14c4e8669195066a4612988c7d705361c1438487faa61f1c2c262530d8e120a62985c25d05354c260b581e4a60f159c33e530588a608c247bc8f7260726044985301834a065401552ff8322067c01542318c9208c297ec6450b594bee24c84c8a5f3126438584c8a5bb085c96e52f784ba1c2c14d52f588921232979c63f0ace14da978c57b0b654bbe470883792d620da976c44b09194bae37292d0a5b7085c96d52e9930223da973c8e3109f2574427495592d62552972c63f0a6d262e4b5898aa5c71f543f452e192ee237a96fc70b0531243e4c0890e91f7211c499481f903e23ea449c97b1125209641288f70ab1245e49c8916903b207448948bd922e24e445e52c9842e4b2296ec64d25b7112411952d991ca24bc43f52d78bf24b5646f8977123949ee326927aa5a722c44b98864a593193c96447f58fae1fd2968c00900021af425192cf8e2e4b3646f897712894b2e10c821d02394b2622b8232a58f1ca43a452c58e021d52961c2b7069d4b0635386ad0ea94afe34d869d0ea90ffe1ff83c8a57b0f9c2118356a57703bc11952b984be098421752b7856e0c2295ac88312ea2372959cb9d06d6341a958c7d508aa1d1c3f552af80da02dc008811ca55b117494852ab903e21140a0486391a2211e4bd88629043208442352a9889a0c0a127c119049d4a9e0b9824ca54b0e7c951c8d1115f25ec45752a189361274316529f8ae6171a94ec3a525350e261c4929b856e11342175299842218ec1125297889e066c9395295846608bc22781b0a5270c9c20583c8a5230e1c1e4528f8432074c126528d8db612d2945c8790ebb25d4441475b8eb61a943ae48d98202432a090c1210032048a411c82311b1228e41188a2a513202c49d8698913f257c44f489b9302226a943c16b00554a1610c824ea50715ec2d7497992f625e2940c8cf24ff2604436527d930a21d649c887492ff26044bf527b842e03cc229823290d320844345279842203441139277828249d6431897b108508c610b819d046149ce10b8230a4e3084431a8437044949be109865908c208fa936c5190a6949ae39984290c59) (ReplayFast.packedGroup 6 0x1cce3ed87328fcf1f543f347e58faa1f923f1c7d50fc5131e24c84c6872709841c94585893a161213bc25b04ed092e10c824a84a308641284249843209223f5c7d50fd54c3603d930ca7bf01ec9ef42eb84be0baa9fec07727f91ef623e87bca5d71f5c97552f780fe4bda958c64b256151962c385fc852709740f481150525518e2bd85d6901f05344075461839600aaa2fc15301655176086802aa8a3139ca28430d80e2097419a8296860f0c1c20a830ca8b713ec99152d5a6ba4b542fe53b1829a02ca9d7c07325f50d06307840f068224aa0e4c06704aa07249d793b0a77b139c9de5375807e4ef29b6c2a526d94cfe03983898e064c8a145c6e905164cfc9cd434788f20e221a0c93911910a66038825d26ea1c141a08347053151663828754a6d70e540d848e980e24fa2446c8cd1119220e30985d685170954248888311d20a2c25d83bd0b6e07aa14cc29907a30f442175347854a09549a3831726d54f261528718a6db095418b936c91cb4f24472545783d6008408f54558d761c42a29c66d0245514601f9339259a4ef2a27d3690e2d4c3612e83e5261951363fd88eaa89709741ed87090529512612e8299052e0f44196539d8c9a4e729f4c25d27d1511e499890592f62412a22c395030d4ef624786bd2779510e02f8717285e50f2a20c863090d50ee248943a8b4f1da431681730b09168e2d385a2894b123c252472d84aa0a2a175c72d05d550fe094809ea5bf097496f543d806207e4050543b8b7612ea9e1c2552785244e307891312e6249a96fc3d925bd50e637593dca86f031c31654358d7a50ce3728714a8631aec9cd53e98e124fa29c8c83127221c52a17d391106150b646f80a0a8571b4439041c982ce07d40e4541984165062a14d37701350cbe2e8832ea84f1bf42659322a84b19142d754238dfa131624c80730989508637c872092a725dc4a9541f8d8e164c3bf483b92ea20eaa0ec2d50d86500a9b3d36706dd506e0108124a833011405c48c193022304207541782ce07d4a0ac58f007e061aa09c1f90b2217e29eec25505464f72a08c6ad0eb1503e24c86fd0a021312a06c25d25bd25c63d18971111916d610280b88b6316c430985b49243202c3bf485582ce163c0e485f910aa2334490540b8f6e17729e7d3cf26b912d624b84b4a813192411754078d3a1d62a02c6230c3a175a9b3d3671105214601f858f02ce12940e488dd12ea21424b7c8ef12de1e8aa01c7250e7150061da81aea7ff059c0e453fd866a4d229fdc6a90d5600aa9fcc30f023d4f3624883c327764f849e688eea7ef14bc291862c865f173431642eb865e0bac06482c0a7eb1ca43aa93f38f4e1ada9f8c06127b14fbe27c872092e323344b8493d92ee24f434c47a58de612449dd85c111de1e944b7c92f12dd4fb612e82989017202c472474f8fde1d3a9f5c8df013902960628149023d028e051800101494fa61ed8298a7cf1ca43ac533b840e4cea9b8c84710dd237e9b888dea7cb00d49ae53e384aa1bd41e1828aa7c3095437b828aa7bf1bfc04453dd862a0a229edc30f02494f6624886f30b7212ea9ebc33726914f564a18714a7a7120c9e8c671049925364a6888c85d30bdc174842ea79f4b8447553cd925e222a9e5c8ef27931c44497894aa78f4d644a153c585ee08a49ca53c3862e0a229aec48f0d8e163425245df893213ec9ae45dd8bba186c2ef530f80fe4c3a9e0c57b0bb54efe3b386db0d6d4ef62c784a4a51b125c94653b787864eda4a6c8cd129a1c4a9ddc6f30b8212ea9dcd39b00c2252c050882f925e20ba9dbc25527614ed6187875a907f042c443896b107d4ece009800f03c94ec637580670515130624c84c0a75f2224429c95d10a54eb603c84c4a7571ebc3d881e8a75318f49d3c6670cf94b7e03f92dea74b075433785da8f431a643d0893d12ee25a20f6c6170c2211f43fb41e983da006c0f4534b8f624d2a9d1c25b009a09da9d0c16b03554e7e31e867ca73b008406f9294912f257c44b539b8dd21c5a9ccc2b5064d4e5e36f827e8b47168c3165395818a03d214dc47b08fe0a6a9c9c16b03cd4e46466894ca71f1b5c963426b84a600e416c826aa71b05ac0d8538b818a047a953d2b9085e1dbc1c9498784324a9c3164685823e0ae4062830a8d071a1430886829197261c20788db119522e64b988b88467085c11953898afa1dca9c3c8eb12c325dc4b05385818a04729c1c3a703554e0612f82b900554dfe00e86b6a6fb124403584ba92cb25744b2537b882e10a4181537984ba1c1435b53778eba209a9bac70500e20a5a9b9c09f10f721ec9b8c97710514dbe4a388a992d622a29b6c71526d70a249b4c75d12854d9e4ba88a4a6cb027c9b1c8e912ea209a9b0c01b26bf008408e497d92fa241e4b98906a6bb012425a535b8d6e1f643b6862c8947123c251535992ea23a29abd35726b2463414e917aa6b30aac1529170a6af45cc8ce82a123054d5630c862b0a6d4d4e129826aa6a30d343ac47698fb21da29a7c48f0d7a138c251534d906e21f29a0c759056e10ba3b4c7690c594ce635e84e70e2d4cce999813902564342999d08b0266425a98ac7950fcd4c4e0b581aca5d719c424187f8a51f11ec94752d18c8a12a429b47bd8fae19b43de87f6a32b084c23381bd047d461e109846b021209028c2c47717ef)) (q (ReplayFast.packedGroup 6 0x553e04f882f12964efaaa6c6bf2735174e2e992faaa971afca7f5549a91a028aaa3c09f291b20bca4655458dd2137c01995438d7e54e2aa0c731058150ce35f9432a7234e44a1fc02f00b650faa9fc3b304f954f602a84b4aa7700bc37281372a734e4404f5537866a0292a9ac31f295d54ce02a94da8b53014c2d453c38de24f0aa98c6d32a5f0ec413e552d80fe24eaa95c6f1128154a603e8880aa2f1bf4a8b551d8de200bc094951caa4f1b2c25155258a061c82399c5190e65548e3e385b0aa4301fca24551f8de2017c098951d863e546e04f9519a6ee0a22a8bc4fd2759545637e8720aa275444a24869b04fa09ec1d282e7065a10bc1ea9334aa230bc41d78276aa1f1c2c14b550d85ce10baa85c33909120e02a84c3f50705541e9b1809ca9c70ebca71550580e202e2a81c4d70e2954060368147018a52b2a7fc03905a24d4aa7ec907124553ee36e827ca6df0dbc9b78718a9f318442ed54f78d364c8aa7ac44d256d53ce0e78174a9e301bc10480b8a9df011c03894daa9db1b4c13d54eb8e16516aa74c61b0cf9539e2c784a4a9cb0aac27394dca9c70bf413b54e18dd652e2a6fc5bb09aa12eaa6ec6cb26a64b642524009801217eaa6dc6ff0da60d1e9f6829704fa0d1c13d54d98dbe09f2a6bc41d0611535636f827aa9a70bcc13d54d183ea4cf6a1d85bb11db4cf4476544d82ce030401b944ca99f01bc10480b2a89b1244a26943aa99b011c13b54cb8d7e0022a64c03f091e059c0069416a98f4cb44a28712a98b01c405954c380e6140405b54c180e6503aa5fc0490a0e02daa5ec19b2977113c3269272a973010435f94b78e2a52d64a292e1094552ce19e811ea9631afc38b536b80821294136858726d54f3637593cca95f1bac15382888a7f017c153943c8a7314e430a853ea9131d74a5693e100425222a56c6f700d61d749fc8288a8bb0d24382930aa62305aca2e9392a2ab0d24988514fa29e16ec8aa543b80d250eaa55c7830d6d1e8e3b0935d0f46249c471538987224e228f8c5bd0f4545368f8914ca95311d424654a78df24f9a977c6c3018200ec16a80d525de128aa52c61b0b5945d68ba90c6a9474b043df54a1882a08caa4fc6b90e2145d68ba949f218d0f4e1e981eaa93f01cc8bb854b25f61c0c8bf549d876a16aaa4dc9450e21517e021945ea93318f42d653cda79a4f12a4bd2e1292b251438c5493890652463389284a91f250c9cd548d92961c62a45d2e1128a4ce2a44c3bd03d5521e35d8716a90b00ec9a74d638d8e1292648cc91194206f46b14c91838206fc6485483838212ea63bcbd319aa06fc63b54818d7a25daa3fc315051151f62249272a78f11d412451f7a78e1c628aac5c123ed453e8a785b922a951ee03880b6a8f3193411754778b5a188c29b54758c3a19f2a39c071262947c62dd85bd23e11c6e43b860e8e331c6c3438718a51b19ac1255175a2ea45da2d4c5a9251951c60399324a8df01cc93c546d8dfe1c82a35c67104a150e628d80cc9e0f3c14783862ca57b11e495e5431902a222a9eec6cd0e414f369b493bea7934efc35e803f128a4b8425253c580ca0c543758288a77f1af438a53bb8e06131a8bac54922e90ede1db85aaa773035c01553b18cd64a129c1c03b259f1af4967934ea6eb190c11750e78a92151c873536d8c7e1a029a3c61b0b5d4c5619b93118e0a0a5a95dc6b90e250036427800ca52b1c2c26352798dfa131a428c1f510a1169e95085a690ab07d442a429380f60a4a935c4df2771260610b929492f7110493c49778dd64db24bac6eb268d25ce37593c88f4b01a43d2496d84ba4c424b5c7db24d5257e03693b092bb136ca18494f80b650e24a0c05f27b924fe0a493c49273125c9df493780d64f32497c491277524b60b693828bf7094c2fd492b8faa4c52112c211044908ee109823a8483084c12049298c9a4aea3f0c7cd0fc109be129826e84db094c13642278422089a111c2110445128624784a0894f123c25342438426090a11fc213047d08f6109823c851b0954146428784aa0a1a25dc49109750a2612a8288849f11fc12747f18f9e1fc246dc4e726e922fe46d88be90ef236c43b486b91b621aa42fc8db10bd231649c88c4921724e449b48fd9272242a466c93911f9217649c885c9033233440c4831919a20c240ac92f102923be49788ee907324bc41c472792be1c9a061c95f018523d64af88f4911f257c447484592be2112458c9731161230e4bd88c2902325ec40848c79302231a0b4c98102d122d64c088b4924f25744b6490192d6240241ac977106920264ba88088e4f253c393469992821a62492c93f0d31183e496860e9247249c30748c99252183a463c9230c1d2316495860e91872494307440f9192103a424c8c5081d20ce463840e9023230c2074169909205a2061c83301850036408800c901320240064815902a003240cc8190019502610b9408a8d31c0c26053e180d64f829f8c4dd27e14eb624c93ac8537097414d539784b64e5a9c4c7d9271109ae362826a8fd31f543f451878cc6461a044c07b0111519e37f808682eb086c0ba47738fb21dca160c25f05811fce3eb87f28fef1f5c3fb47f98fae1fe214bc25d052d0a5612e8294845b085c116422f842e08ba11ac217046909fe12d827e84fb096c13e427984b609e213dc25b04f5) (q (ReplayFast.packedGroup 6 0x1bfc6f74f0d9e1a59c47758e2304d621f44549675043a08640928e32acf73d440ad4f0dacf259c47758e231c1636fc1548f0ca7ff01740f993fe9e1b105c2148309043a08647868cb6acd3087410c9668acf318643158e552cef012429e5675863204ac1b756658c3218ac29e4f0d863204947004e239e1a59947114f0d85a20b547865673ace60c6418a8f30ace718ac31086190c4e38e418b879a9ea3087410c81249cab105c21483090c56086c30c821d1caa3d4470896711dfe0b6429d853d092e00ac12e8f150d561a8c53182a12a4a3d32b38c62b0436186410e9670acdb3c6418a8e40accf086c10e966c9cab3954315821b0c320874b3382d305aa382cb38c9670a794d46214841f26a1546e10e8219024a4b2c18781272a3559be9bb809eacdb09ec12d86a10055599e20b84290612086c10e8a91152a00aa9edcf710a0e3e367c6829d0552375a7c6cefb0546374a7b8cf7105560a9477d4f719e160a747944f2d829e4b2a72ac21b043a388c72a802b04b63c34168841708520c245484e55882e10a418496671e5a388c10e8219092e12647b88f8d00761bdc03593db1e1a0b44365829d26a6395443c53db8d4209ea72ac75d28fe0a249ed8e54acd74cc42515669829e046ab33c62b0436186410e825d0056125c29e400985560022b32c2d31c15598e09392caacc3087410c80a3038a049c08e8e00acbf06fc11e492b8c8e114449548ed8b7223b49ec55558e1601fcaaa565d876609e2b2dc8b911a559663ed872f0c59595e12f825d0699595632480cb018a18b420c8232aca718d4ad55651a592012c8f1563983ba078401543b9877258e2b27c2bd06a559361b480930289592e23d866f03c60932b24c5130a1a1bf497d56478c6a58f20e9c47b03a60922b22c66f03aa092ab21c5532c83207c48a563f8cde075412641df88f6077c12442e58c4618742ed42df85ca100416f563d88820344113563b8c921e2cb15497d8c6e1ddc3f0897d2be558ae22b87e6abe715cc2f38598a3f3193caf951e38c9e58aa81ad03523f20a9c8f156398dba09fab1bc48106ab1ebc33687f686a30d5420e8350a8130674a045613889e584ab1ac35b056a0b82b19c573118d58c6334962f89021fe2b16c0e9259158ae22b9272ac53115c964852d0fd1589e074822eac4b190497156238e120a52b10c777073d587e31f95dcab97112c32095cb0fcd587622592e284871994237879f0485586e32195dcac3301dc99a561791620e72b0ac66d1799584e0cd822cac231b6413d48a3864e228c2ab560f858a0e6ab06c3d900f64c2293ec76f2ae5090e0e387f124fa090a171c0cf05c5582e460889105b95826b008326912b10ec1c382650736225417256078db209e2b02c7b10fed580e40888b70789580643a88a0abff0a0c19055fd8c7a564aafdc6dd0db21faaafcc0e925b957de44a83a2abeb0e1c132839cabe7115c97155f188ae08c244ac8b1112957b644988af2bd957be20582c5073957b6170840b073d038e2b5936c81b3038c06c802aabc31e2caf055eb8c3a14eaaf4c49f0a6d579e36b84b4abcb20a404e55e3917a0f22af0c4550c821f9aaefc1a10b5d5776334867eabb70f24aecc8b910e1575e3828294abab01dc1a955d38cd219f2ae8c57f02e9480e14f9202921b21ac48655cf81ce08b4184830303325732adbc6632b6d573636c827cab9711dc33487c30fed572623b8447091a571e964864f05f64b8aacec44706e65672ae2c57b0bb1570e07392c8ab830a0c1e355bf81ce08b2adec56b0d0556ee3209592a8eb51d429d55b980ee00aaac6c89f117505860b08163060601b4ac655b78212090aadac4770919528e38094a2ab6719ac9474833870e0a0c419889f0645232e3e7879f070e232aad8c44b2b3d56be38384c0ab5b198c0e384b92632090aad5c17d044956a62bd85aaab4f069c93955a58f1a1f9a462c8c51309568e4838594ab431e2c3f348cb91961fc2acfc3772b3b11cc246559b8cc212e43cf85e50ae6170aaccc64328f9565e31e95910c3616aaacac3871181564e333867eab2318f433f52bf822a0d4a47fd2bf2841228e45188feab1f561c0fd558d808e02e2ac5c6dd04f156260738232ab0f211c42c558580a209daac1c81f0aa556063698278aaff190c96d557d8c8608caabdc07d264955e64228872a8df017c26e86f701424d8c25d53ef8d9653fa2fec58f0bfa4c9c01f88e329cd4926102939296bb2d840848b5c8d9f1b4c28bc04704f50f06280946e877f1b449f742cf8d9e1b4492441c580b604bc04d40c384a612444148827265a1d749ac935327c212ec16782c507820efc0e288330ff6145c061528780ea4a1aabbc6f7051155d6a7f813526e555ce0b68392a8bb01dca2e541b80ea506c0f755718d7e00cc4148827265a1d742fd826d295e10ec15a956caadf00cc09a93732a95001e0508007014555b6375805f295e1cb41c384652ad70c9c44f8832aad31baca585567813e20bc4a5939aaacb19a43fb556380f20e22a16d42d26b9358e2c98d62a2ab01dc8aa55618dd61c5aa08c6a72821557e01884e929cd55762788718aa7b1b7ca9e555b8cee159243dc2a90d920e6404d887b04d954c60289530a6d71b2c9b555598cde4a12aabc76b0725555636f8055068d554e02886dd077209f2aa8c9110b85) (ReplayFast.packedGroup 6 0x1b34b6087490d4a10a420f96c4a69b4d3406a56c5ad8a5b1e1a98296ad8b1c84b61c5692595559e37f95672b015b0620b86190f8e1f9ab5fc033005e382a1dcc05107715af600b86b6ad6f0ed4b5b8ee4a6cb01849b293f0ad731be43aa56b78df205e43948621083e1f14b52531fa63e134c2748f84a63f3d8426e8f68876b05e41da931f2d6e14a426583892d725aee27984eb1ed15ae66f184d11bbd5ade1da96b71bce13b46f556b7a98e0ed2aa5d54b09d613c47b2554b9bce138c6ef54c789e613c47ce531f876a132c76396b72d7213cc26f8e1d298e3ecc98f82af1e123934168954b2d1a59d2a63c2af0c56188430c86271e0e3e4435f954b0dca531ab5cd6b71d8e36fc6fa8dd30dca1afc15594c72a955ade1da821b043a259cb5b8ddf09ce37aab5bc21d0436259c2658ec7055e13ac26f8f612d6e4c7e214841f043a0864092931f27595ade7ba8429083e0d4c720831919890ed61da8edead6b016c72656b38eba253ab58c30f1ea15abe09d81351c355ab609a8e08aa8b0184aa256ab825e04d470056a982c64b2ab53c06b12ed5a963fb8754acc30aacaa55495895a00aa1dacec7043608741da94951b7e377c4b38dd30556552c9968945043a086c4b38dd305561c62a4acec7055e525470a8719026a00bc157894b105e001c04f81f700c2017c7508f6125be3c62a4acec7055e086c10b821d12ce525470586bf00661c644a2894b265a20bc1369661072a07c40fb81f91c0e380c9d0c0532741525615796a52a964cb4a4a56a5826a087410d8967055e5234017821b0432001c04f81f103ee017c74b96831df50ed61da8ec6a803018425d43b5ad4a0abca4696a5055e525c15780350d7a236c252935d0b0e0ed409a8007013e07c4b53805f042e3cd4a008e6cad4f5a9c1dac2171c0638a41da81af03e2081c050805d1c0d5a9e10b8219026a001c04f81f103ee0184b53960d035e0ed475c56a79cf24b7c73141ad8436085c02881acad4b1af46df803b2d4a0aac1528dd31bae5a9c46d935d1b8e554c6fc56a7a7d237f437388e4ad4b5a9437386eb1bfa4fa46eb56a580761af410d82170e2e51444a28dc725c24cb4252935d27de161c6fc8dd3076a01440d956a38e524de2b50c2a11dfd5a7e24b84990a1d277e10d86190c4e087479e949d1ce216b42c781f513c6277c015549d8436085c30c8627035a52740d5569d8bb64beab4dc6e70e2d5a661388302ad2f163447656959e9212647a084971e7a188430c86270f8e1f147ac85ab1eba175c2c685b916314fee10d821d27f55a4e2a78e3cad175a2c7a056918852107c10e82190df21bfc1a78124ad1f3d042a38f44ad173d142a48e3cacef1e2c2d7496b92d609aab32c4e91e9105e676381791dd1559e1f693ec9cab01740f9809a82f3395431586192cee05e29c8c0c1025603520bcc1791b9d388e76a84d11dc922ae268939a82f305e470448a780c2087410c8125069238343f5c2a30dee546a0bcc8ab1caa00b409a87eb1c46229c03081791f2a39447a8830f06923ca415186f70512546c44284d3265a3db413580551e153e5603086b9055e137cab3417980c2124409a82d5005a03047ca93911eda01540298f0b1d06094c154826b10f221f443f8809106e20bc069817901354e4609a84d325dd3e5635c82af09be1ba49c848a7805a3e5409a82d51f120abcb458829110a229c1b7830f2cca014c73c8f511c8a4f140e28f1d03e61c1498583d91d495a2e35c862b0436188430c8627043a4b84996826b1e0e259c7b0968789d6128a7cac62b0c321c0c99184f70a79388e31586190a7533d626584f12ac63e224b5c87f105e001a3f5c62b0c3214ec4b582a90d8a53fc43f882f11563954016821d04324ca43f59575287e018402f8e451c463c723f5c619082e1f1c3f582d508520c2467a84dd1f6e1f7c6894cf5882e0b5421483091f2a098c20b8619084a189c7c284e91ec2014c1dd8e790b5e0e642c88cf4ace359c47c084ef1f0959c626c84dd1f39598e25188df013d25ae4b582d50106105c21483092ce23e3465d4f0d843a0864711c349024925ae45586f905aa105c214830927da25ac1f6958092d71be49f6841708520c24310862727be4fa474b8f131e12176c2de81f707e62f92455c6190c563954310862712d610a420f8f0d069e22acb3182a9055e388c29e56798bb64be2b35d66b12b1388e00a8017084a189c02a8e231e15598e4558429083e3c341a786190c4218ac313896b1caa005400b84252cf2599424f9689055637bc711c6ff0da24fa435b87c70ee522ae214841f1e1a0d4c1878e55043a08644559687005a598cb458dbf0092011c70a8e231c161b0c1b793532d1b4cb4453568b85aa0dbc4538953265a50741359689ad1201540248dd2ad13377c0238f02acc718ac30c96771be922ae214841f1e1a0d3c1a9830f1caa00b4b388e2311561b149a9887d11520dbc214841f2cc60d4ab43c12702395a06750967f87b24eca455c02d0c56188430c86271c46382c78781352cfe0dbc45388ab12a620bca0e8f0300a639acb4280070136132c0309680ad0b086c10c81f103e63a5cb41c3d903c93c36b388f0d1d7d5a069d68f06acff1b8c38586ff1e0a3c2c03086b909be54e2b3ecdd31f1a0abc14b86ff1e153c36b3c96711e1a3e3415482ab052e)))) (q (q (ReplayFast.packedGroup 6 0x4fec1a780472cd20c0cb398cc50852107c1a78cf3082e107c1b3848d1a45229e1da862b0c32229c12e8cb90a6d06b62c3817f035a39f2b56d2d90945532ea659660ad535b847b05667808e599ab48ce1f05a23c2ab3ed3e92d392dee5bd8e14acdb1bfc9ee50e79db23b54532c5471dd525f60c0897c914f229c5324aa189f6558a532ca6508525b8c76c83b51d8e05e420f834d1542439cb3994a7292a00e4168967b2cc221f443f8837266259f4a42966cacfb4e44722804927f6516ab3dce51062a3ca2a4acefb062a38da873cec71542107c214834d14ca105cb718303076a439c3558a8705a23c14a2d9354a1cf0ed49aa8cb98436087424b804900552a8620f8429069a2994b7183b51d8e385c7068e011c160a7418a8499043608745508a6700552a863158619009214da532ced9114e299421488a70c5632e420b96e306063b641da8ec70c3214dc20f8429069a439c10d821d00924fec01586b115421d64b3953038a9238da550caa127b6299a873c21b043a1334534804927f600ac35887592ce62a1c16890e6914f105c21496e306060ed4763862b0c32382498185371ee2012475f82d1114d4c0e0bc83b50d9a5a449aa85070e4134ae214841f2d5932e63158619092e14da5bdc2d11e0529a62a48e4094cb152470048a7843608745318a6500550ed6214841f043a08645348b7b114e3e04b5b8fa7076a0d3c092854f1c910ed67638a69076a2decb6b86ff2d6e10a420f82972d520d4a3f5cf6100c2151c2a48f751c821ca437c875906921fac78c48a794d218ac10d8619043a229c65c967b1ba532e64538b7b1bc632e42a38df49973105c214826306063b1c0bc83b514d22decb6b86cd0e525b043a448a794d22decb388ec714d25abc1da8b7b2dae086c10e8cb91c2e229c15182a91c1a5b7470548a79d8e086c10e8d2b1c16259c98185471c4a15244538e009a5701840bc86cd0852105c13180330606027c41492e12a4e38542a38e250e521d246958e0d0a921bdca8d8e00997329a4b3e8ec72db60aa420b842904c60c0c10d821d14c6299465c949526a95b6e7638a69076a2decb6b81790c5610a420b86210c32189cb7283031e0e00bc36685471e1e1ca43a493551a565b6ab72ca692dc718ac10d8619043a59eab6ec9672db95b862a38f74adbb1434a33567d805e3b1c53483b516f65b5c315821b0c320874168967d104e4d64b3d96dcadbf3dd47448d632cba3f3ab6ec62b0c4218643138f0700c25b6c9ef93e91d2e24bc78956db80c23e3477d85490dee546c71b4d2b892e105c30c8d2b26f159f67638a69076a2decb6b967d00c2017c02e8f1d27be3a92b3ecec705a200bc53496af076a2decb6b809f013a0a8cb3e8f1d1e0a4f7ca988ea503e639e2b3ecec705460b4410d821d0a8e1524b6d89671df63c3cb3e83491c6d5b6e53493549d133c3ca988e88adb34f7c75a56d78c56086c30c821d1c3e5b5c16896d8adaf387c6f78fa11f125abc315821b0c320874b6b96d9acf63c2ab6bc06109b200bc10e82190552151c04f95751f8220a4343883527223944a8d812506923ca2b6ac4ef1f592dee1da8b7b1dc95b4e3c18772ad8b0974b554b7b96f629a4310862712764b7c9f485db2c9249e2b61d6c31ed213947ce56c389d213bc7b256b18f8a176ab55c6cd084a189c39486b70f8e1f143b9567b92ce14daa14c09f26ee4f0a7a8c05f28524f0a777cfa709ca3dd25bdca690c5618645bd85369a571e0c3f34cf5814633060fc8f2496f724ec25b8a69076a3b1c214821b082e087470f8def1f423ca401781350546017c6608fc11a563db44b383031e160b445bd815f19ea55d4343951a9a57017c1518135005e139404f8829104e4b843ae84a30d0e250414496b11ca1330602f82a3026a00bc10d821d062e4f0c443888b115220bc1b7809f05a2139478589671ed930ce2748fac94d30ed477296b71d8e05e421484170d9a59ec1818a691b7e30ccb628de31bea1bbc10e821b12ce377c01d8429083e153c6f58dc31ea20d3c9f683bd19821f146fe4cc18e42132c2dc8cbd8f461f1c6fc4c339bea087410d89670852107c37f86fd0df64fec6eb834f00a20c5c6e38dfd1bc6377c31086190c4e37ac2eb85ad0b1e16e46954a699d8e3bbc21496b7083e0d4c53486ff0dfa59ccb6682a3198929a6b618ec71dde5aac21496b7083e0d4c10e821b082e59ec18189672606096c0bc86cd042e186431396c5052e59cc534802b04e201442d696cd0546017c6198cbd013e330441381830eba3a24a958e2e94d359cc53482a32d9b3cc478e96cb8a9e38e2b62c4fd0e415b0e10e821b082e10a4b3d830312ce05e436684cb2a2a4c7a777c417085259ec18196b7083e3bbc26594672d5b0d3c7a85303805e00d470a4eef843a086c20b84292cf60c0c4b396b71d9e00d498196ad11d64b843e395312d923bbab56ceeb2a2e3b54377821b043250042db81e71d2a16ec76f5303843a086c4b38429083e0864092834f28ce0fcc98148ed8b1e23b2b3dcec72d8a5ab4b5b81792d8a5b0c3668429083e59eca36834eacf75adc763967b1ea25b2ab61c5692d865b32b68cb8d172a5b3e1ae8b84ad9b3b1cb558429083e0d4cb65cb8d269259cab64cd6327ca39fab62d6b71bea10a420f96c5069e3d446e1854f2652378ab62d6b702f2) (q (ReplayFast.packedGroup 6 0x87442a4e679e620a7c7874c119cce30446f7568b80960572405c80b283d5456a8a96ad0a9e599e72882ad1c6d5456382833727cd517e75782ad1d2d513638293e6a7b70bd43a44e679cce3ca414f8f0a9ccf0a9c1568efa9973153c6fa4c119bae0a846e949df843a086419a811a91db0814059485585f603d20d6c6d9060209ea0b0d68d2d6e153c7d340af8c42189c0b081f10416082460881ad04ba4fa465c85db13be02bc94a8e231d2a3b5476f8e671d9e3bd403488ec815f097465c82090416086c10e84cb015e4fec01593ed09320ef474a8ed51cce01a47678edf0b7621524efc6ff07e64fb20d6c1610412188431381ad13be5ac41e04f718f86176a0d6cc11035a39e69658d7f828e05340bc41ad9822058410484290c42107c4ef8d7f016202bc9fd8b6d035a1f141fd87f707021d541ab41ad96da4fec31086270bb210a420f8425069a1d643e281ac9aff35fc05693fb27b935fe3668429083e02dc021817928420d5c1fd838098230584104806d00e201cc60889df9afe277c7828ebe9823188431385d90852107c21293ef0f8a0d5c0d6c3e7035a5b346088e451f323e447c2831f078616f468e4c11883e188499b8eeb0a9e393472f85bb078634743a68d6e835b38c47b88ea482c3058473c81ad00da01c4039806f1d323a747188ea5054a4f6a0d6ce7902c2086c10c8179008602e49fd944d035a3a540f381e507ba30420d6c1ad01123a5c74e82ab1d5d51361809666a7b73abc9f78f718a9e3ad273ccf0502c2086c10c8e9500de079c0f283dd07b23afc73c89de9e0b011cb804e798c42189c60888a70bad304631086270a02175a453c6cd2a2905860b080450092229a5c4c5491c65229e7338ecf0c32189c2d68edf0b1e07d460a42978c42189c0db85d90c3216b476a8c111dbd05860db862b0c3239e40b0829712be229c05c945f0a6e18843138507197213ec2ec825d13be45d25b6c21b043a1abc358802a914f01cc03881611cf2229c75f89df9d860a8477248a7a7de439a14bc1611cf22db414b806d00e201cc0d688a7036e188431385d9293a5bfc14e9174914f4fbc039806d17110a5e5b681611cf206dc3108627017202cc4538147052e06b428085d9293a5bfc8ba829d13be3d2214bd3fb0852086c310841f043a09749f4829700560d4c35796a496db058473c8f05017232e412e8b6c9e0b06dc310862700da01c403981ad27de1f142f0917517120a7479096b71c712e267a296b71c7906b67b881ac96db141c9ed81ad9e9a5a8478a41619cf21b6405e827d2e0209ec1d8830102f201c40b081ad1afd2d863808758835b186431385070b5e579a0b0c30102f201b4039841f085201c41a683b5076202f410b86190c4e16cc782944d27de0584b3980a916da2e245b096c1035951360bc80711afd3c160bc806d00e65a2a0b0c429082e058405d4e799e0a05540ac8179015201c4a2686d904fa0ec473c544d882e18649bd8d7f0d9a1c843e386a50fce1d2273ccf0502aa05640bc807300e2053c29486190c4e1b6405e827d0b6605e402c81b70c42189c2ec96ff04aa3b7c1ca8c111c8a3d8473c8e1701825322608ce6718223b3a782c529036e188430c8627017602cc265850909fe016403680710bb252742d696ff1e0a1b64b80827b060251347b68e831f1230447d6544d84aa1bac1528e3d1c223d247a0944d1ce13c1631386190b5a18840db85d92e065c147828c111e120a847d64f059f120a8478257059e060a847b657039d060a84735570185ea5842b7fc6270c3216b431081b70bb23c9478e8f191cda30462dd858f03ea3042b7ec8df287954fe36e953eadf72374b7cc30f2df10efe37e83beadf31d7414456f7805e50fc060883b9076209ab7aca0301a22a1a945d28b26a55bce0aa96f1808602dab77c21b043a097403f802aaddb1b2c0209373a6e64d4aaa7c3352a9d5bae14f809eacfb4f7c37f86210c4e01fcb3e56e980f60f6499a483b84aa20ec3ae8289050e042c34781c31011550e14f84f10dd6550ab73c66504815b9635c82a70e29553e10e821900ee0492aa5d54b2a9e3d92b71cf451f4e4f0c79056e19f225b7675a8f311c163ecab6dcf5505463cc2b6bcf4d09be3d02b60d6b72d19543e03f950eaa7713c435f82ad2a755ade2a596af8a923e42b56cf0f055a3f02b46c62b0c4218643138e490f36151c7224d7f9d8e3b941528ec29acf359c78a82af1e51359e15182a71e9934a66948d7f06c23c541418d66acd35984b46836ea7df007400f86f92d554d9e18b9367278500360068186a77b1c0c9f353318e0a5b12796c7af0bad382e0fb85bb28dd0ed60bc8ec71c1204ac09a8e3300da373a0bcc179114e14a41da43eb80821b2cb5693ee876b5abcb3488a7076a3b1c214841707d6096c12e83031ee2298c5bd8e0b05a23cb412e8e0d083e595c700831514cd382e10b89fd0d56096c70580d1133215a499196b714e50fae1da83eb008a00b4b578ec72d8238247678e672cc221fc99893bd1dbd5b060238ebe87d75abc1da8ec7043608740158a8105560a94b6080b30d420faab60d6af1d8e087410d802b15021a8445383b50ad20a9415583eb01715ade2688f0487d74fec75f8ec304fa0fac9f64e239c463b3ab57cee52cd3229c1da8ec702f210a420b841f0d9a142439086f90dfe) (ReplayFast.packedGroup 6 0x382212bc17900f201fc03e801d010a3ba478a8e3d1e9a384474e8f450dd600bc278951f287e3d544148827105e1ca438192e10eba252ca4293b71e7a3d7449c94871eb1070e3818758815f3c8418a8e48810b3ba404280af25f2359c0e181ad02f201fc05792f903861b640d68179001e09ec161827d0762359c03b807b00b20ed412b82af1d06387c7578e51006207cc0608f890a923e8429480d5263e20d4af24257815e4be46b381c3035a05e403b86d9001e09ec161827d076201ec02c83b52dae38f47388e111d3a030401881f3013a20a441a80d48387070c7a682ad1dfd070e15782a91e1502be3e28819038606b40bc800f0d9a09f40578dcf0f4a3d741518f3927de1bfc1f68256903302bc0e181ad1b9e05e403d807d00ea4fbcb6d88190a9e3d041518f1c903338f41518e3890130fb41fc81e88f4b1e94212841f0dfe0f9c31086f9266e070c36681ad02f2003c13e80af1b9e1bfc1d995310df25b6c214841f069e1bf430c86270e3a0fdc2d795e7263e1fbc69447a5838606b40bc800f29da1b3413e801f04b6109431383b30ee61cfc35b42578852107c03b8353052906b602681ac838702bc0e186ff04ae374c9ef80af1b96188431387c70f8a176c6fc8dfd015e37ac2de86210c324f7440487a51bcd202626584fd0a06378c6ef8069125e01049e74257815e070c37f862b0c421864313825727be3a5c02e87c70f8a176c7848f111e2607dc2de93dd0996202427e85031e0e5a5c78148099e12188430c91770f4b19ec33b8dae84af0aa412b81d90ef310a420f944b2baa4fa20ecc41f0c42095c3fc8f5527be3a7412986ff04ba1b3421286271eba59f43e386ed0fde3d042f08f590ee612442e087610d92076212bc6ff04ba5a54b5541d98f422d0439186b683873e3478a8eff053e376a042cee9010a070c0ec82571d7e0a7c7614257883e1f1412b874b03b21b34214970105ea013412c827907ee0e0c1bd835702a24d5212bc621083e095c39486f92d49095e0ec81c30d9a3cc47338fb31fa60a7cb8082f504b23a2401682791eea59741ca84e91f9e212cb6f41d98f8a59f40ec88091f2202bcb3687791f6618acaa786190c42189c3cd84cb0386095cb5f87a503ee5b62404d315003e4cc23d2c05b1c4a3f4c094950727b1095eb80800f2d4107663e286210dfe189c10c8257093201fca0692fb2dde176c0ec967e84af4f7c31386210bae070c20f874b266e095c3d28f851f323a942de81f70fde35bc1f98c1e8f4b553cb3684cb0f8e095c2a78e5f1c62396c3f787610f491de63bc81570a6214323bcc855009e14b428642578dfe553c1de940d052a0cdc12b87790f8a397c2a78f988ef31f147e94257aa9e18ac31083bd281a1bfc14a833727da003cb80807b00b259b426581c3083e18643138799266e095c3cd8fb31e1e3ad47c881f727e200cc4788831013a049c09488551c49095e37f83bd27da01eca0687ef0c42189c2ec877904ae3e142de8db28ef338c42a78ea484af17046d941c3815e070caa786ff1b86095c1de940d27da378c9f78cb884af02bc3e28dfd03861f1c6fc87610c424f7c6e586270bb659b4265954f04ae01fc9f78de31bea1fbc3d242579b861bfc97d93d71bea153c6f141c3815e070c6e58dd71bd6188420f84250c4e1f142ed83e71bfa0f0c2de8d6c838702bc6eb8257015e37ac10d82190f8a54c41038dfd1ba61bd43bc83bd1012377ca4e81c30082003c0f385b71979202610d821700a60fb40d547798c42189c10c930903d201f42eb4257815e37ac20b8619084a189c6e3825704b2374c3e383bb1bf216bc2c883991aa1096602a970084af02bc6ef87c7038602bc6f58dc70b1e00fc2478dd704aa1b346fc86c726ba237447189650f8a37f437a8761283e1de494483990fba1c8c9ed8dd2838702bc6f584cb099e229c6f140859dd202bc10d821913be098c36c970105ea0144b2e800f005a09e41ca808503865a246f78deb1b8e37e435e84e729ce163c471884f264e2594a0b941f1b961d846fe83dd03ca07bc0f8932a83873b941538ec2810b3ba44ef86d905ea09e41ca965d2e02015402885b1005a003c026826306b202bc310841f0c4e5ac4aa793e9262a4cdc2ed880904ae02147288e4d1c5e396c72096bb03864f9212bceaf1d42398c7558ebd1d721af4aaf858f0ec22482107c9650efd021602d80851f5a3da470e8e7f1f6e5aec09481f327d65b22042c0850b7a3f1c7be8e910d7a557c0e1d2e7282d021610782170432021412b8259151e285c5248b3b088208e43e7960a810b070c74880851c59070e02d85b104322c547418e8d1cea380cb5d86e727ca16343d1848f0182239c65281c310312c560428e1f1c523854b5d93e510971d84405408583ee016c09480c129923db47bc96bb2826021404e48098c42189c2ed802d2d1237ac6e38dbf1b96370c6fe848f282e163c0b380c100c616f44258b151011277e05789df1b9d4be60578dce93bf02bc60896ad13be01fc7c480772a29277e0578c112d62517cb568f0b00663eb40fb805d0c42189c9f48fc70bb6277c97c8827013a132c26e92951f114be69ac93f125f23e224efc0af18225ab409389df2cce04a40988e1f0a5a3e82b58c21b0c42189c10c807b261a0f6496f85d703dd5ab61568ebead430bd4ab34855842e))) (q (ReplayFast.packedGroup 6 0x30ce2968ee8983f095c3d284992dde012c1f28ee9183e14b473e4c1f810a1e9412b83e51dd232dc24c96ef0096013435e8cbd00fe027c051805b03f25ad47868a8fa86a292631586210c32189c3cd88191f4d0f963d28257010a2924547800f009e012c0268c1f18660f947868ca50d7a1c6465ec00f043225144a592e1265a20bc252809f014601740f88cb92cfe398a65cccb92d09329610c8f031cea1afc7ba86e50e2a252c41780a31caa07c4b4043e5801e013c619804d009612640428ee907ca3c0c73a8e410d7e016c04f8829105e4cb44a5826d0e2a0e6437386e51ef23df46528f7487cb003c6198085269e086447392e11062251404f80a3277e016c02e81f10dce38c472f83e5276532e60c0826c994b1ca43b386d526f130ce10c8127027604c49c28e3c983f2a3c0078c1f024e04ec098931a983f095c547804b1492021460f809f0146017c6608e6c983f095c547804d0096013c00a8a490f4a0214417894b183e30cc02f9542986720bc4a5882925c212640428ee91e32248473687290e06358c9df8f350dce1b5479c87670d6d307e7818efb17171af4ab04a8f94921e9424c8257010a3ba410d821d2dde14c45c58c33194a027c414882725c21d7460f934f1e063c6412d894f005601e45474ca58436087402c805f0056096c77d4c3384ae29245c587a509325bbc0428ca518652e2e7748217043a049c09d80f517164b6460f4ca59dd214c40428829105e4b844a5934f2ad23c62619c09f162b017c7614a4984ae2dec77447a584ae3ba43d28a49162a2dee01a85311d9d2d065bb8ee8962b02147748217043a2d046198b15024e14b407a8ca505860c044738b7b22ed2c5661980851dd22c54030809f196f20a49708ca593be2dda619c085027630cc414809f00c23b52619d2e118664d3c7674c338a623ba25a0cee9010a003c027804b009a03945a092e113be3d845bb8f03027655125a0cb410436086441488eb013e028409781f11daa1ba425d85b72596079c71781f31c612d0610e821900c2017c02d8f1d1c8a0d2408d4a49810a3ba47a080611682292404f882925c2307e29685311e8a4d3c79e4b8b810a3ba416183010bf63bfa5a0cee91492049c0428ee9042e08745a0852d01ea14c47a282c306023cf49a78eff11ce2dee19985fa9683013c79e86e9010a3ba429692cf1e891e9612b8ee90f4a2d047aa852d2d1d2d06774813b168214b47d34b419dd22ddc0428035286a2cee35e94b4962b3ba42968f808f4b095c042821b04321e945a08b151f222ceca1a894b105e027c051805900ba07c4b418ea496772cec7744b15810a3ba4030809f105220bc970894b16f6277c58a4b7b810a3ba42a3943516ef14b42988f6496830974774821b043a00b401a8b151676153c54780770056125c29685471ec92cee2988f60962b14c47ba4a8f8a62390240cc14b25951e9612b8429083e0d3c3d28f411eaa153c40c8e3c949300d42988f3c90330864b47814b02411e963d282571dd6017c77489770d7a14b429896a91ec91e9612b8ee91e3a3cc429685471e41095e0428ee902f20ed402c82570f4a01dc03a8a8f10322c545248e0d1e3a3a6401786e9013e209c9ac943b1e49292604281790f4a01dc5478ee904ae206458a8075167600bc7088e1714923894b5386bb0f8638a259dc17900ea01641da8085013e209c3ae94af16760c5c7a08e9d1c163d2259dc179010a01dc03a96e0962b05e402c83b51e9a387c7948fc1005e50a2547c2571dd220643d28ee90e5205e403a807704ae01641da8085151e2c5470b8f1d1d4a00bc04f88270eba52bc9db830f16c23e6258ac085076a05e402c82570f4a01dc03a8ee90e522a3c7048ee90e520214017809f104e1d749ac8b151d3252bc1878b611d7a4d947554b158dd23ba4394892f28763c94a57830f16c23eea547cf891c3e3ca4757802f0dee24dc04f8fc7104e5be45b04a499c3e381c7068e2d09be24da50bc8130c42107c3fb49df8d7a128a49cc6f7128121569819176903320647c484f109d63e042948f609033137c26e8fac8f4b02141da808302b62e0a12bc3b502f2020c042807904ae057c5c1425782f201fc12b841f00f210a41a68059010a3ba49de85290f4a3ca477d8f151c1a206478c47a582f201643d28f551f823c3c7128f75103313acab747a5ad7e4dec0bc8059076a1e94445882f013e206418f8cb710aa2dec275969090ab3d342758f3c8f4b1bc49e18289063e38f212bc41f02f201e4214807f069a01640428ee904ae4ef429487a51eaa3cf478a8e3d1e9a3844275951c8f4b021442a87a51cae394471c94811c811e963d28827105e1d744a58921129e54ac7e049219e523cc4a1a8f1890ab3ba429496bb109730cc7b648199ca213ac7204257810605e403f841f00f210a41a683b502be095c40c94c72daa3e8240cc07900fa01fc02c80851032387c7578e511e5259ecb7b4819810a016403f807d00f220ec10c88192ce62ddc5c384bf1716212c71c8e311cae38040df802f1ea1212e3d2854b104e5acc798483b9c923aa470d8f210f4a00bc06083151075206600e8ee90e521b6400f87030d6e01e403e807f00b2021440c8e391c623804375802f013e209c417875d12964edc38a8e5f0d761d9c72d481980fe02143d288270eba4f1476147a5a87e) (q (ReplayFast.packedGroup 6 0x14c46198eef1db213942a58e4080b33b1c0ec8ee904ae10a420f805902be1264b7784fd2a2e0d349de96731a4d016602c815f82c23b5202cc15f03b2021477484992dde14c402c84252596049c58a8ecf09325bbc10e821b0056096c25d8035013e20a4970951b0d0e128a212c49903b25bbc212805f00b638e2212c41f09320764b778429069a3b1c10e821b00b200ac12d8b6d02be095c77485310dfa02143ac842480b3057c12b8ee90a6212640ec96ef1d8e0214214841f00b201e41a68767035a10923b3c6fd27cd109642a84250ece3d94b7180352cdd109678784251ee91d9e25d93c3111620bc04f854b006a390225dcefb1e321096019892082bf058476381d9010a05e41da815f00b2007c7c096ef00fa01e441d415f82f2007400f83b51d8e076477482570d9a020c214841f0976109437e96ef00f20d340af8b872ce61ca43ab88190d6d10960bc8059076a05847638257010a3ba470b93ef005e027c413875d084912ee9aa817900b20ed40b08257010a13e470b8f85005e027c41589012ab5109602c8f9127863c7403b96c082c3095c0b0802f00621094b5f95311c0510967748b7b02c33ba4212852d0976109425b8ec703b202143b381611dd206b412e821b043a086403b93850056049c24b8a6500c2021404f882925c23d94a9391768ecf0184214841f04320d3c3b38121024e027c413875d12811d9e25b968d2d821d9c79044bb884a3b1c77482570d9a021439486f909761d2429682c306021e9477485310a5a1be43948061010a1d6418787eb06922154b76894f94d23d9242ac13b19491fae77485310a5a018404287eb02763c845bb9577256a549a3f5c061013e5bb44138f190eba55da3d2c06122ee04ec04f88270eba15243ac8e37061e0d24abb8efa8977095c37c8ee90e5210940308ec703b21b340428429083e12ec34887a5024e027c414882725c21d743ac830f2aee253c1a69379142e559c29687eb2a4e21523f5c4971dd21b3439486f90d2212dc3f54a17892e01840428ee903b210943d2812705860c0476796ed1d7d1fae3f58f64929f0d2476147a5842e08743a380f48d23007c9bf44bb8df21ca435986b50f491096774825703b212ec0bc801d0d9a1be400f87290d6e109431386910ee61e1c3c1827d26f61d22348c01d0d9a1be400f93f48977018404283b5013e209c3ae882902f2124476382570c56188430c8627142e253c03d84bb0d0e1a443778e250f363ad4aba80c10ff6059c74444bb80c2027c41393590976292475a85bb1f6529262a78e310b76393250bc061076a027c41393590eba05e403b8075142e12ec52493c31d3216ec7924a4982f201dc03a96dc942f1bbc37b8f30929f12dcb6696732aed250677593c31d852066310841f17ed1de60428ee9042e087407a82c306023bfc36583e589464b649a941d9801e05e402783e51e7a5994007817907ca013477f82571dd207641f289411e82003c0bc804f1e7a013477f86cb009639c40168257010a3ba440c8f151e8a017c3bc8f552a3e38f49658127013e20a4970955f1e911de637e800f0ef205e24a0c00f02f20f940268eff1dd2095c36681d912823d54695969283b34fa40ec43e5801e095c214841f129e1bfc50b96c7001e05e41f28a17149208649c24a498296439a50bc257129e1bfc00781791dd21de636687290ef1253e4a783e5001e05e477482570d9a25040078f1d1e6234acb65494f87ca003c0bc804f04ae0214774828100be4c7c4a78d2b2ce6285c413875d27860a2437b8f90942f00b404f812f1c65253e00781790d9a250639486f90ef31de43948015002e1e9620b8619142e1d523b3c05f050204bc04f88270eba4f0cb5796e287cb003c0bc82571dd20f9440c805f0dfa0134025804f005a005400780171dd21b3404296c30ece1e947358e7d0276248604f882925c2549a3d2c04f2d86017c0168085124220a441392e10eba4f0c251804d010a3ba434386cb05123c3c18787a49243027ca1e813b1f391e9600a80170d9a105c30c87290eae285c3bcc0f10e911d9eb61805f010a3ba473a8f031eca3da43d2813b287a3d4443d88271eea3de43ae87290d6e1d9c7be86f51282546c72043e584ae1de41f2484b90962d8c0bf8b6e9097060c0c08b5a8ef3189c00786fd002e3ba431093df2d8a1de4b3c43e587ca095c0078179009a012c027802d010a3ba478c8e6d1df61b2c40c8f21027633d441492e129ce3c9240cc6fd09fa4f723d2c1f91ed10f96007942704af3ba412b83e50a625aec1f282571dd214c442543e59dca095c77483e50f4a00d45bb47a584ae0f945a083e50f4a095c0428ee9151e206402c80790a5a3d144a78f2090332a3c1f287a504ae3ba449088191e42017c52448198852107c9de8819069929263758a48929f3924097966f129d29260428ee90852107c9de951b0699248654786bd093e0f9412b8085124230cc7a24921983e59cc524805b124232de097809e9243209c417875d129652bc4904a499c72292402f8976983f020c07b92cb1492049c0a586e51e42017caa54a8f87ca1e9424c825700fe5bbc0258c1f024e3b1c0978a8f259638ba547ccb7024e1264b77804d00fe1af4042812f14922a3c372894512964f24996882f0b1e32e405092cb2d6932de03f8f0d18663d14652c12f1c91) (ReplayFast.packedGroup 6 0x33a404980cf027a03dc081949119553926636863b16fa08947248da89cdb1d4c35b488f86da33a2158c44d07da0fe421c8c2119d235c41b6809308ba121c46788d111aa49fc44d8847111e39b469a83810506398c1588cab04c64bac182874b05660c8a736c7d7090239b4636863b16fa08946d48e7182ee1e4c7224e6d856e113410b80f325360e941854b818c922e02735c2bb0e65399e22980f30611398e08081bd0475397e3a592ea9cb70134a694d29889e34a272bc1c70cbe08fa72ac6230a69394631d963c9c9b12ac3704e4982ee391625485b08f6b0c1c18582b707011eae3d587b50d6d390622792729c7b119cad64e39855255d243dc03d10f50f3626883cc830f00f40c3476789e61d9a71bc50928d938c637596e49c5b085cb2a496b807225aa714c43b2bdd3896155956e9c470104a724e1f8e16548270ec6e92a05386e27193829c2f138c9e64e1580ca5472708c011273929a623a8a6894cf194c5334e0d8dca527a703c6bb2d3502be36480ae9c070d94b67497d887e25f2700c65f2cbd37f60188e549bf304ac9774df588aa571a6f7c43d2b55001e01780068a7f13cc29f4deb8da254926f3c06929bd378e15695449bbf0544a594ddb80be54d26ebc0392a4d374e02094dc9b9f00fca7343d382e20f4a10ac06528fd05a610a81688e4f1f4c3934a1788a2285a4cdc4431335372e03b95368c5701cc3154dc78082549a6e1c06b2aed36fe36e965c859f1b341674d7f89d24f926b1c03f1ac5174e38185d29adf081cb064d6780de4922695c4532b1134a632495a699eb1904aee4cc3809a538a660c2a5278924fe025893e925f01a44974cbd88ea4ec2494c2171251093e10c824e8f37112411844058db210121d6c3ad0f3532e624c96ee994b0154a6a4c7788965892619c64f2c55307e03f929497ef01549cb4b9b88ea58fa5c4c66b0cfd2e069398233018a4c025bec63702fe110c1124b7b8cd211f43fb4b77886a0dac2434b758c7258f25b7c7930b5d2d8e073961296bf03a4a044b5b8c2e08d25a0c1bd24dd25264a4823e962b0904abc8142801b030401b800c951f197c0df823e87ff0ffc2434a6986f21232533c5e3253d299633884830fed29263c995de942f1e343f2499f869e0d4c06295b8933718ec113494f8b7242fa4a0c64d046524863a387e890ab1eb49f9483b890651aa415c45d090d20661ae8486880b0134180827e879b00d435e926b0dd21af49cd8035128a250c9709359094a179ca0043cb879a10141e547eb8cb615ccb2185c48f4b00cc35f926a830f16441cc81868f3705b4aab477980be52ba3b3c6bd11ca4f92315c4ff2de512ee36c82ff04f51096970932d26d5095e283942283b3076412b82af054e43aa12bd0f1054643b20eccfeb1fda0a947fb41799fd60a747f44161a1c243ac14f8fec82bf1c0c3aa40af873209b2055d44f051102a603a812480b301646e780ab015201b46bf40a99dd202a40bc807302be3ba4054817900e602bc7c28e4d1ed214a42a48f9c815f3ba4054817900e201bc03980af0a520582057c6210c4e176420f8429069a02140ec8f81015e3aa42dd8cc283b33ba426a84ed1c8a3e249f7854b1f2105e626587a502f24fec2968531264607647c28f8109c23d820ecc1d91ed213547b241d9899e13347ce41619d9e057e76f84cf1da902a605580851dd202a40bc852d0f4a086c10e815f00561264315415f883e0974b2b8a671d8638cc18a8ec6815310a4310841f0c4e086403980a900e201bc053834d0bb232fc63b81d881571e940428ee90436085c10e815f099602ac0bc852d01ea1e6c29882c30ece095c12e802b1cf205844cd4257815605e410c9385015605e43d28ee90f36057c26585310ece087410b80f5058614b404284290436107c1a6816104ae52544ce899f0055095e042815f09963ba43d280ab02f214b43cd8531043a085c07a82c30ece058410d8779093226bc0154161884a0f9412b40ab82be132c3d280851dd21884313807300e202ac036806f0bb212ec1da81610f3614c43bc91748977107c214834d04322df45af8b75170206fc0ecc7eb1d39057e0428ee90852188420f862703b205e41da807300e201b4037834d0bb2057c5be88191e9a3d0474e8f49097616ec5cd4819810a07640bc83b5083e01c4214806d069a2df40af80731dd259ec25d8b7e8fd73a6418a8e308977388c29480af09ae13b47c2415f83b205e40428ee927de12ec039815e897705e4036841f00e210a41a69673097507663d28ee90c42189c296879b0a621fac9fd807300e201b403785d922ea1de471186f903b11de610e821701ea0b0c04283e50ef11fae3d287eb016d0f9636583e48fd71e94774821d042e03d439f852d00e601c4036935103b11e96007804302f11e6e10b821d060203d23bcc94f1ec10f9602083e48ecf3bfc79e80410ef102be0578f448c573b645c48ed489770ed45be41d983b218ac31086190c4e3e9c7c885490f350766214841f069e0762212cf650266390212bd177026638da0afcf411eaa01b4b4940599dd201640af931f0a5259c20ecc21902425b04b46854f1f01058629683b482bf095c02c815f02f201f437e84cb0c42189c3e285db0981057e02c8ee90a62095c0af95172d85057e774849903b25bbc12b8429083e0d343b380591dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x41c2a9ac10314a554ae012801701e9549e332846f047d549623796e6aa43524c23f952109194c7e23f931eaa430cf4975531fa63e04640378248aa3b062c243551b90c62ddaa8ac127037a024c89e929f203904f661093f3027954366fd87df1be5541e25e8510a8730af406f9438aa072114b2653f39842024c674413d99d232ac23381bd295e040c438813d0986033ca7393f29cff39fc6c754e78c9a05dc11a413d827a55e411d54e5898621c2a71c57b29bf12a497e54dd8daa1d2280bc093202d535612f825d069d534eaec83c4a9931b643a454c78f3e1fc2a5ac57b0c8a12a42d554b3a90e01ec1a654af88ce3a0a757c7d91d5d5276674949586d2343aa43c353069a1c149f654819f8231b24adc64512b551fe813901b05424062a36c00f023d51ae228878d28c3192c3f3545f802202caa2bc0c92a81513e3278217289e47e2a29c64b0fd2513e39d8fd29e9b06dc7a6543f90e23b6626181fe9c2334a422782170c9a52f44948e111db23902750c1271d4150a623e9604a84f1e34619541f83fe05dc8f15417a4fe38029bdc65f0bce4dea207c875081d504e43884c303f5501e03a81e4a8030ad416d53f58cde09429f9c09303f54fbe32d92e9121e155c30485c6a7d7191429a53e98cde078c1284caf88d611b46574c6f9a22034463753e58c4a185c2d653db90ce225c16f53d7912e0b6a9e7c6712541252632f8948a77f04140a05203ab0e080a8f4c639277d223e4478d8ea3bf1e34958502fa05e47a49019050a05f40bc15382ad23bd4f362338b14a79325544a353c58c7210dc9dfc17f04493f4e3ea8a6525d619c43808fd2a6ab11341d29354a05f40bc150903aa76f05fcaf953af8e0a1d5a0f0c66f03c209429cec3631a694e5e09090b6a7071d3486c537f88864a6280bc79f0382405a9bdc57312910ac6158936b87ee363a9b2c6210bb14d56177842ea6a307048a35337849a01d4942531f81664c7c022822ca663186c126532ba306432c18f91a0a63f010c0594b5b889a3a3417983b116b54c6e2dc8558a607110cac79298a5f322d44304685a7ce1a1297bc5852cb14bbe03781eaa5cf575cb1187f4a5b30d4c1a68705259f01c49f650a3a146413c09490ee856312141584857916a215a873c48121cd4b2e3d88a64a53f4ecca674f3988fe4a6a1e3c5e7253d0c861e3840b06420c8c07b87ef1e7209421e3c3c5078e06dc3f7825101ee0ca295ac1bd07914aae0db824ca53b19948ca5295ac464bdc99a807b0bb9050e2b0814285630ac43f6885aa38305dc8e052938c8a4a0a158cdb507f230841ca81270562367c2b780bb012a15848114c0b8126025c605496d8ce2120c4b64ceb99d635ca937c67125d6299412692850e961e640db80f72525492622895a49d6b3a7475a51c1819e088a200c401090d43c63a98122a1cf1d4c3a88efaa1c31ec40f687e69fdb040c7b44fd3a542204a7e7c709069d3f1e9b88e829f83343c5ba8da89f7710741854fb79e52121a675cceb050634da7d9c06d00ea08327d6d27f1f413e9ea0685dc8317233c0c2d27f1d05000e0c5800303093e862308e829f3b184c311853c9f3309847814f918c2257aa7c6c7db057610ba755c6651d552086243882102853e260e894609f0b01b405b4f819a1e39446364f7d81e608b27bcc5611b3d3dd63cc8a649edb120c07b94909ed34aac4394f658cc6071c7b0cf59097218242e54f5d839657427acc5610972154a7aac46b04813d4610d838b25350f3e190840b079d3c4608c8f109e9b03dc41d4f498ec2202a7a2d285018a3a627a0c671251d3cf694280c91d31064e0c981a300553ce60db83ca9e6b198c8ca4c8788be11846434f3183d60932511ca2310a925b64b6807729213ca64678f25a4fe461a790c69b280d3c76067899a9e331d147264f15823a0d5a789c4ab0a1d3c4608b802a9e1f063c0154f0d8a2214a42874f0b849a261c0f5480b9016358a784cb4716861ada3c3c38d0f0e1322783c7af28a53c0e1c5802a9dff1d14139871f0f22393277dc44d25364ae41c686b68563355c1588db69cab19142548e550b553bbe8c3846b2c113b964238e509dbf033c11a4ed9832600aa410c82111ad3b561a78eb906a53b3e8e0917705424622761d0c9218e0a8486a4c9588c2117464a4ebd809a53b275cc07727d93ad686390d5055a0a847f383a721911a4634886b7004a047a757c38d085d3aae08082409d53071c11d487d92aa21f2750c12121963a760828103190d3a6612692851d2f01d408f4e91a502121a746c44d074a5432744c6710906299412692850f5e01d4a2b4e75804207aa158c2b11b1d398e29682328edb1db435b4e498a264ebc28543a780e24cd2158c3a705610ea615b844d00b24a7418143a7911e0fb41fc8735087230846b88ce908ba021424388cf11a2235493f889b116a211c42283a91a6a0e9c73a43a99cc60a0c6558a6525d61e643a583c708160c8a1d3c44d0fae120494d83a9074e3a241168e489d13033c4cd80f318d93a0e0818663048139fe1b58d0e9cfb29945b092ea9cbf0e9421742b187f20fb41588e5e9cf319c424193369ceb343c7288c6d089e39d272fc88f087230846878ce91ae2117424388cf11a2235493f889b108e21147288c6d089e39d469a82b50506398c1918e5f195539d632682330902) (ReplayFast.packedGroup 6 0xc8423b835507f607a40da837325ce049c5618e9d024242dc86490dd0786434c2de8d6a958706d41b98ce907e24a3c3e2812702423ad2552c393085d1d0e3a187890fc9294e5298ac3154a2b84597846b254d4a3e19081b506e6049c96583fb1d113ae67888b609cff120c75c94908efb562cb0387e2836b06d40938ce9070639fc158877d2cbe09e48b9928f1a1d514e2308b14944708643eb92b928a506d619084770efa112c2468d0f0642049c674837d07e20ac43be844b29ce11dc3eb955b04ca3afc95c8a230fea1fdc19887530ea21844217961d0fce5a343b581b494470c843eb877d089611dc1588ce929ce556c1328ebf257254ac84980d10fd21cec3a08a22aa570c843eb877d089611dc15894e71d7e4ae4093952b0fd2525639d9670a54f0e1caba4c6f82e21dba3bec127292a39fc1c182b119d21df46888c6f1ab2425413295868efb343ca4a8e7f0efa31b467482b12bca4a3e1328d568efb0c849758a65292a1df415884830ce208643eb9493251e09341a181cb08b24a9a3b7c76f0725561e9d19172aa3b0e1ca8ac4672ae9540eb32837ca92b0fec3bec2b10ef94f5ea8188668efb33a4a4a8db518da30846ab8d0f0efa3e04221958701a2219c20593d6a98f5684b584c2f8422084c617549d8c8e16aa9f9c64d03325b0a190c3211b6d4e7621984612a393df62298f7c86430ac41908d56a5330fcc6b8439d9bea52a2190c39d06421214b4a4eab854241ca631c469298d2ee62368eaa92432484b218bb8924305f463143219b1e0c8493d839c86430e742238921073a33a4190959d27390c861ce844719d20c841f88d71091a0fec23a8c212a2a32aa190cdb518da0e7467483731a6a11b41f88d7105060fec2448c2127e64a640be95df10c24f6c0e0889b116a32ac6d7866f06410e76158839d1aad52066198c6c9f0356b4674477d9f0236d21cec77d0866118c242949d10b633a46878265090e23444238893115e520461991f90eea1cd41ce840b2a8152066878c6d29020344325878b2caa0b7aad6c2651a1d539eac596070fc9504e06792c88efb0ac43be8d56a7b711a433281bd1f83504c11f4caf84ca45ca3becfc119d2363c687826508760fc46b88387195e4f6c6da8c330eea0e74456927f0ef94f6e67483f11ae20e1c687843b04ca1124a4e877d10de22bc9ed839b019e539a9edc43b112622bcad682de8efb1124158812707f61df49f98cab263e24a413b9018995f049c1be94a9195d3f06674949d056231b46ab8d8f1a1e10f41328fc11b6a0fc47c08d7127b621941c387df2c2d3f0668780d10562355c21e844b2b4236a47e0818310ce219444b88b105be0b6c39a840b2d115b261c39568ad8f112cad056c588660e7ab61c0ef045d5b0617d837ead7f413c82884db20955aee18883c4a6b71c1c9ad56b7921e1712b5ac1812be54ad643888b925695ace15a843b102152a622494a8a56b0e1c95a47e1887e1f82657c7cf0562343c69a8e9d1aae32ac21d82b5195e5494109840ead63478cb2881b0ad5f224c408839705b95ab61f88d70989310cc21b8c48995b10cc64a951d1959576e64a82b11aae32ac6d78d711d060e1c0e395daad5714645b04fd38c8a14f47e9853aaad310f4ab4958ead53008c00e811a9147120c3eb82192572228c9715557aaae5a9e010801b023d5a963d793c0ad4359645b04fd3895215ba451c73d1fa5181e19388a3113a181c408559588ca5652b4dc43d02fa55dc6f752d3887a563c96995c68ee31dc42c18392ad2f49fcaf75625ac4a233ab4ad68310b55a4e23c92c2ad2331244cd8d58ad1f1aac3588754ad1b1acc0148392a53310f46da929918415a263f283a18eea0e82a63c65d298d5a1639a87750fc103260648308a5470e1c9514c638302318ab41c4551241218e431958ead034f2439c55a18c8e5682b3ed67d1b6d55a60c19568acfb1d3469a529982fa4a62b3dc447091959e63cc92aca8631244a185673837e07fab15d27f2c5559c6b2f88549093585c424565f8c96597ab37c1031935599e0818e00accb4bac19e949282f71cd4b0e416982f605a2b2fc7410f121f8aa55c64b0fd21f9c39d8741295559764688b76acb71bf435b56578f161f8ab2ac7350fc54fa623d93e8ac8705f40c18c12a86301aca188dc2ac57233c5bb5625a4fe32aca578d70ac430a0407b834c9db33b64432560f8afe15f41c9560d88ba2ddab04c2190fae120c338949325d60d54126933703d605c4a2bc42f06870d0ca2b560590c2219446088b12c1d217642e88b2abdf11bc741438f871e10baaf5c6d304f9101e20382daabcb3944433889710c249fc068844305b6101c7418caaabbf024c0be930286531d2c9a543258652101c19255d98da60c1aaead4df0c464b42ae8d5a72559571e0c19620ab731e3c3c28e6cab5b1f7c1ce55ab8dfe3ae2ad3d65b090d563e21e86390306089272bc4671cad561e21f95871ca14f6e06893db1ca1562602a94d8ab0f05f4abbc86511620e6aabac1c70cbe0f24aec823ea547121c951839caadf22c44385569a5a60e7aab3c013003602caaadc2b11aad553e3c786b6aa970134a7d5545893a125c2d5554380a24c4a158d46b05611e06098901c8efb308494e8db68d131e04344877caa8310d416e4e6d8ea239b209ec13d1ae154de88290a90252)) (q (ReplayFast.packedGroup 6 0xa749055491a92217d42f88cd2a9232f542f78bd2a80f417c2719078a6771104113519988b610ba63ec6570cb231f21c5c4412675063e0c7838aa1af11845474f5582023d52851c019001e03d2847c70b0d6d302e605908ba1ae3f9c09a908a9feb428ca038ff5026a423a3c0c78123323f9c09d90d0a8db0ab414f920aa8bf1e4413986e0a56b4ad483c82a5207d131e34d84c6a80f04ac0978fe2a73b188c30a85aea6bf110411252ef84b64bba72fd02f1cbe3d3c6ee82a71e2d4cee2218d02a33b0264100501da03a46741539182a47b13ac91e4193832649ca977c25f0609160e39a80588717160c1c552b585460abc90652a78da212d26d3c6330c62361260ecc1d182e17ac6d34c1d8be2178c60e529b8c9a14d2072c0e50055065e0cb85b2987718cc31a8c3aa51f1b6428b438b871653ca8ccc781025e04cc81151979ac2395c6c64f0f80963c3a898d24b24b2137c83850db808a3c3c05c50d7825e04ac7ec4c3f886e10d421c8c3ea18f01cc85bc047016d425e436823e8f03432c3c091989ef3011c7c24e5f875e397a79ecf3d1ef20a84156903e9ef340c415391e09e7b47cc83c829f24193c6678c9097026a408a78cc13902763f62789d27f23293c0e22782171d874ae4781842e86330c6418a9190928303a44a04eb9854a370a75ac4652b813a8630981749d3b457c82781f3226139fe32985c29ceb006473a4e49ab1e4dc472b4e338036003c0d9418b88d6084c0c54d918f0a553a511c4831445362632396569ad710443fb4d598422060cb02958e995b0d6c6564d5384321a141284d4586120144ae64cad856a0c8a64dd3a30a71325630c817b0109223e0c195772b1d0c861c3843d02fa4a74ab7839a836b06d4a54431b8eea1f9a0c5d27f116a230411d831b078904f6158813c82e30e1cb59413d82e204f44478d8f19564e746ab414583162dda09ec32108ee0514224813d091931be9d19585045904f61ac83f1028a11240b883fb0279319e23392b496b701d40f3468587c210ba13ac021280d05c60b883f9028a0c843eb8a6525d6120ca49867104ea52a45a38171049a072c1f08b5b08624b2c0db8799111e1a125adc217257210bc3988b5b068505c6190848325961f5c0a2867104ea52a41269337042e049c490817107fa113cb04842f25363cf2624c6490b590a5e24182170fae115c95c944e84eb0c84093829704e92d6e75c8a5381da0664116492189064b2c1aa81ea87c30f8463746859ae2363c6ab83dd88ba574214bc32114ca4bac38084830ce2051410b81270892524c99b9665036a540c5ad8684836b299422484830ce209341ee933729264bac10b87d718de10bc1a182e9045a0d5499d414594a6223c0a28921064206d42408ea0836b294c4478145024e24840da832106aa0a5c8d187f51d420adc3a98c491ae2319c8c1834d078644f403a935f03dd319e4478089281a44f48cb85c11b5d31260938ce9111e3a8415883f31842024c80e8c49069a01b4a2f811c98930f64147913d25f602cc8cb80450b82447c6a9817d18cd0a5e19083550f621e6414b4c0ba12a407409490ca965f1f149ab4921824e0c845298ce925d6299438092cb1cfe0ac424183550ce2223c0a294930f8a0ff49ab825b15862cbc3a8811925f624846cf969f1e262152597cb610d3a09f4570c01128d92b0e104824c94a705140da832108ee59ea496c011001e0472490c0972d7d1db6ab392ee8237011c05940218042006c08d476ba5421db43164275acca0e020a2c359056206d419087d7024e09d41c082b70902599456187f70fea1844310833d0ea21d4c0a2892105e20bd421792e314a6096c3b582f6924333a4190812704ea0e04b328ac309021fd419b82b1028a0ff41ac833d1ae22cbc86490dd218e0f0c14f90b704123f9a0a2c12704ea0e04190848115861fd43a98751066e1fdc310966506aa06d415b87d707e6210c0a282f1085e0e4417b87c90da63c2217bd53f0dba5af20a2c1b52d060c840938275070212041aa966515861fd419b83f310861d4c3a8833d028a0bdc1c884c890870984013801d03ce0f9a17bcce9124206d4421871f1e1105166748321024e09d41c0966507e624842408ac30fea1d4c3a8833d066e1fdc310861d0c22186c1aa81b5056e1f5c3e3814507220ba421782f90a7614f42828c4928fd05160938381056e0d64158814505f20bdc7e9853d0db61e5a0a2c42f25720512490c1270176302c2b78f792045210e5708ec31e3254d435b414599d20ac43e38ae11d8659bc0a2830b0e8a1adc3cb8017125a537a0a2c775070a33a415880cf01e224b4a6f87970db639242ae892110860514624c0931841248642388af2d222484b624a5394a62cbeb378c49192a58942434a53a1ae436c3ef8a5295c3049c2b78f791d9d2b0e190812704ea0e04240835505621e643d896651ae2576c6a28d892a3a326a529c2b11ab232b46c84297abb6363a13ac1b50642049c23b837306aa4a3c1f883fb25ce07a456182e704ea3a7409090b7219243741e18d7084eb096c1f8847706aa0fec0f484470562049c3cc87a70f5a1f1452982750d6e09f40098e9d02420e4c7198f8c84eb111c674847725ce0ac43eb812704ea1b7c14b81211d3a432486a82a71fcd0a5eab380b3072606ac039842f052e3a52561d28f07e2) (q (ReplayFast.packedGroup 6 0xc242948ea3099e3ab271fced70fb61f6412d8e3f1e5638ec36986b70df2394e2a78f329c7f3b5c210842b069a1f6c3ec861f084e189412d8f231ca638fc36986b70df61be41f385e11cc25bbc72c4f239dae1f6c3ec825b1dce1b4c35b86f90a9e3bb2492c20f0996249424b86a10d525b9c3908faf1f16133c7b74e4f9ede13347d149258996011c05b842b0c52393c49296f3029e0332727c047099602e405b84270c4a096c0158e4f124a5bcc79190db041205d2524c2552861249626580470172083c30b8625124a5624524953c9c9f18a430b8f46924b24947278f87099a3e7a727c4e1099e3e0a492cf631ece13547b5420f899618a430b820f124a431c7278f479e0a05640a9853a9c9f132c1078925008e01cc05c90c7093210ac314825b1c9e18ac0a780cd00563c8c0c794709e4710ac20c827704fa1b641844e4f9c9e5bc4265820f124a011c03980b90c2e189436f95890bbe068405e85ae9d0b0c5c6624e4fae323b9a4b2d71904b61b7c8478f2b194a3d3c151970892af18a430b82592d1214ea107c20f2e32393c7b784cb2a7a56241d98fc50c4a1dd41d89424841f393c26584f109e6259474282a7041e4c3c78d420f89321f6c314842d0c3e185c12d8055194a1b7cac496e52a7a0b0c847935b072a1c0c2c38f231e763ccca9f94031e6e255c3b0820e9d0b096c7b58ca50dbe5b94161908f0dc61c0c7428fb52dca1b8c389805f194a0b0c4a2894312a61d74a0184b72e1a3e9412c8f469d0b3c8c79987252d024aea6f4cf732df23cfa4b2ce4f09963dacac4953d0f263eaa492ce4f2e32132c6f88de12b1254f449286bb0f2637ea492d7191be25c4c49286971c9e3784265953d0b0e56241ca8e8512ae25943bf83b31bf5249612d8e4f1bc21b7c8478dd904aa5b943818df70c3e126430b87db0c5210b49ad8dff0dc60154b8c8df12e2237a42948e851be6255439289250ec254fc6fd4e85adca1c0c6fb8ca5058614a4a018df29c9f3a1427594f70996139c2718ded04b61f643ed84990d6e1c0c8478047218e09ec16181271f3e3ed40a781591c9e3d2c79382a500ca4d9aa7bce8509ce13ac26594f700e637b2b7bc499085618a420c825b218e18ac05c8159019a0c24015818f04ed3a16b8c84cb2dee37c403994f72e325bdc6f884cb00e6011c863849904b6423c13e8f2b001a3e8c2708fae801b09541ca80b903e2123c2158629029e05547298e21019a019401590db02ca3a14006858f1f5d5c6612d86d32cb5423e3ed87d90932423ab8bc5ab2e2b16346cc54c98fb61f54a6483011b8200ec4ef57139bd25c462768decae1f1c4caae8faaae1b14a47d84f479e8e33049e18fa91f06558c7254fab8d721aec7e685291f555c2e01a89dea59b1af43ec87d507661b743cb8587094a4b34ab0542f8e2a50bcb38570985865b9402f8f4f0e063f0cb848e210a563e8c09d9366ae135b943818fc30586017c7a7813526cd596e3ed87d90932596ab83c02f00623812b82c02f026e027ab81c3171a4d5a1e01786b92d0d3c8e7918f1b0a523cbab7cc7db0faa5be2b7fc7db0fae057ab7cc2f529915bde2748faeaddf0f0c2e096eeade35bc47b584e31f3d5bc627384ed1ecd5bbe18b8d1caddb1ecc2eb56ebadd6135c2718f62add73e0c2688f66adcf5b9c26884db1ed55b9e7c384e71ec522961b788a511521d744a38dc30e261aec79b56e58fb61f6412d84970dbe1ada360c6c12dc7163425056e19f9650d47b956df8dd21bac78f56dd9d8a3b2c6608e34adb71af435d8f7aadb3159ca9e56d788961f9ab6ac2a500d602aab67c2d326a525364a68cc0ad9b01941528315015542de03890b691571af445556cb889208b21d5c3ab2ae55b1636982f504f11ce639282d90e715b0e5c28b8306ce2e52b5fc3b1274502ae37580aaa2e351fc15682a722e15a2e022968a831711842198387090e062c46756bd82fe3b648f450e78fae439aad2c4510c825692b4fc4770fed5a56335847504991b260de943f232909be01e86c904dd552e1d9954a923b4cf42dd868d0bf21dfc4b0891c8b6b01bc02285b48ba31744ad75691842a4e4441b88868d271dfc3498738ad1b00ccb75568985e63292b3dc1f70b7617e2b38c05f0546027a75ec2f31d79244e48985caacdf16dc9bec6f726f959ae01d966b2839595e31f9592acab18fc33f565386ce121ab21c1c1255958964008d5c9f033e046ab486390c6121ab0bc1770b6158261329178ac0b188c30a85aaa147428cb7855ed982a30842f78c0cabcb19142d552d58b1a4b52aefccd717b602545c155a98c7a56a2aedc8fb0cf11f9622587e48e9f1bb43a755d1a88e19e2ae7c63d250557369bf95c1a6e208faad6cdef26e22a3aac5c47f0ce2524c12681cb1e2152566c4949514c9561e24087f4aaeb1bf426055718c6a2dca399c73b0e6555b621e8224aab701dc9a4544f84ee09e4007869b27d93d7622b944e8f4b0ab43d24e17854a385a1c5c43707151d0e22a87429d53119c754419183223d72aa7c63d171102be01e80ae94d3111c53445d3887a594a214c07d0ba5105e21480590e6a105c18440c380d6030aa9ac2a72ad953561539570851701ac145483388ca20caa44c0752911267ea6a899eaa5710ecaf648cb88d2232aa81c4532b9d4c4603a931090a3123c42854f38556) (ReplayFast.packedGroup 6 0x3d3c01d8f2b0dc61c0c7e1831705ee37c4023807309fe431c006827c85ef0a8c09a805f2a3259c20afc7db0fae057c25196f91ee63f2c372880b1be600d417b8f73041e3ec43d18fcd2aa6514474347a3a9164d7217bd6f9101637cc01a820f0fb61f6412d82a71e5e1c2ca06808905ee0ef41ed8eb31f9a475c7d885bd0f45202e27f8159218d128e12d84a31016423c36c930f09fe3992405cecb054a3b12251c4a3101500b61079611005a277a405c20f0856108412d8f731eee3cfc36c908f1e360d3c18b8975197e017c27f8de08947126410787db0c5210b430f861704b6128cb709435035a1b64713908f26b600ec7998fd5259a381c7e844a3928a4b8410784a31f9606b4713803b1f6a236c9ae8e348947251497086bd041e1b9466b84ff1016532401a84a290173ec46f988db0ece38fa346c6bd1ac6202c970868d2935331e3ed842b08421f5c3aa875b0e0a0d321e6c3cd0a6930661ec8292924b2a044924c178076128a472c5471f951a462a38e26879b1f643ea8dcb182e1ba44728cd90d2212dc10786170faa18942d596db079a3dec38b89430eba4d64a1d8ea31832164473b8e530a1e0ec46634c198c4a185c2d5820f19a6143c023842b08423064a67814f02b25b721e6cc1711ca33641e686250c2e16ac374820f1d3616342c78dfb1d1e394c99c8ebb12864d64a1d4e9b8c4a185c2d588e519bd305e3488ee691cb1f643ea8dcb0d2223947b78c171be2336425b850f041e185c3ea86250b563f142c68d7f1b3623744719359264e4fc4b3d8fc91d624c3479582a31e9e5be43ef8fbe91cb1ba460b8cd9041e23946f082a7055e3c6c79f8ead2df23ddc7b98e0d12864d649f8943b1efe4c3475148e58fb21f544728dcb8dba554c1d993e50f2d239666c8c170dd21af41078dcb0db25be47c18e9b1bf623946e44e9b855e1d9c7ad4dcb99b2305c374820f1b963a046fd82af1eb53a062c68eb89ccb37cc1578f529b9733643748c171b963f343b38df29b97336431286170b561a4460b84b70a1e372c7328f231bf5399610797149b97336431286170b561a4425b850f041e3ab46e597151bf5372e1078e651fa238344a292e12d0e153c7158dcb1cb939963748766982f02f43488c171dcd394e03780470832185c102811b262605541194de99f060ec47cf86d91c86561260bd6db0dd233641078c17279650ea60bcde91d02189430b85ab008e336410787db0fae3dac7298e9b054a305c74f81591f3e399446d92e1128a38349628eb69ca7011c21584210fae533c0a78159069a1d6c7d18e531c753e8e1528eca9ed73a8c78d94cf054a056479f4f3b8b723cea740c8e91bd31a443e44c1980e2533c1ec814f02b2521c1d34c179d3e5be47594c138faa1f5c60c8c170ffa304a66ccde90d2212dc7d78fbd0dd21f0c7dc86250c2e16ac7b58faf0d7a083c66c8e8111cb23946b14cd9841e1f547c183b12b0a1b647d887df1b42143c7218f9e998f33646698777198d3e7e02383b10416559c0d84f67841e1c4275cc6bd0e22251497084a09bd31a447d78f671bd23ed2756c7db0fae0cdc9d74de98de6083c3ed87d70eb61d5418787051d5a250c6f48f1b0d7a1c426f4c6f3041e25cc38886bd0d7237a2756c20f26b224bc3ae8f271d721de46f680471d5a3d2c0ac94ce9ecf12dc3488f669f070144a974f678f32083c3eb87ef1b46143c05e87c89e8f056405d4f23854e3cda769c03b163323942514691963215a43484e61969e2d543fe8f089c6b3f44aa98e8a8d232c6434886d30fb61f6412d871d0d6e005c71a95ea9c7f3a1caa98fcc9c6b26cc540809307f227ba58ccb191c6a38fc3699421041e10ac21087c528ce0d3c66b8d270fae368c5ce83630fde3d7a71ac6d328423bb258cc6d328423bb42158b1902a21b4ca108421010e1bfc1a78691041e38d2725c74d1b4538d67658ec5062e556c65f82a31d892c6636994211c691a4636986910a12508458c814f1c6b3bb42a78e3496331a4402395eb0a12392a348cb192df21f6c3eb8e610ad25ae436987db08561f64210825b1bee153c6e2871d0d6e1a4400b8ed507da57aa730cddd0da6083c21584212842519c6fb8dd91c9f0d3cb814b199632011c28486cf2bd6390c725c3f90175390e21584191c852c663e38dfb1bc21b4c3ed87d90c2e1f54312825b163237fc37d86b70b5637b4a86858d16512c666fd8de10da612dc10787db0fb2187c30b862504b61e642d58ded0bae16342dc8d971632249638e86b6841f24941078ed71ba213747714e3f8c52185cb7c8ebd0a7914d631486170a6e06b429a4b6f8c2e18945b74925841e011c49295eb2b1238fcb738f8a9c8705540ac83089c7f083c4929589008e57ac71f84d11dcd38feb738f6e924b2494036820f099638fc7308ed312ae393c36994211c861334725854f1f51390e721854f1eed393eb758e4e9da738fc1078ed30da61b7cb758f8a9da739847828e3f008e18a430b827b05e614ea730c20f124a38fc210842b00da01c41a687d70eb639847c18e470a963e4a730c42108560d343eb875b1cc2392c72cc5471cb139863eb875b0a9e15247d44e3f841e132c215841907f202ec0aa81591dae38fc2688ed3194a14a41844e3f841e2494036807100de0fe426580bb02aa056476b842b003e106471f8eb10d9e)))) (q (q (ReplayFast.packedGroup 6 0xecc21386e3041e017c346809f105e252cb87402d800a162c2138ca505865b9436f820f04b637cc6f281ad04b25c6484787031b8237746f88dd91bee04e4152802d26dd162e2ae800512ae12dc2ae80052dca562436f86170c4a162c37f85112a7a0ecc4ba458b800a5b942c585bf1e9e1be43b345bf841e0014b72858b0cfa109c37187d70d221be47df8f2b035a16fc71093b505ed1a4631480050dbe083c3ed87d904b60a8c2a38fc3124a335a33ecdf10df219f22c5c58b0cfa1c3c00284272b12083c030842d291a1c9c04f802f0d2206b44724727884e04ec09b8f53035a384a314c5471e65162e3878427000a5624107858b00c210b43148f2f1e2e06b409d85bf2a8d18a600295890e1e10b4213868d1d96083c09d86292ce11a3600286df006216fc0d68f831d0d18a6107948c8b7f001436f8f832e0d162e00296e50e021d2c24884270dc656241ca8ca505861b7c10787cb1be636ec6ee8dd91bfe06b412a82a51b8204e41d98f831bf637243b08e070d7622944a289430622258449e93590ef61dfc9be86370b1616fc2a087271191109e00296e50dbe096c3148b2916de109c49b868d1bc924de6ee8df10856108484787031bb237dc1a782a51d091a360028ca50e6a10ac20c8b290612083c24b86df2dca18a45b784271be21ae434680c51bba12dc4b38dd9190a0a94b6a8701061e37fc49b8dcd01d63a5a4b3c629084e001436f84970fb61f649bc867c8d1b37746f887db0fb23714b668dd90e164de465f8de4884f001465287350856106459483090d1a109c663468d800a329439a842b08322ca4184868d197e109e002958900aa125c213862504b6259a346c005194a1cd4215841916520c2466c868d1f2533660028ca509f603ac863468d96521cd40028ca50856106418480050d1a13ecac48055092e109c312825b0a96391c4b3c06d028e03149c280b312ce3e2478781748d1b001465280eb218e1a325b7c005194a1cd4215841916520c2431496e52b125c6437c8c850a0e54f407580bb03422dba65fc5491cb132166f2867d8a8e37da314c0830e6a15740028ca505865b9433e8b2912ca32142888628990b1be437d86ff190a336465f85471e8532fe02f813b197d33662a38f1e997f0a8c9b34c858c3e18942eb8f571f263f547da8f33054616e46734b29800a15744ab467d8e6a157430f86170c5219f45944629800a1b7c31486170c4a54f429d954b170f3e0ca124b298e1e020c2ae80052b121b7c652825b0a22423c5949689085a33a42b180eb17052ca630b86290aba1cd429d49759f0616ba216c083085610b421082af1cbd23b67a187678a8e3d5a29ac2a70dd604eca1743cd862e0bda002c0050aba14d20afd5530b55001e36092e1000d003670693c92805001e4a2949e800b001c76d8005079a083c3ed87d90c2e1f54312825b001a3d8c7c5848f0d861b4ca988cbf1cf616cc7cb8d630b2623740af86b70fbe2ca20afc6e30df21bec37f8f931f363c7c392876104aa4a22006d7191dce001e1e6800d000e3d8cb7f8f76800f003476d815f000d0f6e03788ec800f001c1ed96ff1bed128e67087fd19c50f6e27f933f1dd9001e00286b9079a083c6f2800725c2251438886e72dbe23a47cd415f8e1e0f34107808302be32fc7cb86170c4a3e1c287971682bf003465f96ff1fa20f6c79986eb02bd0f6ea0683db1faa1b9c0afc7671f69034e153805f0155003676d80d3001a128c37280050d72083c4ba894512864b843ae8ecb197e057c5c38de11bf6305c6b18dc1190a37225c3ccbf25c2001435c820f170e376c78d8f37182e358c7078e6f190b0bccb5f4b87800a4b8466c8cbf0d72083c6428cf1054e2e1c3bc4cf19e3638ec60b8079014a383a66cc20f061e1de4b858f1a990b1ae479b8c85061e1de265fc7d90faa372a642cf7b1cba305c03c80a51c552e1e3ea87d70fbe1d346784975800a1ae47b344a3800a1ae41e6820f09463d8c7c38e0d128a4b8446d8e7b2aa65b8c7cb468d808e1d2c107842b0c3e108485b8f85016e3c7c723835700de0c7c5c3825102063212251c80b1d95034e76d80050e6a0034069804700e613fc863814f1c865bdc263827a81a73b6c00686e5000a1ae410780d31bc20abc38a89430eba128c0af8f1a89470c5c3bc415f8c3e1894385940d00fe4b7c1ed969c81a73b6c00286b9041e59ac0698dc12a9637ec372820f1d0237b2069c20f0d7259ac1ac86e50e6a0abca1a894525c2034caa58ef10ece3b8a069c20f085610641848dbf1c56358c70283b12b0900b618783172a1e3762006c3cd1dad001e1e68f63041e185c31280bd1f2e358c73d85ab1bd100161e6820f001a3d8c7c781ad0db2386401d815f1f1600146f2804704fa0e5405e83b11f2e1a3473d4005835a386401d815f1f165be47a1820f0fb61f5c1578135000a50d47c994591e3e277c46f9670800b1af40d68e190076083c4a2894b25c220d4417802d094a001c04f82c30b0e07c4002805d01a63a9c10f817f2a8639ea0afd6f91e8606b470c86d9041e1f6c3ec825b02be379409a84a31e3e1bfca3386b70ad226ca251c1350fb61f5c151805f2ce2209c3ae93c32d723e4a0afcf43041e10ac21085091c6e508478f8e4f1f25003610787db0fb2096c24c971902be3dbc7df81ad0db25be4710908f0d6e) (q (ReplayFast.packedGroup 6 0x27ee4fd8a1d1416281c50a85eb1c7d28ce24b849d0b5927fe5278635159205f41c3969b22320a7488b49c9939229e45198a7113fe29b423386352b592a9600b86a104fa1aa400f93ed005206ac24b87c30f8a27bc2d88e6926ae29e45198a711c8e27fa359c3f712ea23b423b83550052007c1f887d70d5e1aa43ac87f50ff2188498589b30d42005c359839304fa2a942258c3b09162cba552c6af004a12342178379058126ce35780290d66009410b844925ea567c1bc83f705822a924bac025003e04746e0897514b223b401489ef15fe26cc23b810306aa079c59a85eb037e42fa4bac8ed14b2196401489ef150225d45158e0d0c6a10dc72c8b229503200c5a74975a84e115ca6348ed9b7a2d3c476864b1c1d23b64928b351b7a2d3c4ba8b230bc62a0451586350ca62e1c5868499092e29646dd86790aba23b46e04dbb924a2cd4498927f1cae36ea624d5db2b1d2a066de87d718920fec6fb8e350ce2009400f811d124a2cd45918b4f15fe2a044d98a590bc65a0c081836d070643ba6fbc0e9259237da734c6350c622852732c541118539868f4817f240538360148017092e1274323878b1c19397e2f58e3721ad39760c086312be5383e10c8e0e9cb317c433c88fb23d1394e0c18de89c9f120c1aa4c3b946630ec4ff8a71139229e4723c4672b5a29b2721c63512f538fe0c086c89c7719e447d85d29c6f21b433c4e35842e19349504e2b88d656b2713c1c12d79388613283872d353866132911c9c270fec22b8029284e531a1a3c005068d383e3eb93ce989306746244cf1a92633c49754e0d925606ac2d9490dab1e24342cc4e078726515a702c35d1bff0ad46fdc1091ddd37de35786a10936125c32680e90a7a34ac3a44deda6e2563a6f4c4272249379632680e90469312624b849d1891378622b82349bb7120cb1f4dd18c9a589a6e6c4d3204d372e8f591e5054640da6e4c4831d3137162e0916a9b7b36f41fd8afe9b83158c4d94dbd99c61abc35486a10d66200c7844dbb87e62b9a678c1150eb1338e5c38b0d19c3159c3414cd9970e2c3261bc2ab053a48321eac3d5244530d623a9558970f30dc61a8b8699af19ac664c6430cfd331e36296ce970f331c24c8b8709ce46da663c497099e136c8d54cbf88fe58fa65cc61124e532162a790d2986f12648da84cb0d521a843908497238e13448d44c3589961aa43508720982f2bfc4008b5498272b9c527c1bd0382293a5e7c7c514c92e1e24c8497234925d63c5897496df1abc35486a10d663982594cb550ffa2d3a4bac497093a5272492c66d1249259e267901e92cb46a48da84d32049255e23f928492a7151c8ed493788fe0932492c499093a3cb2476c0b10a19239643289070b2d2316222848c87ab48d42e0915e87a30f541e84693928a254c4b08692914b1bfca1547cb830205f461b4767999230d40bf8bce8e4f01c4a0c409b8252026a04fc05b026213c404f47098eba4d64a41872c8d23018401993728d1b45e48cd82a9204919f68cd9025025e434a330c449170118a61838d068b7f1b0c60b458ba1a619dc868442d885a44fc2de91bc885b16ec2dc9146884f109c890858d2251109e2c8858f235d0a4e2a490dc841f0104252402d8c825b5a006c055000a32e4aaa4005805a3b6c002958907663b8c0029589194a0b0c36f8f830c2e18942d796d92a7a1414281852b0a523b9c27b8497041e3744b8387db0fb20a4c7e68f971d1e1ae40fc926b054e3cdc9bc800d1fa10a4e1fc8e690b2207e4609402d852600b421380048527187c00286df005a177c31296e5085a1c242eb87db092e1f649bc8055052636942c58fb5017a3e0c7e885911d15162e30f80050dbe00b42ef86252dca10b438485d70fb6125c3ec93790fae01541498db30a8e1fbc7cd42938c3e18942eb858b0a8e152c7c38f9b1c8e16f475383d9299e0824149458b9f263f542dc8fb4885b157400289570dbe00b42ef842d0e1e5b9421584210b160d3c38685bf0c5223b22dfc7990f6616fa314c005085a162c36f802d0bbe0a943148f1e8b7f1f2c3ea87d719be33bc6768cc519ce18dc330874d08da15cc7c98dbd0fe21504462458b8aba00144ab86df005a177c21696e52b12187c3eb86250e02175c2c58f4b1e4e3ef41528ce719de1e7c1f68cce8b17187c00286df005a177c31296e50e02175c2ae8957085a162c33e8f830b7d162e30f80050dbe00b42ef86252dca1c042eb855d12ae10b4ac48395041e02f42c5467d8c3e001436f802d0bbe18942eb855d12ae10b42c880bd0cf916fe73d8e731d2616fc737467d9f2e3d6c7eb8f370b7f16e41528ce68b1716fc2c58f5a8b7f1aec2c58f431e2e3d7c035876127b24e1c3bf458b99be36941528f3b1e3d10b60168005085a141c773442d800a54f401684278dbe18941e6c0bd170d00b621380050dbe162c7c1802d085a0f34b8c896504b23efa1e6c0052dca1b8c1078f8f1f1639ec0d682590df21bfc0188e191e863e4c1e68f1e885b00b400286df1f0656241d9858b084e5b943718ca50586125c10787db0fb210b47c78f971cf606b412c86bb006238643938f43055e14d43898f1f128e252c9bc88a9105e3e4c1b796751bfa0c3c7238ea707b25862216c55d000a255c12d80050dbe423c76280052dca5624016825b0dbe423c387842d0e4e) (ReplayFast.packedGroup 6 0x347c336962f1027204c3fb48419aea57e496e80cf08923c5c246835917263bbc64b81031e3635c43fe85631aee05041fd835510822ff4a0b8d6c9e3749ec67f84490c9a3bbc64b8ccf07f6564c1fb8bfd1ada07a469e8c6f037e099489c4f1797263bbc64b847708e635dc68f81010eb604849c14f0fab7a35c2777ceef2bf22e4a00bc10d002d3bbe777812715c63b9c6b88f0f1aea1ff46bb8f1187ee06d2787c475089212341ce837c9dcf1124321957d1dce49ca777c44915c654846bb8f0f1dde35c4773957c9e1f478c9398d750c861ff46b84eef9dde333a781c17703fd3bee3fe95a11ae92e06942933717013bbe7778ef187f62ff2777c4492a4256746bb8cff0ffa35d4ad0864f2c3a509c9648d69080a34f42f896088f731eec3dc86b69ddb11ac6af962b230d3b9eb4a8e8519791f86b5787e09d4f57cc7538a8e9dc7178c2b98679288e166276dd2c91ae9287615b8a1c9daf0adc4fd8375143b0d3495b8a1d06053b2e334969e9d8b16bc9d085aa9d8719b43f94ebba3f24b2429686829d73118475bd43f047d3ace3338cc8921b18e44864eb18ada1a0a486c18312193ab60df937a9d4f241c4384ea387b20e9a74fc033053e017c945872c85ff0bbc17f842e9d37334467787ff19d93a5e334875a9d271f9c30886190fee4ae442a42f985f2112c1c14e8f85464f0a745c03509ca017cb314e8785aa0352742c0c50096005a740d2851cf710441194e7799d233444018cec90271c04971872910252dee3d88b7a9ce70adc9618411060939be37c93dc841f1b2c2c7820e996f016c65b4e6d83e62bfa3b4c0792649071666093770389169639487030d6d026e3b485a50f2d00be02d802f013504c68e290dd026240b2734c5730ca61712725c6670af65bb2723c56b0d0138ee9a395909c6b196484b867892df24bc2e0896e866f1c1419b83d10529005e00b92868cc3005c3304e13802e5252708c0172b15064e00b81929c1f005c7cc4e0d802e3b0a6fbc0171e05364600b8d909bc7005c7c44dc1802e52aa6dec0171cd936ee00b95b89a4f005c7084ce3802e3c4266ec01721cd336600b8efa9703005c5c0499f802e267a42ac01710a9321600b96a28f57005c3d54c3b802e58e260bc01725fd304e00b930081b3005c06c4bd9802e4c425c3c0172701204e00b88128d6f005c35b402b802e00aa5b7c05f29aa2b7a5aac66d0f5e1fca5a7c6df1f0654f431195890f2650925a3c14f1f092cd6039945a965304ecaa44b23808e09f2586d6fd2abd259e586896720412c3627484dd23492bfe019805d014110960b58205008a1092573c6ff259d237e6eb88df2e092b7e02f968c95b3001415582af1ba92b260ac80b6956b5acc4684aa58276378a215c00508561064181853112490026361804105a6002254ac29d05523762540c0051e2e3c0414f8ddc94f334cc3a68db294e3392c6934a6d825628f252cc16f130e10449394a4f80aa3294a7a94d8947b0aac168966885bf099416f40e5802e036c0724a33802e03849dc47cb802e5a2c01580d703551d9e3e58766945728ac5198cdd0bd6336a519c5f10bce3392515cbd517b2178c5eb4a1d802e1b64b514a15a03a285481382a32319285615782a52035282e15b89e2940f04540e9449dad2e24c200bc01719c62d1c24e8c1693ff17c489249fb856e0dd41a949ef82fe4d7a4f1c47f257d25d6337895691db19a43f947f98a8e471223ec47d0ff100a607b8028893319c45e64017802e338c5a3968309310c6632a867880530c64995402581ce0c0a00bcce3168e005c515863500520fec012855d093a5b1c47689ef164617c45aa8975159123b60148a1711da4922014cce309322d1a00fc44123d1005e1fd801f0c9a1124014801724e60fdc0d84499893a2ca224bc46f151d007e00f83fb2bf2005c05980250c92338c24c84970ade143c3e395448d670f4c21746afa3961aa664291b48d4342748bf82d923a9126e23b87f4804b0fec54a89fb0d52005c01280f50936125c94d86af0d4227fa354c0cf19b2338c5a38499092e57e451586350caa4cec42389330d6614340a386a88d6727bc6718b470cf21acc2f88b6f2d8e2c8a354c6a913c6151c2a490d893ff384c3a449fb8936125c29b88ed0a7127a6361966a924b10ac49249e38d5212648d990cf0a9646ea4eac2a9053a0aac82049d1800a0c0a4e4c14d22e926fe141913a93673a4486b49758cae38ea1f2c2d307c9255e08a895691db1abc35088ec924b001418247559ed20902354c6af0d521acc3aa48ed8c961d22359cce3093a2d1a2f0c11529251276492849d25961274241867111da00a400f8f30893b007c4768029137e079424e85e10d6629644ba865513de2b9c5648b350bd61b240be89b2937f178435988ed08fa0d5452c89bf12e9271631a8e3a937f27bc57f8ac9166a17ac0df90d710de21c442384c30ba607fc4d9ca2b0302115cad08b228bc323b435983ed13de2bfc00f88ed0052079424e8c1315022cd4a13892b0bd628ac59184372d79127624c849d0cda1ebc2f0497595022bfa359c97508ee1acc1bb88c50fae25d423b88ed0052007c1aa81e707e226cc00b81ab0d660ddc35493ed154a5a7c30889c9146627ec4e289e913aa278c4e88e49137d27ee32a89fb13fe2b7c51e8ad9156a17ac0df843d2d79))) (q (ReplayFast.packedGroup 6 0x1ff452f4749823a185a30cc77500b21044a3045db870e084c21d87cf056a5acc460886f10c2563c1fd929d1379111602c847108ee11d454d8a89146a2a2c5468a012b1e218493f929d07f6272a02cc059083212320bdc56d273d016612f8261088a112c217861902f60162222c25d04b61d242ed8a911342111422483fb12ce1f1c9ab899892cf097412d899926ae007400a80b9132a096c283899113d62b142d88e2f12cd2686548874904be0984217825b1d7e0b4c7634995802a009c10581aa8bb71d242468449088a26541fd85db1332298a2edc25d04b6176c3e38f5a9333009c00a81ab04b627f453589c702fa26424cac99507f61f7c5658a2d02fa27c24cac015004e0fec0d589950fbe2a5a4cac25d04b61f7c5658a8304ca44bc89682a31ff5264688f82d32239176e6e585db240a0a7c82b474980b21d2495c498da3c20a948f9496589c652da3a4c98d0d621a8c4c889650d621a8c12e829d0e92463a4c8c25b0d621a8c3a4917c931b11242228015003a009c4fe8a6b150604741fd83f114f606ac4e38a6f0ffa05f4542835503d629dc0e0911492cb1d248cf458384be098422392ef0b0610ba354c74708aa4bba350c47508964ae230bc6b10d561a8c35a8f088bb70aa414e9044823b56f408e81e58cd6595208ecf6703ca122c00e8b1f1ece264400a802303ca112407a80b32cae263408e8c0a83cb26447b38b1f04ba005412f801d004e098412d802307e2259407a86a10c26184430b8619085e11d423981e52d5226542ed84890f8a4d5c3548998932b3d9c12f86a10c32098430b842f08ea11ccb548991002a008c4b280f5163e00744c684890d5302cc60546a193220054011896501ea009c58f81ab0d621a8c50c87491ece0fc4355825f003a1ad4130825b2b26577433f81eb0f7e187c310866b085e047497d968f08e61aa489386a11e5925967b3868307e22c7c355801504be007401386b504c2008c10b86432afe3dacb0d95930a56187c33587bf03d63384217811d25f65a3c05a84730d5225948a18c9113b51aa653c842d0d5126467b3844704be098412d86830c7e19fc30f8621085e1224977852d0605263658f8a19134226344c8899492cf05f4508496592ce25927b5c6432b26085c58f8015004e1ad4ac88681036226042c292730832147c3164f67ac3e28647b14f258d621aac3fb8f250fe53d8e57d8f5f9cc62d2a7aec63f28e93d6e8b8947f231a0a7c8bd4f5386d62a4258fcb1f07f62bea58fca191696398c7a98b7b158a19a45719591070e4b4c58f4f578c7a57727a9ce632c36289a4d4c63d0af63dc494149a3935e04045534991936a26a44c8863b2b5a11bc23389b916f6268a7a5c79f25213cee230846314bd3cde1c392d29e4b12043ac4e638ffe2d42717c17f03022812583c65f037e3ae250cc6411432115c8fc8e630d0528665628015004e3d2c0d58f3b14322c1c79b8b1e960f10f40c18b071c5e3d4c8924e2f9e9e060c11b87d5003a008c4c6958f10c249fc08e8e2f0206115479290889ea747a42f3886124fe3d4a717c25f04c2040c7418e2f23313d4e32095932bba26a4af78b3c960f19047a98f570be6179cac986830ada2c1a7abcf530c82564c34189e50ada17944ed4f538306449279bc6410f1616bc7a994e894333d2c4de8027002a06ac56286411e6e28440c091250bce564c50c4e618be639827a9cd890f1614a42d84f4f802a008cb4180f49e970fcc7a586412b262cc27a5c6412b262e24aee86ab0d6a1efc013801d03de4bec7a1c42d236a473c2e091409e7f453c8a691ee9e7719045c48a549e6f190400a80270f1658ec0d58e3a9e671e2c9414f318cda5a92797c2170faa115c95c4f2d9512272c0be8a00828b11840a248d986be2362795c2d522fa0b448cf42d585b20b548b94f2794c603444fe4f25937a03444e54f2399c6524a78fc55f17393c6e2b18b6a86a70d4c642834c9e2f3b649bf4f0f88ea19ac99b9695197a08643ea844b18ee4bb417586b29df718f425492f30c4616b2778c7cd0c6e230a071c66b01c53bbe6af88032c3e35c2776c47f27613b6e32d85611beb12e42ac47339e4a218215fc2bf0e651276231845f1aee178468f42e1889e2502010c49d05c235c40108d5f10063b6a6e4ce830ac63fb2420c47f022a092224ec49d192e0b846b880211abe2b8c40088031aee3d746ba467d8ce2372224ec021093a03a45c98eed24f633fa24ec0211abe0b846b8849d08ae200c6ba449d9a3e00846af82e11ae212744008d76893b0b846b880211abe2b8c4018d751b820ba63d687532b0d0b860108d5f2c3635dc3ff86832c5235d2010c841093a35c4ad288411866193c224849d1ae249cc1d681772afe033c3ba91f90e6a1f5410b8d3d0042123421782e906b20acc67f843b199e0b8413295f6804312746b888410c9e3bbc2398df52c76564c1fd8d692d6235b45fe95bd0042559c2f3867d172537d623988411bea0df4787849d908230cc3ba91f90e6a193c22491e3259205dc067849d1726567cae18d1f19fe492469e8ccf08760994afb9634893b3bc47778c9710824b2406791e302ee1964619877523f21cd43278449093a35dc23b95c9091a509c78b8cff06b234f4a95886e893b3bbc64b865908923bec6b485f10c62158c24e86789e2f2b8cb338f551ada) (q (ReplayFast.packedGroup 6 0x5540a7909f21ba0b4401c969096c7151c2a791c5029e43725abd423167a01bc05b4b3d853a473c598c5dd085a3352597c07304ae13ec8e980b50d7e25dc1048067228d2cae09d8b2395be4ddc54f48eb83f2473a186d1cf0e1e132c8d8830d237a142c0ac88eb232651cc8ed86e91646011489588db11ba4d64a1d854f228e437419a8ea296475314a6781f10416451c99e858f225523ae37482a12302011c78280bd299e475c8ee91470b1a50ec99e88eb03ea4b8489585bf0762427c17994cc861b132c27f91c5061a464c37582a123023c1405e91d7000e4772186d4730e16476c186854b21b922ae37488ab28a2250c895935907b650ec8a34b1f80ea01e42164b1b83f207dc8958e85228d2c4630e861b25a24704a6f4aed849609243088e7a95d300d4274942c95c7004c00781ea95ab011ca82487d8d8a09ac43e8738959f0aaca65438f90021ff4601428f860e562429c40d988f20adc1a6828f0faa115456780d904360e3a567c4550faa11e415b8417268a3b5a52ac43314a92b2e5b1950293eb158c4fa4ac58bc639a217fc00505fd2afe00295549577086479c4ab38d72500a360c4e10d812abe002953295470014a6d4a9f80be3a3a54ec6471e650f6e02283da84df0e641374a9b800a53ba54bc02118a12a363698b22924b10644924a8b8e7e39aa544c4ff267d2a160028efc950700146ea4a7b800a3c02061c29d018529de232926e94df11046ac4a6b88765aba531d3371e15297e32d8f60879f11941e74a5588ba4a8a465c65d1195064e227819287bb10cc1ee4a358886571a516c00526a9287e32d8f58943300147464a11807238e2504c0052a25228e22a88a2940b14c49644a018cda1ee43fb481390262f324fec47706a9005e9e88017292527ae3198cec934705ec551484384be09843eb8477085d1d5e240842e804b114c01246a980724d349a944718b061ac4355825d04b61aa457d95b1154e210c23b847116a21d5c5718a7d050646443f7919309122cba421c6a915f6112c3ea825f04c210bc64a8a7c8d531ac435586a30d6a1aa44f78f088d5312143a485830d52295412e801d0046210c9a58ae313462a9c092810921920a0c53e49a389023c1c7978b31144e18d44d148438b061aa435886ab04ba1d642408f2f06aa289c598863513461ec442149a39e5e289c21b8a550faa097c00e802704c2096c0f78ae31cae071c4378e952272211c217822708aa2a4416886a08d531ac43558cf08d4311847488e568b0726bc02cc9ef0b061a847978059090627f202cc6a124f6049c2c186a12592280479786a909025b04b5480591346432a354c58313de27f2350ca27024e0054011825f0faa27ac350847f04c20864217845501ea160c4f786a913fa599450290948d431a8409385830d52282452a8a2708c228146e44a098b062bea502c0d1140927ae09385830d521ac4355801d0046047c3ac9683024e0054011837f01ea27aa350c9ef0c2d160e2c18f2f08e62a9c4f786a10b063cbc30b812708e65aa435886ab08ee1d5c96480cf04ba29544ca810110e6432486c8845062e05042ae858a8b0728243ea8583024e005401180f5089611cc95c8e09192a3c9a2c1c47306e6160a504c9ef0d621aac35186b51e121a8452a8aa7132a21bc4238a272c8e2816b418a909407158c9df4a01a3f23d3a4fec749027927d61af81051c851d263a48afa9347268c52a46a986b21aa402c49efab4a0472350c2190faa1a824f5c25d212a4cacb7a49db932a04047b449cf82f62bea4e6c17d1e2d210e1f98842938f200c5a5417b938e05ec5a58e631397199c79249c782f61ebc7af417bac3e05ea4dcc573121926d63a58dfa82f705ec24283f91ecd05ee2428f670d561ad40bd83ed0f7d05ee2428f67004e00741f681eb144e26d4226817b15d22cdc5ab89f10f3e4d420bdc4851ece272c3ff89f5167a19ac5768a850382271c9818f17012602642f389b9162205ec59549c784c2096c4e349cb84c2096c79d87ff167a2bb44fa8a5f0382197cae689c782ee05fc1dd8793165526d62428f67004e00741f681eb144e10dc4e389b501c63cec4e687ff13ea2a6c54289cb14bd27364f88a971506296c4e5c367136526d600a801d0166272c3ff8ae913e22a0c80b89b493972d5c5768a9b13721174a8d8e50938f2cdc3ff8b3c937b0a846ec49a19e56426c16ac2d521260b4c84a499985a2388a4c8c6592329259e0db85c48ebf118422e8a388e9320045a8461981a2088a2edc64f1bc1016657d8f53135d00a61fb874900b211d452a802900b211dc5a84445a1d643cc1e190b88053186402c847300522a1c55583fb08e211cc54f8a9d139a06f4222886f2a4d11162388473153e0e1c21d88af073e05dc0be91e3140500a601488470f9e084c02c847108b61d7c2ed83fb0889176e54b81711595111608e8847004e5b1cb588445157e287cac78b1a888b211c3e7821300b2116c22285db02e22aea2edc6310bb6273c4f78a048ebf009c5748ab32d8e0fec56a958f2d622822014c05908b61994437824108e611dc35886ab04ba1d7c01442438e9a042412146198c322d2c3a4c74900b211cc238847708b61f344b382130cb226445678a9b15da2abc21f82b5070e204443783fb232a27d24cac6591ea926463fe874892cf1d2402c847708ea) (ReplayFast.packedGroup 6 0x2a7c8ed80c9238a140ca1040c98546017c05088270eba4f841de8dc3061e506c1238245294e0d6402a855d0eba370c18794ed2bd611340a594ad1e8a03220a5c44d02c604341768e0c814701542838f8504ae46f428386d116c650848ed404fa256013c8c993fd2346028c8e2852b2a2e140c84f91bd239e052c8168049168d052e09a81f900c221ec16640a3a39e44ac027919301464ff48d1814b0a5e0fac816452f855204ec2778b7e829713e40a545238a8e138e8aa91da81474ff48e791a3014640b412b814ba2aa254c8de40a3824e157401e8083055213bc0fc8163014614c441491d7265a331a027c00923460a74816829f029646f427c95632a2e476c8e2804f0292427c43e88a723ad052e00491a3053a40b41b791c50a56427c475814b053e25ac29491d686df00248d1829d205a0a7c02784d9024e052456f8547213e20a48ed932d067a529c13591d685af00248d1829d205a0a7c019807500f2451c8de80af9c16473a052c93b2379013e00491a301a6474c14e902d053e017c314804f09f246f405785b726fa23c444688311b865c1418780a5213d02be00491a301a6474c14e902d053e00cc02784f9237a473c70591470c5202bc895816b00be3bd477c82d7104e5c14050909f03e22c6c49f939303d611ec95c42d78012468c06991d3053a40b414f8033009e13e48de91cf1c16451c314875d295a52246e180c503e20c3c2a3909f23b625aca5391d6815f00248d180d323a60a74816829f239e017ca1e8829265a02bc166c7c723b9013e06991d30012468c14e902d053e18a4019805f0da23bd477c8b7f14e604dc84f804f018a14bc25a802b0a4615fc316880d24f246f4a56882701422c6c8e7429d80da0534a5f40d3853a427c069902d06de01b400491a30292013c15086eb0d7e1c544a19501007246f2069c29d213e00248d181490a62475c15086bf01ee3bcc77b803309e238c4069894512860c3c996875d0bf609b416b82cd2a6a151c8de807927150a7607b80091de63bdc14e902d00be13c409b953b16dd0a7600491a300920a744af91cf0542157410485dd085a1a0c33b8ce487d7012405b429d809200248d1814d00da00e627d80b6801300e48de8009205a0fac8d8825723a60a7486e8aa123b60c5c2718127028e28f484f44e387d646c4004902d007246f414e90dd1542476c27191c504ae474c0248b2f06df13b48e7429d801240b401c91bd07d646c412b91d309c6471414e8315198229b40998887213e22a4298836f05a6475a271c009205a00e48de83eb2362095c8e986eb0d7e0a74271894d21b9138e004902d007246f41f591b1009213ec5a343eb87d61aa48e243eb8a6a4374004902d007246f414e83eb23b6558c265850129c2474a1f5c53521ba00248168039237a0a7437884e307d6427c02181472972474c2808b5689c700e48de8009205a01cc26584e31102474a354c53521ba0104004902d007246f414e95171512474c8ed86a90bf64cb44a294350e13139c8e746a985a60b448eb852d213d14d6004902d008200e48de80730a6a471470b940f23a514d6004902d0a6a427c0328039237a0a7454491db278622149968cc70a5a475a29ac6cb053a0b56168812b01821aa2061ca8923b5002606191b1042a00248e980c323621b2c019805f007246f414e8a11213e0b5486e9517238a04ec74542d5825e0b52004c0c323621b2c02f8039237a1bac27580090e1225dc8eb830f277a476a061c03300be00e48de829d0186474c35f8939278633048ed90dd2ac6132c27b8535238924e60198885265a1de6b308cc70d0f427c29891d6818700cc02f8039237a0a7427c80c30ef2437418a8cb71052209c996875d198e0a248eb86870a6253fc84f4779807246f4a8b9563238a2cac8ed462989de473a061d1cf09de030c8e242d5853a1b2c16a8cc70c52475a384c29d0dd613ac3bc875d19a918a62968e8b23890b5643f882f196e085627491ce818700e48de951709fa1bf41ac82570da214ac0ad9329001e15bc26095fd096900e60618039205a052e26e91ce8073030c01c91b100d7133c8e74039818600e4601806a8073030c01c806ba38a13548e740398dee01ac14e835904c614a429591d7213e0b5413580392d2221e486e875d27860a248ed830f024229943ad40c38186052c8168629238a142460184b7167a082405d414b81861bdc0358033042a47140a5909f142204d417b86c516460c3c8eb94a723b5085601980c30dee01ac14e85470276476c56f86f91052209c996875d198e0a248eb830f27cd052e14e852b2362052c46e8dc682971bdc035875d27860a2410a91db061e43743ad814b018a0484a56807527a5030e03591d30d7e1c2449c902d006614d450880c3238924e68e987090dee18a48e28acf12711c2638491d29273474c061870989b6473a061d09f0d7e1bdc035829d1de63bdc628902d006633543ae89390ef24374187814b018a047c03a91470e12030c0504cd58d7e4f52628c6bf053a523c605c75d2a02330486e46298dee0a742a490dd0c52474c35f8e1d159e250ca80909e8c530a742a490dd00da18a484f9501028e23746e394bf236118a614e854723b61bdc035835904c6033c1f582d12362141c60588790eba0a2418794a70c51302e01c8cc71cde475a601c6f7053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x464a018c04f23a600dc81682ad0d7e00348d1803d237a028c89591cf03f213cc01892df228e08345e9950f00ba13dc19a81312a71028e37586e52326476c03f9314807b013c8e986e92256473c01b902d03f213cc018800d23463bd401e918100aa54fc8ee86bb0b2249aca6882a7228e464c03d8a08807b07e43d24037a39e00dc8c0803d237a013c8e986e901461afc9e5804f23a61ba4024800d234650ec8a394f1299e14140a68293238900f68e78037230244ac02791d3001a468c02480a309f601cc05b8153213e053486e80c101721afc01e825329e2451c0b38063024a0a840b2d30f2325049653a83f30ff650344a295612325028e024800d2346013c8e984cb09b613b48de91c500e62b2201bd1cf001a468c02791d3006e136c27691bd1016471201bd1cf001a468c05191bd101613ec01b40a3801a468c78291d70dbe012413e839504f60b0c02791d30d7244ac37480bd23ba16443499454806f00348d18f0500921b7c13e8e5b2a7a191429d87932739003602791d3001a437405181c5237a00dc2db91cf048a14148e281250a46464a092c4db054a47dc9be4037838a028c092918100aa003486e804f048a14148e2803723a646f48e784db0dd244ac0b291471bce23bc4a59455031302f48ee4165a3a6533c8e780b1017a30648ee91930b220a9466f4037809e474c05182450a0a47140e291bd239e136c374800d21ba01b409291810dbe01548958587017a09ec13e91dd05860e5435d8711128a250c4a3884d12c24d6445486890efe379c3b28763228e533c1048127028e427c01b8c1923260a9414582d502ca08840c442d59de63bdc9b78371061e117c21c8ea323260c442a2854106810916051812523021b7ca9e83cd024a4604a9e8587038a46f402791d3239e136c00690dd014601b436f80550b42477435d94f104fa02e48a3839503e224720e2c0a3024a460436f84fb0bbe51c42bd83cc8147003486e804f23a644ac816803101460bdc8de8245232640b48e9831705aa071438191da862f40b48c9805f23a60abc18b42f785ee40b218bd1c50276551a17bc04f23a6137c02791d32256028c8c991cf0a7e20bc4a58972838b1bac02f831712ee0bdc35c86868147013c8e982af2256028c8eb86b90a5e476c37281c5237a137c0308715129620bca1e91ce838b013c8e9852f23b61b9405191d70d720abc00690dd22561c2c1f582d50e2a47144a5882f038914be006915521b90b5627b93ac8147003486e80a323b60d24a2640a3809e474c15780a3105e252c294955d2389028e02791d32256028c0e2c2af0276151c6fe91bd25be451a092c00d21ba013c8e9912b007a049429791d7038a251499696610a62427a0e2d02d23a60aac0e282d523790716004919323a60aac38583eb038a1c2c1a493e68a5f40b4004919323a60aac01e8cc710fe4cb4417894505aa46f438583eb296239b4372914723b60f64a2e43eb89964eb216ac4df2a990496004919323a60aac092932d128a0b541f591bc85ab01dca75412585561de2006c125001a40b427d8505017d003609284cb001a460402791d300b6389416a8686838b50cc8ed4125801a46040049193009e474c155912b007a07148eb8cc7265a251402791d3024a0fae35f86e90e250b5602791d3001a4604155912b007a331c43f882f196e091627991ce838b00348c0804f23a60aac35f853105aa427a092d30f2379003607b912b024a00dc018909f205a00348c98315048a46f42a4852b2389003636f80551dea0032092c6df00aa3bd4092902d07d60036038800d038a0d1a1f5c125205a03dc02791d323260c546608885106a09148de8549238a14a429591d7213e04ac0608e86848b013c8e99193054a0d6459a870306a23312092c04f23a644ac4758124838b46f438280c8824b0abc0e284cb024a46f427b8b29238904960978124838b0abc0e29193025e4c3c8de81259f2a15248eb80a38a524712027d12b009e437405191a3024a46f427c8257205a00c4097952d23260024151918100aa24eca9e807d0b0e451c0f981671bfa20a442694452bd5049602790dd024a09148e24125809e0a4a051c04f21ba1b44051902d04ae141ca1083ea814b437412b91bd0da2141c09240a3809e028c86e86d1014a140ca1083bf07d7476c176c54f2379029686e91c50a920292051c04f21ba028c8a3807d237a0b5e05782458da2140c092d4210193153c8ed40a3a256473c0fc804f010606dc1068083239e028c8c080c92326020414f86fd09f22f4c6f584ef2389032686e86ff00fe37ac05fd1bd015f15248e240a3801e020c8e790dd1d7a427c09480a30102177421686ff16d237ac0ae40a39d7a5c0437e84f91bd654f45a79342809f44ac027800f00ea01b403c8077228e40b48de919303e600c416b91810146468ca7695eb239e2c7c26e814b26c64df2051c031054602ba027d1cf1df23bd40279181127646f4557919300aa44ac051902d006207e426e80c923463af4a7695eb213e0b0c17882e7029620a4413882d106a4d64993937d085a0bb48e281370a8e476c06a833d017e04941228e0c85db0544281856f2a7a19cca32414b80be3bd404e81272a162862064c04f2302028c8168ef5155e464c151912b03f200c402f86d11df2382ca3784dd228e16dc05088270eba) (ReplayFast.packedGroup 6 0x1d94136831d2d6622dc948405d859a00cc8c991cf001a46c402d91d70d8644acaaf805f161a0a7c8c088e71062238c42788e112aa476c3ba85b100065604161940280073af484f80332326017c00691b1006a473c0fc809d02524374093858f072a052c001838301a20fd45f1405ba39e00cc8c9805f001a46c401a805b053e0a8c8c091a32a6206b4b6282f52256427c1ca83b30b1e07e48ee85b11ac6238c473884f1062000c04e80d1024e54245f1405ba3b6473c019919300be00348d8805b230254c48958b0d287a1b1c41391dd0eba0ecc54f96c52345016e019919323b61bc48e7805f001a46c401a8ef51df2002436591a3161a44ac02d91c50a5a427c70a90dd2a2e0bac0a891bd1c16451c103806105864d4c43c935900b9018603a837d07060c3c19c848b051210bc44583d311de59ba02dc0332326017c00691b10012468c378803511be547c84f90dd05f6052402d96fb06f901769be85b72911016e0068dc7236100ce02d918100d601a4816803322564f7c05187c7228e238c8e791dd02ce213c0c3405b80b601a48168ef500ba468c09a812f213e437402680771545017602d8069205a4ff475e90dd0252427a02dc06b00d240b400691b1006644ac01f805d21ba016c05088e71062085404e405d80ba01ac034902d001a46c4019912b007e545c8de84d300c2027441492e1014301a4051902c80bb01a48e2805d238a40b409d813127fa468a02ec069205a4f7c8a3805d001a46c4272806b006644ac01f809d10524b846b182cc80d701a48168033225607cc9ef914680d300348d88033225600fc37f8ef515364b3c8c08069213e028486e80c100d6471409680a5234651cc8ed80af01aa0b648eb966d0a020bb2057c6cb107220dc4ac88e10e72375c8eb84cb2cd9029686e909f238a00348d882d1272220dc4708dd709c2473a035c00d236200fc28493dd23ae0b6405291a3272201ac41c91bd12b22a24a0e91da814b14241f98f4680d700348d8806b1bf10286034909f001a46c403886ff27fa45548d191db01424714284951727ba46f48eb806b13d102862a380ae80d300348d88ef515364604365807126921bfc9678479077a00cc8958043019202949fe9155067e051c4cf94c328f602cc8de84cb039a473c8a380690141032628496f2814b437403891c527be0294057d40f237902968a38063001a46c477a8a9b23021b2c37f92cf077a00cc89584b7099a473c050c42d10a1027ea3991da80671bfc12e800d1dea3be404f85b7014a00cc8168071259e01141e091cf269211e4216816b040a0f6c6b383df00562f6494282bd0c36184430e842f019a08a43e583b7262500ce0508033014b027c05784fd014a473a057d1cf013e16dc60f80a5a7be10b204fc09f014a40b42848726814b00348d893df228e028c47193270f8e473c8ee84e903ee16342fc40a3801a46c43e391cf1afe477204fd1c5013e40b43938501237a148c149409faa624604019d1c5001a46c4272804127be451c3e391cf0cee47740fb92d4801b0034019902d013e474c28380a3013e474c019902d015e468c14e80a4815f003404f91d30012028204fc0c9013e46f40e29181015e23bc4a586bf09961ba438840af838a4604019902d019214148e291cf0996027c8de86e9001a50ec2a4914721ba0f6c0a6814723462b3c84f409f806640b412b84fb0192474a019c00d013e474c01980a1aa624602019c09f23a600cc1df91bc8067027c8e9803305520a7c8d1919327fa1bfc86e8deb015d00ce04f91d3239e1374030803301a6464c092914703ee02844148827265a4d64a1d86ef23b6088416b90dc84434ff41a491a3294e331c8eb412581a6464c04f93df23a5034e006809f23a6473c26e80330da2014c77a8ef91c161bdc8a380d3238a14ac28185290a3a427c25a91d70b461b1413582d912d621e474f869103e21d741de81270252370c86e830f048e09d2069c033013e474c8e78e0b228e152486e807506dd027e11091c5013e07148c0409f81a6464c04f91bd0a92437403b8125154a468a110c0c9099600342958529239e427c8eb81c523020ab44b581f10441034e06484ab001a034c7c1918081a7034c417894b054e1bac06484cb2961034e02f82a70192132c041800d038a46040198adf014207c406991cf044307dc8a3816b00a612a4295852713024c4a069d1c501a604c204fc07f013d0716027800c824b00340298ef5024a0ab45049180824b049498a91da824b027c8de86e90192132c00680531dea473c5049181024a451c0fb943b26c62bfa092c25d001a014c0b58d6f07b24cd4671854f21b9027e06484cb1dea13dc8e2812523b61b940e291a3157e460415680332962252c417809f21ba0cd4a8741c5819213dc8e28125239e1c2c2658359055e2ca412e800d00a607dc8a3816b1ade0f64015829b2616338cb274125824a0abc98a91a2824b032427b91c5239e1c2c265800d262a468c59481f7228e35bc1ec84290536517494240c9801a16a438787c881471c9c8c9404f8dbe3e0a01ec6e9014646f201bc337019100c603980be801b00348d1804f23a644ac77a91cf006e40b4279803d237a028c018918100aa54fc55f91dd23261aec15394428063013c8e9800d234600f48de80a3239e00dc81684f322561afc15680312886)) (q (ReplayFast.packedGroup 6 0x468c003800b001a46c435e87152d9a25144a190dd25c201b42df909f2a02051c06291bd09fe47149a7800127f202aa018c0192346001c005800323a600348d88ef500e200c437186e9237a13fc8e291cf006600dc8eb83e523020d1c36e91dd292e1b0201bc00323a6002c01886e9237a13fc8e28007001a46c438c894525c2521484f81ad1b8e4602018c00d2362001c00191d3006e00c201ec00d2362000c8e986bd128a4b84252858712864d64003800b09fe473c8de87a31b9e50ec8ee912b228e0814212816b1036460201bc007001a46c400191d30d7a01048c08715128a4b8401f912b2aa6477401e84a08033001c00691b10006474c35e8019238a00dc38a89651c36251401f8041213e4b84895918105e612841dc91dd007b16348e740378006474c37586e5013e464a00cc0070016000c8e9800d003246c2018c6bd296d00660ac84ff239e22ac8de4007800e475c0188019205900c601891930006474c77a8ef9055e0ab48d1805b23010066005800323a6003400c918105560c348d14019800e475c018919300e200648ed8ef51df21b64023928f04fa0d1c25d82ef0e1646f451683d10a9e0e9c1a290dc8063000c8e982a705420a9481691811e0a468a00cc00323a600648d1803123260a9c150902d1e0a4602018c0192346000c8e98ef51df2016ca399181055a40b200cc00323a63bd477c82af054a0aac81691932302011c25d8298800f000c8e9800d236200648d182af054a0aac81691932302001c84f8df913d2138c86e4007817a477400191d3001a46c477a8ef919860a648ed86e5000d0066005800d0006474c00c9193054e00c200cc00b001a000c8e9801923020ab4018c30d2059006600691b10006474c35e8ef500324c548ed86e514120134769909e80333bd477c8019001e01dc03f90dd237a544401882e7006d00c6a88827704f60e9434d869d065a0a5416083d0801700348d8800323a61af4005902d006a00f415791a300622c6202dc6d905ea5c0413c8011001e0ebc1d29449065a1a9416083d1266900f601e800d2362002c8168035008b000c59d91d2807b00348d8800323a61af49cd8717237a000c8e986eb02c900c6001803d23a5002e8e7800b0006474c01891bd0dd200348d88b310b6a5144895400ba39e002c8c9800323a601148c0872722560aac8d1947323b600c48de86e9001a46c446d88dd26b250ec2a7914721ba082440740458062002c8c9800d008e473c05e94f10e4e10b42d884270bba365a019c00323a600348d88043008a011c84f912b2302163c4cc403182ca002e00191d3001a46c4375800b230200c415291a3017a3c148ee91d7000f001c8e740318062475c00191d3001a46c435e800b23023c148d18033237a01648e286eb0a5a427c01d94b680b3000c8e986eb001a46c435e8e1d1286386c605909e8067002c8c0803123ae3c148d180590066437202cc00d2362000c8e986bd1c2e01948e28977018500ce00591810062475c78291a30006474c375800d23621af4ab191db12ee0004a5b40318016460400191d30dd600348d886bd0e2a251497085bf213e00c48de800323a600348d890c70c56054c0a391c52346385c86e4031801a46c400191d30dd61af438a894525c216fc84f89430eba370ca808c0b21ba468c082815316fd002e00191d30542002c4a28030801700348d880410006002c8e94031801a2e2c8d8400ba5c2277a001c0332326000c816800b230200248d1805922560114105895f21ba016ca0c8f470061016e01991930016460400491a3000640b402c912b008a082c4af90dd0a12140405f40598066464c00591810012468c02c8003205a00348d891cf041e23749ac805b0a1214048e291bd0a924df486e85b7085a151c036814d0412476ca6795670eda079c19e801107ae091c74c405b80b200348d891cf0b1e05dc3e385b11b31002e8e78061001a46c42c7800b0df2476c0199193000640b4a6091bd0dee0164a689147000640b4a6091bd008e53c428487f88017000c81694c1237a2a341ca86cf0586011c02c8033232600348d880870a124714a9880bd2256477401f8d6311ba23844719359106e2404427937d0a9210b486e94cf028e049c84f80d5001650542f5856480b3000c816800d2362132c8e784cf284646f2001c00d23620854019919300be00348d88035239e016c02c912b03f201748c080690546468c3e38ebd23ba16c484f86c71ac617f447188e70cee213c41891c5013a000c09495eb21ba00440078dde80d300348d880332326473c02c912b03f2017c57482cc80bb017c365829f1619016602d86f9239e00cc8c9800d236254c48c08009053e468c3e391dd00ba16346bf91d71ba6239c36682c310624b1c56f8059024e0be46e0405d8012468c14f800d23621b2c02f80351dea3be48ee858d1afe2ba46e988dd11ce07c40fb82c305b21d744188333228e427c56f826d02d6012c0938395035606c41be822904560c3c19d83310b560a1c217857d077a55ca02dc00d2362016c8eb86c300d201748d14069a39e00cc8c9805f001a46c41518009161a4604030d531225501768ed805b23ae1c9400691b10d8600cc8c986f1239e017c01a8255091e3bcc77b805d2a62460414f87c723ba16346bf8ae91ba6237447381f70eba4a2419982890e5a) (q (ReplayFast.packedGroup 6 0x12441388a43148e27e4694879b146e0fc44e18a3b0bda07042348f4b117a1712138c6830aba11bc138856b13610cf61359657143602cc526868308de157413895bd13550a2eb2b865d0cca286c0598a4c84d70cd41fd833504221f3cb2b8ce1067a2c5c58289e105f219741358a472d2a3c3c0db828b051109ae32e846f04d62a3a19ec2112cae3384b6395910cd60cf45268a43138629742f6863b067607041f88a3a867b1a0c2ae833f2b7a0cf431d89b6867f11bc093833d0c760bda19ec2110f9e595c670848f092a1244249833d149a290c4e189970cba02542f688c311e6158427a433d8f9e595c24a84930cca11bc461886f2bde26ac547898e86771f3c32e828884bf198c12f4339a62e154212ec4950922124c13881030cc6102412e41c98786072219bc51900550cd61808afc851312542488288806704340198dd08667033ca3c43318e961e64476431d8cce4f0218bc035005212cc2d643118f2a4ac2180d5bd06010c360e38e57123e1712180c9b10602079452b430199c22c2c230856104e10bee47a82d085f30be42f985ed162d0be64f085e513cd0bde1388a5c85eb1c1c9d642ef8c8219fa176d3a50bb21ecc9d642d787f22b1a138c10304e10b560c9955085a3123c248809509e90b364f98b39053a2972160d4fd0b2d0a7632f822b123e435a14dc437288237ba14cc10904e10a560e083dc8527123c24a863902fe23949e2428b8c7618e45934289832624442e24287920a165a13eca61016628c213ac641171109c624884930cc64c6412040d986ea0362136c49509221e7c2e5426b90e2207411542618c7e4c1a12fc4910926154c08189b084bb560c464425b8c36537a12bc9a52c5a2832102c48f005a1dd410281772b3228a2123c65f0456246443b8213032610245474245ab46248a115c495092206fc2e242298eea00b2110c55d0d05085633795c4841f024c10142058b3617fc2cf41ff88a21e3487041e7820a040c64441cd8caa233c46b92e91216155c3008678838b30dc4c641a79bde4be494841938926125446141898c8a1e2cb0285ab27d615f439d802a830f02bca5080cc82f7085c52c862c81ab11dc225864b01a905e61fb96c7035d059657194f082a70d3c0a6835682970f0c2e09208828f054c15e80cc82630adc1ab412d822a0d42092c125025a2edc0c18c06825b05f40c08c5c824b31145f8817f1a9104761cc8f4881eb1d848f840e58daa1cac01540158d7e0aac389400b802a002a06cc01501b1035600a881281a700545004017802a005a064c0151d09031600a85a4818700543dc40bf802a3c8a05cc015170102ce00a8ee6815f005451940ab802a0392052c0150cc1028e00a8e1281430054708409f802a596a04ec0150ed5021e00a8d9080ff00546f1406d802a3702035c0151b7901a600a8dba80cf00546934061802a338a022c01510a900fe00a87aa8077005461d4035802a305a019c015182500c600a8bd88057005435b4029802a00aa013c06727c5008e02a953e803308b411784110c22093200ac47100620054014844714fa4bbc39a8085108600cc00c8014803b05e415182a921bd005657d8027006a0474022803f002a097c00e80230fae12046fb4027804e29f4018825f04b62bec1b6836706c22a1c4ce8aab004a200c4d14027804e3d8c01a87af1395009e0138035023a0fe41f6803b13ca292c59b8adb15e610e43318467090e4a048ca403b804e00d408e880900c20fb41fc8177007601143af81a700d210e424388cf11a649fc261806b138228e452281c10bce07fa035ce5721ae274a034ca5b13e22c942f38b06807729f4018825d04b628fc56889d70cc6119c0e3914b22ae0a7c7e04027804e4f4c7b14027804e00740308207124200ea030c06114fa096c12e8031205e005400e8035023a0fe40598eb1017101863e387c500c101960fa81f920150186130825b006a3d8c08e86691ad60eea02ec56902c5016e81a805b24260a7c840405b855a0a84821405983063862022c9ef02f500c6018803b08e20064019403f890a00ee01d89ef1ec500c62388030807b10cc350403180621ac4355803d06ee1d645e686210916210a01ec0352c36273a01dc6b10d561a8c35a87491e1100ce0198616806b1ac435586a30d6a00d4784403782ee16ba01ac9c715f500ce01b8b4a8063160c0188b4300662bec0bd927b070600ce0188019168500c62c18b4b00622bec01a8033006d00d60188afb0b062d2c4d7835904be096c5138035007a0dcc53e8aa7007e033c1858735010a00ea01fc99b10ce2114501403d944e160c5a589af002a008c07a8a9101a2382401dc843006f1ff45a840358062122c57d4033842e112442140318b06271a00cc3f7023900364008ba88017112c6e04007abae588c3f9400384e2383a000c00323a600348d88709000240b400691b1006a0114003400999720932003c00700061c648e94001800e002c00191d30032468c01891930012460400091c509fe473c8de803312ba0622019c00b0002471427f91bd0006474c01891930dd600648d18007001a46c44a1803d181600ec84f40018002475c00c91a30062464c0049181008e096c00191d30dd6001c00691b11c36016470b909f237a43740a380c5080a0c0403993950a66064a000c00323a600c48c986eb0032) (ReplayFast.packedGroup 6 0x125455b947d02ee165c2b195d08143297459389b724f64fcc54c81d315d608a4580836b2c1a029446784830142226c45a8a77155908a69f986310c9a123c24a8491092651f496d817701be165c03f856312064f1c97480f70aa5074e31884910926074c07b85630452154a144c22105122d3217dc49509220c32144c2130ca619343e686330512071ca5e87cd10060be41f7947d15ae05dc11e42f995e2091455b4221840a0882175d4090826037c0c8807f005210447d9824885ab11fc030824885830dac01e42458f9a123c24a84930c6e1ddc122428b80960814110865318661dd4af88b21092a123c3188595120a24cc4d882878ac619e213ed1f9091e1e6c8f192c902ee14c47668ed1164208f62478495092618c4160404b809627b2114c8f70cf1077e08881de809728a412f823d045206fc025827d164206fc0db8a5727a658ec052427d836e2bc452093d3160658ec3fe8b00814b200c4008b58809706dc0df849114ae11d4a54824927a60934308861f28fa4b6c025814902da09b40528079236909b659387fd165909ae4db87fd137505b6a5484750892085c8fc839d05d60df4217816d00c108f612f86530452125424885c51232217c514826d283e28a411e8a571e222d4c3fe8b27068234a41358acc84db08a412f8a29047a09b424884950ca6171448c885f283d09b624884950ca6171448c88bf04da200c4008b2714ba2d64694867128522994566967915d509b63298b010f9a18cc76e8288817319c405c40338066524a12bc67101a908f624884950ca6171448c885f10ee084c14e823f08120a243178633047a284c50696c7145d08f611e810304ae3c0ca3e426b8cba11a43cf81c104da0e1caf141878c3a061a019c111006502e62248475017108a6102822904d6288413e8205050e2d2414589ad2bf21ffc57b428b840a0a1c5a48637040a123c24a8edd05620a2c56089030302165a143c457259214c43f4427d891e46a2135c2291dba18c432e87cf0b0e16dc34b848f092a1a3c345869509220a2c16882891206165c2ca818103e61ff43f7877b12c625844aa89450e6e09ac13e84cb0e220a1c27d84f920f10a1e8358507249d09f6248827d24a241ac02495e684fb09f483e907b2776003caf3427d80e6131c2ef426b891e124413592452472417c03993ba84d7123c347868b0922132c388923920be1404920422984522d4c1358a5684e3243c3cc8e7e84d74bac3a58a650f32125424884930cb6170c48a881f1eda156a12fc205168909760db93d2848f0a0c1e54229840a12542498213053a197c0df822b1232207443b823f0812248c3188a2115ee57e4110c13d1359081619f824704520814110833504d63384248849304ba2c4c518827d089225044dd81031c7a1fac57781bf07de27da12ec2470442097419a4247845208141358ce1067e1794589961b141d08a619a826b0b0e595c67082291612091c1fd82f8848f08a412f826b0c72123c24a8287048d097e19a826b2cae05fc0c189e707ea2af2123c2470452595c19a8205167e2f743a5822111f2124424985550cc603dca498a4c848f08a4b2b8335040a2cfcae58b3917ba1d2c108822104d6125424884931de223e42a84229840a097c32f8271048e08a416a81bf13ed0b5619a820504be09c4123865f0452071c1f78aee845309ac31c8211066a123c24a84910b8a0a2448887cd120a2d641148594848f197c135863904220cd424784950922572c76587990b860b4448887cd120a091c4f9859707ea060c5664271866a09ac67085e50bce2c4c4ee83f516f62ae47248ad284bf0cd41358ce104be290c13885e707f6277212fc26b040a088419a85e504be09c6110833504d612442498cbd06025a5212fca6104bb2f7416a8eca840b0cd4135848f092a1f3c19f865d040a084431c828b120609c412e85e506760b442cb81b70f3e060cb4a8a3b07d228da12ec65d0f9e064c488833504d633845219695036e0cec13685e715a656cc4ee4205867e19743e78221040a097417d821303261a0c47c856b04bd0bee6708a0f066a124c4fc8345197a038c48a80f71326207c50f425d8c7e081419f865d04420cd41358ce1091e1254059947d2bf205dc12e8a43132e179419e859713860bec484425d866a18fca3e81772bf2081419f822104d63384247849504260a2c48185970bca09744d34345866a09ac67084950922283c4fc85e512ce5a52102c33f0cba088419a84910926081448192e90aa603dc65e8a2914ae57e412f4205867e0d141358637066a08145a6434584d618dc67085e50d062c3cb148a0e86830fc4575433facae2cca19ec33504d6123c24a849128fa05dc1f785971206243c14585c304261e7c51d425784ae2c0216ac74b0f320b52180c1b701ee1faa145c49509261f3c32e88c684d70a2c180826b16063d5c578428b84d60a2c5908f5714620cf41fd89f6867b08446708b132cae2cfc2f695912d8e19443358b5914c21f3431d81bf05110b5624a84910926196c2a896410b850b4624a849105a90a2e135828b05a2586c59642d18f361124321821f19c21244249961b0cfe1a0c13e89f7162619442ae85ed0456245447a881f05a2154c4dd81092b3e2ac2145c26b2cae586c59f426b866a09ac145866b01665644509428b867a09ac1458ce1092a)))) (q (q (ReplayFast.packedGroup 6 0x36c440182351b1509f6030943884e31004193426d9006362a12fc3871d6908d66d782351b62097c1258c1b1e222e8433887d70c6611d410c92cb2d3e46143e2826d088e0adc1b983f7085e0e14ab983932ace31a46738d55012605f4b4d8ffd05564002136c56318d2343472880d110ce2114b268ce684bf08d41258f1104be306a135cf8d1aa65a9c1c9425f8ce25a7c3cc92cb1a6635b41fb825f1aaa21841c388b51d6a339a12fcd550ba631a2122c63518d508d65d0813d1b62200c6c58daf048a32a460d8db11742097c319844907e208d212fd59d183636c43198d0d18d20fc41fb8ce71ada38846aa425d86d232ba125cdb10ffa36ca122cba11b6232a41258d3324f62e844ca8873108a34341af824525b9092e60d8d330c662654634886f108e37bc1fb8d54848b033c50142358cb2339c6b6809308ce06f48ca8563020638d47e088730be205dc4228da5027e192476f4233a56e0c0c50e839105fd08c60de8e34845f0404235809306c62c5203dd619266a01ec9e3422b88fe3bb412681cb00c1088623b92ec842b21bc438881111725aea102cc67232907fe38093e7142d06660ca94de8327191405584b328ed03be38380ee81a71e4ca5a401784be034c3fe80171699034e0698b52802f034c0c9886b16a6005c12f86350422125424987cf0cae183a0c9c1932d8e2c8400b958f045d064e069819904be09f458140efa5f60f8c03c883a81a7064c0cc801704be18d410884950922124c57e89fd1666194c0ff879901a6295c12e80ef0b962d3448896c707f6211c4618b2113da100c8f440d384be194c24a849101a507fe12f819915fa27f45998653032612442498a650936295c3a582fb1cae19dc19c41938332005c12f8635042207fc3e68ae528524b2c3de86510326244412f83f307e2276457a8a410bd608aa0ffcae5169a1ec40f687bd04be005c24a81ff16662bf456396d72d8e1dd459085e31219066612f8801033211742308b5315ca4b2c52b419984be20045a9825f100620040cc89ed05ae085412f8803100208141aa84811552393c52b82210cee0a6210ac25f10062d3410a825f16662c842f18221045f51ac563422184be005cac7818310ca241c136421584be20045a9825f100620040cc8233125627b45998ac72b42115454983f315ca29fc1b3803d0146295a0ccc199040a08545a981f1002e097c31a8211092a12441108b390bd6194c1668a6525961e645758e7f05a2070448c840d117e0f22110c25f002e1254248892b16662b1c2f5829d0ba6295c430827114c908560cc8b20840b2d4c1aa8411169a5684590419b8f661ea4015419984be005c2f8829281df005c31d87cd0422125424884931225038622980e70469005e10280171689034e0e38e570077247c2e540179452005c01d8b4d259247e4298848f0cee58a48d340c38186034c76184810385037e9d985dc818f075c96480df01de00a205cc4a90ad2581429b403b802e1ff4070803b018e27b201dc6330fba1f34401867515fa0fc44f68495092617d42f5803b033227f452680b915b9066624a849314c22bbc05cc2130e36465201dc0b9162600ec59f40e1802e1ff41358803033203846ed819b0cb227f4520419b9bb619b431987cd091e125424989fd15e2290432694bd04262adc46387af0eee240c2ce81771ad649ca070c3fb1605028611894090826104407080d7014106661fd8198830f3744074864d27e606340c3419995ea178c578418f8336063cb0980af03ae029c1064019803259140cc818d0149031e2f88b20807719bc694857b0c92085c10a928324e616b4117878f08221064257809b049a031c01d42158cde15ec0ca81a5044238b401d8029097e0852110c66f0af6192410b824b250a3a0401d8421286d005e110825f0ffa005a11ec4532b7d00660ea963f2c8a006420d8411022249cc75080ae845319bc052824b04523a0200bc01716660914110825f14520a1c5a680c914ae5b1c10986570f9e27b45909427047a060456342878442097c13ec80115f909b624784950c62165a122ca29048a478c5a64245848a2bf4514819d02ee005c110825f1666195c3f687cf173609f4136828714b909f6110825f0cae09f45144287842608f2122c2211002097a064c66f186a11d496491e301920932114c0d700750886514801704422d4c1148233969a08144018b4484432d4c5998c3323f228141104229966627f457e42218f061b54247849116aa031491c4017802e28a20e9c933050d02860c880a500fe0922025c0a515d9005e02582050c9a02845af95f901d24a5c11992c91ba24fcc208818d030e005c5288b490cb62c7456082130489005e11081d3002d061e1198411014a092474081d1030e01fa052c111021a00a200bca5d1602005c05242218ca605dc1098221164e3b8411e42218426200c17c40a180960a2c11080a1045209ae3cd880315f908a6114823701421e6c11089b7160211842b182f6845302843cd82210452297458093f32812037c03f93d3014908a6050879b044206d40e9c803148106d60ce823127e60baa050c2210ca60a2405081d3132e52f4401826b036a26920e9c2210ca60a24050864d03a6291c9f9880315e24b6c06f807f27a609b20e9c2210ca60a2405086530c9a52f4401863303a63b7412241d3891e) (q (ReplayFast.packedGroup 6 0x2e6c93d81af07e2131c265866f08ea093461a821913fa111c74c8f4515c20ae425583b70f8e1f14af580010bae13e4a8b830105d6047433b8137204904768d3912322ee04748e143b787ee06bc1f8929513fa0c041db8f5b09461d9c4ff43b7aa7e0edc2ea87c8898f030c5cd89fd0ce602ecb41856f0ac6408c26383008a471a7c35387208a0702247d345018be2366227ecde9239a164c8d4422f86c617c433a84fb045e43ac1418c9289f717c408284e289ef2b646f844f59fca0a947ed44e39a5e1ff469844b7888e12da266c3af0f91131e04995de897f44cc83881f322cd12ee826903d054a41ca25bc2b706e60c0c7c184ad86121b6418144ab8c4a1dc421740dd8052037406644a58e66563a250c43f087a316224ac6350bde3122249c38702fa0e7a248c4f309ce4172247c6351cb110a62308365091d030e0619683084b2e544018ba481875a0c061840189220eae40088031b71030e33696370f5e0d54208841d083e10042bd86450756175c24980c28803393c93d96372d060d5422d8b550e961004212849507f210a224acd8308e2351c6f68c568803200c6588d391f420d9493f8dfb119e1002249c78f0f921b343698381060912466ca87fd1b25123e748899488e3348c4ca8c9c885b315c6c18d9316fa3002214cd830be23002212c12121a6040c0828c82884312f4386407d8af6175c03e93c088330d941b68cc4881b1bcc4b744098c6618d462c44058c6a18c462943a78c6a18c463242ed8f660e9a0eac1d50cde0bb2201c6a70d361ecc3cb87c887eb08242ee428f81e20a3a1f5c4af0a1d0f961f283eb09a237321f5d1b709d640821f2d1a52356137c80f43e3979617c465343df90962dc45b3817d171d0f6ea9e95e706150f5e15d830887a71f5c15b875687271a6c34f869d07264d021e8c31f23150f261dc8f9c877b42b483b812922110eee30994f887731d1439f802a876f57acac4850e875f1c7438f802a8757596454543a78af6021c0cd84b12bc90e96987956325850e662c0877281db075c1cc40dd81ba03b21cec28307890e660e78028872332cc3fe8cb086e32e1c217436f974e1ff45d24301984a1ff4611400d8602200c006430197321ff45cb416fad0602020b6c16d07f6099a0b6c2170102478c13394272d8e5ac40b7864f0faa587496d85250c5a194429683f102da2e84180868302790c068f181771952306c6b686c9183617c46d2416d84ce0fec040826702d75944327947d0faa5b1ca13816d2d6205ac9e3426781022e846c5826719521184180927f119e1184b418b771a19099e133827501010d3e22a95a0867b0a2444542f78e860112134c0452b0d099e1338dae81db03b4014426785ee0ce200bc26704d2005a17bc08117420bdc2b18c692d060cf46868e4301ee040ca498ca8868f1d0c975834114c90bde5d0856301022e841a2829719520bdc699941313b50d1622b8c332cbe01b43c1806b0f5a561a1a0c7a700d506662bf8198867f024c100433d867a3432004c1cb031a002219ec36b1b150bde69983651b15093e21e8226810336c404083fb049e587c17b8d8a86771dd42ce424f849e2e84136813c8673362c4008db2866712b429c432788a6294a00bc289002d0bee306956a85e30a0c19283cf0e961e6424d427185ce0bc4217424f87f602020f5c7591cf102060408db08283050411d879910e649fc476889f119e1d2c138414188c206f411d887124fe22e446783fe8103306c040823517420bec193814105ee3434654829906d6118474181031b3a21cc422814282830bdc23f95651a1a1ec414c836b1ada367422e856116ee234446a8847108a3944634866b049e3bb49e981eb01ee05ac1998140864f0bec040823505ee0adc5d08439090a1f5c33484812aca58bc14c8b7b0e021e9c3a88d9d005602543e28745064e31a47308da509620cd6a2f83fc864f085c22980f31efa10bc1d5830a861b05d401443019d0632a20a1c09502850bee04082351a660bdc5d0836508be10e414c8d9d020a02542b0882085ef1ffc6d94017802e1a6216bc01712790a2600b8814827f005c3fd411f802e1e82040cc1b051202046c540b58c365092040c23518d2020431f8ba1088602d408f8567053219ec6548db32bde21bc4238b7d1622369208fcba1016a11cc31d811f195236cc6ce846f0cca57bc08180950ac22c544378359108e23146f78d54823f2e8465484730cd23b2ca1487991b3a35b43318103012a158410293cd1aaa0d6446240b58c7e19ac65e80f72b225674340855d0ace36946ce8d0d16fa0254068813e810331a411a8ba1016a0204090875b14f232a408183f103d20b5c8614081974202d431f866917ba3b2ca14829927561c045b095af27ce1cc4397808105ee266a040c1211742033c06880cd0a7a3434a1484770fae111c18580070176562402a808116da383205ac63f174219ac65e969507ee577403a95910d02047c3ad8a79035e159c0089127016a049404a902a85f30fc46b642f790c249fc65486631eaa465468e42eb835e3f6484880930ecd0b5e0de8d6c85a305f40bf8d4e827f49d409f42cd837a0a760bf95cc853318fc2b395d285130a246c582352b3205dcb0d8ba119520fc46d98ce70042024c9ed4293aa4a0a2eabc813e851308d40598d8a850f18ec6f742359b5e) (ReplayFast.packedGroup 6 0x34d4384845f086a192cb168c6d0e6e30841a388d10e321c6a39bcd0f1a6a1ba465586710432192c6ed93d303961cc653292eb0f4e2d8402292f68e5b343c69a87090c960fcc610962d18da117c38f88d12492211c44988af1aae007c0be8da91b121cae39a85d719d11c7e347871ba492355a38cc21102fa0e1c165471787ce4c3ca05460397ee581c29e44c9816215a40ae433b86f63b22022d65f2b421e2c6c484130822132439d804500561fd437c87c885b3192c39d926d0fc6127c19d42cb915e211c112822307360e7c30182d9059629aa38ad60127311a96240965f04d201b420986a500d60afc01546a58f061322134c6a50ea609a2386c70d119d1c462f396bc8e1b49fc79a46058c0a3c4a327d2a50d1d013622b864f2bf60132384c35d1a1d1bde48f8ea883ab0754b22438d88460e341a946f18e9a232a377c3610dc11ba61f091868dbb0dd415b8aca81bb0dd415b86dc8097039c052804b03a20372372cd351a1e355c35c8d708dc310dc43146dd940e11fc2d546d98bba0eec06292e283ff115410c81fe8dab0fe46ab46cf820a040c5e046cd8cb658ca217c42f18011b1e1b684868beb17d472b46c188be0d8424342df85be224cb2e46b18d62130235ec91711411aee3cf951c8d73117c1c38ab5068d1ade7248bca8d6b0d7401e46b3a47e496427490728d631da435446ab976a2ffc0c18bee8d531c0c98783508a1b144c37e850c8d471ebc47646a198021ffc611469d8ae639945624689a9ca172a123c3612b4e091a330d58d0a9d077e344867883b719846f741a38fae120c338803127a64cdca498e7515c637dc1a192ea815f4f4c0ef949303b602bc0d180a48d3311bc30b4697892e4dc400f469590ae0cfa349c2bd00511a4669e8d1f0d1633fa347c433090d1a2e1ae829a87c34a041a3c43508be20620ffc34709064bac53293d303fe2d841f08f8c8d134fbc498468790c2243c53343c790c2070448783c685ef4bac53287010ce2112c3ea847504324b2c2f782f7068e4f9c15d8f8d0fca555c6a9468194d20b4233ac4492b3d09b61368d8c8cc305f476c46579ada2644654464998e61ff4638462b870e0e72314c35b2801189645e83c68c2f1e7c756460d88d63a9a2fdc7772d690e661cc85ca8bf307044e645f590ea2614631427f84fe5b42018c45301ce00c224cc0f706490b463388483266e4f4ca4982190fae112c24c83430d6508b61688c4703023182018d3d329262b8c018822c873b11941ce45ef889a1f5c3c68a170e861cf474945db889a0adc4e88aba8baf10cc1b382652a82102c1cd45d587da357a2e5c1c1067d170e1f880208b7f5b1c6a845b58bd659ca2d5c115296621022d2d651271a478a2d1cc25100230022d0ce4f0a09167e2cf8d051006345a2cfc8010ffa340a2c0c5812da516761b482de8b3734544008d008b2b156c4018c748b274c7468a4587972a06964008ba6832b06940ca8583821e044c014423388f2085c22982b701ce0dd411989fa8acb32744008cb28ab731643fe8c5a8a8b05fc2a245578cb214d22aac3f1152d154e1f88cfe8a9f11941418cac8a9334ec3fe8d388a8b06f475b453f837a34f220ec35b195d009620e80248a6b17c471f45338e9a0a0c90840258892039c0128d452d9514be23687cf02e1149e3a68cb287a3434c1e891ca8a0319ccaf685f50a01149661285f11b5903765c380dc82d70fec0b540b98c8a02e20b2c20902c9052e2de814a89f7199c4d441618ca613ea00ec01d02c109fe13f8051824e01421ecc3d9252913e62b18f1e892710f424940c7839e031a0bcc3fb02f111a623484f88a0b100442d44a1886612820b7c0c302dd026e36d809a89f718c477144f983823d2a27bc63d1c75138e32f8e5e898f18d433c44ab88be1184644449d88ba1272251c17d2b9912266c387fd1b0910be1ae8be68843195c220848e845305fc6a041a3889e068c116417b8cde1f548fc864f25925944292817b045109fe691835f1a010146701836b19e5013613f8051009a176a08dc11b142904761f99294800f19b43de80068187047406189fd2d060dba118c5f104610f66a87944b07b21772179c2f322ed100e25e871d08050dc63b7837088071ecc38643d789ee37721dbc52b0dc10e6626189350cf10bcea7991ff054248c2175c3b91ccd046e08d935685cf1b34aec42a5a7ce0a9215ccf9d2bc90a961eb8758845f01bc03995c4823b030cace9683023907160e291e724020a8491941ab84824dc4ab6411d8186111c17383f124f627f433983f707f64a5415c875b0ade2a2c0d581af023a1234090841b045e1f143e38399075d08be0ee855d142a4d5c28280bd060208bc8e3918b054a466a117c427045e138a0d5ca8b296a06ac17687c708410b9eb41811d018627f4339875b05ce0ae42b78a8b035612a4176871d097a1c3428785dd07f659fca6242e78ce6030c15c856f13fa07743ad8a8b023a048422383f107ee12241fd830105d6142428284ff253e559c20185dd0ede1ea43e1819b07721b8400282e705e610bc7ce936485d7024c81284fb1fcd0ae608e812103ce162a0eeccef0ffa33b20d5d4b51516021a09bd5290bad0476b4180c3098e11d461a83f7173649ec08e866f049a077457081ab29c50476061866f08ea093461a811d15c2533a08ec0c307ee))) (q (ReplayFast.packedGroup 6 0x200c9758a651aaa356c3a587010f3207fc9f38cf71b120d749cc83191aa1064e22c8342809708f46958327031a18540254191822204340c8803503260292051c3150906117c0d2867d052e192c4518a230862312c5f9863506aa028c9658d551aa21a442f58e268cfb06941ff4315ac4a06960d2873908a218a20f5d249080106960d281eb062a11462288a22862b0fe418a880324f631c41f6845f090a19cc21b867d14ca308c6ba8db10f3207041238e768cfb19cc24285a08347200c61140af815e068a18ac67108be121410c867305c230fc40185a10c064bac5328c231aea36c41c48c710f32070432985eb062a5af42b88dab0c8a5a821d5c35d18790e261ae8d12866715a408880a501560cca069c95b01a601f41c4940483d751ac1d541b5ad4e20ea065d3d30396524c6ed86710fae086432681b50cfa032c31685850d4e1ab43d381ea86331af453341a5834a5a0c18c41a58e6e06941fc8b908e6f0c6439b946b1a311ce64008d3a8e6f0c64a3588010e6e312c14b8d5c8e6f0c64a35865d93ea33da314c8031a710c6618c83ff9006356a18cc3f9034b200c24281a517e6308c2288a230b4506960d284850ce6180c40092cb28d635720d2c80306322e945c884511446069218cc803063220047448d5c863351ac24282190ce635d469c845d06ca14142d092eb14ca19c411a87990f5a194c2f583150ae215cc6d586452cb21d6218ac1c10b8e246441188bf07fd0c4e2b183188477084c0de821504760c5418996028c4b11844d94603a59614121a1c2190fae120c9758a6529260d0c9e944f58c760a6a245c46b2b6d0c5e3228316866f13d415182af21410c36056820b0619055e9d186028293355c19b8377029257e41bc8359058e59f46878db51a6a33a4636843b056a1f3410886248293052419b83790915052619b83772bf20de41ac82c70c52355c0ab814902a20cdcafc837706f20d64163847701ee30bc6878db51f0232ac69a8ce918da10ec15a87cd0c7611ac39b87351f222f343fb874b10661ec46b84157866e0ddcafc837906b20b1c0ab86299aae30bcb3e8d0f1b6a34d4674843b056a1f34312c8332d59055e6ab83372bf230bc1bb837906b20b1c312856902ae15746878db5195634d46748d9f08760ad43e6846b0212198c314874b10664e646b888a10f7a23346fa8dae8c53367c7c0849b2c2a2f342e88daf0c22187425c860321c5189619b95f9185e0ddc1bc8359058e343c6da8f81195634d46748c6d08761f3415a846b021218ec39b87350fbe1974874862510664e646b8889d0f7a224c39c80cf0c5118968bb837706f21d2c2a3849b2c2a438c3e086252a1e43947f48749854e437a39bc2b50f9a10ec39b960b113a0e1c9cc83291ae10cde19b8d8e8e87071ca698ea88e7b0e1c1418e57038e534a39cc62502b91cde21f87cd12f21f82342c4a90d0a4b4238bc7351f211a1628c853929ba02e224cc64d1a550cde6ab82c70a0a0d6439b873927a61c5c34292eb14ca4b2c0db874b0f321eb43d383371a2235cc1ba92ad1a6e33ac45d889f0932524a19bcd0f1ae20ee41c392ad066e22dc6d488af24f628d463647398e6e10cc1ac8d0f19560dd42308fb71a691cde163850505860dec2f082c70a0a0b0c1bd963708660d646d78cab08c21cdc1f989b318411cde6d78359007a35c219bc539268612c419b471b89221c6a0f7c41302e9004e009800f03dd1a160a8949289174f4c24182190fae122ca498a6525d60d0e1a1868489c30534a49449189c2124435944e189c213b427790608e57449488a81f71ff11c7e839913109b641a238dd40720e11c6683d925f054e483a163d683058d019674e8065223207dc7fe47178292524a384cd8f0de334d41b08ce88dab10ec15a86f08cbb2fdc64d4625a99a27221cdc65d08d21e7c0e0862485c71cd417142c787360b1c9b5439b858e363c1fd82c71b1e5b1c6d48d0f1aae10ec36a8db7184206046748f8107e235c41c3839b115a226cad88d350e9a153a36ac2c71b1e0fec1638d8f13fa36bcb638da91a1e58b4636844118421b542f38cab037e5af2372c28323211b564fe82d0886b15ec76243538ad23952190d11f2b0a45ca165c5ff0b890b1e68786e50e121c5c1638cab08fe35c46db864b059658fc4208daf036e1e7c674836707ba1c6a165c64b0e3635c4610962d18da11fc08a8db708c61f3c1c3871906b229bc6d4965f2b42362420a83532582278a163cd0f0c961c2438b8d7106423084b168c6d1b6e1b5410984630f9e10d41c386bb1b5e1ce446788d11182211cac78da9153a05dc11182c705950c866db86650426118c3e78435232a4924437927f1aae22bc46783870d1e20441628e2906421dd4a4047178e1236dc23186e50c96343c38b8a072c5a30846368ce906ce1c7c4688847112622bc00f83ed1b5233a46878d5702fa175c39a8d888e2f0fcc38486e51a1e1cac1f68c6d1956308423c8db71aae1cdc0be821308c610d4243829b119e234431c927f059636a4a938497070a1e2c0db8daf296a1edc38b472b87da1c246db84631a1e10d46ab872b0e73121c39bc36719d11cae22b8de502ee343c4688893115e1cac8fc472d8e6a175a38cc45d086a121c38c88d08e131a94372c64b0e5a1c24b168c6d042236dc3e792490dc91c263968d711a1e) (q (ReplayFast.packedGroup 6 0x14343a08188846b255c42080cd0c3607440e583168197061c06581efa7e607bc0e5827d00fd07be23f82d5049a0634004861b03dd06a6a088e06832f0eac621416582ca0f920c7ce4509f1051e11c854d0b89044e1b4897a821f21040e881cb12ae1874503811508fe02b403f81470d2503ae1fc801f801a007c1ca82cd2b3a168c0d184810bdd003600f8395059a043c07583ed001903ae07581ea801b007c00680c303d2007cb41810f0ce600340b78395059a07ac21284510fae12043c381bf1d2a39dc049900501763bfc134806b15163362087c01f072a567416640eb8fae12047a8844d06ea03ac087841707a5043e22682b706ea03ac0668691061212b40898028803f51ac0068395059a007c08783f70346100469494bb2c6e05dc0c7880304da360c0cb83ed1ddd065e2b981bf0cb2084c4c8806710de21c411a8ef0831f068c60e8d93160e36c200fd46b001a0e54166810f07ee1004b1b81a3003e200c2ea8395059a0034a35810f07ee068c200963704da06fc2f5846713224dc433e401f98e2344c6c98db10c6a435c271886f0abe211c6d0801f0d9e39c46d5410f87ee114206dc5eb0d122642066c2bd021e146c06d80cc823715a4968411382260e3205fd3570a2e2852033c467031d00360068395059a1af423f83f703d61f5c7a88219056e1134757873107da030c03381a9017d019e23f8219056e113475783f703d61f5c33892eb19ba29947a8874504e61f142c2945f27ee0c2a006c395059a019c1fb800d1256178420040a38146131a033c395059a019cb32800d12560c041b78d290b2619240ee964701a2158c9eb4067801a19144958793072a0b3423f8673118a07ac30192eb0f0e01ac0d484b1292601842bf8196801b0e54166800d07ee17840f5400d872a0b3439c811900ce51ac1ca82cd0e7203dc1fb800d2cca046a006c38f0b3e003432a856306920e2c721848f06d612221a4c5951002156a08dc67328d60e54166811903d64bac53283490f8a046c73b438f871e30144018c268e730fdca4981ea8353191425981a925e216cc57193308e6f12a42b4850a8e631e4403592ea89b31364927471d86d632ea372c71d11fe1bfc1ab46938d26521a367c4410c6a089235ec11508fe08641ba82b7089a282c0758eaf14391ab641f828c8d230dd415b844d2d31113e34f869b0f7d10b63678b5c878f35d43fe8d76859b0fdc1664235903a08d2166c0d3034a01ec166844f034619cc228846b151e49fc46783c7100610b463884370a831b0473b442d900611442358d2907da150401043c788a22a3c43884c310de211c0df85eb0d22315c2168d930f264dfc0bb8e45078d1a4648284510426194c69480f30c9a3df46d381771c6a15746c98d830ae63bc42cb85152bd1113e8ef82cd81a6069403d946b0346113c2f5845108d606fc547886f24fe211c467867d10060b3233ec45118ae10241c582251c6a05dc21687931c8a18562af8d7a889f113c0d1c1a31801113e228844f07da06fc2db81e90c2a0dfc13f913c8c2b06fc2f5846b0ca6185232ec1c717f91516afc816c81a70fdc06942bb8cb2461c2af8e3684d70d7c9cc4231856a0d6caff418f8c6208c2069c1a500f6034c6c5880328d636c2069c1eb28d61f5c3d7866d0f7a0d545aa841f08b61d2c069845104d6200c6ba818f18e20fe46d5865918460aec2a2418f8a82063c0618e031bfe344a2a0c65918460aec0de8b411d6e49fc0bb88cf1efa0b361a38d1284d707aca3584510cb20d5420f87d70f5e19b45aa80d308b61ef46c98d5f1b06150462b82cd04d515060f5946b08a22d543a585411802063c061827f1bfe34022a0c1eb06aa107c3eb87af0cda2d540698d830f7a357c32c874b08b610442f881bd132221cc44f85410c2b37940bb8eb68a83030c5ca827f1a0204049cc4451993a200c65842458c66091215dcdab0be2308a135c3f9180108f664e835d19010176058805c846b150456241d38ac6196433c8fad126102be2f580ae834b069468c40af815e599a0d2c3f71a4651ac31440af90da0c4a03dc07b015e3462051c8fb2c8d01ee051807a82e719c410c823c80f701ec30a8671034a57e49e981b709064cdc057821913fa24845e68e7d14d20d0c0b984312cb219146258bf31aaa35442f596bc80f702bc6ae874d0c2a02bc3ad83f100f6332c3728d3c834b0694051c0af01460fec6a341a583a602bc0d28615088e19c4a1491852d3e19c424187d7043239f415d826a83a702bc5c880a3015e069422881d317be27d45d841d3815e028c0d2845109060d5433886730c2a035411a8c4b19ee18d42f586532c8e211c0e94615815e028c6a344519e22351a0d2c0af034a5a0c19541a5814602bc6a381a502d62e4432e8c4a865735743fe8d5a834b02bc0d280af0146351c1be94a8863312e492541a586de06944fa8648834b33e43fe8cfa815f0fe40d280a306320fdc60083f708a219c424187d70ce618540578d8b0656191430192eb14ca5aac531432b8ce6180c7ba832a8c2b0fdc22886730b410f1e668919d1af50cae3298d5f085a0f1c6c14319834a19c4241949327a64cdcb538920862b1e7c66741eb8802192c0f541a5a8d6069214bc281065506961fb8400814706940518d18847b192c39840a3834a028c18a93d3036e524c07b8ddb08be) (ReplayFast.packedGroup 6 0x26e2077cc4318625a0c0cb8dff1879037601a8045010600d400680dd01de07f60ff968303f907fe6448d1f034a392469641fd89560e9ca358171230e21bc4388847103a07fc69e8cf71aa2071c1ae8dff0bc607f471a41ffab1e35a435a8d0a82e310dc2558ca7047a218c64540ef952e30c4b41946b032e00f462540dd80f629949e981ff0f3206dc06e80ef1a5a35a40ea8d0a81bb2a5c0cb83dc81070e340068c570422348c01a84650106327472b81c710de21c440e80dd1b2a1f3c3cf8a671b0624ac1a78d4702e2340206ec86f108e0114a35833b1b05020e0068c571a4600d403d808301b903be343958e81bb3654108874d0daa318c2cd8983069e211c18540838b6e4f4c0e58172806b0034339850d0c6a00d416681a30bd6037469c8d5b071238ac0418d7481bb17ac31a86731006348c6a383891c56357c041c60308a100d61f9800d0a1a19cc01a84510a8e395c93f88cf010603746c98083810617a401a84510a8e395c4378847001a14342db880313360bfc6bd80cf0151020e01a84510a8e395c93f88cf001a143433980831b26037621b85411a71020e01a84510a8e071c006850d0c6a119c71a8e5710e220744378847001a14344cd80cf10061f3431a82110ce61414329827709961a742c14035810619cc28285b701ba19c453292eb29264f4c241933701de1eb49f3810d036e072c01480ad051e17a42f182cb1b4200d46d542cb900635ec01a82fe851f03dc339850525d61d2c5328799072a003428686350596364c6ba83dd03be0d642ae828e859703dc40181df06661852041c3f3001a19cc282808308a2151c2c0838b1b260b2c69c438b9006003433985050106151c2288e5710de1f34233850d04220e2c2c08d23056a20441c383f91a8d16166d580a91b41160e4018d7b0152360a2c0cd011006344a2a3c6730a0a3bbc6ba450d98ae200c63844e38f9a5aca257ce4917a9122e93f849688b312bc5df826517790f86235873c84531aac1f0822884934c94abd807904910f860be818118a5085672b81c7042610cc01e838704290e260e081da83bf194c0ef432981de299205cc5e901710b2e1f08e5683fb151c5624083810601ea0b0d6b310de122a041c39503250036b16800d0ca619cc0b082cd2bf214140d185eb059600cc2288083037e34e46c98d5b081e10cc0bb86251efa0e22041c1612bf2068c3398505059600cc22881bf0bd603a400686331006348c2358a8f1c6a21c42ae84c306523df40bb827703fa046c25480830a190ca60b095f9034619cc28282cb006611440df86330bd600344018d2308d638d42ae80e90d0a09da165c1612bf2068c2f586730a0a003416686530b6e0b2c22881bf065236ac6ad8181081f3ae46c943298c66200c6918d471b0606043bb860c85974f4c9658dd1030f2b8c9c6416182c20fec2004161801a57e40c394bd24f611440b088031a72344c22c82b5071226d49a54161abf2061c22894bd16be360c6d38d471b2615cc2f18dd102ee57e400687771a461664084890324fe3aa420740b98ca6157c25c82cb1c690036b1685850b0219d4329800d1006114417481610346007c2f581bf21ae356c43880e9103a2c1c0c08dab023602e46d084e309720b2a0b0c00d10061b7468986750b02114433983f91ab60fcc6ba803d06ce39da006c5850b0219d464e82e902c2068c2f581bf001a03a46a382770ad2046c6c185571b263bbc4be87172851046e08d84a90a32021cb024277993a194c30a83290c6635ec71a86790972119c49882771ddd0ca632985b71afa12e42c186010bfe171448a8919103e21dc2a88329232d160e3298e350cf2119c4988d6104ef4ba4487934b0b8a1d2c3048550831b00346a385eb0ca6369c6c186791266364c482851682c31b742c2867505d216dc33980e916be4fcca5e8dd11b06351c0bb818d0bc6160c2648e7704ee1854260859f0eee05822cfcd031afa099425c91ee8b2b07ac6a345858cea58b420045818ce6178433a962d0a0914e636a8be68a4f0fc45fe44af859a01ec5e143eb8a4e322218bcd83092a351a17fcd830bc6362a15ec1770aba02e4aea80e59b56060c6ad40b98abe3682054c0b10ad212a405c811b0a7214343c280e4806b00d4257952307d501fe03f80a884fb0a0c1c38580833f1f5c336857b1e62073c0eb82bd062d015e0cf84b30352015c16a827d05fd0c662f483188b03119c3a1457f887a223a2adc461090d0b461fd82d08063012c018454d83463082118c4650461146e31c93b684e3001413845178c6e17ea1d5c461075513e63d48580801b07c400642cd872a0b32069c39501a50856232821481bb037403d44c782063b6a256c6592b82563a247c26506d20e0c8f34489887657d222ccd3900421ad46ad441786ce33ba207c3f300410eb629585ac875711bc2358d24871f186cb17438d87e6357a1a9c387081e395a18cc55f06310d268c38d22857b087415e433bab1e351a11ec23d19110c2eac78d82861301a497542d59f3a4bf215ec6450c5a146c18b427dac1e0eb497e41a9833e12cc2d840a18bc202849e981cb09063d04a4987d704320fec134845903524baa134d2eb1cfa1ca46c4423987e633fa0eac211061e12141ae833b0d7106460ea85692c7e591420d819083ab15ec0ea41898f1602c41a984a90ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x166abb956c806f3ca4360403597d2346c2ab8d20801b00d401b803f08e60ddc46283fb00b2003406c8c4b06565a0c1c540d9801a00d401b803f07f6016406c96c7060208f432440d981b20fc40ea82cd2b1e39244308bfd091635da06cc3f1068500fe23983772b3e10541f885aa806f0164200800d017200dc00f85a301b25a0c2e9817d0b36219c43288971162043c6c48735007e20042eb8cee807f0164200810f2b42105420880371b121cec3c5800d0172007c06c85a30ba6218493f81972cbe00d46ca8d5f092e00fc64e9389022a00ac37287c8821f003402c80b9006e007c06c85a30ba621944588867112e1004b41859b02fa17ac325810f100236b44dc87750fc61cb4677410f801a00dc00f81af00b202e406c85a30ba6218493f84012d06166c32985eb138a05f43258635042200d46ca8d830f9e125c2b98c9d118e045428a815719a2150c13290b4806f016401b83f901b358946a34037801a016405c8401006a03641a7878b0b3608d42b2818907e600dc4008d77082e00f201bc4010c8e18d46ca8d7b1abe11bc2f48e57038e1e7c4378949108e15c401b956c81b3003402c80b9087a100401a8653021e15940a3880108c236b4165958f1aee2184423927f11a2090407b80d919de594c2cd41479b0639241c6410f872a003402c80b9006a194c5038115021e21040e881cb015605740ad84c90aba0d6408d8801093a1b846d6411b862e35ea05ccc731002315a02cc03505d20164240800d0ca602e41bb85e107f623146258bf3191618d42f581bf0d4a356c22181471aa2046c1f88d3c823718d48ca846710de38d4423855f044e352c067811a828f110c3e681bf042215cc0bf91e92b9a218493f890f0d9a051c70040b980b200d412d83f90171096e00f80b98d4a02a61ff8d4680b300d402c80a904b61a942f082e907e20b3405c8bfd1aea17ac0be81bf1e2d02e621e8635032e392423381c71cae30544378871108e207411380cf023602e460642cd9796065c64b425b806a1a9405480590346174c0be819710ca130c2a392cb0b6a1142054c3fb006a1a9405483f30a8d03966c188031b5502a601a85e108a2016421e8635072a392423381c71cae21bc4388847103a55b411380cf01ca02a40fe8803017216120fecd7b0bd209da072cd831006039202cc035001a194c02c8bbb0bd61a942868c710bc218cc61881bf0aaa1b242338e3f040a05dc71a8c650f32157cb4f825b18bd016601a800d07f61a94286403580b207f4166803506760c6c0d2807b07e20e221c5cbf31aba16fc645869719ed0e265f98d5d0b7e322c69e846d0c2d0c6e01a83f1006a0cecb63844b00b207f40068343071217ac32581d5063626e21c4c00d03fa01641a18211006a2ff45f68c25182a1adc5348538868731cc54b8bbb0736319219dc05903fa0b34195800d00b219240fe8301006a08f60cb822187e20f1a02cc05907e200d202cc1fd059a016469e80590b6e07f403d81e9059a00d45f981c1034a11dc97389bf1995016601a81fd001a08f402c8d1f06165b1c1108197178239245f54221985231042ab8bae80b300d41a1800d03fa0b34b6381af089608f4110837929ce0cec1c480590bd605f4892405997a22f8402c8bf8871316dc0f48c2b189e2ecc0df818122290cee01a81fd001a5b1c1c3833b032e0e241f084ae871311642bf8bc8867716dc0f4833b0bd607048a0433b975a0f845d5429b992e2ff41c48a96816302c41c541978c6a065a058c2cd016218d419d83e117960a6c6584343847a00d423b81fd001a4b9c1a1838b859a194c64b80b117fa0e266ba846b037e128a1a1c5b703d20b34058863506760a0c1f0913b03822f2a19dcbdb1c5631ea11ec03508ee1f5c0fe82cd001a16dc53486810ce22994975896d06864f4c73e8799086206dc3978a63047a0cce68f830b97da34e4621829b8bd617e211ec62f047a2ff454b85eb03b508f6232829b0422069c11e429b987230f463882831d82020a11ecbe718462f6c041c35b010507f61fd803481bb1ddc0ff40b19886312c61c8a9707c230c2041c265056a1f3423283872c161f7c424403581060b3401a800d0162200406e863503fa34ec2d196252d06117c345859a83fb0b340fe92cb26961d2c11e828f834a322cb41828e847b12ac31a823d17da56b4644423d8c6a5a0c11e8e2b085e37fc5f3423d89562f2c11e829a83fb01140fe807b14ca4bac3d681d503fe1dd49f382e38c961f8a0eac635182a35a40cbc5eb071103761668c4318e6312c5dd845f08665a0c0cb868f0c4a233c61888b52596299454b87992c8502c604182cd006a00343298c011a8e315c69185eb0ba6084431a89c5087a38acb41886110ce219443583890aba32746808897120e357c15a92cb1b2a597c3e7846d118202c46c1878b1b121cec30a803f27121332058c64b087a08440be85730a36165c3078775072e127c28a87e305c614da041c0350106200406e8d3b03aa02c2165ce4907f258920eac00d100231cc495834f2c4a166c1f981d51aed02c606e8083100200346398d3b1b5a02c42b2918710de211c0f5958f2c4902c66d685730bc631cc31a86530b6e01ec1ca958f030607fc43288470eea241c49985970cf2127c2ae855f1b4602c4b248e331bd103761f980dc851f381467b41ff8bc6) (q (ReplayFast.packedGroup 6 0x171c2e485cb040215e40468a48817f041415a835f05f6181a01ac3dd119e00d40e6406388661b1a01ac5bb10490066219882a801b00640068035017e018c1fb832b1996112cb6396830c96539c3f387c701a60334ad883d881a702fc031801907ee0cac225800d0c961f9c3e3968329ce332c1bb807b034a0f647ad8159029a162c0848c8a819b071433b82f30ad2140205fc0cd0032112c00680350c961f9cb41800b2cbe57e4b6380632b62034c246845b08ea1f1c1ec80bf198a30e463d8c7d01b218d407280f70355034e00c80cd2b62112c00680350c961f9c1ca96c72bf2002c03180d301aa3312072c17d03062f5206ac7c707b203640a8814d01a903663ad840329220f4206ac1af2a0e52448e39125237e4094278812481a7006406695b10896003432587e7072a5a0cb2f82790f8e0f647ad815901a63b3c33b91790542471a069d1890cee462a066c06300320774afc8649006a0c042e9886124fe22d406683c707e20062066c00d00c600644c8839112ea11d43378549255618aa00fcd3f13223232006c06300320034125844b2d8e00d400f8d55183657e43258c69045a1f9c2e9877510ca22c4b418d0d19ce01b621d82650745018e00c800d13fa57e401a806308961a04352946b01aa002cb4187e90ca21eb439a849b0e96355469996c718d20fc433980cd00da2f946848c7f0a6a33f2036c35b00d903365eb8cdb145631e471f8ccc80db0ad421e826505ba224444c889b10d2153c2e98bfa80c700d400c89fd001a007c6aa806d00c63432036c00d003227f4afc8c69006a306c00f8d550ba6218493f8a6907e2195a031c00d003227f4673800d003227f4afc8c69006a306c1228e2105f100d61fd8019806a018c00c804581d6589200cc06d006a018c00c85a301ca5a0c2cd864b0866200402280b90ba6211c46883471a7603342b284170ab503362e98865116218d41ca866f08fe04549f482511aee06dc24981db0eea10d4292406d8caa00d403180190b460394b41859b08662004022817b08ae30cc6f285652b4201b43ba817708c236b429287b31d6e155c0db8d770dd234ec23c829119de0f9c1b383850c9d00660728063006a2004022962d003202e42b280d31b5a2a7406681771a761ccc93840d388c2196432584ad036e03646d181630e761f8c3ba83f32d9235da00cc04500c600d440080192c7e064465f80b908b636b469d86ef19dd018e01a804501ca0034b1b8b551c9e034c3a5828f01ca00d40228e4f16aa0d54208806d0df21c14381864b0fce5a0cad0963709561d2c00680d30f5e58b42ee80ef036e36fc0b8837b26ae12b466f403580c600d42ca4063806a0114006963701a6351a01ac03501ca018cb41859b2cbe168c1ca80450caa041c62b863502fa174c430927f1b2a046c2b291950692549c6af8479036e1edc000827919a21fbc132969b22fe44741c292c1035e0f9c6428d8882370394022803500c6168c0838c570c6a174c43082112d06166c08d811527d2357c7108cd08237226c4bf86550876365469187cf08da1d3415a87f111821e641c283871abe4fa40f1847b01ee0a5c1f34107806a039403196830b36597c2d18395008a05ec22b8c33009a37942b295a100da05dc6c186310be2155c6af8107052211e43d987830caa36542378eb7036e0f9c3e38cd108461b640a98f3c820f1d6c1d58d951a460d243a682b5057604244398d7b113e0a5c2014063806a0394b168c57008a055c2b2815b00c60336066965f0f1636240c481a90e7603b40cd85dd114e1f22031c03502ae15946ca846f15f20394b168c5702b6195431a8395008a360c0a381832b1e06dc4308865108e49fc4bf92e9120e24cc120810700c6125433c811b0ad2058c15f82d902ba1d2c30485750fe210342a84163acbe066c2ee84bd00da00ac20984f882bb0e1cac78865120e060c16c85892ad1018e031958f10c225fc0db87cf0caa18d410896830b36597c30a85430a96231c3f885750aee1e642ee84bd00da104c27c83f30056357c39183870f3a005c2bf415b84225a0c2cd8d951a460d24437852f0719055e01a80e52c5a315c32a8045072a25d41f9963f2c8a06443ad8d5f082258640368157080619dc08d41578eb63654691853319a100d61ca804501ca58dc3de8e4f06aa1044ad081570c961f9c3ba962d080a056c114956d10c2219493f88b102ba461c01a415d978a124c647415b976a30b4626855718a5055e022835508221ebc0728b552c6e043c0e781d701565a0c03687e90e061be41fa8f0d06f6058c29483e51af5051e64e84ad1b05043e1aa841b09f210443d78b550db20eec3c487e6808b0394006804528d63552022c00d0672039408796831a1a1a94699962d008a31a46d2958f108e23441a3410f801a362a072c00d0ce61414087963701ca034c05440e58ce6003408785a108a21964282835508221ef42a387af0cda051c40180e5034646542ab886f02ae36aa072c6730a0a00340879637028e200c69c843306aa10440cf894101ca1434ac7884711a215020a3c673001a043c2d084510cb214141aa84110f7a151c3d7866d028e068c8ca855710de360c0abc8471e6201f42e993091bca14320a3c6730a0a003408796371a460d5420885a108a2067c6c18941094a1432087c26d100636c206cc55f0929) (ReplayFast.packedGroup 6 0x109433980090a9a00d453292eb0b424b2c3cc87ad0f4e1d2c133801700b2200c2a38147052a02fc1ac8581056e0baa02cc017061e19cc00a80090a9a003401a85a104ce4bac3a58a650f324b2c21285630bd6194c6c98d5f0c6607040664017801a005433980350b42099c5328799259600242a68425002e01641b282950a8d016600a80170ce60054004854d001a00d42d082670bd64b2c2128d5f070e070406a8e76806b19cc00a80090a9a003421284510cb200d4b1b82670bd606fc02c88030162103c0a2863502ee16047be850c80b31144339854d001a099c0df85eb084a158c13b80af0206063420490d303322d6c8a04035802a005c00a84510ce60034004854d084a265443788470ba6143493d858106fe048446c4009818a299497587a7019601ac3e2800d011a030c1948015072a1f5c33884832596002428686350f5a05bc3398547070e00d440180dd1b060c24561805901a60c642888d7a81a715bc1dc8e4c806b031496580150a8e2994975808d0e961e64006816f084a19cc6c98563006a0db473b40cb872a1f5c04680c50ce2299424192cb0196002610c8453266e0c9c004837081970054006808d02de109428680cb100603746c18563002a348c31a80c525d629943d6800d084a19cc73e93e70e5e04147e980cf02a20d8c73b40cb802a143431a84a1018a4b2c2a392eb0e9629943cc800d011a05bc21283951b2634e41b2845d090e2344423824f2ada033c15e8034818b0054339800d084a031422884611d0649fc46780631ced031600a8451001a02340b780c3084a364c2b18633018a14341f9854708ce071c71a930505fd031600a8d930c6603141748451001a02340b7865301ba360c1f9854708ce395c0e3886f03fa573442384a902ee093c72294df019e1e141e440c5802a1144006808d02de109433980c50c66200c2388d2310e649fc40f89310196151c1f08e76819700342128451020205bc329934b0f62158c3a583130ab216e400040c5802a114400684251b26034c69c408d802a02341ca80cb032502fe6c9836b0ac600d2046c01508a219642c0800d084a02341f98547017e58dc1338e57038e49fc49882c11b26158c0fe86330cf20bfc0ce8e4529be01a41c740bf802a1604006842504fe02fc0408b550e96053400b40bf88ce0e1c10980151cae00f44378d9309c6348a058c1d31b25023600a84510b020034212850d2c8e218493f899507e6151c72b80812c6e005e3148d22802b005478892cb07f6003400b82f702de031422392eb0e96299433884770fae051c3e6843f2b3a02342f580b118862a5c0778c38816317ac0cb85d302fa333c43284c3041d02363cc839517da2f6c5dd8bfd06c60a0c12f8211117620cc44f82b3064a03dc6a94017802a095c00a8f1125960fec00689fd010203143298017061e4bac3a58a650f32051c31980b10bd602fc2b18a25152e19e40e08931126a4fbc45a890f098603ec07f83cb0b92171c19f82011b8615e4046833c817f158c07c40b1802a3c4400689fd01020fec965814725d619c48c2801700d611dc3eb8bbb01ba075418484b10c8a58145314017802a27f416883fb002a4bac3a592cb1e2227f40068081018a051c21f87cd01620e1c1858465002e065c2b180bf1879005e5dd801717cd03160068b7316d6065c5c940b199fe2a5c4fa8d1e802b0054b418152802b0fc40a980b118661e0c3c4800d068a04841ca804d23f21f744fe83fb03d205b410f80fd08ee12143f68a9703ce201c4c587c30f8e251c1be92e7093611149f380c50dc63cfc00a91130296430206dc1c708ce17ac06d89eb1c69054e05883f113fa00340b6865307f6087c07e8a9702a632c45e58c7b0ac618cc2f5839882a70fc4058821f152e0e1c4fe83fb001a05b407e8e5710e649fc40f89312a2a1e6424d874b02a6036c4f580ae82a7194c6118f1b0c6619e4081931a829b2654080846b0e2902c60a69683029a003422395b506e605bc1fd83f101620cca0a8d277049d0536006814d089656d4352837c829b03f44fe800d01020fec1f881470c66053461880af1775053631982cd029a395c0cb886f1dca2f9a0a6c0af17f9051e6388c23032e35d207ec00d13fa2e843298b7901fa051c1fd8b6b037e17ac7be80f302ee12dc75b846b1719051e00680fd1706111c5bc89fd174255c45b995b506e62e341f08e2b1726046e1f98b6a81fb03f40068b7913fa2e84329811b07f60d145b58ba5037e17ac31983f11726119c10285570d9238d43cc8b9f02ee063c034849a823700345b989fd17420fc45c9819707f62daa07ec00d170a2e3415a8b7908d610ec4fe8ba10ca6046c1fd8b6b151e21bc48280fd2d8e30cc5cf87751cb903f64fe8ba116f211ac5d287cd01fa0fc414d411b801a2de44fe8ba116e6046c22596c7173e39240ff8b930eea438208dc00d171a2de44fe8ba1170a0ad4235843b174a1f3407e810787e22e4a07ec21306a503e62f586531389005e2328387087a0844b2380d1056a0d7c43088672b2a226c44b860b0fa21f4c135832305b603dc07c80fd04aa0a1441d8017036e05a202cc43d072a098cac4961700b103be1c381c101a903962f580a281b3198412f40d58d2a0e7201ac3dd1e9a194c01a801881a710cc21440cd8626077c498893501f622d448784c30796))) (q (ReplayFast.packedGroup 6 0x334ade8c6d1b5e00246ab80091e8235c41c3865b27a61784a49810d00fe02b40e581b70ce2120c99b8219029202ac02e8d9f0972034c6d480570141034e2b98a350bca5adc45640cd801256f416385048197002463640c9aaf64c94a388e330419031eac98062818700840b68eb3008902fe38d8491017e1acc2729240817f13c491e402187f20fec010804d1d76586c6a38d5b0ffe3572010c3fb009a586c32183f317123324341861b24f658a467080c9018e00843ff80c2804302fc5d3802100da0b0468a40c98c8606741d69408818f36540108b951b0632746bd959b02061bda061c21f018502fe5d48d1706d602fa062c66b0455030e54b86bb196102fe6bc803d196900ee304803a817314b41db40b19d5258841e240af8012343a054c2431a79028e0048db4812700246ab408d80120ac203dc00919d101b63ff8cb280cf0024655406380122e8a028c0091a6901360048ba3008b002409e4035801236a200fc0091b1d005615b844d0bb6000c181400d81c2065411940098012003400a801f03d6589200ac0eb006a00540048c8b0d4a01ea01ac00d001203ac054401580120054022801f801200340758d46802b03ac11b800d001202a4352804d00a200d2006c3f7001a5a0c0068447002a00241958c8b2a4201ea006c04d002a003400f80670ac605ac031801f07f6002462585bf1aba33dc2108bf280cf00246454063803e1a9400a800900f6322a00fc04d002a0024006832b1916018c4fe8f110102312c1fd86530ac603945f94015803e5a0c00a401f802a007c1fd804d001216fc5f9856300ce170a00fc08d07f6013411b800900da0fc4430927f003e549c29f8bf2803f007c5fa408d811a1a9400a408d809a00240d2899510e6227c0808ccb07e233dc1188d3c80db0024625964719ed0056004832b00da111c00a83732b690056004832b199601340d28363020200344fe8081132a21cc44f8871117200541f880091a7901b6026800d00120cac4fe80810cb2018c1fd8bf30bd6158c05180db0aa9018e0048cf6809b00240068b90802b071c1784009802a0024026859b2d061002026c06d00120054200804d2cbe168c1618395001a09e403184572b42024c2f8808d19a22004677408d8586123a031c3950586002400a8401009a597c13c800d0706168c03680b90ba603444338847112e23440588062809b002400a808d0aca0b0c2008395001a0e0c05780b923f207bc02691e30e6a09fc9648177019e02fc4008cd1112a0e3205fccef083a34ea057c06d0012005421d840101a2591c4338847112e2344031880119a209941b4859d05b61cd42058d890afe024a031c43b1b2a33bc1b58265080e018a046c009002a100404691f90e6a0e54161804d00da00341c180af0163200412e8cd0815f3654677836b08c2504c16f4093802a00246c188011b5902360368009002a02e4b23884711a2024c0c1806d058600540048395001a0e0c046880119a209941b483208127002400a80b900da591c42388d110ce225c0688401011a20046c18cd11b121cd42ce408d9b2a11845bb406d802a00240068586802b003400a80af00da5a0c0b58c81011a0054b63806d2d06342c2ab8552811b02fc036c00d07f60054057808d02d601b421d8c330eea5b1c0588c7b07c6329c13280930302080c42e83a28163005404680af2d8e02c466f85570b8502c60468015015e30cc3ba821f07e22a5c4c8956f0911023600683fb002a02bc0b58bcb00120fec6128bdb00da00540578c330eea11bc1f88bfd09120614456406d818a0fec06180152d8e02340c08631015e30cc3ba800d00da22cc47e96b5174203245bc8557020d02be05780152d8e02c405f80c72d06342c2f880cb041e32ea065c63110b2211cab68c3c817f00541fd968317cd02c600a844b0162192c3f387752d8e031c057839507f606bc05f8c392c8e219445883f10926333a05fc44b017d02c621d80af002a5b1c1fd8bbb01a2591c4338865112e22c45ed83690162060c60a40c782fa060463240af802a5b1c22583fb072a00345b983df0186174cb41864b10ca02bc3f388b10eea01b4062c00d1705030e0068b6a817f0e54161826529ce447200ac0bf08920024006836f07f60c041ca81dd0126030c1c894a924f60df498f8c6f002a164a061c3fb00120c0405f800d0cb2030c2c9816f1efa03cc2f581bf02ee12dc75b846b0a91030e004800d06de158c00483fb06020774006836f06d2196404983f1078e040c9e640bf80120fec1808649017e0e4423a81dd0ba62194261817d0c6a0024006836f0126083c0fd86770bd606dc040816f27ea164c07b8112817f0fec00483010c92174c430927f13220882058c2650b3a0b6c39a840b07421f92057c00d170902360068b9e80b3040c14594ae802f3cf42de900722a20a9c8a4401584ca4062004c0090d4a003400a805900110056046801700120054028d68303ce0034090837f00a2432a046c009011a003402c408d801a2de4006801700120054b418b8d230e49fc467845f086609fc24340178012005400b800d006a01669758e7d0e5e29943d693e704d2393c33882190fae192c0b987e30b4e06d201ac47124fe24c401a963b1b0618c418982ff0be2043c0638c00806b348c62b89f52d06340200bc015001a2e52004c00d002a) (q (ReplayFast.packedGroup 6 0x56b2079c0c71742001c04d8ba5087e018cacc957f02ee0fc45c98387073611a45cf88b7115e1a0c1cf87750a56565a063c06301e62dcc32180c681e7050c5c981bd08ce03cc5ca809b174a001c031863b02fa069cae687990cca3b2c5d3414381e60fc45ca40f381362e940798b930ffe050a079c00708c2026c5d2843f0f9a0e1c3ff8ba72c6e2e3411d80188137001c04d8b95086605345d0862501e61154b61414dab76018a0a1c7bd174d03ce04d8b95000e052cad08b9e8137026c5d080072d8e018cae58ba7173e0e6c083409b80c6199c04d8cc916e5026e03195cb174e199400396c7173e563c430927f232a041a003c09307f20fb45c9809b01e62e9cb1b8b8d07ee2e545c1838106c20a0c003918281e70fdc0798b9481372dac5d083f7172a118403195a5174a1ffc5d386692b222e7c0a185e716e6026c58340f380c61ffcad28ba481d72dec5c940e5890a3cdc3ff8eef1aed038e0728c81015e038c66b8c3c81c7087c0758d0107ee024c07180f281d702bc0728c810cd603ac1778d1281d702bc31f95dd0ffe3452072cd0d015e197c0728c3d01d63404230814d17ce06fc86b80e310de024c42395a5278a344c68595cd0c7a1e4c0bb85af0c360fb467f81511c8e2e120a8c65f015e395c0e3887310e2207c40e863f02a23454ae982990aba341c25c81030ab20cc452f4151815e1aec3ff81510125053611c8cbb01d6340423080e5187a10dc6868e5724fe233c243836d029a2e120a8d5a51a2505361fc805681d703ac079c3fb17cd03ae07280e307ee024a072cd0d0cbe02bc0798d012c3603ac1f88d1517ce33fc0a8879f1a16081469480e481e734340a98b8500422f9c2308a8f10e6207c057814d1a2a2dec67f80f319e658c43a581031db60a64683414d815e055c685814b01ca56940a6414b8bce052a0abd63b0299054e0578d0d0d0603ac2b68be71a0e06fc2f684b9228255ec8da40eb815e03ac6864151815e586c1f88d150d3233fa043d659010d038e61e817d01c602bc64081510c7a577468a846f0cca57f468681bf2b9a344c3c58d890d0614a4acb4151987a02bc0718c8102fa0e540f881af1a164494ac785e70be621844328d0d1a0e49fc458815119fe0e1c94e8a351a2a33d4689415196f61edc68a9527036e502c39583bb09fe4e9a071c0af01c619ac0a88c3d05de56440a980812c96342c6898f3719fd054e2f38d0a82a330f40be839503e244940d7954f015d05363ff8d12803306f400c818b0c0a233a0a5c181160d0526ac98ba081db06fc0e08c968053086c3108627043a00a407680790bb102ceafc80b30099051e02b83fc8203082418640fda30e014205ec507009212d2023d1a1239604048e882af055640ac8bf804715aa02f4474872729e207c48ec8001224e450c2de859101fa4c3c48d91bb26b2136c4974101a3964684775966d23aa04048158a9b22fe0b4c9ef88e90f8e1c9c8a1800123b2449c2de81f50b2209bc99780fc820359b48ea91cb23420aa40a388a522fe46b43698f8309d21b0c0809126828f07dc9ef91428143139c96b88da813705dc05040938126026c0f28c8a8287197c0df829c8137024c04d96571aa9026e0a18b910136351c7d081471aba026c6a3814b19ee5a0c0a4414b8136351c230814317220394625886f108e040c32f80d106d62dd43aa8d510aba024c0a18b910136351c0728c4b10de211c31f81470cf6040c439881f1aba10dc5888d4b143e1804b1e8cf7069e05263ff8d5a828f050c5c880930cd205249b68871103a21cc40f80930cd2159c6a58103028e1d2c476847d0f323d9469e414982862e4404d8fa11a8d051e439881f098d050eade80928137024c04d95bd172100260048c8682830024378413d80121c22089c0090291043e00482c6820b00247c04101801217f207fc009100903f600485f681f700246d740f980123082077c0091ae102a60048d9e813700246ab809b2c3e357204dc00901ca312c6ab846f01362fcc07c8d5501f618f433f86830c363a0c437884701de05dc2d680fd19ee567405440fd8012355c7288d5b0a5231da07dc0fd01f6346207ec0f91aaa026c5f98bb9020221cc438889f11720fbc6658d3d05060d8c0e3879f079d03ee6a880e5189618e4237959d19ee3f1cb1e40f98012595c6ab409b8012355c23780e51896040c741886f10e621c44238845103e2074077817702fe35442df8d5b1ca2266c67b80cf1df6352c0a1835907e20ed469e81bd013635543cf8a5e813718f433393a90af6573c2d6842b0a3a026a077d37f1ab65a0c67b84410c3103960048d570c86564c0778d5d01ca2fcc6aa81bf01f2351c3ff8d5b08ae56846a885e70b4a450207cc00901ca2fcc6aa81bf1aae08dc1f881e90d0645042f685671a9503ce0de846106ca04040a040ef8012586c6ab40e581ca35540048d5701d756f401040e580123acc6ab40a987de02a468c40dd9b061ffc6d540db9b4235ec3ff8da281ab1eec87840d38fb21f6c01540cd88720d842ad40b1816202d6240956481630d04b1840ab8822535a050c6431c8101fe00480571b1d01760e3927f116a02c202bc0092b7a0b1c6da8009019a56f402b8c6d1b5e32ac0048d572532002432f84610f9a071c79b82152a3a57346d48d350f3205dc24095870fee01a405a40578012) (ReplayFast.packedGroup 6 0x1f147c183f724fa06c49b08cc9007e57e401080bb0892085c30f832d1eb61abc66985e717a5012e2fa8ca2808b00fcb0d83f10c9a564c6d18d650a8a1e7c000957f2b22186c341852b0f86579201fcd7b001a587c6d1803f0fda121406d403f807e10dc62f800d008a335c6514045807e10dc62f8237008900fe01f804518be0034320803d08c65a0c6838b9d2566328c06886651f42040c4378755108e15741118b75020e05dcb3b8d98808b00f493d8b9d1a0e0514651403f84ea003201ed5bd001900de0bb9599024900d65bd8da28067411c2de90088063087c092937f1a990096333800c803f1a0c006401983e2434c86690d504160284859400d801a018c026400d804a02bc00680ef006e03e400f8067037a119c109801900960e1c3e68045000e198c25180cb0cea05840284025801a03bc01b80f9003e019c0de84670032012c1ca8045000e018c08986630946032c01292f4803f012c00c80b3019610f4108800d01de0114003806314d202bc01f807b0106014200cc0e30032014402280070bc2011400380630f9a012c1ca8113021e0064028801f08660034077845d006e03e41c38067042606f407184810cc6081411f84a30f3258dc43788710196561c3fb80fb03d2204445c861b0c2200f40a582b3078a00d41408069069a065407085b3015e4e3c5fb82c50592454a00cc01f0032019c01880e28033012c219800d01de117401b80f9070e00641b2823b000e1f34031403180660034077801f08ba012c01b80f900ba0d94003810f00c6168453280fb00621e640e080cb0c76069a02ec033003e01740228007021e168202ec04d001a03bc22e804b006e03e4031803109ea032a019c00d01de007c22e804b072a00dc07c80af06ba006403380e3008a001c08780630b4213d406593d31ba200cc0c3404b81260fdc049808d000e043c02580fb0a0a0234003810f00ba1684033405d806e003403d80ef003e023400380f90e1a018c066963700a1012e049804b011a0b84003404b801a03bc01b80f90382024c046800700c6007c21c80cb0e2200d408785050b6e11743c9807b00964bac2418a650f0e1e643e2824700a20454035883b06521cdc25881650151012e03d80cb011a001c0878063003e10e428287d7001a03bc01b80f9038216dc22e806703d22a3c312914510de0d6409e83670fbe211c24080af1e3a0ea201bc04d006e04345aa83f900960fec03f404b8146046cafc805d00a200dc08780890096019c282810916aa035407d4089803e003407780630eee0e54057835d020a295202ec0630eee57e400680ef011200dc1ca8113025a019c23382130dba018c21f83870f9a043c08288490a0a0acc24082e91da900de01b80630f9a043c00680ef07f60fe400f8093022601ec22e84390a0a58dc2f0848101f6051c03386dd015e041402e877702350176109838710921224159805d115900de3ad80370e021e64028874b001a03bc1fd83f90f5e024c089807b00fe0364057845301ce0a9201bc05114ca019c01b866d01f6042406ac00d01de0fe4049827d00f500de532806700a2018c3fb8477003e10e401b807a8113022406a811d01f50356044800d00f604344b6806700a203bc1fc83e101250226086800d011219b406a87af0a05022607d8141021a1784033800d07f60fe4174801f0226040403d8499011202bca27810506ce452a0a0c00d01de06dc0e3884100cd046e5af8034821b043c1fd85048203007c23080fb00c6024c06580570c7656b407c400d87e20034071c045000e043c282400d801a0fc400f400d809a00341f980f8801b0fb404992cb00ce118403184390f7a1ec407d866303da01ec0df86250296128c0a08367006a032c00680e281fb1aa426240a7814e0402004c009021a03f408d906a82af4c84991415383d20494648911482a318f4a529590829b2a1453d82a315050526441867e8143163c050414382863fdc876829f21c9050e0a18feb05423fa20a1c2ad0e91046e08684d720f104468bb946d1d5640f2086c00901fa13b426a906c81fb13c427784d880131c7c89884f309ba4932001c3792b7a043c2828009043256f408983752926120c0868111000601ec9e984e12dd22f3c7ad4009ab7a0dd41bc8359003e018c0048439090e233c93f80fd00cd041e30994e881e710447dd4003800609c2075c72b01d607cc0fc914081d740940fa900480db01b465840e58f2613da051c3f90125026e26095af0e0623b2031c10f0145001e031809b174a19040038b8916f1026e031809b172a1ffcb0f8ba68137041c1fb809300c6001c5bc954f173e1ddc0598b7307f62dac24988b311fa145cb2b8ba0800f026c5b583fb000d031e32180210291001e03180e5174a190400380c7174e03ac5c986bb029103ae04d811a81cb031c5d387ff1729031e5ca800700c619a40638ba116f658dc35187af2c360d545b9841f01d65a0c5d280e5173e18f42bd94632cb2070a063c0c7172903ae5c28b950dd22e32063c09b16d600845b980630cd2001c5bd8b932a3a39243cc8b9f0fee02d42088b8d2b4208543e68ba48137001c031809b174a1f340638ba101d62e543ff8ba716f62e4ca8e82150f3202d45c640eb818e2e8432f800700c603cc5d38ecb0f32081407540f3818e2e8404d8ba5000e11bc0798b730c76)))) (q (q (ReplayFast.packedGroup 6 0x16ec87b8267018e02ca06cc0db026e441c06c9100826f02fc07090fc81b7441487f80db221501c60938043016e01cc03883590a5602b409682b706a24b6424088ff026e43e487f80d3221504de09b90f501f2440209bc0cd01c243ea08fc11f07f60064096c12d02063272096c36d020631ea092d021019a407a08fc00d07f604567f3813b06b202b408a91050202038c06590f721fa0efc88341158a56047487c80fb01aa442c08a90fe823b040407180cb21ea43ec08ad40d0f8a0d4405a88fe81cf409409a9098803300641fd80ad824e106405640c5818a33cc1b48cc4818b0d7c1b18cba80330034776847f0cd658fc06295b3024e0d641fd827504ce0984124801901ce3de45738043022a046e08d836d06d2340208dc71d19a104569618e6f060d039e3e2800101ce02d418a8cee81cf025c08a401986b20fec086801900aa18fc25995dd01923a6c073868c822b00fc81040ff81f6469206bc03f20d503266c1836d19bd01060649575019245cc06b80ff0dfa4c8c00792a720921b2c020930f207654a480587c520b204543e39056822b16341e186f501ea25a497084a681ff1bf4991800f254e4c3ca9481010f8a456c8fe921f053e0f0c37a80271112249c07a87c72439035e06495290f8a0c7400640c981ae03fc07180cd209214a4064410989ee003207fc0d701c6033482486d122e6094c82986c50f8a1f1c82c90570b721bcc3b0942120aa1c943f7811e81af032482587c50202485c294922d0202485c368917304a6489c36287c724561d843ef942124521bb439287ef05ae262407f40c981924134071922081930364077904a818f199c11740a78cce256a052c027078625c204acd5f037a3272041c0830129023e03590048107031c6e2926480af0fec00cc00d0412082c0828019251a023c0528f848033041400c80a7001a08241f983f90192012402b84b50c7e1a7c34d95dd098a035c3df808280af0fe41f98019014e0034104820b09f651c402b81091e85015e02b80ae81930034105815100320034104820b0192329c08787c3022a56f413341158776564a087c42709f90326082810f021a0fe405385b70191043e006810f0a121a0a087c019014e0034104820b07e60fe43e2810f0cfe0eec1e08f4304ce023c02b410f8cd6199caba80839e86099c02bc14719310066006820b00ae00643e384f7016500660068683020a006402b9471009200341048529168e00f4a3d8267022614ac28e8f430c3619a408781150236000c18380832b1209cc1e6411b80920adc1ab841108f203cc1ed844f079904561f994a2821f32940874113acaa003202bc1130032029c104820b07821f1c2d883f90f8a3d0c13380571b0231547298d428227006408294710219043e1c189a126ae32ea086c10d236e471c06691aa8033082400680d7041613ec2db8105046e1314a60869b0bbe00f495780190206001a086c10d01c203e48d2410da36a034c8d441098f8613da083d0d3219e0334866410599c2003206bc6670bb2184cac940c78b7616e48b7406d80da3272053c00d017a031c105864324e6104c9ba815501ae041c05340ad99a2018e0318006814b082c104800d011e19ac126847f15c24a32047c66b049a106c94680ad029e029408381748043023c010410189d2008207dc4eb004103e62738020812f025c010409181220082045c08b004103be277802081d317b401040e78bca0082072c4df0041038e26e802081c3136c01040db89ae008206cc4d500410356269802081a7134401040cd899e0082065c4f30041030e2788020817f13b4010409b8096026a02bc48500ad02f609380c281671b4405e409d81a60272057c2672d8e0202054d3c10af604da001c37b00060e02051c5f300410286133961d010102661ea85bb0b72458204ad25724aa45942ee85bd04ce00b4040408d8ace0032044d15d07aa16f491640838c7e0c1cb6c853a80ff199c0a4406b812a008201dc0b30c8655fc074852700d61a0c2ae8567004201fc5e586650206564c0b6879f0972071c71e803b1d5101feabf80e9000d01ee2b0802080d7586c61240698c7e4e9a033c63f0019018e1b683631a45017625f805d03ea07e4807405da266446c0fb8ffe80a302fc2898020809b0014a9e80458a3a256a01fc4b9004100de23f932102ae1ac49d681e0806b026401040098a220024010403187ca008601f800d008a09d401a83fb0042317c1fb954f006200dcac7937f1b35011600683fb0042011402680510c825b1c0d783f12b26054a028c0450126013401a802118be0a1c6d04045a8d6011401a802118be36840268b7d1b3101361fd8c0c808b008462f8035008a05dc9bf892b1b410116072800c806b0fdc049886124fe0034025804d00a2011401a95bd010100d672b84970069011611b800d07f6302401e8e571aca2dec0224051801a0fec02881e5178d0146026800d009621944838ca32a9e36746d085171b3100d601a8d64809b012c432890710c249fc00683fb0042317c01682752d8e1dd40268bc71942146c64f404d801a572c6d182752a4e01341f88c90809b003413a95cb07f600f4022404bacae0032022cbc7181e57bc5b24021801a011401f961b07e21934ac980b31b4635942a2879f0002113cad795f90042112449495992946012c5388473091a) (q (ReplayFast.packedGroup 6 0x42a066c0cd01c9019601b952900c902669878098819b033407180d6819b412c0709050812b04ac04a80cd01a903ee81391c701c646da072d233209e039491140f181ce486c919810120a1018603080f1019603ec8d440f1a38e04048d5407580ea032c07291b4802300f400f806707f61bec001838300fe03c408c82670c363d0c02b80b70022081c3e3942481ab035483e412b8256494a096c03d2d060e0a095c095020241ba008c2b70a561bfc37c8529254e54f4008800f01e63c52039d21322220c7c933404983ce001a01cc04900e600e2093c13f110a0a3203dc07b000d049688380cb1fe502ce01e8382801b02cc006408381060032053c0a70019048e972800c80ff01fc006409b81360032034c06900190486476800c823f58c4006411d9eba003208ccb890019045e765800c822b392c006402d805a0032087d6d90019043665e800c820f31dc00640ffab26003207ec669001903c633f800c81cf039c90c80fb209d039e06580f92091036e9d4800c81b31a6c25a40318a1e00c2023ca83137a37c201bc04701b200dc90b40d9808e00dc080904a81af032c91240d381d203b480840d1819602fc82640cfa0a248c4077923281330adc1d2834c8113026404440c98d4e1302063c11b000d02f600a800681671be439088ff0f8a02ca05cc56b001902de05b9025235203548da40b7824a040407191a4814b1bd40524047808e488a05ac32f2b5d02ce47680b51e4102a63e280a880df1a8403740b1ab5e51a4abd92bc813b4544809829f22b10256922923b01c64192049d377005d021e04380ff013a41aa043c0e101ca034c82f407980ee41ec83180f9210101de03b92430196491a03bc0fb0202497a03ad02501c24082030d02700ee409201dc14d152a2a0200cc06f00760064350403b80de003401d8bbb00e22f2cade800700c257bc5f3886f01a2211c4cd8019184501c60f2800c80c35a0c31f80612b260204038959d0eb6048421683f103d243649cb865d07d501c661296830d4101be6128061ac3e0032023d04f01aa486201bc0e3019a412200ccbdb001a51ac32596830efa002c3ea801918ee00b4225803d192a007c2b3852901761f1c7ad8e1f02190066006800b2d0656f41c1400b801a51acb41965f04f22f6c0058c0101265a0c5f3826506ce45ca005c683005a1f1c3e18bdb2cbe51acb4182790ace15ac05d95cb04ea0fc4005864b25da56ec33f847303d23a5c216812102861c2c023801914f100a6074806b01ad006e07480d6802b005400f40198032006c2de85c121fd006e4a790ba8033440c88785bb218900560068567001a005400d811b015a0adc00c835907fa1134a7a83030a520ecc1d885b1021e032200ac037002a049c00d812d0aba046cb4180ad0052033c295938500f200c43e280b500e23a6a01bc015025a00a408a908a802b046c05682b700320d643358061022e046401b80f10029018623f94b304a100de05683590236006408b8119002a02b4030801b06b2046c23f866b0c7e147c2968925130d006e08d9683015a0adc31f802900320d6400d806f0432045c23f8119006e005407883fd089a383c1e980750011005600a83fc80eb23fcad592c280df00a400c95d3274e07a474d836d012e300404a90048053049c00c80ba80370d643c0401980de00a400d8019024e4abc999406f803600a478c4059a1523f8406590aa805301bc00c800d07f602f400d80590052021c03a409da0b603e4836408782360d6417387210dfa039c09281350202038c8524075824e04b4056805906b201d49b0892d01ce046c05682b701920d64043809d0202163c2c69001210606ccaa992a8813b418409a90a6810f032c03bc0f9203d01d67fa811d1fde03e47fb406f80320fec00d805906b2049c95780ad025a03f4083405980b20d6408d8529060d01661ac8ca52b1214a4a7a80ac8087046c1838a4f015900a602c801b00ea00a4037812f008500a6014807515ce0432021c3591fea01bc0718135211900a602c800d0c7a006c1fd80bd00320d6408d80ad056e0d34b418411090200a4181807702be010a03bc3fb0c46003431e801b017a006429e811b0e8e00a474d406f86b23fd4037812b1fe203347f7407580b2006c00683fb015a503431e8359076a1ac435483510cce15ec04395a880df3f747ef80cd1fc5016600683fb023657841fd811b0036003405e8019024e0d6449680290086068402c830729f60ae202cc11b015a1d140588e9a8087046c05682b706b20b54a4c87450e7e186c2be802b1d3612043a98fcf024500a61b68c9d18ae357c6c994af0c76110c437884712f208940bb82d52d0a16c200dc12700de006449680cf07f6006400f855d00360db404b8c9d00b2357a00dc06f0032049c0068043270a006c03c812100ee02f49ca8075003e14ac29680b30ea61d44334834b06b2147c15b863f016a1f14014809d016e0bf43e180b8816f24941828273072500a61fd8019024e00a41338ccf18f6071c01f8ea4816723fc018407787f6006405e801f0a5a15740378127272a4e1400d8121056e01dc07b80cf06b2267c739848100e23a6caa592b080e30db404b8c9d05263652021c0431f0901be00683fb017a0064093811f0086428c05b8071025a01bc03d910480df01cc06c806f024e01ec85e90fd019a) (ReplayFast.packedGroup 6 0xc436994670e4200441a84021800a003402b8030800700f41fd800300c6015c01b401780ae005a00ec03d07f6031a00bc01f002e001404680b7007a02343e2801d0bba0fec13386d10e421bfc29480210a560034090855d00ce0fcc3e3811905c6020c0128359016603cc01780f7000e01b43ef80970cbe4f3458a84611ac100961fd803d0bba099c18380c701110076046806707e61f1c10380ff0232042400992a6802f001402b803d00120234003809700b500160828004802b019c28c926d035a048a002c03d002a008c00290c700c100560118005261e00f402594712b5e55ec00b8081002a099c0bc83fb0091005e0268f3d008e16f407c80cb20cd00161df803d010e00e49878067007614a40028f3d009656bcabd80a1008e032c01982a1002e40e2002c03b0a3a0074002810f0dbe0154ac4827b151600ac383804f004a029c03e93fa809f14a401c80670ed255ec050804f07f604341f48019006a034a027c52900ce0284abd8769062200e49878003005e02c423f83f900bd012607580188077007401d80490dbe396c08e4049807600e4987811100ce3cf40348048807700e4987825900f6044200ec039261e00ec00e87350a52148429886d7010a013c02a958904f654f418883b9014e1c1c03a806f00ee55ec040807300f1013e9878039205e044419b8139000d007601c930f010e007400380970976013c81789d500ee40ca027d30f0072019c02a953d2a7e013c9498075009356bcabd80730141007600e8039261e14ac029810f00aa09eca9f804f149e02aca1292930c361da4abd81d904a20122029c01d0a56147401c930f0076019c608830700a61ac41a8802512b618b425a85cf126e24b2029d02f018a001a00ed30f007200ec34d86df0db64eb4608801d0116014c3e4408ba05e04440998006810f012ca344079a4160a8c25d407780de01d405f82af097501be03780ce80eb4ad40379232807300f401c406f81a2413c061922e80cb0fe4ac440479e7a02742de9085242a0a7c8fd404380ea03ea00ac03d02d9002e00f803d0176011c00583832d0601bc01e874b0006047c1c19683000e01ac54580790f8a41e407480a304ce0bb406e8dac8017011c01e80bb002a002c0374015807a1d2c00a852b0a52001c035808b0086413c3e283bf0da203a4051812100021c8413387ef022a36b200ac03d0e96001c03580150f8a048400087ef19de36541b6904f00ca54c40204015a0a200540184047807a02ec3878047000e006403b808b010e039c00ac0ad002a046c23c8098811701ac01e852b0a3a0ed4021904f019a03a4051930f1bba099c012895b19be00941eb902f12b654f2023c70f007a02ec00c807700421c94033800700d61d2c0018383061e047c161968315162acc74d8951102e1d3c000808b0a561474023808f0123006c133408f807a0e0c0cd87b70dbe1ed422683fc808f4c3cad785d10b9a0bd4023862d083e00ba045c70f007a02ec04395af03361edc19a4077807a001c3a58529011601dc0568015023611e4b49809905224f74018408b807a1d2c1c18a8b0e8a01e43e2819b2b5e00c203cc74b0006047c01e8067000e01ac00087ef0232001c6778d95196601ec081866306da514a013d30f010255ec0749031207e41e4808907f0d7e009a03bc0f1114e00da026cf3d009a032c04e407381de038405f85bd2025016602c83bd2a6e04942de8129201d009e373871326d2009a02fc0b900de001c076808e80b701d4813404da022403407c9012808b0094054402f870604c40014021a392008481480e323710086010849f00f2008e0259574804300840268045261e01dc017921304aa017c04582a30122016c91b953d0046013cb449293226e42c4260957b0ed251a4ad786e322da444403991d70786059c060812681174c3c90980671dd200f492f80ef24ba147402991d7011655ec05085bd22d9022e37a8ee90b6e009431685cf22da0f0c013888910a6249c9ff80f5226e16a4934402f80ee00840268ee92aea2204007802f254d01de01092470dfa54a48b195750b6e0114987920700ce01347748077065e475c39086d3059e47b43b0829f014901de3e282e4809b3efc7b986d1013d0116010906321021b446f98ee92aea220400784b5005f029c28e80da80433ba4387802120c637cc01e907b017e41d402290870b52400c033851d00a64c3c8eb9043005e16dc012804d0c5a016c2e781c92029011683d80bf20ea37cc774804523ae014e033851d0169011683d80bf20ea00f46f9870f1dd2019c28e930f208600bc2db8025009a18b402d85cf01ae4052017c0a12af616f480a402180ee032c017806b01160084061925b008a4c3c90780250b6e032c061925b1f6200d477480670a3a18b419785cf23ae45a405281f30ec244d42d49262808b307c90786eb2af61da4a3491690a56443493090af063e030406a402f8186032c387925b005e307c38c8c1f241e55ecad7876922d2475c295910d004e024c857402f8196030c92d8fb11dd2009402691f5055a0114987920f0a5642bc01285b71f623ba4033851d0c5a0cbc2e791d722d20f0c01388891116214c41793ff005e44d4886805301b24eb203bc70f00ed038605f80ef2109035e3b080a481ab03540dc81bb0d59035612a8289027e222c41e828d037a))) (q (ReplayFast.packedGroup 4 0xf40f8801507f6014404d957b09824c943b495af0d4e1a6c0078003096a01ec00380590a6200366c48e9a8017006401e804b0002001402895af2af61f242d4807b00b90016025947080031f1c00083fb000a1bf49ee82e30039001601e87c50f8e01fc0028f430f8a000403f805707e61f1c103810900ce046400992a7016d000601e87c70022006c291800300020114002957500522f6a000c7c5001a0484291800300ce006c00887c717b601ac000800b1d3641f4958946b0efa04b408d8040800300443e28523003e000c006812100362f6c035800107e201c400b8023012a1fbc677401780ce0efc29492a701be005a00ec11301fa148c0018e9a802b099c004c3fb00310016133802d0101000e082801b0006006404b803d00120054002804b0121006e01e80068013041403380ff0006006401a8009002a00143e2800d022e000401e801b01d2028c0578da4803741ac83e87ef007e36ca00bc03d00360282004c015000600140338009006202e4046852900960064050803500350056001801f0172023405d4011807a02ea001c005002e000c04680110a1600541d7401180ca005a001c017007a00140108f7900ca00f41fd800300621b4c00694670e42004401b801d2d2602f2008c0110061008600b8065002e0014001802100ae) (q (ReplayFast.packedGroup 2 0xf402b80ba8007002c000801100c200f4005801100960014000800707ee0024ac484c12b5e1a9c29480030036041c0358026800f026c0258005000e0324001400789824c9434d8529001e001a005c04b000a00041fd80570136130499286a70d36003c00180610a52001e00684b4800b012c00080050016) (ReplayFast.packedGroup 0 0x3e023400180010086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39086 : (runProg 6 (evenMask 217) (s39086,get4 s39086 0) p39086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3274 64),Z6758,(R u1 Z3 1)⟩,⟨(R (R Z590 u16 16) u28 28),Z4130,(R Z7571 u108 108),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1470 29),(R (R Z5008 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z139,Z3496,Z6869,Z139⟩,⟨Z936,(R (R (R Z4300 u56 56) u84 84) u120 120),Z936,Z936⟩,⟨(R u93 Z1594 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6208 u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z308,Z3691,Z7139,Z308⟩,⟨Z1140,Z4547,Z1140,Z1140⟩,⟨Z1854,(R (R Z5460 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6356,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3881,(R (R Z7409 u16 16) u80 80),Z475⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4793 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z5732,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2972 u60 60),Z6570,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R (R Z6784 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z689,Z4171,Z7652,Z689⟩,⟨(R u93 Z1492 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z165,Z3542,Z6965,Z165⟩,⟨Z993,Z4382,Z993,Z993⟩,⟨(R Z1733 u38 38),Z5271,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2509 113),Z6254,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3732,(R (R Z7192 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1169,(R (R Z4659 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u102 Z1956 102),Z5535,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6418,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z501,Z3998,(R (R Z7430 u16 16) u80 80),Z501⟩,⟨Z1332,(R (R Z4890 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2170,(R (R Z5784 u56 56) u120 120),Z2170,Z2170⟩,⟨(R Z3020 u60 60),Z6606,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,Z6812,(R u1 Z45 1)⟩,⟨(R Z748 u16 16),Z4211,(R Z7748 u108 108),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z5108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7062,(R u1 Z195 1)⟩,⟨Z1091,Z4451,Z1091,Z1091⟩,⟨(R Z1812 u103 103),(R Z5333 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z6297 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3773,(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z377 u16 16)⟩,⟨Z1187,Z4692,Z1187,Z1187⟩,⟨(R u39 Z1978 39),Z5601,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u102 Z2777 102),Z6458,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z522,Z4054,(R (R Z7462 u16 16) u80 80),Z522⟩,⟨Z1377,Z4923,Z1377,Z1377⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨(R u124 Z3080 124),Z6658,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z6842,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4251,(R Z7823 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5172,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6164,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z284,Z3635,Z7083,Z284⟩,⟨Z1119,Z4496,Z1119,Z1119⟩,⟨Z1829,(R Z5401 u84 84),Z1829,Z1829⟩,⟨Z2574,(R (R (R Z6323 u16 16) u80 80) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R Z403 u80 80),Z3843,Z7341,(R Z403 u80 80)⟩,⟨Z1206,Z4737,Z1206,Z1206⟩,⟨(R u39 Z2037 39),Z5661,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2895 49),Z6534,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4095,(R Z7494 u108 108),Z556⟩,⟨Z1402,Z4954,Z1402,Z1402⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨Z3183,Z6723,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z6766,(R u1 Z11 1)⟩,⟨(R u92 Z599 92),Z4142,(R Z7598 u108 108),(R u92 Z599 92)⟩,⟨(R u29 Z1476 29),Z5015,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z148,Z3503,Z6884,Z148⟩,⟨Z959,Z4318,Z959,Z959⟩,⟨(R u92 Z1637 92),(R (R Z5231 u56 56) u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2492 49),Z6218,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3712,Z7150,(R u39 Z320 39)⟩,⟨Z1145,Z4567,Z1145,Z1145⟩,⟨Z1863,Z5488,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6374 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z484,Z3888,(R (R Z7415 u16 16) u80 80),Z484⟩,⟨(R u93 Z1281 93),Z4819,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2139,Z5738,Z2139,Z2139⟩,⟨(R u124 Z2983 124),Z6578,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R (R Z6788 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z714,(R (R Z4175 u56 56) u120 120),Z7656,Z714⟩,⟨(R u93 Z1496 93),Z5059,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6090,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3547,(R Z7009 u108 108),Z174⟩,⟨Z1001,(R (R Z4407 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u102 Z1749 102),(R (R Z5299 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2513 113),Z6262,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3738,(R (R Z7199 u16 16) u80 80),Z354⟩,⟨Z1173,Z4668,Z1173,Z1173⟩,⟨(R u102 Z1962 102),Z5550,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2708 113),Z6426,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z4026,(R (R (R Z7446 u16 16) u80 80) u108 108),Z505⟩,⟨(R u92 Z1337 92),Z4903,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2182,(R (R Z5843 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u124 Z3028 124),Z6616,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,Z6819,(R u65 Z65 65)⟩,⟨(R Z771 u80 80),Z4229,Z7760,(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6138,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R (R Z7069 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1099,(R (R Z4456 u56 56) u120 120),Z1099,Z1099⟩,⟨(R Z1817 u103 103),(R Z5345 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6303 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3797,Z7307,Z382⟩,⟨Z1193,Z4703,Z1193,Z1193⟩,⟨(R u39 Z1984 39),Z5610,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2782 u120 120),(R Z6466 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z536,(R Z4060 u84 84),(R (R (R Z7469 u16 16) u80 80) u108 108),Z536⟩,⟨(R Z1383 u28 28),Z4930,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2214,Z5964,Z2214,Z2214⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6668,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z6848,(R u1 Z103 1)⟩,⟨Z901,(R Z4260 u84 84),Z7834,Z901⟩,⟨(R u29 Z1566 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u102 Z288 102),Z3642,Z7092,(R u102 Z288 102)⟩,⟨Z1124,Z4506,Z1124,Z1124⟩,⟨Z1833,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z429,Z3852,(R Z7378 u108 108),Z429⟩,⟨Z1213,Z4745,Z1213,Z1213⟩,⟨(R u102 Z2069 102),(R (R Z5689 u56 56) u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u113 Z2927 113),(R Z6542 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,Z4100,Z7506,Z561⟩,⟨(R u92 Z1440 92),Z4968,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2247,Z6000,Z2247,Z2247⟩,⟨(R Z3208 u128 128),Z6734,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R Z6772 u108 108),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4162,(R Z7614 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6054,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z157,Z3527,(R (R Z6902 u16 16) u80 80),Z157⟩,⟨Z980,(R (R Z4354 u56 56) u120 120),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5248,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z6226,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z331,Z3718,Z7158,Z331⟩,⟨Z1149,Z4586,Z1149,Z1149⟩,⟨(R Z1869 u108 108),Z5501,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6390,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z489,Z3978,(R (R Z7419 u16 16) u80 80),Z489⟩,⟨(R u93 Z1293 93),(R (R Z4834 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z5745,Z2152,Z2152⟩,⟨(R u124 Z2987 124),Z6586,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z6799 u108 108),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4187,Z7661,(R Z720 u80 80)⟩,⟨Z1500,(R (R Z5069 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6106,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3566,Z7022,Z185⟩,⟨(R Z1010 u28 28),Z4419,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u102 Z1755 102),(R (R Z5308 u56 56) u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2517 113),Z6272,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3758,(R Z7231 u108 108),Z360⟩,⟨Z1178,(R (R Z4678 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u102 Z1969 102),Z5571,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z509,(R (R Z4035 u56 56) u120 120),(R (R Z7451 u16 16) u80 80),Z509⟩,⟨(R u92 Z1347 92),Z4908,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2186 u108 108),(R (R Z5858 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3032 124),(R Z6636 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,Z6823,(R u65 Z69 65)⟩,⟨Z776,Z4235,(R Z7777 u108 108),Z776⟩,⟨(R u93 Z1533 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6146,Z2382,Z2382⟩⟩,⟨⟨Z261,Z3615,(R (R Z7074 u16 16) u80 80),Z261⟩,⟨Z1107,Z4470,Z1107,Z1107⟩,⟨Z1821,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z389,Z3810,Z7314,Z389⟩,⟨Z1197,(R (R Z4718 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u39 Z1998 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2828,Z6474,Z2828,Z2828⟩⟩,⟨⟨Z543,Z4072,(R (R Z7475 u16 16) u80 80),Z543⟩,⟨(R u92 Z1388 92),(R Z4940 u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2232,(R (R Z5972 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6692,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R Z6856 u108 108),(R u65 Z117 65)⟩,⟨Z926,(R Z4268 u84 84),Z926,Z926⟩,⟨(R u93 Z1580 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z6186,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u102 Z292 102),Z3651,Z7112,(R u102 Z292 102)⟩,⟨Z1132,Z4527,Z1132,Z1132⟩,⟨Z1837,(R Z5417 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R (R Z7398 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R Z1227 u56 56),Z4761,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2083,(R (R Z5698 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6550,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,Z4114,Z7537,Z565⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4981,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,⟨Z3237,Z6739,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R (R Z6779 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4166,(R Z7645 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5041,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3533,(R (R (R Z6939 u16 16) u80 80) u108 108),Z161⟩,⟨(R Z986 u84 84),Z4363,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6242,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3724,Z7176,Z343⟩,⟨Z1158,Z4652,Z1158,Z1158⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5517 u56 56) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6410,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z496,(R Z3986 u84 84),(R (R Z7426 u16 16) u80 80),Z496⟩,⟨Z1327,Z4858,Z1327,Z1327⟩,⟨Z2159,(R (R Z5770 u56 56) u120 120),Z2159,Z2159⟩,⟨Z2999,Z6594,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,Z6804,(R u1 Z41 1)⟩,⟨Z741,Z4206,(R Z7734 u108 108),Z741⟩,⟨(R u29 Z1504 29),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3575,Z7056,(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),Z4431,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1770 39),(R Z5317 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2523 49),Z6282,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z369,Z3763,(R (R Z7293 u16 16) u80 80),Z369⟩,⟨Z1182,Z4687,Z1182,Z1182⟩,⟨(R u102 Z1973 102),(R (R Z5582 u56 56) u120 120),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6442,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z513,Z4046,(R (R Z7456 u16 16) u80 80),Z513⟩,⟨Z1353,Z4916,Z1353,Z1353⟩,⟨Z2197,(R (R Z5871 u56 56) u120 120),Z2197,Z2197⟩,⟨Z3037,(R Z6644 u108 108),Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z6827,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4240 u56 56) u120 120),(R Z7797 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1552,Z5146,Z1552,Z1552⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z276,Z3619,(R (R Z7078 u16 16) u80 80),Z276⟩,⟨Z1114,Z4488,Z1114,Z1114⟩,⟨Z1825,(R Z5380 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z398,Z3816,Z7326,Z398⟩,⟨Z1201,Z4731,Z1201,Z1201⟩,⟨(R u39 Z2002 39),Z5645,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6482,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4079,(R (R Z7483 u16 16) u80 80),Z548⟩,⟨(R u92 Z1394 92),(R Z4947 u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2237 u108 108),Z5980,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R Z6863 u108 108),(R u65 Z127 65)⟩,⟨(R Z931 u84 84),(R Z4292 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5202 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z6198,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z303,Z3682,(R Z7130 u108 108),Z303⟩,⟨Z1136,(R (R Z4537 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1847,Z5441,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,Z3874,(R (R (R Z7404 u16 16) u80 80) u108 108),Z460⟩,⟨Z1241,(R (R Z4780 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u45 Z2096 45),Z5707,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2967 u60 60),Z6558,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z580,Z4123,Z7552,Z580⟩,⟨(R u124 (R u92 Z1455 92) 124),Z4995,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R Z2266 u60 60),Z6018,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3261 u128 128),(R (R Z6749 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3280 64),Z6759,(R u1 Z5 1)⟩,⟨(R (R Z591 u16 16) u28 28),Z4134,Z7572,(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1472 29),Z5010,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),Z6034,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z141,Z3498,Z6871,Z141⟩,⟨Z941,(R Z4306 u84 84),Z941,Z941⟩,⟨(R u93 Z1595 93),Z5224,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6210,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u39 Z309 39),Z3707,Z7143,(R u39 Z309 39)⟩,⟨Z1142,Z4551,Z1142,Z1142⟩,⟨Z1856,Z5462,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3882,(R (R Z7411 u16 16) u80 80),Z478⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z4795 u56 56) u84 84) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2973 124),Z6572,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R (R Z6785 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z692 u16 16),Z4172,(R Z7653 u108 108),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5052 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z166,Z3543,(R Z6975 u108 108),Z166⟩,⟨Z995,Z4402,Z995,Z995⟩,⟨(R Z1735 u38 38),(R (R Z5273 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3733,(R (R Z7194 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1170,(R (R Z4660 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u102 Z1957 102),(R (R Z5538 u56 56) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2681,Z6420,Z2681,Z2681⟩⟩,⟨⟨Z502,Z4002,(R (R Z7432 u16 16) u80 80),Z502⟩,⟨(R Z1333 u28 28),(R (R Z4894 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2171,(R (R Z5785 u56 56) u120 120),Z2171,Z2171⟩,⟨(R Z3023 u60 60),Z6608,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,Z6813,(R u65 Z62 65)⟩,⟨Z750,Z4215,(R Z7749 u108 108),Z750⟩,⟨(R u29 Z1510 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6132,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z218,Z3591,Z7064,Z218⟩,⟨Z1095,Z4452,Z1095,Z1095⟩,⟨(R Z1813 u103 103),(R Z5334 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3793,(R (R Z7303 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1190,(R (R Z4694 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u39 Z1981 39),Z5602,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2778,Z6460,Z2778,Z2778⟩⟩,⟨⟨Z524,Z4055,(R (R Z7465 u16 16) u80 80),Z524⟩,⟨Z1380,Z4924,Z1380,Z1380⟩,⟨Z2210,Z5958,Z2210,Z2210⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6660,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z6843,(R u1 Z99 1)⟩,⟨Z883,(R Z4254 u84 84),(R Z7824 u108 108),Z883⟩,⟨(R u29 Z1557 29),Z5173,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6170,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z285,Z3637,Z7086,Z285⟩,⟨Z1120,(R (R Z4498 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1830,(R Z5402 u84 84),Z1830,Z1830⟩,⟨Z2575,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R Z405 u80 80),Z3845,Z7357,(R Z405 u80 80)⟩,⟨Z1207,Z4738,Z1207,Z1207⟩,⟨(R u39 Z2039 39),Z5666,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u49 Z2901 49),Z6536,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z557,Z4096,Z7496,Z557⟩,⟨Z1403,Z4959,Z1403,Z1403⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨(R Z3205 u128 128),(R Z6724 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z6767,(R u1 Z12 1)⟩,⟨(R u92 Z605 92),Z4144,Z7606,(R u92 Z605 92)⟩,⟨(R u29 Z1477 29),Z5016,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2307 45),Z6046,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z150,Z3505,(R (R Z6886 u16 16) u80 80),Z150⟩,⟨Z960,Z4322,Z960,Z960⟩,⟨(R u92 Z1643 92),(R (R Z5243 u56 56) u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2493 49),Z6220,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z321,Z3713,(R Z7152 u108 108),Z321⟩,⟨Z1146,(R (R Z4575 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z1865 u108 108),(R (R Z5490 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z485,Z3889,(R (R (R Z7416 u16 16) u80 80) u108 108),Z485⟩,⟨(R u93 Z1286 93),Z4820,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,(R (R Z5739 u56 56) u120 120),Z2146,Z2146⟩,⟨(R u124 Z2984 124),Z6580,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R Z6789 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z715,(R (R Z4176 u56 56) u120 120),Z7657,Z715⟩,⟨(R u93 Z1497 93),Z5061,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3550,Z7010,Z176⟩,⟨Z1002,Z4414,Z1002,Z1002⟩,⟨(R u102 Z1750 102),(R (R Z5303 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2514 113),(R Z6266 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z356,Z3739,(R (R Z7200 u16 16) u80 80),Z356⟩,⟨Z1174,Z4670,Z1174,Z1174⟩,⟨(R u102 Z1963 102),Z5566,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z506,Z4027,(R (R Z7447 u16 16) u80 80),Z506⟩,⟨Z1341,Z4904,Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R (R Z5848 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3029 124),Z6620,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,Z6820,(R u65 Z66 65)⟩,⟨(R Z772 u80 80),Z4230,(R Z7769 u108 108),(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6140,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R (R Z7070 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1101,Z4462,Z1101,Z1101⟩,⟨Z1818,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3799,Z7308,Z383⟩,⟨Z1194,(R (R Z4714 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u39 Z1987 39),(R (R Z5613 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2787,(R Z6468 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z539,Z4062,(R (R (R Z7470 u16 16) u80 80) u108 108),Z539⟩,⟨(R Z1384 u28 28),(R (R Z4933 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2215,Z5966,Z2215,Z2215⟩,⟨Z3105,Z6676,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R Z6849 u108 108),(R u1 Z104 1)⟩,⟨Z906,(R Z4262 u84 84),Z906,Z906⟩,⟨(R u29 Z1567 29),Z5181,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6178,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u102 Z289 102),Z3644,Z7095,(R u102 Z289 102)⟩,⟨Z1125,Z4507,Z1125,Z1125⟩,⟨Z1834,(R Z5410 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R Z7380 u108 108),(R u65 Z434 65)⟩,⟨Z1215,(R (R Z4747 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u102 Z2071 102),Z5693,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2928 113),(R Z6544 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R (R Z4106 u56 56) u120 120),Z7509,Z562⟩,⟨(R u92 Z1442 92),Z4972,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2249,(R Z6002 u108 108),Z2249,Z2249⟩,⟨Z3209,Z6735,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z6773,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4163,Z7618,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5037,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6056,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z158,Z3528,(R (R Z6932 u16 16) u80 80),Z158⟩,⟨(R Z983 u84 84),(R (R Z4355 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5251,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),Z6228,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z332,Z3719,Z7161,Z332⟩,⟨Z1151,Z4587,Z1151,Z1151⟩,⟨(R Z1870 u108 108),(R (R Z5504 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6394,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z491,Z3979,(R (R Z7421 u16 16) u80 80),Z491⟩,⟨Z1304,(R (R Z4845 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2156,(R (R Z5748 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z2988 124),Z6588,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3366,Z6800,(R u1 Z38 1)⟩,⟨(R Z721 u80 80),(R Z4192 u84 84),(R Z7667 u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5074 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3569,(R (R Z7038 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1042,Z4422,Z1042,Z1042⟩,⟨(R u102 Z1756 102),(R (R Z5309 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2518 113),Z6276,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z363,Z3759,(R Z7265 u108 108),Z363⟩,⟨Z1179,(R (R Z4679 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u102 Z1970 102),(R (R Z5573 u56 56) u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2731,Z6436,Z2731,Z2731⟩⟩,⟨⟨Z510,(R (R Z4036 u56 56) u120 120),(R (R Z7453 u16 16) u80 80),Z510⟩,⟨(R u92 Z1348 92),Z4909,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2187,(R (R Z5859 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u124 Z3033 124),(R Z6638 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,Z6824,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4236,(R Z7778 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5141,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6148,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z268,Z3616,(R (R (R Z7075 u16 16) u80 80) u108 108),Z268⟩,⟨Z1108,Z4475,Z1108,Z1108⟩,⟨Z1822,(R Z5375 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z391,Z3811,Z7315,Z391⟩,⟨Z1198,(R (R Z4719 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u39 Z1999 39),Z5638,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2831,Z6476,Z2831,Z2831⟩⟩,⟨⟨Z544,Z4074,(R (R Z7477 u16 16) u80 80),Z544⟩,⟨(R u92 Z1389 92),(R Z4942 u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6694,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z6857,(R u65 Z118 65)⟩,⟨Z927,(R Z4274 u84 84),Z927,Z927⟩,⟨(R u93 Z1581 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6188,Z2435,Z2435⟩⟩,⟨⟨(R u102 Z293 102),Z3653,Z7116,(R u102 Z293 102)⟩,⟨Z1133,Z4530,Z1133,Z1133⟩,⟨Z1838,(R (R Z5427 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R (R Z7399 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1229,(R (R Z4764 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z5700,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6552,Z2942,Z2942⟩⟩,⟨⟨Z567,Z4115,(R Z7546 u108 108),Z567⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z4987 u56 56) u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2257,Z6012,Z2257,Z2257⟩,⟨(R Z3258 u128 128),Z6740,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R (R Z6780 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4167,Z7646,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5043 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6070,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z162,Z3536,(R (R Z6941 u16 16) u80 80),Z162⟩,⟨Z988,Z4366,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5263,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z3725,Z7180,Z347⟩,⟨Z1160,Z4654,Z1160,Z1160⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5521,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6412,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z497,(R Z3988 u84 84),(R (R (R Z7427 u16 16) u80 80) u108 108),Z497⟩,⟨(R Z1328 u28 28),Z4862,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2160,Z5772,Z2160,Z2160⟩,⟨Z3012,Z6596,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,Z6806,(R u1 Z42 1)⟩,⟨(R Z745 u16 16),Z4207,Z7737,(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5086 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6120,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3577,Z7059,(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),Z4442,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z372,Z3765,(R (R Z7294 u16 16) u80 80),Z372⟩,⟨Z1183,Z4689,Z1183,Z1183⟩,⟨(R u102 Z1974 102),(R (R Z5583 u56 56) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u102 Z2768 102),Z6444,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z515,Z4047,(R (R Z7457 u16 16) u80 80),Z515⟩,⟨Z1358,(R (R Z4917 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2198,Z5874,Z2198,Z2198⟩,⟨Z3042,(R Z6646 u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z6839,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4246,(R Z7798 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6158,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3620,(R (R Z7079 u16 16) u80 80),(R u102 Z277 102)⟩,⟨Z1116,Z4490,Z1116,Z1116⟩,⟨Z1826,(R Z5397 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3818,Z7333,(R Z400 u80 80)⟩,⟨Z1202,Z4733,Z1202,Z1202⟩,⟨(R u39 Z2003 39),(R (R Z5648 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6484,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z550,Z4082,(R (R Z7484 u16 16) u80 80),Z550⟩,⟨(R u92 Z1395 92),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2238 u108 108),Z5982,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6718,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R Z6864 u108 108),(R u65 Z128 65)⟩,⟨(R Z932 u84 84),(R Z4294 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6200,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u39 Z304 39),Z3684,Z7131,(R u39 Z304 39)⟩,⟨Z1137,(R (R Z4538 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1848,Z5442,Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6350,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z3875,(R (R Z7405 u16 16) u80 80),Z465⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4784 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2968 u60 60),Z6560,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4124,Z7555,(R (R Z586 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z4996,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R Z2267 u60 60),Z6020,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3263,Z6750,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R (R Z6764 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z593,Z4138,Z7575,Z593⟩,⟨(R u29 Z1473 29),Z5011,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z6036,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z146,Z3500,Z6872,Z146⟩,⟨Z954,(R Z4310 u84 84),Z954,Z954⟩,⟨Z1606,Z5225,Z1606,Z1606⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6212,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u39 Z310 39),Z3708,(R Z7145 u108 108),(R u39 Z310 39)⟩,⟨Z1143,Z4563,Z1143,Z1143⟩,⟨Z1857,Z5463,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z482,Z3885,(R (R Z7413 u16 16) u80 80),Z482⟩,⟨Z1254,(R (R Z4809 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨(R u124 Z2975 124),(R Z6574 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R (R (R Z6786 u16 16) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),(R (R Z4173 u56 56) u120 120),Z7654,(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5053 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6086,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z167,Z3545,Z6992,Z167⟩,⟨Z996,Z4404,Z996,Z996⟩,⟨Z1736,Z5292,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3735,(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z352 u103 103)⟩,⟨Z1171,Z4666,Z1171,Z1171⟩,⟨(R u102 Z1960 102),Z5541,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2682 49),(R Z6422 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,Z4007,(R (R Z7444 u16 16) u80 80),Z503⟩,⟨(R u92 Z1335 92),(R (R Z4899 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2179,(R (R Z5839 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3025,Z6612,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z6815,(R u65 Z63 65)⟩,⟨Z767,Z4226,(R Z7750 u108 108),Z767⟩,⟨(R u93 Z1527 93),Z5117,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6134,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z7066,(R u65 Z221 65)⟩,⟨Z1096,(R (R Z4454 u56 56) u120 120),Z1096,Z1096⟩,⟨(R Z1814 u103 103),(R (R (R Z5336 u56 56) u84 84) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3794,(R (R Z7304 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1191,(R (R Z4695 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u39 Z1982 39),Z5603,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u102 Z2779 102),Z6462,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z528,Z4056,(R (R Z7466 u16 16) u80 80),Z528⟩,⟨(R Z1381 u28 28),Z4926,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2211,Z5960,Z2211,Z2211⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6664,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z6844,(R u1 Z100 1)⟩,⟨Z894,(R Z4256 u84 84),(R Z7830 u108 108),Z894⟩,⟨(R u29 Z1564 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z6172,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u102 Z286 102),Z3639,Z7089,(R u102 Z286 102)⟩,⟨Z1121,(R (R Z4499 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1831,(R Z5403 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3847,Z7367,Z406⟩,⟨Z1209,Z4741,Z1209,Z1209⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5668 u56 56) u120 120),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u49 Z2902 49),Z6538,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,Z4098,Z7498,Z559⟩,⟨Z1406,Z4960,Z1406,Z1406⟩,⟨Z2244,Z5996,Z2244,Z2244⟩,⟨(R Z3206 u128 128),Z6725,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z6769,(R u1 Z18 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4147,(R Z7612 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1479 29),(R (R Z5017 u56 56) u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2310 45),Z6050,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z152,Z3506,Z6892,Z152⟩,⟨Z962,Z4342,Z962,Z962⟩,⟨(R (R Z1656 u80 80) u128 128),Z5246,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2496 49),Z6222,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z328,Z3715,(R Z7153 u108 108),Z328⟩,⟨Z1147,(R (R Z4576 u56 56) u120 120),Z1147,Z1147⟩,⟨(R Z1866 u108 108),(R (R Z5495 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,Z6382,Z2626,Z2626⟩⟩,⟨⟨Z486,Z3974,(R (R Z7417 u16 16) u80 80),Z486⟩,⟨(R u93 Z1287 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z5741,Z2150,Z2150⟩,⟨(R u124 Z2985 124),Z6582,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R (R Z6791 u16 16) u80 80),Z35⟩,⟨(R Z718 u80 80),Z4182,Z7658,(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),Z5062,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,Z3563,Z7014,Z178⟩,⟨Z1005,Z4415,Z1005,Z1005⟩,⟨(R u102 Z1751 102),Z5305,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2515 113),(R Z6268 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3741,Z7202,Z357⟩,⟨Z1175,Z4671,Z1175,Z1175⟩,⟨(R u102 Z1966 102),(R (R Z5568 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2714 113),Z6430,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z507,Z4031,(R (R Z7449 u16 16) u80 80),Z507⟩,⟨Z1343,(R Z4905 u84 84),Z1343,Z1343⟩,⟨(R Z2184 u108 108),(R (R Z5849 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6630 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,Z6821,(R u65 Z67 65)⟩,⟨(R Z773 u80 80),Z4231,Z7770,(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5127,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6142 u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z244,Z3613,(R (R Z7072 u16 16) u80 80),Z244⟩,⟨Z1102,Z4463,Z1102,Z1102⟩,⟨Z1819,(R Z5357 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3800,Z7311,Z385⟩,⟨Z1195,(R (R Z4715 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u39 Z1990 39),Z5615,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u39 Z2807 39),Z6470,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z541,Z4066,(R (R (R Z7471 u16 16) u80 80) u108 108),Z541⟩,⟨(R Z1385 u28 28),(R Z4938 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2229,Z5968,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6680,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z6850,(R u65 Z115 65)⟩,⟨Z907,(R Z4264 u84 84),Z907,Z907⟩,⟨(R u29 Z1568 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6182,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z290,Z3647,Z7101,Z290⟩,⟨Z1127,Z4510,Z1127,Z1127⟩,⟨Z1835,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,Z7383,(R u65 Z440 65)⟩,⟨Z1218,Z4754,Z1218,Z1218⟩,⟨Z2074,(R (R Z5694 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u113 Z2933 113),Z6546,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R (R Z4107 u56 56) u120 120),Z7526,Z563⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z4975 u56 56) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2251,(R Z6004 u108 108),Z2251,Z2251⟩,⟨Z3211,Z6736,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6774,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4164,Z7621,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z159,Z3530,(R (R Z6934 u16 16) u80 80),Z159⟩,⟨(R Z984 u84 84),(R (R Z4356 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5253,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z334,Z3721,(R (R Z7173 u16 16) u80 80),Z334⟩,⟨Z1154,Z4649,Z1154,Z1154⟩,⟨Z1871,(R (R Z5505 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2651 u56 56),Z6402,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z492,Z3982,(R (R Z7424 u16 16) u80 80),Z492⟩,⟨Z1307,(R (R Z4855 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2157,(R (R Z5749 u56 56) u120 120),Z2157,Z2157⟩,⟨Z2991,Z6590,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,Z6801,(R u1 Z39 1)⟩,⟨Z722,Z4194,(R Z7671 u108 108),Z722⟩,⟨(R u29 Z1502 29),(R Z5075 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z189,Z3572,Z7039,Z189⟩,⟨(R u29 Z1044 29),Z4424,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5312,Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z365,Z3760,(R Z7273 u108 108),Z365⟩,⟨Z1180,(R (R Z4680 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u102 Z1971 102),(R (R Z5577 u56 56) u120 120),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2734,Z6438,Z2734,Z2734⟩⟩,⟨⟨Z511,Z4042,(R (R (R Z7454 u16 16) u80 80) u108 108),Z511⟩,⟨(R u92 Z1349 92),Z4910,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2188 u108 108),(R (R Z5864 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3034 124),(R Z6640 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,Z6825,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4238 u56 56) u120 120),(R Z7779 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5142,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6150,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3617,(R (R Z7076 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1111,Z4486,Z1111,Z1111⟩,⟨Z1823,(R Z5376 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z392,Z3813,Z7318,Z392⟩,⟨Z1199,(R (R Z4720 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u39 Z2000 39),(R (R Z5639 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6478,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z545,Z4076,(R (R Z7479 u16 16) u80 80),Z545⟩,⟨(R u92 Z1391 92),(R Z4945 u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6696,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z6858,(R u65 Z125 65)⟩,⟨Z928,(R Z4275 u84 84),Z928,Z928⟩,⟨(R u93 Z1582 93),Z5192,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2441 64),Z6194,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z294,Z3656,Z7128,Z294⟩,⟨Z1134,Z4531,Z1134,Z1134⟩,⟨Z1840,Z5436,Z1840,Z1840⟩,⟨(R u49 Z2590 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3866,(R (R Z7402 u16 16) u80 80),Z455⟩,⟨Z1230,(R Z4768 u84 84),Z1230,Z1230⟩,⟨(R u45 Z2089 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩,⟨⟨Z569,Z4118,(R Z7547 u108 108),Z569⟩,⟨(R u92 Z1451 92),Z4990,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2260,Z6014,Z2260,Z2260⟩,⟨(R Z3259 u128 128),(R Z6741 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R (R Z6781 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4168,Z7649,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5045,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R Z6074 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z163,Z3538,(R (R Z6942 u16 16) u80 80),Z163⟩,⟨Z990,Z4370,Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5264 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6246,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3726,(R (R Z7188 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1166,Z4655,Z1166,Z1166⟩,⟨(R u102 Z1951 102),Z5526,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u124 Z2662 124),Z6414,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z498,Z3994,(R (R Z7428 u16 16) u80 80),Z498⟩,⟨(R Z1329 u28 28),(R (R Z4864 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2161,(R (R Z5775 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3017,(R Z6602 u108 108),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z6810,(R u1 Z43 1)⟩,⟨(R Z746 u16 16),Z4208,(R Z7741 u108 108),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6122,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3578,Z7060,(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),Z4447,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R Z5327 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z6286,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3767,(R (R Z7295 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1184,Z4690,Z1184,Z1184⟩,⟨(R u102 Z1975 102),(R (R Z5594 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2769,Z6454,Z2769,Z2769⟩⟩,⟨⟨Z518,Z4050,(R (R Z7459 u16 16) u80 80),Z518⟩,⟨Z1360,(R Z4921 u84 84),Z1360,Z1360⟩,⟨Z2199,Z5938,Z2199,Z2199⟩,⟨Z3044,(R Z6648 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,Z6840,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4247,Z7803,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5150,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6160,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3632,(R (R Z7080 u16 16) u80 80),Z281⟩,⟨Z1117,Z4491,Z1117,Z1117⟩,⟨Z1827,(R Z5398 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3823,Z7334,(R Z401 u80 80)⟩,⟨Z1203,Z4734,Z1203,Z1203⟩,⟨Z2030,(R (R Z5649 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z2838 u103 103) u120 120),Z6486,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z551,Z4083,(R (R Z7486 u16 16) u80 80),Z551⟩,⟨(R u92 Z1396 92),(R Z4951 u84 84),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R Z2239 u108 108),Z5984,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,Z6721,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R Z6865 u108 108),(R u65 Z129 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4298 u56 56) u84 84) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1592 93),(R Z5207 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6202,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z306,Z3686,Z7137,Z306⟩,⟨Z1138,(R (R Z4539 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1850,Z5448,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6352,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3876,(R (R Z7406 u16 16) u80 80),Z471⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4785 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),Z5715,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2969 u60 60),Z6562,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4126 u84 84),Z7568,(R Z587 u16 16)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z4998 u56 56) u120 120),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R Z2268 u60 60),Z6022,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u64 Z3267 64),Z6752,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6765,(R u1 Z10 1)⟩,⟨(R u92 Z594 92),Z4140,Z7592,(R u92 Z594 92)⟩,⟨(R u29 Z1474 29),Z5014,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z6038,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z147,Z3501,Z6875,Z147⟩,⟨Z957,Z4314,Z957,Z957⟩,⟨(R (R Z1627 u16 16) u28 28),Z5230,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2490 49),Z6216,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3710,Z7146,(R u39 Z315 39)⟩,⟨Z1144,Z4566,Z1144,Z1144⟩,⟨Z1860,(R (R Z5469 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,Z3886,(R (R Z7414 u16 16) u80 80),Z483⟩,⟨(R u29 Z1255 29),Z4816,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨(R u124 Z2976 124),(R Z6576 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R (R Z6787 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z695 u16 16),(R (R Z4174 u56 56) u120 120),Z7655,(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5056,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6088,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3546,Z6995,Z172⟩,⟨Z999,(R (R Z4406 u56 56) u120 120),Z999,Z999⟩,⟨(R Z1737 u38 38),(R (R Z5294 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3737,(R (R Z7198 u16 16) u80 80),Z353⟩,⟨Z1172,Z4667,Z1172,Z1172⟩,⟨(R u102 Z1961 102),(R (R Z5547 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2705,(R Z6424 u108 108),Z2705,Z2705⟩⟩,⟨⟨Z504,Z4011,(R (R Z7445 u16 16) u80 80),Z504⟩,⟨(R u92 Z1336 92),(R (R Z4900 u56 56) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨(R u124 Z3026 124),Z6614,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,Z6816,(R u65 Z64 65)⟩,⟨Z768,Z4227,Z7754,Z768⟩,⟨(R u93 Z1528 93),Z5121,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R (R Z7068 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1098,(R (R Z4455 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1815,(R Z5342 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3795,(R (R Z7305 u16 16) u80 80),Z380⟩,⟨Z1192,(R (R Z4696 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u39 Z1983 39),(R (R Z5604 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u102 Z2780 102),Z6464,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z531,(R Z4058 u84 84),(R (R (R Z7468 u16 16) u80 80) u108 108),Z531⟩,⟨(R Z1382 u28 28),Z4927,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2212,Z5962,Z2212,Z2212⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6666,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,Z6846,(R u1 Z102 1)⟩,⟨Z900,(R Z4258 u84 84),Z7833,Z900⟩,⟨(R u29 Z1565 29),Z5178,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z287,Z3641,Z7091,Z287⟩,⟨Z1122,(R (R Z4500 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1832,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R Z7370 u108 108),(R u1 Z408 1)⟩,⟨Z1212,Z4744,Z1212,Z1212⟩,⟨(R u102 Z2067 102),Z5671,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u113 Z2921 113),Z6540,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4099,(R Z7505 u108 108),Z560⟩,⟨Z1412,(R (R Z4962 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2246,Z5998,Z2246,Z2246⟩,⟨(R Z3207 u128 128),(R (R Z6733 u16 16) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6771,(R u65 Z19 65)⟩,⟨Z618,Z4151,(R Z7613 u108 108),Z618⟩,⟨(R u29 Z1483 29),Z5020,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z156,Z3512,(R Z6894 u108 108),Z156⟩,⟨Z979,Z4345,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5247,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6224,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z329,Z3716,(R Z7156 u108 108),Z329⟩,⟨Z1148,Z4583,Z1148,Z1148⟩,⟨(R Z1868 u108 108),(R (R Z5499 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z6386,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3975,(R (R Z7418 u16 16) u80 80),Z488⟩,⟨(R u93 Z1292 93),Z4831,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R Z5743 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u124 Z2986 124),Z6584,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,Z6794,(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z4183,(R Z7660 u108 108),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),Z5068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩⟩,⟨⟨Z182,Z3564,(R Z7017 u108 108),Z182⟩,⟨Z1008,Z4418,Z1008,Z1008⟩,⟨Z1753,Z5306,Z1753,Z1753⟩,⟨(R u113 Z2516 113),Z6270,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3756,Z7203,Z359⟩,⟨Z1177,Z4676,Z1177,Z1177⟩,⟨(R u102 Z1968 102),Z5570,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z508,(R (R Z4034 u56 56) u120 120),(R (R Z7450 u16 16) u80 80),Z508⟩,⟨(R u92 Z1344 92),Z4907,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2185 u108 108),(R (R Z5853 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3031 124),(R Z6632 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R Z6822 u108 108),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),Z4232,(R Z7776 u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5131,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R Z6144 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z247,Z3614,(R (R Z7073 u16 16) u80 80),Z247⟩,⟨Z1106,Z4466,Z1106,Z1106⟩,⟨Z1820,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z3806,(R Z7313 u108 108),Z386⟩,⟨Z1196,(R (R Z4716 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u39 Z1996 39),Z5632,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2809 u56 56),Z6472,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z542,Z4070,(R (R (R Z7472 u16 16) u80 80) u108 108),Z542⟩,⟨Z1386,(R Z4939 u84 84),Z1386,Z1386⟩,⟨Z2230,(R (R Z5970 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6690,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z6852,(R u65 Z116 65)⟩,⟨Z908,(R Z4266 u84 84),Z908,Z908⟩,⟨(R u29 Z1569 29),Z5185,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u102 Z291 102),Z3649,(R Z7111 u108 108),(R u102 Z291 102)⟩,⟨Z1128,Z4511,Z1128,Z1128⟩,⟨Z1836,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3856,Z7395,(R u65 Z441 65)⟩,⟨(R Z1224 u56 56),Z4755,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5697,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z6548,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R (R Z4108 u56 56) u120 120),(R Z7532 u108 108),Z564⟩,⟨(R u92 Z1445 92),Z4980,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R u64 Z3216 64),Z6738,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6777,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4165,Z7643,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5040,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z160,Z3531,(R (R Z6938 u16 16) u80 80),Z160⟩,⟨(R Z985 u84 84),Z4362,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z6238,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z340,Z3722,Z7175,Z340⟩,⟨Z1155,Z4651,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5508,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2652 u60 60),Z6404,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z495,Z3983,(R (R Z7425 u16 16) u80 80),Z495⟩,⟨Z1316,Z4857,Z1316,Z1316⟩,⟨Z2158,Z5768,Z2158,Z2158⟩,⟨Z2997,Z6592,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z6803,(R u1 Z40 1)⟩,⟨Z724,Z4203,Z7673,Z724⟩,⟨(R u29 Z1503 29),(R Z5081 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z6114,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3574,(R (R Z7053 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),Z4427,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5313 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6280,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z366,Z3762,Z7278,Z366⟩,⟨Z1181,Z4686,Z1181,Z1181⟩,⟨(R u102 Z1972 102),Z5579,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2755 u38 38) u56 56),Z6440,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z512,Z4043,(R (R Z7455 u16 16) u80 80),Z512⟩,⟨Z1352,Z4911,Z1352,Z1352⟩,⟨Z2189,(R (R Z5865 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u124 Z3035 124),(R Z6642 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z87,Z3432,Z6826,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4239 u56 56) u120 120),Z7794,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z6154,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z275,Z3618,(R (R Z7077 u16 16) u80 80),Z275⟩,⟨Z1113,Z4487,Z1113,Z1113⟩,⟨Z1824,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z395,Z3814,Z7320,Z395⟩,⟨Z1200,Z4730,Z1200,Z1200⟩,⟨(R u39 Z2001 39),(R (R Z5643 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2835 u120 120),Z6480,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z547,Z4078,(R (R Z7481 u16 16) u80 80),Z547⟩,⟨(R u92 Z1392 92),(R Z4946 u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2236 u108 108),Z5978,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z6861,(R u65 Z126 65)⟩,⟨(R Z930 u84 84),(R Z4290 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1583 93),(R Z5198 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 Z2452 64),Z6196,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z300,Z3680,Z7129,Z300⟩,⟨Z1135,Z4535,Z1135,Z1135⟩,⟨Z1845,(R (R Z5439 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3868,(R (R Z7403 u16 16) u80 80),Z459⟩,⟨Z1235,Z4770,Z1235,Z1235⟩,⟨(R u45 Z2090 45),(R (R Z5704 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2965,Z6556,Z2965,Z2965⟩⟩,⟨⟨Z574,Z4119,(R Z7550 u108 108),Z574⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4992,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R Z2265 u60 60),Z6016,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3260 u128 128),Z6742,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R (R Z6783 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z671,Z4170,Z7650,Z671⟩,⟨(R u93 Z1491 93),Z5046,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z164,Z3540,(R (R Z6944 u16 16) u80 80),Z164⟩,⟨Z992,Z4374,Z992,Z992⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6248,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3729,(R (R Z7190 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1167,(R (R Z4658 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u102 Z1954 102),(R (R Z5528 u56 56) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u124 Z2668 124),Z6416,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z500,Z3996,(R (R Z7429 u16 16) u80 80),Z500⟩,⟨(R Z1330 u28 28),(R (R Z4885 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2162,(R (R Z5779 u56 56) u120 120),Z2162,Z2162⟩,⟨Z3018,(R Z6604 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R Z6811 u108 108),(R u1 Z44 1)⟩,⟨(R Z747 u16 16),Z4210,Z7742,(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),Z5100,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6124,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z194,Z3579,(R Z7061 u108 108),Z194⟩,⟨(R u93 Z1083 93),Z4450,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,(R Z5330 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3769,(R (R Z7298 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1186,Z4691,Z1186,Z1186⟩,⟨(R u102 Z1976 102),Z5597,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2770 102),Z6456,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z519,Z4052,(R (R (R Z7461 u16 16) u80 80) u108 108),Z519⟩,⟨Z1374,Z4922,Z1374,Z1374⟩,⟨Z2206,Z5954,Z2206,Z2206⟩,⟨Z3051,Z6656,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R Z6841 u108 108),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4250,(R Z7818 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6162,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u102 Z282 102),Z3633,Z7082,(R u102 Z282 102)⟩,⟨Z1118,Z4492,Z1118,Z1118⟩,⟨Z1828,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,Z3830,(R Z7336 u108 108),Z402⟩,⟨Z1204,(R Z4735 u84 84),Z1204,Z1204⟩,⟨(R u39 Z2035 39),(R (R Z5659 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2839 u103 103),Z6488,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,Z4094,Z7489,Z555⟩,⟨Z1400,Z4953,Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z5990,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3169 64),Z6722,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z6867 u108 108),(R u65 Z130 65)⟩,⟨Z934,(R (R (R Z4299 u56 56) u84 84) u120 120),Z934,Z934⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6206 u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u39 Z307 39),Z3688,(R Z7138 u108 108),(R u39 Z307 39)⟩,⟨Z1139,(R (R Z4540 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1851,(R (R Z5450 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6354,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3880,(R (R Z7407 u16 16) u80 80),Z472⟩,⟨(R Z1251 u120 120),(R Z4789 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2116 109),Z5716,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),Z6564,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4128 u84 84),Z7570,(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1469 29),Z5005,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z6024,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3268 64),Z6756,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39086 ok39086)
