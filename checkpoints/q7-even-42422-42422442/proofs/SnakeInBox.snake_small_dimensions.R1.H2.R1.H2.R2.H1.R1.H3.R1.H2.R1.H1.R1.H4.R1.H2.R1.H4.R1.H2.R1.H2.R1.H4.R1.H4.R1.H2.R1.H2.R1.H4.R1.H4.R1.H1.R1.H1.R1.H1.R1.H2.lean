import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 1581213) (lf 918844286085726280) (lf 1581213) (lf 1581213)) (node (lf 1548443) (lf 136350985551916) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1098955282677694476) (lf 1843423) (lf 1843423))) (node (node (lf 1188989885118226436) (lf 3293509) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 128104447385737) (lf 7822203192758487072784) (lf 128104447385737) (lf 128104447385737)) (node (lf 55530505183301) (lf 9150593966940080570422) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577847527) (lf 9076590800270807924758) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 900809545336029200) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 109961632350236) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 882790748511567884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528305913909) (lf 107764488110136) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295670933) (lf 139649252352126) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 11678318638) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 130852286480472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905775554793))) (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 14228414548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 7896107279136445759534) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 9076590795872761413646) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3539287) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 9150503874056812068880) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852101) (lf 9150548936441364922432) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117020816129425608) (lf 8781442902787499622436) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361882121) (lf 734173611149213724) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381430800) (lf 1008898686111711262) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750395977) (lf 1071941932995690510) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 129755526299716) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 1116987273641484332) (lf 14429642887) (lf 14429642887)) (node (lf 105015642742935) (lf 954873083440300104) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 738665111585325064) (lf 66526426865737) (lf 66526426865737)) (lf 16376496348))) (node (node (node (lf 9463472261) (lf 3440941) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 90169885884436) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 954855490448949276) (lf 95119232770189) (lf 95119232770189)) (node (lf 127556839309448) (lf 117661435084876) (lf 127556839309448) (lf 127556839309448)) (node (lf 1639370194860933164) (lf 101166210285606) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731940489) (lf 13087506460) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 9150395795362336374814) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 11006861348) (lf 5839167571) (lf 5839167571)) (node (lf 136905775308983) (lf 135255500439656) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286299) (lf 12080021539) (lf 1286299) (lf 1286299)) (node (lf 1405189058262908980) (lf 7895990184446622285868) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810587) (lf 130851011411976) (lf 1810587) (lf 1810587)) (lf 8523620417))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 86871082516496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592313) (lf 123157382692916) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413))) (node (node (lf 25839664226315) (lf 3359103) (lf 25839664226315) (lf 25839664226315)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9372063005305799114848) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 9076626843361478115376) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 13087522846) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 9371909846634584522782) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 882806692436803640) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147497)) (node (node (lf 1302559) (lf 1116992774085738550) (lf 1302559) (lf 1302559)) (node (lf 136901614280873) (lf 7527172396562072010796) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101305037) (lf 9002749775282748817420) (lf 15101305037) (lf 15101305037)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3277079) (lf 548871) (lf 548871)) (node (lf 1843345) (lf 1008916278633300040) (lf 1843345) (lf 1843345)) (node (lf 1466539) (lf 7084369475098456277038) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 82472901722126) (lf 14967038111) (lf 14967038111))) (node (node (lf 11342520453) (lf 3391821) (lf 11342520453) (lf 11342520453)) (node (lf 8560118009301034123428) (lf 98965710602256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621361843598311524) (lf 882787996242837526) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10671480967) (lf 918841536031588368) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 9150503880653881835548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730827) (lf 1044920335097200652) (lf 16040730827) (lf 16040730827)) (node (lf 136905641320661) (lf 114361557975096) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47830836371475) (lf 819749701120606252) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 12080971828) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 6493884492663606050824) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905708437736))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058205) (lf 8265060175009817395246) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 8560117990604973473806) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 123154966773776) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 136352327729216) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129196200) (lf 107763145932836) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389073414974177288) (lf 783715955829489692) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751783081) (lf 7084324430306089467934) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513254010118275088) (lf 792718756500865044) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 66528440148023) (lf 1044942872669519940) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026205551422750854) (lf 864786796906020910) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 1144026466813460556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 792708307113869320) (lf 778333) (lf 778333)) (lf 134156258083004))) (node (node (node (lf 10000375941) (lf 3408175) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 16644333688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 136351119769646) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 7231916391796985692180) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479126669) (lf 3244397) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 6420241642551826022428) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328511995280900106) (lf 139651667968076) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307900154029) (lf 11140792358) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026940557) (lf 783715955963707422) (lf 14026940557) (lf 14026940557)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 882796796832153638) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323415) (lf 1107999865461997648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 1116991671687995444) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 7527082324569524437036) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1071931485487562760) (lf 1728715) (lf 1728715)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3473723) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 864783497096069136) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575601) (lf 139650057355316) (lf 12953575601) (lf 12953575601)) (node (lf 16443547813) (lf 135249863294996) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 107214463729699) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 98966515908636) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 738675560167014408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 8560172052492199690288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 95668787241006) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593222676) (lf 136350046027806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364932) (lf 13154607172) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528440295481)) (node (node (lf 10551960982613777399822) (lf 918839888039215168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16711688377) (lf 7822338316140471222316) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 7674638245168773726220) (lf 14832803997) (lf 14832803997)) (lf 3260681)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 13691543628) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 100065222246416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 9150503900445091135552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598295112) (lf 129752439291926) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1187857) (lf 1008885487811190800) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9150539909450900865052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681615) (lf 747682759824424974) (lf 16040681615) (lf 16040681615)) (node (lf 16712114405) (lf 135252279214136) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777044238822162438) (lf 918828892922937388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855654) (lf 1116992774421282870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 7674476113383164837896) (lf 53332287348821) (lf 53332287348821)) (lf 136905708339384))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548445) (lf 7896161322331974303790) (lf 1548445) (lf 1548445)) (node (lf 1876131) (lf 127552879132686) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 7084261378811794538524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 116561655005256) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 864780749122306076) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 9371720695450234617886) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432081) (lf 10403086356) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 135253889826896) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1515671) (lf 1008913530592428078) (lf 1515671) (lf 1515671)) (node (lf 9076653868811560468630) (lf 14362673238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9002839845076273135624) (lf 778315) (lf 778315)) (lf 140204310388927))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 17046683715) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 8265006135112823734324) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 9002803822876323872788) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 136353669906516) (lf 1663115) (lf 1663115)) (node (lf 15906480301) (lf 134151559610406) (lf 15906480301) (lf 15906480301))) (node (node (lf 114910844559497) (lf 900809546275553310) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 112160789856286) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1044926383417786406) (lf 64327403610181) (lf 64327403610181)) (lf 9372063017957968363734)) (node (node (lf 10478164998020038606860) (lf 918834390481076278) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7674485122781442850828) (lf 1810525) (lf 1810525)) (lf 3260675))) (node (node (node (lf 747680011046158471) (lf 3408193) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 128104984289447) (lf 6420241635954756255760) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 9371810780636921724982) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 738672808166719510) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879765196806) (lf 774708755769425936) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318524510375) (lf 8264961085922410414108) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 85221278679048) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 130853695766576) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 105564391891008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702591025317) (lf 810742502201393196) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 1098986071620747332) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121131065)) (node (node (lf 12819095695) (lf 1008913531800387648) (lf 12819095695) (lf 12819095695)) (node (lf 1007677) (lf 9150503889449974857772) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 8560117989505461846028) (lf 1826911) (lf 1826911)) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 1144026466477916236) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 96766553096206) (lf 15101321425) (lf 15101321425))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 116561118134336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 6494001601647080685604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854089) (lf 9664225296) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 9150593952646429409308) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978771065159822) (lf 10403037198) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136905641205941) (lf 9003074058645175894072) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546503) (lf 11544059948) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669463) (lf 1008911880922333248) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 6789068426640514777096) (lf 66526963769431) (lf 66526963769431)) (lf 1007723))) (node (node (node (lf 4630618117) (lf 3309863) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1117010368419266646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 9371900848231422787630) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 135249460641806) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 774711505353801756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 139651399532616) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 6789194543922755797030) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 1008892084880957468) (lf 9731956873) (lf 9731956873)) (node (lf 864788446912512144) (lf 95668115193886) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 123709085556937) (lf 747687708499165220) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204444672215) (lf 16375513176) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 101165137297544) (lf 1144009973803499566) (lf 101165137297544) (lf 101165137297544)) (node (lf 66524816023607) (lf 16644374648) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608356753915930) (lf 9076680864566774104072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140203706269886))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 7822122127965194256400) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 107762072190996) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 6715398554930970476572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 136353804124246) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 828759094365454384) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 82814444134824463330082835) (lf 1008895937332641822) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 9150539910550412492830) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 11812429872) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957162926262)) (node (node (lf 14832345229) (lf 1008913531129298998) (lf 14832345229) (lf 14832345229)) (node (lf 106115288703145) (lf 7527136367765052981292) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 6789068428839538032652) (lf 6241820749) (lf 6241820749)) (lf 3350935))) (node (node (node (lf 1188959098322862084) (lf 3178821) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318121808009) (lf 9150359758868735950864) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 9150503894947532996662) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 7231916392896497319958) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221927) (lf 8265006121918684200988) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 738675560435449868) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 8560226095687728234544) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 1376419) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759972) (lf 1008900885806055468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 15838961772) (lf 65426915254295) (lf 65426915254295)) (lf 8121032793)) (node (node (lf 1581215) (lf 13087801408) (lf 1581215) (lf 1581215)) (node (lf 94905178124558540946620442) (lf 117659287601196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 9395961868) (lf 8523604055) (lf 8523604055)) (lf 3375377))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 1843357) (lf 954873085252239432) (lf 1843357) (lf 1843357)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 6493920524759159963662) (lf 17114603743) (lf 17114603743))) (node (node (lf 9731907719) (lf 3342661) (lf 9731907719) (lf 9731907719)) (node (lf 128104984289417) (lf 95667175669776) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734143692805) (lf 9371954895824997842998) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 101165136543766) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 900799095143686160) (lf 10671480971) (lf 10671480971)) (node (lf 105015105872015) (lf 7822338307344378200092) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 10403020812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724918087124272185396) (lf 7674728341350577111096) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7822230220957683957892) (lf 783720904101576748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 864790095776448564) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1071984265065775208) (lf 135804116164759) (lf 135804116164759)) (lf 136905775554745))) (node (node (node (lf 1597579) (lf 3522847) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 14227767363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 109962840309806) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 101164599672846) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3178841) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 116557896908816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425576) (lf 101166076067876) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44533509398541) (lf 92369916755996) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526761) (lf 11275583518) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535388905489) (lf 698140415546802196) (lf 44535388905489) (lf 44535388905489)) (node (lf 9150688575524852891828) (lf 130855037943876) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429905047) (lf 1144008874291871788) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322663) (lf 13423149128) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 7231916385199915925512) (lf 66526963769417) (lf 66526963769417)) (lf 16376496316))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 1117015865977405536) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 123156980039726) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 7231871355800711905300) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3260777) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 1008898685977493532) (lf 130303739125901) (lf 130303739125901)) (node (lf 127557309112456) (lf 123158993305676) (lf 127557309112456) (lf 127557309112456)) (node (lf 13429720636300764741676) (lf 107763280150566) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316510998665) (lf 1116982328255512604) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 8264961087021922041886) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 90170356072484) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421719) (lf 135255768875116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 12080930868) (lf 1302683) (lf 1302683)) (node (lf 1405189058732695606) (lf 8264925065921484406828) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827027) (lf 134149546344456) (lf 1827027) (lf 1827027)) (lf 8120967233))) (node (node (node (lf 2617434119) (lf 3309881) (lf 2617434119) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 9371657637358869921808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575929) (lf 9150593965840568942644) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 9932832788) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3383707) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189316623) (lf 9150368772665060474908) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 139654620758136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485231) (lf 107763951239216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 1116979577060089886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 123155906297886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 12349300792) (lf 134704470319301) (lf 134704470319301)) (lf 8121147481)) (node (node (lf 10551816850382935736334) (lf 1116992771199623222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16711622837) (lf 7822320301741961707564) (lf 16711622837) (lf 16711622837)) (node (lf 1843421) (lf 6494001588452941152268) (lf 1843421) (lf 1843421)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1843393) (lf 13422362691) (lf 1843393) (lf 1843393)) (node (lf 1466523) (lf 7379517380278345973806) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 6493992582353198022670) (lf 2089183) (lf 2089183))) (node (node (lf 13490004101) (lf 3440973) (lf 13490004101) (lf 13490004101)) (node (lf 8560081976655523119240) (lf 9150395787665754980368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 9150485886046581620800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 114359276273686) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745222791) (lf 954852740864573456) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 7896161312436369653788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415695) (lf 1107970729880502284) (lf 14027415695) (lf 14027415695)) (node (lf 136905641320629) (lf 12348751928) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836371463) (lf 864785697394393132) (lf 47830836371463) (lf 47830836371463)) (node (lf 30239992635415) (lf 1144013272673927220) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254360342678) (lf 6789032397843495747592) (lf 135254360342678) (lf 135254360342678)) (lf 1121531563521933496))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 1144030864524427348) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548469) (lf 112161863598126) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 107761669537806) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3359067) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 136349106503696) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 114360215797796) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10035389090457605750796) (lf 878297595318222876) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524493969) (lf 8264916051025648255006) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791027728) (lf 792714906532446228) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 69826975260727) (lf 13959364688) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237141) (lf 918841538044854318) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 14228455508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 8560081958509419560968) (lf 761931) (lf 761931)) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 16643981379) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 96766955749396) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 7084324429206577840156) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679563) (lf 117661971955796) (lf 1679563) (lf 1679563)) (node (lf 15906676941) (lf 127554489745446) (lf 15906676941) (lf 15906676941))) (node (node (lf 114910844559501) (lf 810737553727979550) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 9150449838557864919070) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 11141341222) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323383) (lf 9076843033735778336848) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478020865789331144716) (lf 1144013272338382900) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 1098953083654438920) (lf 1728667) (lf 1728667)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3506491) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 900812294115098640) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953559217) (lf 8265006136212335362102) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 1044916484390453268) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750407) (lf 734172510832263184) (lf 25840603750407) (lf 25840603750407)) (node (lf 91276186993368266130636814) (lf 9150395794262824747036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114897932) (lf 882790748243132424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 114361021104176) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509573) (lf 107214062026798) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025331) (lf 139648580960286) (lf 134702591025331) (lf 134702591025331)) (node (lf 990909030104334484) (lf 936856485035114564) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528440164409)) (node (node (lf 86441664369572064459407374) (lf 954868685058244672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711622825) (lf 7896125292435443646508) (lf 16711622825) (lf 16711622825)) (node (lf 1810637) (lf 792710506137124876) (lf 1810637) (lf 1810637)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 13690830915) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 100067235512366) (lf 4362575925) (lf 4362575925)) (node (lf 53332555800657) (lf 7674593210272011567118) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13490266249) (lf 3293521) (lf 13490266249) (lf 13490266249)) (node (lf 1400875) (lf 9150404794865009737744) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 9371864829330008408128) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 130851950936086) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 117658213859356) (lf 1450033) (lf 1450033)) (node (lf 130856783577290) (lf 792718756098211854) (lf 130856783577290) (lf 130856783577290)) (node (lf 16712114389) (lf 936849883469054008) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 918841537910636588) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 918839888374759488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 6493893499862860808200) (lf 48934106603593) (lf 48934106603593)) (lf 136905574121656))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 8265096203806836424750) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 8264852999531353325596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 117661166649416) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 130852890460196) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956877) (lf 900827138327379996) (lf 9731956877) (lf 9731956877)) (node (lf 7084346957107568115856) (lf 7822203200455068467230) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101206729) (lf 85222083985428) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538391) (lf 15570108504) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1220745) (lf 11678277678) (lf 1220745) (lf 1220745)) (node (lf 1515577) (lf 15033761888) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 107761266884616) (lf 1007711) (lf 1007711)) (lf 140204243271902))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 17047249022) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 105565196386356) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 7231952420594004721684) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3277173) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812884109) (lf 8264916049926136627228) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 135251071254566) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14027202705) (lf 900827138461597726) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579237) (lf 9150503881753393463326) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1071947981182058534) (lf 48933972254741) (lf 48933972254741)) (lf 9372063017957968363702)) (node (node (lf 85837127663780156267462668) (lf 954863187500105782) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639145) (lf 7822239236948668891180) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 639588118806249484) (lf 6510321749) (lf 6510321749)) (lf 3285391))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 6641602564839673528336) (lf 101716168335497) (lf 101716168335497)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 6494001593950499291158) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 878296495001272336) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 100066027552796) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 698136016963354636) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 134152230699056) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 112161461657676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 864785697729937452) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 13959913552) (lf 1761367) (lf 1761367)) (lf 66528306077785)) (node (node (lf 8191210140077751713934) (lf 12885426211) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 8265096202707324796972) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 107761535320076) (lf 6510338135) (lf 6510338135)) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 963886874261880899) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 105564793733166) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 7674638246268285353998) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033287691) (lf 3359063) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 109960827043856) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 9150539929242110165056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 91270471270436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361898505) (lf 13087408144) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 9371954881531346681884) (lf 35737416605713) (lf 35737416605713)) (node (lf 130856783577230) (lf 936833944174329870) (lf 130856783577230) (lf 130856783577230)) (node (lf 136905641074869) (lf 114362363281476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282224791) (lf 11543273516) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 12886278208) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 81372987424776) (lf 66526426882121) (lf 66526426882121)) (lf 16443613405))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 15033172003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 8265105211006091182126) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 9076734911060837531662) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 864783497901375516) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 8265096220299510841420) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071986469458493610) (lf 96768163708966) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 114908697059465) (lf 1008913529384468508) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446778294416) (lf 9150368773764572102686) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912724066449) (lf 882795697320525860) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204444672183) (lf 16509747288) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 237595) (lf 864790095440904244) (lf 237595) (lf 237595)) (node (lf 66524816023605) (lf 17047027838) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 114358336749576) (lf 1827037) (lf 1827037)) (lf 1148553160883421374))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 85771570872336) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325151) (lf 9150503893848021368884) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 882786896731209748) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488486540) (lf 7822203199355556839452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740300103782) (lf 8560118009296671146032) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 9371900839435329765406) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 936845489918836784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372058511608756486326)) (node (node (lf 14832607389) (lf 12215148598) (lf 14832607389) (lf 14832607389)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 6493929530858903093260) (lf 6241820701) (lf 6241820701)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104984289445) (lf 6715398548333900709904) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 96767089967126) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 819734301515366416) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 105563585773596) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 747682759690207244) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 1044931877553242160) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 1376323) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759956) (lf 11544100908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856315822162) (lf 15973179502) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 8121032761)) (node (node (lf 1843359) (lf 1116998271643877440) (lf 1843359) (lf 1843359)) (node (lf 1564861) (lf 123156845821996) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 127552744914956) (lf 6376054815) (lf 6376054815)) (lf 3408145))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 15100780689) (lf 963880282359513160) (lf 15100780689) (lf 15100780689)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 81373390077966) (lf 1827031) (lf 1827031))) (node (node (lf 11342520455) (lf 3162443) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 9371729694952907980816) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926090784102505085681668) (lf 136351656640566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 828744800714293270) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 900827137522073616) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 7896125283639350624284) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 936833944040112140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724918087123332661300) (lf 882806687940509752) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 900818892795478068) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254830145746) (lf 1108016360619688046) (lf 135254830145746) (lf 135254830145746)) (lf 136905775456441))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 14228676692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581245) (lf 7822338317239982850094) (lf 1581245) (lf 1581245)) (node (lf 827427) (lf 7674674275065304383502) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3211609) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9150539902853831098384) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 828752497295687716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398537) (lf 774708756574732316) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751783085) (lf 1144006674933071902) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 738675560972320788) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 134153572876356) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 1144024267790205000) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601495457864) (lf 96766150443016) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 16376365244))) (node (node (node (lf 11074084997) (lf 3506477) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1144037461594194016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341871) (lf 9150593962542034059310) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511141) (lf 11275567132) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249731208) (lf 9371954907919625748556) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 882796792335859750) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697043081) (lf 92369916772382) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1044925283906158628) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421687) (lf 135255903092846) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 12080144436) (lf 1269907) (lf 1269907)) (node (lf 1405189058732695604) (lf 95669054717996) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827019) (lf 135249057988616) (lf 1827019) (lf 1827019)) (lf 211114689232960))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 774711504548495376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 9371954894725486215220) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 127553281785876) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226311) (lf 3441023) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 7527082315773431414812) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 698134917183275016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 7674728336952530599984) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9150593953745941037086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 101165472350264) (lf 134705007206597) (lf 134705007206597)) (lf 8121147449)) (node (node (lf 10551960965571011592206) (lf 1144014371850010678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526441) (lf 109962706092076) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 6789194529629104635916) (lf 14832804045) (lf 14832804045)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 1008911880251736208) (lf 13423370312) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1400987) (lf 7527091332868290822190) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 90169483231246) (lf 1826975) (lf 1826975))) (node (node (lf 11342585993) (lf 3457357) (lf 11342585993) (lf 11342585993)) (node (lf 8560118005452542083208) (lf 7379517363785671557136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757368004680) (lf 10067050518) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11745353871) (lf 963859940119330832) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 8265096193911231774748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 698139315632504846) (lf 14966988943) (lf 14966988943)) (node (lf 16443662549) (lf 127555697705016) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 900814494413422636) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 1008906383364194358) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830145686) (lf 7231754255613330292744) (lf 135254830145686) (lf 135254830145686)) (lf 136905708437688))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 1008923975214694486) (lf 99517145063557) (lf 99517145063557)) (node (lf 12684992669) (lf 9150503890549486485550) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055082509) (lf 139647641436176) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 7822338331533634011208) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 11006574628) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750792) (lf 810737553593761820) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766697) (lf 94568603549726) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027432137) (lf 828747553519894548) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 127557308317776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659209) (lf 954858789453594670) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 1117009267095699540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 101164197019656) (lf 1007709) (lf 1007709)) (lf 8523800687))) (node (node (node (lf 13221601413) (lf 3506479) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 16644595832) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 7674638249566820237332) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812916909) (lf 7379472334386467536924) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 123159530176596) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 129753513033766) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 819744752982736926) (lf 11879456905) (lf 11879456905)) (node (lf 16308953267) (lf 9371810767442782191646) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 936839992360697894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 1099005860212703320) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164980977407000588) (lf 864791194952532022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 136901614297269) (lf 98967589650476) (lf 136901614297269) (lf 136901614297269)) (node (lf 1663131) (lf 1107960283043397640) (lf 1663131) (lf 1663131)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222823) (lf 954855489643642896) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953526449) (lf 105565330604086) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 6493992586751244533782) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 734173610343907344) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 7084369465202851627036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323595) (lf 10402988040) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718383) (lf 11811881008) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 98967322124340) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 9372062969021915398174) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 107762542116932) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131113)) (node (node (lf 10671546511) (lf 963875884313002048) (lf 10671546511) (lf 10671546511)) (node (lf 499763) (lf 8265060173910305767468) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 9002803818478277361676) (lf 14832738461) (lf 14832738461)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 13691805772) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 9150404811357684154414) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 6789194530728616263694) (lf 6510288977) (lf 6510288977))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 105562780467216) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 7896161332227578953792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 135249997512726) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854093) (lf 9663963152) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622125) (lf 9150548916650155622428) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059750981774) (lf 828747553117241358) (lf 122059750981774) (lf 122059750981774)) (node (lf 16712114357) (lf 8560226100085774745656) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282159251) (lf 954857689941966892) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 954868685393788992) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 78074452492296) (lf 66526426882133) (lf 66526426882133)) (lf 1040507))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 14362894422) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592311) (lf 116559910174766) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 130851414065166) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 86871887822876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 134151425392676) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 918823944650850332) (lf 97316511015053) (lf 97316511015053)) (node (lf 797232803100295312) (lf 7895990176750040891422) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027399313) (lf 738675561106538518) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538359) (lf 15838576728) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1515669) (lf 13087653934) (lf 1515669) (lf 1515669)) (node (lf 35737953558581) (lf 1117015864165466208) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 882780299661443080) (lf 680011) (lf 680011)) (lf 140204243271870))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 7822320306140008218676) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 101165002326036) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3162487) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 94568469331996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 123159664394326) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 101166881374256) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 954852741804097566) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 7896161313535881281566) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 828759092217905179) (lf 64327403610133) (lf 64327403610133)) (lf 9372063017957968232630)) (node (node (lf 10537312397) (lf 963870386754863158) (lf 10537312397) (lf 10537312397)) (node (lf 136901614297257) (lf 8264961094718503436332) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 6051198665889813790732) (lf 6510321741) (lf 6510321741)) (lf 3293443))) (node (node (node (lf 40133315338247) (lf 3506497) (lf 40133315338247) (lf 40133315338247)) (node (lf 128105521160359) (lf 7379472327789397770256) (lf 128105521160359) (lf 128105521160359)) (node (lf 680003) (lf 8265060179407863906358) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 91269531746326) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 783715955024183312) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155303) (lf 9150404801462079504412) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960662733) (lf 698139315498287116) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662515) (lf 135251742343216) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 116559508168788) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 918828893258481708) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587159) (lf 1269848) (lf 48934106587159) (lf 48934106587159)) (lf 66528306077753)) (node (node (lf 1302685) (lf 12886237248) (lf 1302685) (lf 1302685)) (node (lf 1007679) (lf 116559775957036) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 7674728317161321299980) (lf 8523620447) (lf 8523620447)) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 1008922875703066708) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094009373) (lf 9150449847353957941294) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 792711605648752654) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 9150485859658302554128) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 6789194542823244169252) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398543) (lf 1116982327450206224) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381430828) (lf 136349911810076) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130856783528078) (lf 85221681332238) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443547861) (lf 13154058308) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 13087637548) (lf 14429708439) (lf 14429708439)) (node (lf 135801968418983) (lf 1144019869743693888) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332425) (lf 666607517547266056) (lf 53332287332425) (lf 53332287332425)) (lf 16443613373))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 15033720928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 117659421818926) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1044913185855569934) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 900812294920405020) (lf 97318390292621) (lf 97318390292621)) (node (lf 127557309112516) (lf 116561923440716) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 792724799788285990) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 10940022812) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 9371729702649489375262) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 11006148635) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775440087) (lf 129757942218856) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 253979) (lf 900827139937992756) (lf 253979) (lf 253979)) (node (lf 1405158271937331252) (lf 1144050656069271672) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 9127526408) (lf 1810643) (lf 1810643)) (lf 8523817057))) (node (node (node (lf 2617319431) (lf 3178809) (lf 2617319431) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 9150287701274697891856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588483047582) (lf 116560312827956) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 8781532965983954173972) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7895990175650529263644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 136354475212896) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584176538450182190) (lf 8781478938181588418608) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 936845487771353136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 103914386137229) (lf 12214362166) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184565) (lf 105564659515436) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 6493992581253686394892) (lf 6241755165) (lf 6241755165)) (lf 3482023))) (node (node (node (lf 1188989884648439812) (lf 3227973) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716168319113) (lf 7379481334988652527632) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 7674638250666331865110) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 864780748316999696) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221903) (lf 9150449837458353291292) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 792710508485935116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019665060905138) (lf 1098975073886994480) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12147925125) (lf 1597608) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 1144008874627416108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996333166656897046) (lf 16375832692) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 8120901689)) (node (node (lf 12953313425) (lf 1144019869408149568) (lf 12953313425) (lf 12953313425)) (node (lf 1548467) (lf 9150593961442522431532) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (lf 3457297))))) (node (node (node (node (node (lf 286727) (lf 3211543) (lf 286727) (lf 286727)) (node (lf 1581201) (lf 963880284506996808) (lf 1581201) (lf 1581201)) (node (lf 1564827) (lf 9150395804158429397038) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 6493929531958414721038) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004103) (lf 3375437) (lf 13490004103) (lf 13490004103)) (node (lf 6789194545579406164104) (lf 7527082309176361648144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 139650191573046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 107762206408726) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 918823943845543952) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 112160655638556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 85221547114508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712114419) (lf 9002893914660080746552) (lf 16712114419) (lf 16712114419))) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 1008905283852566580) (lf 65424767508519) (lf 65424767508519)) (node (lf 122060220809366) (lf 5239505895649074839560) (lf 122060220809366) (lf 122060220809366)) (lf 136905641238713))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1117009263874179139) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 7896125293534955274286) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 828740402667782158) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 117657408552976) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 9371954901322555981888) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150634525732254580904) (lf 8560118002699601379364) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035244958226898321416) (lf 878296495806578716) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524526737) (lf 6420241643651337650206) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750363153) (lf 747682760227078164) (lf 53331750363153) (lf 53331750363153)) (node (lf 69827109511223) (lf 135253084520516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 13691584588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987481672) (lf 7674638242969750470664) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 15839494332))) (node (node (node (lf 13221568645) (lf 3359023) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1144037463741677664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341855) (lf 9371954891426951331886) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 6789194534027151147028) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3342697) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1144006674798854172) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 114360350015526) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 774708756708950046) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 9150404802561591132190) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 828753601303609382) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 1044949469739286608) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 13087703092) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 9371729710346070769708) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1044909887320686600) (lf 1826971) (lf 1826971)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 783718703803252752) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238779568176) (lf 136351522422836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 130851816718356) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3178881) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 8264952078723155656732) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 698136016694919176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 882802289893998640) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 94569275613228) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 9371954882630858309662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 1044936279022436408) (lf 134704470204565) (lf 134704470204565)) (lf 66528440295513)) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136902151184553) (lf 9371846803936382615596) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810645) (lf 96766418878476) (lf 1810645) (lf 1810645)) (lf 3227913)))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 1008918477656555596) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 7822239238048180518958) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17114587295) (lf 6494001589552452780046) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490069641) (lf 3539277) (lf 13490069641) (lf 13490069641)) (node (lf 8560118009301034123400) (lf 7822239221555506102288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 112713432342661) (lf 112163071557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361843598311496) (lf 127553416003606) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 6420178585566483398790) (lf 1008895936393117712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 116558702215196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 738675560569667598) (lf 16040730767) (lf 16040730767)) (node (lf 16443662517) (lf 130854232637496) (lf 16443662517) (lf 16443662517))) (node (node (lf 10256632915856606773254) (lf 900827139401121836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93694038668630720082395158) (lf 12215189558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 76974940848136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1121531563521933496))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548461) (lf 9371864819434403758126) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 9530179598) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 6420178592157042720796) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852041) (lf 112163608428616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960523) (lf 127554355527716) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605734408) (lf 819744752848519196) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318390276241) (lf 9150359766565317345310) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206733) (lf 882790749048438804) (lf 15101206733) (lf 15101206733)) (node (lf 113039213253971786519593014) (lf 130855843250256) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1237129) (lf 1008901984982138926) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651826838) (lf 1008923975550238806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 828737104132898824) (lf 778323) (lf 778323)) (lf 115457101795695841518534718))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 17046986878) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114341567) (lf 100067638165556) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 8707655917696434176020) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 7527046286976412385308) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925323) (lf 9371954912317672259668) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 130853024677926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026940553) (lf 864780749256523806) (lf 14026940553) (lf 14026940553)) (node (lf 8929043885775664726162) (lf 109961766567966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 91269867700262) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 1108013059601662040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 900827140072210486) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719529) (lf 7084369473998944649260) (lf 106115288719529) (lf 106115288719529)) (node (lf 999920077649821850) (lf 6493893502061884063756) (lf 999920077649821850) (lf 999920077649821850)) (lf 3227907))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824393) (lf 11275468816) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 9150449851752004452406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 90170020102166) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196810) (lf 92369916657680) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 91277957943850287122169870) (lf 7822239228152575868956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 936833943771676680) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 127555160834096) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182836931262867980292) (lf 100066833752118) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573461) (lf 783720904437121068) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 1044942876092203076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121131097)) (node (node (lf 14966579351) (lf 1008911880586788928) (lf 14966579351) (lf 14966579351)) (node (lf 499755) (lf 112161729380396) (lf 499755) (lf 499755)) (node (lf 1810589) (lf 828739303156154380) (lf 1810589) (lf 1810589)) (lf 3195149)))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1117004865827602499) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 9371765740242601426990) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 7231916388498450808846) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7822320286348798918672) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 1107967979624792086) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 10939924496) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 123155772080156) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855844003982) (lf 882790748645785614) (lf 130855844003982) (lf 130855844003982)) (node (lf 136905641205973) (lf 9076734934150581715000) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 1008900885470511148) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 963875884648546368) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 7674485120582419595272) (lf 53332287348809) (lf 53332287348809)) (lf 1007731))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1117010363385823299) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 9150539919346505515054) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 134149948997646) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 9150296715071022415900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 136352864600136) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 135250937036836) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 1008895937198424092) (lf 114908697059469) (lf 114908697059469)) (node (lf 864788446912544912) (lf 8264925058224903012382) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 10403102742) (lf 15101206673) (lf 15101206673)) (node (lf 140204444672231) (lf 15972810840) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1515657) (lf 1116988376039227438) (lf 1515657) (lf 1515657)) (node (lf 66524279136309) (lf 1144037461929738336) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007699) (lf 8781532959386884407304) (lf 1007699) (lf 1007699)) (lf 140204243140798))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 6641530507245635469328) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 109963242962996) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 828743701202665492) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 9150593984532266614870) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324271) (lf 7674674293757002055728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 963859941058854942) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 116558836432926) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 828759096714264624) (lf 51132995510293) (lf 51132995510293)) (lf 9150697582724241866934)) (node (node (lf 12684861581) (lf 1008906383028650038) (lf 12684861581) (lf 12684861581)) (node (lf 16711622839) (lf 100067101294636) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 6493920523659648335884) (lf 6510321693) (lf 6510321693)) (lf 3326211))) (node (node (node (lf 40133315338245) (lf 3547567) (lf 40133315338245) (lf 40133315338245)) (node (lf 128104447402121) (lf 94567664025616) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 6789194535126662774806) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 810737552788455440) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 7527136358968959959068) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 698140415009931276) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 936845485422542896) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 123156577935456) (lf 14295408787) (lf 14295408787)) (node (lf 6936804533563976614036) (lf 954857690277511212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 15570526312) (lf 52232775720983) (lf 52232775720983)) (lf 66528305946681)) (node (node (lf 1302673) (lf 12885450816) (lf 1302673) (lf 1302673)) (node (lf 417835) (lf 8265105209906579554348) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 882782498684698636) (lf 6510338079) (lf 6510338079)) (lf 3244303)))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 1008922877850550356) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 8560081961807954444302) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 112159850332176) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 117660629778496) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 96768029491236) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175837705) (lf 1144003925214478352) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842879504) (lf 139648446742556) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 1044920335231418382) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 127556503011396) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 1116987276527599660) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418967) (lf 918844286421270600) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769429) (lf 7231862342004387381256) (lf 66526963769429) (lf 66526963769429)) (lf 15906611389))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 9150548926545760272430) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 6493992585651732906004) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577771) (lf 918826693429919772) (lf 130304007577771) (lf 130304007577771)) (node (lf 114362699776136) (lf 9150539935839179931724) (lf 114362699776136) (lf 114362699776136)) (node (lf 59930162339885) (lf 9076590809066900946982) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14026940559) (lf 10469531676) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 11007123492) (lf 1728595) (lf 1728595)) (node (lf 136905775440055) (lf 130857453863016) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 221203) (lf 1008905283517022260) (lf 221203) (lf 221203)) (node (lf 11511308769138242404404) (lf 7822203208151649861676) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635)) (lf 8523817025))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 6420178585559972954128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 9076680871163843870740) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488437388) (lf 8264925057125391384604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59929625468997) (lf 139653010145376) (lf 59929625468997) (lf 59929625468997)) (node (lf 1648378493627318318) (lf 9002839867066505691184) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 9150548917749667250206) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 1044931880975925296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440393785)) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416622761) (lf 9371810775139363586092) (lf 12416622761) (lf 12416622761)) (node (lf 15101305045) (lf 90169349013516) (lf 15101305045) (lf 15101305045)) (lf 3514795))) (node (node (node (lf 1188989885118226438) (lf 3260741) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 128105521160357) (lf 7527055287578597376016) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 792716003695263766) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745239183) (lf 900799095143424016) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 9371810766343270563868) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 828747552983023628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 9003056039848619868208) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 136350717468792) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424645268) (lf 864786797241565230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 16510050422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66527500640313)) (node (node (lf 1286289) (lf 1144019866924638272) (lf 1286289) (lf 1286289)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1044912086343942156) (lf 15101321431) (lf 15101321431)) (lf 3358995))))))
set_option maxRecDepth 524288 in
private def p29420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab4157865104461b744124fe588ee084c02980289c67126c2a185ce8e572af41c0811f00ea044402c8057000e000410a872b04ca097431486330cda1a1433f8fe11c56386471c8e3104ce09b47068e230c9a1da434688c10f9a209c11182a5055e38cc7f1c4f10da53f8610a805704ca19fc341868504ba07b4087850d035606c4007801f035216142a18fe11e3a3c8c7718f1f1cb23c041338fdb1d513f8631b86291fb31274296849a8e572af408f805905c23f647158e1905f21cac71a4fdd80ea016402980511c1a3f6c702472b842a0e0403a805900ae06ac0d88e051c4638bc7ef82630c5218cc342867f1c7238c43b5872b1c6613c436982c91fb93f7e03a805904e2099c7188fdd9c1a3f6e1ad8fc89fb3047c17b8d59157a3b8c182830305fe07b41c080750222015c285850d020a3f540d4815f02c2103c2e781db0c3610941064fd782e63f4442f4fd59dda06c476a81ab1c9611dc7788d59042a015c2b981970052014c74f835b1f923bbc25a865d0cfe3f542e785490a86191424a84f10d753f5632e84b508ee13bc24a854f0efa21527e4c007000219bc3bf864d1f9113e633184f909393f4e00881a890ab001400088549fa3237440048cb91b6232a7e7cd210b9d3f36326835b1f931a341128fc39f8a23027e0c61b09de14f27d1c66b00a6126245dc80102dd1cae33a8009000e1924356868d117e1b763e488bb1196189c39586dc910322c44404abd957a0e04090805b1f463a2c08f812100ea017402b81ab03623bac7638f091e560854132825d0d0619fc1338f2f1f823cb27d1cabd0702047c03a805b00ba015c7d08e7b1cea0854132825d0d0a1a0c33f826704da3a547498e8f1cde3f0c7414fa1823e01d4088805d00ae06ac0d88fa11f4607b4087801f0042143c0d48573105e3b247608e450efa3e4e2a9800500023e4a417c057000a0004132825d0d0a19fc133882f1e663c347328f411d5e154c3b5835b10ab05cc42a85a4905f001c000864b105e3d147598f371cce3c3c3b4835b0aa6169411288a51f8b2374413482f9f8a3c2c7518f110ece20ba7e2cfc11e763ab47e1c769105d3f063bf8fc9105e154c7204fa380ea017402c80571c2238bc7028e23042a09942a986830cfe38d47e48e309f43017402c80571c323aec7258ed51dda143c10a82650aa63bc433f8fc91ddd3e2637887569cfb056c2074abd9cfa0e0402d805d00b23e8c4018fc4905f19bc325800700023e2434680b3118e088c3ecc7d9105d200e7d1812100ba06ac0d888031f823b1a401c1b103563e8c03a811100ba01644018fc11c2239147648ec10aa62af40f68fa0957b01d430882030efa3e7405880b315793e8600480050002083429e81c909a63e827e0c07500b2015c10a82f905ee38d47028e231c5e154c7e48e310cfe09c413140a7838e029a401c1ab1f4611f402e805900e6015c401810d1f861302401c53308fa01d4088805d00e6015c0048005000208340e484c11f823914764855302e2200c3e9887f090a122427086571d9a3eb474d82c906753f2e2a98fc885eb0bd4178840e9f47047c02d8e7b023e048477581b10356047c03a805d00b2015c00480050002386475d8ed51c963bb428782150aa63bc47e48eef0cfe098c1358e9f0cae0d6c7d184889f930024000864b0cde1dfc3468f8709113e4e2d28f93114a2374058880102e13f1e05880b315a93f1670482f71ce93f0e7e08e10914f233c4534fc184e23ef255ecabd06462b327dec2151f793eb613d8e9a9cfb047c73e8fac9f731784265852f09fd3eb6225805b1f723eb47dd4fbf845200a27dec2630cfe13027d6c1b11cf520667d688189f730c941948b7a9cfb047c0908075015e02cc7dc844b040239f455e83e51f7710942374e7d80b63ee473e82011f7539f60048005000239f40d58e4d1dee154c7d0c1711f4212127ddc52d160d3ee6194820115893ede13286830d0a1eea7dac68504c53ece10a82649f6310841968faf87ca11ba7d6c8e311653eae0bb817f005121f60868297061902ee0048003000202ec43e84849f5317942b54fa78c161bb43dc4fa590f6237442f487d90fa1fc646b87f09f1319bc7c44fa382e63e8643f8f8f919e200a464c8d7119121567c788008fc31f8442a4f9f8bc610ac3d34f9d801200042d38f9109093e6e46e887a9f3322cc44dc8e31135227e40788b4907f237c41f47db8fb6227a7cbc32908dd3e5644088b110593e4e0048001090a16947c8c87b1f1f23744524f8d90a623644084f8b87ce1a7c3c84f898012000432584870d1a3e1e43d88dd11813e16379854c9f070a5c18446ab8cfa1a82354c6a90c521aaa7c0c6810ea53dfe20483109efb085c10c840e9ef72a6c18d8be49ef310bc36887a89eef10d47b347dd8fba1ff40954f7590e2203e46f880e9ee7089c21382d490a3237c4284f7188f211ec2e74905920a24040144f6f8b2a15042af4f6d8a8215fa7b5c3451ed30a5c213840e9ecf0cfc1c94f658cce126a7b1c8251ec3236c418484b91a2212a423c8e3108d3d7e2a1856c9ebb21bc7adc8e31031208645c882091c3238c4704f59884e0b5a3efc7df10293d5e0dd80af03a22fc60958aa1901e237c3fd4a7995422fc40588a78954302bc05a8aa09eab06ec2eb8417039d3d4e0de85f70872079a7a8c4cd09f9) (ReplayFast.packedGroup 6 0x3eb217ac3b300ba0164708850d0a16352c0398ecb051a3f2c761866b10aa153c56b835f1da20b162b185650b9d002602e8237001202ee0d88ec08013017402c82371c22044403a86dd023e3aec00281050a1a142c0f680570356068c0ca8e451d920b1476580091d36084c13d865f1fca3b0c2a98ad706a208e4152832505923b3427080bb1f3a0724179c6110419002602e8d4b06b6002456b8ec30a9e155423b84b51da23f0478b42c580ea017402b8fcb1fb63b0c7f28e9a83b7008c007805d00120d6c3e48ec2800b017411b81b11d82076c002877d1d91076e02b805900ba044411b81b11c2207b46a5810f0a161434007801f004606ac7d081a91c8a13bc76140058dba2e3c11b805d00ae0164088811f1d7606ac7228e11020a143428583b305e60bec0f68d4b0dba01d4039800500020ca419188031d86076c7f28e9b051a0d6c25a83c117a2217c05787cd1175076e0af816103b508de08f805900ae085411b8e19058a38d417c8683161209941308e31072a0e947118e390ce21da439742c5823e016411b8e1906060e541d28e231c720b143ae87690ebe38c471b867f04e23d1a162c23700b20c0c1d28e390cea0e54711839b0742047c70c82150dba015c1628b090e5e38c413086290ecd0b1602c83951c460e6c1d08d19042a093416282f48607047c02c82371c321dac11b821500ae0c0c132825d0cda1cba181c11f00b208dc70c86dd060606c4711430380b238bc0d58e05042a015c1818e311fbe19fc13143038d0e0ecc02c8d19042a01d402b81ab1c0a38bc7ef83031fb6098c5c882f51c1a18d4342878f02be0db41a7476b842a016402b81ab036238147118e2f0ed63f7c7da8e388ecf016468c8075035638147178fcb06063f6c715840f1c1a3f7415d823a8e5f016402b811f1c322c2471886dd00ea0444003800104ce09b47068e230787193434688c111861f343e9882710c2088c1e182a508be0cda162c46b00b2346403a81110356381471783031c620cec7b582c51c1a00241ad8b851c550c0e03a80591f963f6c7158e0d1fba19ac78a423780ea044402b81ed1e9620bc11b82f7021e143c286800f003e071c0d581b103520e941d0839b16120c0c7a28f3f1e1e1da4397430380ae2c24207872f06061d9c799876b1e191d9e3b387691e152c2610a867f04e2098246ac855047a153c1a88ad68e5f1eec08880070002103c235872f066623547a28f3f1d66399c7898f0e91ab2c24181433384ce0b1419943039e223cec73483031e811cbe1388338860708547e58fdb1e4e3adc33582671e2908de417811f03623b5477682370eba1dfc3b587771dde3bd4779867f074a3e2211bc11f1dda06c476a81ab1c9635644178057022207b47a582150dba01d4287850b0a1a3bc418183a507420e6c77a87bb081e3a44087800f004608dc0ed872f04c22e94314867f085210b477782391fb63a7a397ced50e5e09ac74f800906b63b8c3e4cad7096a19742a7849a8e5f3b540398eef05223f2c771866b10aa153c2b18ad706be3bca11bc675042a001c000845f046e0f0c42e885f10c21eb43e487cd0fa6235441388c30e5e2ea43118eef04d63a7c1ad82249d23143c778824d10031eb45dd43038a1e3bc4286850b03623b540d58e4b1ab2015c08881ed1e9608540038005000206a400f815f02c2043c18181db08be0f0c42f88610f9a1f4c400882711862ea4777867f04c609ac74f835b1d212ea6337868e974b044411b820d0f5a2e94563853901622ea25c2c4b5170908de210841f046e1eb474f835b171520be08f8075105e3d2408f81b11daa1df47764f49823e01d47a4882f82220bdc2878573042a06ac0d881a3105e3f827a5c0a305fe043a7a4c573023e01d408881ab0346392c7768f931dc63f8418282ff0a1614340828fd49e8f196c3514f179f0a173a0edc5cf03b6103a78ac2c504753c4e3388fcc9d2305bc05782209c6738cc7898f150ece3c5a719ce331e8e1dac7a54e338efe1da47a44bad9f8a217a584c7910f5a338a56bc00500023f5c1e040098cae0024000855306b612247d283c0957b29e458480b315ad1cae46788608dbb0e0408f812100ea016c02e805900ae001c0008abd0dba3a2c7048e871cf639d417b821504ca097431486330cda1a1433f826704da3a547478e6f1d0619343b4868d11821f344138223054a0abc7f18e908dbb0e0408f812100ea017402c80570dba38b47758ec705ee0854132825d0d0619fc133826d03563cbc7968eab1e1239847ed8f2a8dbb2af41c0811100ba016402b872b1d86352c708847703da1b74087850b0a1a06ac0d8800f003e39140d484ef89de12d432e8fc11c6513be2b9805d1d923b0402c8e110a1a142c6a580731d961dfc27785cf0b06150c42a86670cd63b443c7828d0aaa2eb242ac4771fb113be02e8ec11d961dfc23b807309de215424e86670cd63b4414685551755215603a805d0a9e159442a835f1da11b7608f805d0e563aec02c8e1105e60bec0f68d4b0702044402b850b0a1a1b740d4815f02c2103c2e7846b03b7076c30d820c8dbb017402c872b1c222af4761811f1d760414286850b1d920bf476782e108ee352c03a811100ae00240038001035606c40cb8e451d823f9474d835b1f923b2c25a865d1f82173c2c185431da6125433a84f11d9a)) (q (ReplayFast.packedGroup 6 0x2a3eac7d500151f5e3eb800a844719441114e958c063a523b0c1c30ec113e623b84f883b711dc0ed40bb8cfe02ea0b1c1c502c50a8e10b82a284c30854130425f842a097a0efc1c103bd08fe109823e847b084c11e4239842608e211dc2130475125e23b8496893b11dc24e434f84320d3a2a6c47b0a9907ce0e181f2893311dc24c449588ee12527f0c60b1fc11cbe22a872e9f4711dc7d14f798bd63de27ffce9b1d521e3e339878e9ffb13cc24c4ffb8a8616120c9c19300513fe63f988788f1f129c3c742df89a2173a16cc2d907fe0b7a7d2c7c118d13c4e01e8f129f0f007c0684f6b8cc63e9245cc4511ed5205640a83f9117221aa281c4cb0a05230e10882e511851e3e01e878f1f0e3c4a7fbc60d1feb132c2894397842a0e5a7f9c8b5112b237c44a4f1388e2192c7894ff183c208327f7cf7508cd3fb610882e9048d12262388488849308441244fc9842219cc7e443a5822601ea132c06f042a0e94132402f805e01f27f5c10500513fa62ef861c9e5f08447974fe78ce620ea7f1c64b0cde1a2a1cbc685072d3f8637682369013018c404451b85061a9228bc5170b8a146a3b5c3870ed602023f9c8db0fe5233646b88cc86430844190486591c621941fc4fdf82aa3f762a9803d02e520ee108883a9fb7180430e4fd98de21d427ebc65900fd22a61af855902e5202e21583768ae31d041d6456f8ade16f42b845a582aa154c0c885a5101621b44544fd58cfa233a24dc47709353f362e485c50b09213e745845108120c1a190c247064220c642788309f970ffc183480591b620127e4c38504913f062e485849f4b11dc0268fa49f6b132c28c408184220202165c2cb067521ee43d855311ba22942d34fad86322e02361c6ad0d8507560ea80d28db71eb436d4fa78c6e18e40144fa589f612627d0c6050b9d3e760ea804901a53e4e41888db0fc600027c4c7310c893e1637a840e9ecb0e741d1840e84c708541314bd1803e0362040c67917a101fe35886d2800301fc0008080872f0e5c1314f4b84ea1a8a778c80f103522ee0ee818290770b8c12347eb8fd620ea346c673070a1dfc77888bb0d19231e3f6886d118e1a2a165c2cb057a103a7a4c5c509f93d1e31d86ee9e7f13ec06a468d8c921a32797c2e5048d163623886530aa212222c5c58b0b86163278bc5430b113c5637886670c893c4e2a984889e2311dc7b24f0f871a3bc23f5c86d118e1a221d7c8b10fd50eb61d68403075d1f2610787c89de3084477847f7906a235c3fb4ef18ce6018c12448cf8de21e0c3ab4809842205541c28249032220dc1bfc8cf10110df61bf83fd06f93b4e30285849da311647d34ecf896a19743504ecd8b763b1e22a87b69d831cec0044ebb8996145274ac3fb0f71210e46888429d270a541774e918d621bba745c451074d39d632180289cd318a4733c62b0ddd38f63bd8e3c8447083c01b82af0445398604e810e9c8b027406a4e379efa103c37c834e8eb31bc439147558eaa18d43ac4e35842a0996342826489d7112c275485b91b2216a711c7530ea20e942c34e19813a034a708c1c70382034a704c5450df9381610b829900512f461c38248977b006c32248d39056233c4694ba9868a103a5d2c401081a0b525c8c2150d0619125c2cf610fc52b5e300851491ab01ec413c82711ba1f92461c68b048e22ee7b088be912722c4449484f91b6213a44bc297060d218646c889690bb043c28a482f8cf61a8a243c471090d200e2e085cd09fd1f4e10782228f9b11c432584a3090d1f2e37985ce8f930d6c326803b04491e3e32584a70d191dae1e0883111b62172051c2970146043a3b3c7210f491d860ce860903e5036e307845b0f71035e06b800f01b51d7e292812a8e5f181c3a687b68dbb1cc43db46718e3a1c343224565889e180c3db8681084a178c3d386b105e9143630183c289d70a5c192830c89cf139c2d584ea89df179c38987a88787113c3dc43a18afe0e6e3ed881c866717ac3d34303899e182c37087b9080a1aea17ac7a50f4e1bc4330864484db002c3e687ca84bb1cc43db85c30df908de22c87ba83b7197424a40bb8cbe09ac35240078c9a088a002c12100b601640028e8b1c12001c2878e92800f001402d805700ba39d408f8e7b00b2382417b8b091d1e001c05d826d0ef63a0a05dcb091d1e085413086850ec23a52003c00500b6015c02e8e75023e39ec02c8e0905ee2c24747866f0daa0854003826104ba1a1474a87ad00122ef403ac3d70f21002622a87b4800f001402d805700ba39d408f8e7b00b2382417b8b091d1e1b7403a8111000e0004133826d1cde0f0c7414005823e048403a811100ba016402b8007000200147168eeb1d8e07b417b82151e96043c584801f09a23cb40048f2f0d0609941308395074a099c7848f311d5619c43b4864d0d1a23043e68827044a0d6c0d58e608013015c5848f2d1ae61b542898605035206ac0d883a1073639847848f2b081e3f6c23583331d55001602e8059046e3844002850f1d9d001602e8237000a0024764877d1d820e643b18ed28013001402e8237023e3aec36e80750222002405d805d00b238440f68057021e028c010800f1a9606ac7228ec905ea0c0c76581db06723a6c224846b0cbe103c1a2823c860701747ed8fcb1d363b0c33588d485eb003c02e82f503b6) (ReplayFast.packedGroup 6 0x236c1ae88349eef1a4441380009eaf0fac3504f2f80da0752788c031023e23547204005800a01f275ac84905dd3ace30187b6831f01b40c74eb186b60882753c26b04793a8e37a834e9d37182c3db48bb809222ea738c06f072a098a737c89d0af5390632686ae9c4719ac029849c9c1b0ebc46284dc918f19344634ddf8c163b1a2bbc64d0cde15dc35743a5805a01641d24005800a0002463c8c700f51fd63fa82249a8323141d7800090d7197425a886a91570144788486b809a22aa3f3c6771e5d14a603d852910d61f9a46dc35d11b534f632b848691b7195411248d98cae3dda451c18106f5133626686ba90f30d141d54835975a0f023fac24902e514062a985008d17018434546af806e0ab43e94691807a0d6c112468b8132045435346138cd208f22d2c1811ebd16360cb81628aef3f14460868a8aeb150c7d04507807e195c283835b11061f6411245078aa612221e2c35b0f922eb41e245018cae1f4c7ca84888993098c130823d117208ea180c66b04790bc6335823a84933e3c41541d78a0216fc28341d5860a1a0c7d9418f860a236204dc155031d000e0018e0c806b1c1c32240038492075401a8eab011e06cc0db81af0006045c08e827700d219fc131838104c212e424f8ead1d5239047518e6f1d3e11c401e85530efa017c46d82f10b4a3acc2bb81d70d5e026c26a84c910f1000e0d781b7036600d4045808f0492075413b806909723ab40018ea283af377c0aa8d411a7a34fc1c085a50d2215d47b2841103ae0c0426984d901ae0b4c7584301807a154c24288a310fe184c7c785b902e2205c0e840039cde3904754867f04c2098c170849f1d56145c180877d0aa600f402f88351bbe34fc1c085a50d223d9400187f51f3612142c684d91d6a1e74758400383ae03b4001809703c2034c06884d308420bcc4514a8d8586234635a88d0906b026426d88348fff210c3ff48a5868a0dda295c68504c107560db8a8d006a127c7558eaf1d5a3a7c452852a81e30a7c32240ef899613440ea400381e2000c0774a8d849201a413788db0a2d29f62e385cd0a29238e2b3849c91af18340f948d1813e0a8a457c67b0cb21a8a124c2491d5a1df40db8ea2914b1de43be8ea68493092470648a38b4e3e44242424984923a6a125c65b0cfa1e043514249806a092425c8ea91d5a127c1258eaa900b178430e44fd899613f2125c1af1cde06dc0d98ea31c820e1412547f788aa103a124ce0d1d3606dc124468f8bc61e82124ceaf006a06bc3fb8ea3093e201445f868f070a0922402c0611ec23f24737461f80c63f22125c155007a154c801847100c2084445288a31f3609b44028f610912063c30f80e9049521ee43d886c90f321e424248938bbe15aa295c11d0a551a3e24f8f571ce1092603082491ec21a3a295c6150a56224c26e483581da3fe424246df8072388a310c8af106a188436f488d8c1a114c0f9484f8cba12623fbc6731d5d1a9e17187f68d1b19f43c286a6806b383434688d1006a01040d781b3028206dc8038eab109e235c446851691af3a8c7208ead0cba196c754856f06fa238c75a484f9d4639bc74d83851d3e04741718a8d109e29f2346ce0d0d1a01a446880350082050404a826f11ad3d5e3bf84dc91af3aac74f811d15351a360db88d1006a06bc0d98ea31cde3a6c7578ead1c821dfc3468f571ffd028605080d291a33aac46888d6a00f09dc0348094995b19f43c08fd892072a440c68aa6806b06cc755803511ae230c46e856b11fe3ab40d98ea91bbe390426d8553195923fe26584fe8f9f154c54b46918af23ada01ac0351c191a3e45f84dd8d22187c347403591a2011c0d78eab036639bc6ef8e4100be045c04c84dd02aa00d43e7808d17451f3e47f89030f9e21ac29450058cc6140a788c5671e21400e30a85a69fcf19ec35248d191a2011c32e8499093606cc7f350018c1e07ca7fec6030c393f9e2f2851711ba19ec2b687130d413ede69f85ce91a323447554f7789b6121a7abcf6b1d613c560308fe69e2719cc123489391262312190c4650641388e26d87cc98ab1e4c378879091c7154c1af8c5489bb134c26d84dd1d523ac446fc663093123762e185c90a291fde07687f7048d23464688eac91b70be446cc68304c1235e75684a11d51230e2dd88c2919b180475d46df919a1b7a468c4ad1d5d230e2df8514917b1a1471148b1883a3d5a457c67311851dae02e876a915b08547db48ab88ee3ff2448c0591fcd223633d851a9077017441d456588ee3c52003c20f000d14362b2850c839f06ec0e741e3837a078a0f4c1bd03d108861078220844b083c11241d1837607420e9c1bb03a5072e0dd81ca839b06ec0e6448588e21212245c471091521de1da8f7683d706f40f541e7837a079a0f2c1bd03c9092e108824a848b084412242478422091a3d7c7950f5d21b62538f12904721dc411481790ee205a3ebc86d0fad1fb643687ec8fab22c43ea488991a222323fec8d10ff9214e46c885290cf237c43347d191be1f42442c8df111121a6471886882b3238c0ac485791c6215a435c8d711211fbe46e87ee8993236c26447c791b61f1a313c8bd0c4d16e645785b890d322ac2dc4867915a16e2264c88509910fe643583f88fff21a41fc47d190ce0fe20acc7ff02b1002e3e8800a8f9f1f3c00547c78f8e))) (q (q (ReplayFast.packedGroup 6 0xc2433c813f08de42aa33cc7871e9515de0e381c30a6a043a1ccc40d006e101c18690990cb21b4c3198d59073209846888b8087330c8401b84070b8e42643dc81c7038a1964369863d0c7e00a4319863b0fda17042e5869f0aee1d4c65688bd0b0e0e64143804f045a42043914577881a00dc203830d2132071c0e286590da618f431f80290c661fb42e3840b0b96070c2c2857704fe06d402a45778aee0ea414381a9009e06e22bbc407081615dc7d986a700a90c8684c81c7038a1964369863d0c7e00a401586330fda33b401b8d59081a1004203840b0d421e043c3846f064215dc02a8679061a3ecc353c1ab075519e6343813f1ef63222190d0990fda33b401b8d59081a101c0e381c30612424485b8d11064236146a98d210cf21a9a190d0b7118219dc353805d06423452353c05910761a9c41c8099075e341c68084a900f523066a78d490952308a353c0590d4d1fb632c85c10b9613c425a9007092a1b4c3198b751d9d15de200840b0cfe09ac3518fff2116098c38a804f079a0dea11cc7870f4900de6ac90990d621fb42bb88c10cb201fc26988e9047229c46728ce919d60ab43578037214129c684c85770d0e29c26b6c031005a33e2538d0990cb201fc29690990d62196403f88e9042a19ec20085c10d421e943838a0d0c8908e633d826b047123a633d84010b8e101c2e087ef0a5a1a843d287810f6d23060028d769123013c83f4239842610042e0908b0472005483e87a48fdb00146bb867b21321ac4200840d05aa199410985c7080e17043f688910f6e1fbc3d287070e2a191400a8ea69123171c33d86650d62101c351826b0f6e1fbe20684070dde143c18347ed8cf633b46ac90990802103416a8665038e071410987ed0d461a8411480290a1e14d485b891a8fdb10042e087810f491a1e6b484a91ae900160028ced072b12cc6ba41d5816a29c205bc4ab1f9d01e63f28078800b02dc85988c103aa340c0e381c51fca00141d788c51b023f8c6b640b7a16635641ca81d51a06047c01681c7038a3f9484c8665042607043588d6908e2192c2878d19013201641d287e50fc63e6c3f78f610fe61224243889101da153c2698d4b05c21b4c3418261054a08a411380b70052060c698816902da23a413645778cc642d20eacd592166075468143959182341c85987ed1ab242cc84e88c11a85075634385cd0b8e17042e58fb71e2215dc02e805900b635ec6a58d191a6e063c0ea839505211fb60e281c71fca35a46b9802d0fda1b7a84ec02d213942e6092811f1a0942de08c811f19e542ce4608cf09c1b17342e38512918335640e281c7216638346728ceb1fca33a47208fc511821de426e4e0d8ef2340c7068004a16b13c403f4005805a0012859c77909ba23141d78ced006600146814a078d622e42502c1c5038e28145038028a163198c85650af8d621ee273ac1c5038e190473a50ad89e21262855c533041942a638987a49f4f07140e38fa69f7b3ef410690a787ae11ba852c67b0a252dd6389856c8fdb220c3f68004959f10040e0840b159e2fa45ba816d17920f7c1bb50a3836e0dda850c8290fe2428405cc099022a02e2850c50f19cd427e2588d76a13b390441683af0009426e6b984af1ae9426620085c10f4d425e84b8053008e33a284bcceb008a34ea84ac11f1a05424e2e685c70b82172c7db46c1905223243605091827e043a09dc1c7038604ea18fc2e7022a0c7a7e7c4b31ad9344668882e705c6354a688c5cd0b8e17042e58d1105ca3f3a847c1c7038614c4087508b838a071c845508d933200a2845c23b042618bc0144993838a071c4c88993005104ee09d810e930b07140e38985130600a23b3c5e708561d9a844c0b503a1421e12683d3051d2a762ce859f1539421633186610ad11ade35b85cea107085c10a8306a103150c2b5507f86ea41ba83ec70f0e3e191283dc6350c521c8a83cc5d720ed0ae62e485c50b110ad615c83ef056941de20e80af03a12d362fa85f7169941d62f4871320e710c43d250498bde4122838c17906f9419e20a831520cd41be334823ea0db093c143506b8b6a13542ae430f8e72181c3db430b861e101418550698e723f82833c295056d419612683aca0b71d3482d506382f615aa7b2cf6505194186301905f88b21ee20b1c54b02c5417621287a6a0b7068c1d550598c0e0f0a82bc4d1014d4156332823a9e8f18d47a35053854e0d8a828c60b0785413e410884ca09b0934184504b8cd219943d4504988621e9a823c24f005141162a085950afd410e38a87a4a083198403f503f89a203d4053503d84821c941d6503b84ae3a2a812c5e3085e180c22a87a70f6e1ee43639024a067030c8195039852e0c9c07f86ed08b20c3281bc22706ed40d633f86a0a06702f40145031865e089c14347e18fc22262817c42f205b178c3d2502b84820e420f5c43f0bf6063439481eb072640a642d881ca04f199c24c50258d020bd22a3c54702c5408e40b8898a04305e41bd501f844e0de280ec5430b0d406e201837aa03301b401450178f961c8a80ac40905ad404e2d884e8a0230cfc432500da01a1392807c4190bb202d40b681d2a01b2224409500b8a8640262b68569200f014446f5003849a0c1a7ffc65f04711d7e05980e7062e07a43af8ff98ffa207a357c6570d5d3f26022823a9f43) (ReplayFast.packedGroup 6 0x13dc70848d58cb21b4a460c1c5038e18f431f80288feb0b2482a46558caa0d843fa488194e602d4543482d807e34f444187d90fa51fc602684f31c211f3e20684010382071c06980d700960b5a3c2c14500820252364c657007e23543e9468b82663842156c5fd03d108e65cc8bb70f7e2ed209dc84310e504e653c8a5c817302e409c8113022e33ba09ccce50236341205ccce719e6048468d40ad8382010e0e1820c80731ce42c240379a06356408f8ced1ab200140328d03022a3462002c0ad000a00dc84c86df012608e201bd099000a02b436f82390802103401c82d504523e9c11582131cea00dc364864504fa0a0413482270382171c203840b0b96070c0d781b31f520c7c1d38587140624cc4a989bd139e28140b6818d1a4500e684c8005015a1b7c11c81c5038e00e4109804504d20a0413e8029008607042e384070816172c0e181af063e0e9c2c3898f1266254c4e78a05015e063467b40438dbe07140e3814f063e241201cd099000a02b436f82391ab207140e3813b007204e40a788f111e6230201cc68b0072356400280ad21321b7c09d80370086424c26986af055a20a43f880b90f09010e0e285cb038e053c4828a75008604e41568fa91a4a1f3c6a1413b8d16426400280ad0dbe08e46ac81c5038e0454416813b055a26344c788c0827710340e28407038e343c09d850f061208540448a0d005120b63458d59022a1e1600280ad21321b7c11c882d1a3a345c0db81af03661e12416c40d080e04ec287830904ee0c7a3c2d099000a02b436f85cb006e3ea46988553063e426400280ad0dbe08e46ac8407081609dc1d38d370c4a358c6a5838517a51a2e01b9099000a02b436f82390802070420381c31a0233e40a78d070d16129c68482850a5e1e12345cd071a0206dc0d98cff0a0e33d201bc0ad2132001401b86df011208e218fcd691aee129c6ba4037838a071c01b862f0c6200a201bd099000a02b436f8239081a071420081c7105a00a431e831f050200da18fcd03038e071441680292132001405686df0472356418f807f0d1609a431281c1124e264c058814f11e51a2e20681c1080e0c2409d8d111256261405a89aa863f340c84c8005015a1b7c11c8d59081a100415282d504d235dc20684070d160c2409d8d4b1a3235ec78a8831063d1a2e2878d4b1a3219cc345482da132103420082130c7e00da36fc663008e12dc8564239815a00146ac840d0802101c11c8213042a0b544b386df055a20b409d850f061120b610a8cfb080e420c67982e312d11b7e0e08923042633e405a80af12e614c447742398802103400286df008a0b5411c80ad1ab22364021802b0382053c4748cf51a5e34cc1568e41094e299455c882d0162220469e48e98b961704021856b008a23a409c82ad1a0e129c2a9808b174123a620081c108162ddc55c816d21462dc246cc043008a01cc0e085c10b96425c67c8d25029e350c2b5855316ee2b040578a6c8dbf07140e3897d005108e66bb80ad000a42642e6840d0b8e101c32c84bb0d4a19ec33f830902761472056c0ad1ae5088631786d2815b0014056821504723564681822104ee09a436f48c1811200a236fcd770b9a171c2e085cb1ad21b7c44187d91c823eda110c0ad1c1a063c53e413984423402056c401081a04e416a8d731ab202b46818625024629da312c5cd0b8e17042e58d03055a3eda294cd1f05c6354211cc1c5038e11dc023802884430ab469d41399ae6071c0e28fe50b9a170427f8213000a011401480051ab2340c6b4812309b6242409c8d4b081a101c1838d1905c626aa056c0050b9a171c09c8514806f0b543694005806e35cc84c8005006e35dc2e6840d038a10042e381c7015a134c2898fd705aa3f9468184db1ad102b60568cec82d30f7c14340bb8802170435086a504720a1a056c0372136340c6ac802d02d202ec6b480ad02d21004206821b05aa08844c98be100a212445678d30844311dc200840d04360b540e281c7211a1004206821b05aa3564016803721720704028848f09262b345f18d3102da0004413822082d317342e385c10b963edc0168d59006e42e40028d770b9a07142e081c71fca13fc0b4826b1a9601742944169838e07147f288d8815b23043f18f610fca3564156802d006e42640028d7711d23e6c15682a50b9a07140e085c1038e34fc7f284ff1ad23f5c23884871af6189432987e71afa352c448826b1a622afc056816891d300dc0028d770b9a07142e081c700ba352c69f8fe504d613fc46cc4bf173d23066ac8037217200020b4cf9b04da05a424240bb894a02ea45ec7070df91a9e10a82750d4d20ee30e878588de0832353c6590816172c35888af0c8a1e1c3c286fc8cf301ec5c287e686431c1c3d240bb8d5e3e5446c4037800a35dc05d80370fd904fe01680331a0102ee0e381c50802103419082d51fca426432c80370382101c0e1813f021e0c2433f80bb04d614cc7de86a2864335646769095006e0c842968d59081a101c33c8309061a04fc05d8d031a7e0ab453b4679806e0c846ac8401080e423c33c86a7107634447d78a6690771004203867f04c209d423747ed8b9a171c28e46a78a620c8233cc3211ab214c42bbca83152a0e6618a8a76864310042e087a5213219643698633006e103420081c1080e070c19083990aee)) (q (ReplayFast.packedGroup 6 0xc7c02c8d451ade02ee32b882c810335e403d802d1c22071c0e080d10d9e1a9414284010382171c20385c1038620ea03dc00d0082001202ec1c1038e0b4406840598382071c06984d301a20a94849864d105a35a202bc9051ab500ce23289f8805b051446c402b8b9a171c032851c800f07140e3896912d600a2000cd790002001c0158687016e426a015cd790002001c016813f016e35646b4802b000a00dc02b807b0fc63d84019806d1a961f9c2878d7a8067171c2e085cd0b9635e40008007005a02dc6b4802b1a06356409f8037000a015c03d87e51f8a1abc7db87e90e561f8c7b0865901da35ec1238d4b0cfe09ac753825f0d460d441c083cd0eba0f046b1402b9af207040e384f711b204dc06c81111a320b4402c802b1a7d00b62e685c70a2635e4000802d00660e5469f867f042a356400386590d6201746b4847704ea191202ecd73024a19bc01540339ab235cc092802d000e35e400086590802070420381c71a96017405d82130436050416882e504fe03640198d6309a601ec3f287e31f363d8424387e70102194c6bd8d7f1afa1ac433d86f108ca191423789f88177352c02e8d591ae6049401680071af234fc0158d6909f61a2c53e402b806201ec3f28f9b0382071c364802b1a7900b66ac8005006e015c00d801d1af20004681802d00f61f8c7b08a7d00da352c3f38d7b0d6219ec13080ba81db001407680c2827f00c401981c1038e02dc09f8d3b09ee0b821cac26b02810c1600e8bbc84eb19ec35886410c8639d413080c3017614d446c42618d6224ca076c0050cf61ac4206840701da0c1c4a986ee81db001400d86590cf6007435886450816172c07688af117a006c33d801d0d6210042e082f481db17342e3826b174a23cc7eb40c38036007432c840d080e1ac433d86450d4a1a8406186ef0176143c12783068187171c20386dc817717342e386ef0216145205bc4b5216100ae26984dc800f35640068005009601240268001081a101c05d867f000e02dc015830d04c209d46b48d311a7e34646b1865702323dda015cd79000e02dc006800500960124026802b0b9a07042e381330a2613dc06b82a51ad234c469f85011ae902de0068005009a1a1a003c00d000a01343438d79000202ec33f85c70b9a003400280b7060a005432c851509ee01fc0618621054a1a9c0258049009a00ac31287e51f8a001c6978d3b1d623582003cd79000202ec33f85c70b9a003400280b7060a196428a84f700fe030c31082a5009601240158395023203b400343958d9234fa05dcd4b001a001402680011af2090402e868701760e541d28625805601f21d7c5c7080e1ee21cac6b10cf61fbc37680b681770034002804d0d0e09040258d79000219640398395097e19ec05d4395848200ac00683951a32017408c807b074b1f8c7b087e71af50e562068407061200140e381c31c1a04dc08740b78026005420085c10d6224ac377406b8cae1a42000cd7900d6000424f8f6b016e35da000c0011aed03b668785011a39001e69481191a1900060358d7901da35641ca8d790382071c0008625000e044406988d901a20ebc15282d111060e9475540078c4a000400343af89a6249c1d740079af207040e38d7309ee236409b80d91a320a9416880591a7e01ec41380068c4b000409286250fca01ec337c05700b218840998d188c4b35e42e681c10b8e17042e581c71f363f143128d690f9a134c06c82a505a219ba312c51f00e635e42618f6a800335e4358800d009a19e400084d3018a18947cd89271ad119e6025800d0b9a171c2e085cb054a030c3128fc50cdf001c7db46258c421f9403d8119024a34642878d728c43071c0e1805d00b2352c68c8305021d00060258049009a070406b81110c421f9400046219af23f143108d2f1a76193411286d306c219846b846219f3634c44368d74874b1f6400340ed80d603b46ac8111024a35e40e08d7b1ae613dc46c87f101ae00ac0258d69054a34fc7f18fc3000d03b603580ed042a0e946bd866f0c4235047f146219af207140e38d6908ee013401482e500ae231a26ec2a501b10ebe27b84fb1ad50e966bc8395805600cc01882e58b9a07042e385c10b96071c7db82e51ad103b60768d5885cb13ec170c2d101b103b66a58d7b0ce6017417286210fcd01ae00280ed00da352c00280ed00da01ac1ca82e1074a00b468143a5800a015c01b807b0fc63d847898d7b05ca3562170c00500ae00dc6af8d091aa2360c016867880d703b42878d77074a00dc7c980ed074a35e4358800500d601b402b801b003a00dc2e685c70b82172c6ac8d031a9634dc7888f0f1f6e35fc332868105c219121d2d09f1ae50b866bb8d031a9634dc6b9802d096201ec3f183af1ec2231478784dd1afe1db43788d7c81db001402b801d006e35e431286651aee356468c8d03013224241d287e31ec21fcc78a8d4b01da0b841738d7b0d621a0c5c88f4712a71ac400d801d126710042e0892b85ea171c20387b6921312c46b9849f095624246b449278c96121a312c00500ae00dc6b6839500f61f947e28d771ab218940038d3e872b0e546bb42478cee1f9c12382e91a2524262788fa2920b35341718d1a91e714b428a425f881a101c036830d04bd0506025814091d30b3c27b80d682831994168823a81070504041800491b3) (ReplayFast.packedGroup 6 0xdc4017809d159a1b14151816e806338540188e61159a01b403282130282337c520860b09961b1427b828f214a41f21b5c0430d161c7c387904902f207d421485ef03be07040e486c7059e0b0c1688ceb188605be538892b06a204445b180e700620f7c0d881b706d600bc2078e61060a1174073860b0dce1ecc3a48b2110de119c1f68c7f03d63352018ce151cc201b40328287176500be0738e1d1b26381c7018e0b0ec61de4018815500b6388470f816f0d1a3f4424f87e5005d0bfe59b8b2b0277173409d906682070e2c2d981e88087010c0818cdf07960d14215811105fd1ae60888bb485ff083422881c303360e0c20782ff01d9040e021899319be04441a2842b041a11540e1819b01b6103c07686b90205264e0218cdf08560d140888455132624ec49b80ad081e0a6c10683cb068a066c1c180db072a03b4342818f20fa06fa4c9ca710222083420b845508560f2c1a281c303360e0c06d83950c1e3df420780ed04821a1436a86b90526063c4998227037e17441bb907d02ca26c40e7843715820bb2499cf7105e91fbe7f089330d0a0c22021cc75198a31d4021876710f63b446418b1b17fe333c21a841708ce3dd4294466f845a0df2021cc7502221fbc5d986cf19be290433786c70d9a116402189928fdf31d466287ef162d33167688c83077233823f7c42718ea091c08880431da2105c66287ef19d133de20b8c7f198633be21a8ce99fde056a63acce914e224ac58b841718ea203c4388ceb08cd31d63b38a6d97f614a466648ad8bd6179c63a486d915a29b44364ce999d22c5a5f8c0b117e133a6213824719d233ae63f83b919b933a620b8a711256119c438880f19cf056c6614ce59da2320a65dc4670b9a105c5694c75882e23cc0ad852917d92f8e20b815a97c306c41b74bd3835206e25e8c69f0f252f0e291847f09cd0b96201840905c914162de85c90a092ef60ce836e976b02b445c4baf81ba235a484c29b081d0e2e0de8f5b108e0e2c43241998bfa24220c9c19903252e96032809497431cec74d4a87950e310a53ac60b0f711f763ee881e8213042453a4b219eb62c825cfc22705112c865908b77175d2e16088820c9703110c0f4410b82163faa083c1c5068e3da2080c10702012de6118817d06f92dde07384430fe92dd68338b719086204a5a1c0dd01d92c36578815b18e92b3e56f815b18512b36730800d1c89040e08182a29583211c4064abf83360dba55cc43708722cda543c0e716c529e6054906694eb040c01448ad84ca22b403680ec94e7310c5b18c7f19aa039c4824a718632310a536cf2f115a01bc0f94a6b88120ffc20680f0940b10241ff8378820304040144a0386921bf24e7c37906f6013c11d49bd947a290432249ab8c1e263a4c9c4271ed23df41a48644931f06ac0f9438b85d60e2c0f1498d9eb607a2416c74b1059261618d8b7892670c24499830c81e33df4078840e92d710e421a8b4292a70c6418d8bc2925710dc495439780da0e5a499c06d04c524ae21a8c10924f0d24207490981ce07a2482c18d03c523ce586815b197523a631686290ead238e2078f7d0536191246ccf5d08cd231e026849c918b1bdc322488d8c161eca43dc31b17f51b3e213831306322ecc62182270d9d21b6307845b0f7520ee3748644905b1d1432248279da20cda3fac5fb03d117b621c81e8819f17b406747f38dc61332067c42d019e06d40ef47f18daa036a3f7c437086a311c45c8c828fdb06343f4c5fb03cd1f9e0c0856e8fc70d140df47d988120b723e6c7350e7e19123afc51f00e604ba36ec22705211b3e14b82d68d93110c3af45ab8b5641aa357c4a710f5137626584dc881717cc205439986320e62353c45520b51a462a190628cf310a481041bf884e407a077c04901dd05660df81588cdf0c8c33c4501883a19ba12fc60104bd0c7e215831e84ff182c13f414b829623a21b7c60d0a010206332808080bb0dbc02e40598cce0162178c05305e11a2e2f790728cf3116437482511f0519be2ee90888caf17747f790888ca73e8c7b582d48c9b10ac0c0872106f518961268e8a8c43180c76345cd882a0c6c23345298bb641da0adc5dd02b5140622b810d03e5137680284fe85cb0d1c17244b5834e22321d0c3a103cd04b60f48ff90259121e06e81e8881716447b643a588a2400a1cac60f08b61eda1c1c19b08a60e9a18fc7150f450b96184830d013a4062170c427202a0de213fc6e70e6e1eca13ac7390f1909860368e3484bf1784297861c848f1b4419941dd8dc219120adc0b103a104fe39b8f88826f308c6448319153503b622d9000818710d418a829508ce0fe41c182ea817701a413780948107011413c87f48103012c168823e80f701240ee8bd1117501760ad8ea280b3014447140578d0a098a016c5e5099615d2001c52d1d750006000800319d900ae1f282868007020c03d81c7038200ac00280d1054a35e470884fb09a60174001849f0102424a015c087000735640018005006e101c034840d00ca0c1c016802b1af214a402b808514d5015e18f86df00ae12b46ba402d810a299a015c003000a35e4061802a800701ec6bc802d00ba3dac02c8fa700ca000c05d831f0cf61fb205dc1c7038203441528e1109a6020605d8d6880b335e403d8f6b010238446bc81c70382034415284d300ba)))) (q (q (q (ReplayFast.packedGroup 6 0xfe2037c29300dd08860b282209b131d040d1858a85b3197c16c4d37888634da384c7170e1220ea6c2c7170f25360e20d85db02da073a3f6c43f0fd9360633e875a9afb057c1a7430180a60c026bdc81110a60d8a6bcc18d0bf60e4c81481e69ae73e341b24d7185b60b5c02586129adf02540dc47058042004c0694703809601241bb46238e0a188c3814d6d882a0aca41dc6e310751a36359851c805f1a341ed802e9ad737bc3bc8df09ad3378c1c28dda9abf3df4086860d1ee2357c07849cf939e1e8a017c02f089610ac7cb8bb29abf1b946a24d5b8bfa111c0f34d59808202ea156c4470559354e06e851c9aa310d423344298c0a10a243dc87b194526164c28b989a9f18ec31987569a9b0a7482b4d4b899e15d26a4c10b060e415c8234d4584a20c2a6a1c72d0f5d1b9637286eb0c8901be086836f1a8201bc1834bb7883e2eda6a0c30d060e1a0c1314bfd8856410a09dcca5188a04ec5fe49b19efa34fa090c51f0a25046e4d881210226046c6f44d3f8bde07048248c470d62036a69ec5eb06661b146234d3b8a96173a69bcf5b108e078c175818504820e9a698c66506f116ce22985b292770ddc334837a84430614110402f927600bc49d8ca29833221444a84e50b6a156a586cd310331254e4a98b0d183124ee100893a9a671cbc6084d3190420fe24e7c3790cca273a690c289052201a47d9493b92762c5a586c319062e2f6a49dcb0d188610ac49d87670f461e9435e85eb17f610740578317052a34845b8cb71056d34be12083a88cdf05f43374d29852a0ac2692cd03194524ee49d868c89ef0d1427b4d1b851a1a7c65a495b8c12069c0f9493b83f2346c6218d25127625644ad8d1e9277113c14a83170e42107c073886d1a5224dc49d8d1e9a5320f4406841d015e348415b86bd066521b62218f5b108e07a417785f110d934966218721161a2d9c5b18b1719be066440d880f14d9348620e852911e5347e59090509a372c345fd4d19862e2fea689cb71056134460d583769a13113c2374b67888611145b34d078b7615aa682c0af1b9d340e1518cde9a031ca467bc541074317ec1d04ceb852e0c8c16b4b218dc22c82674caa1025d3386730800d1c3133167ae819898eb067c81d4c47872a036c307868112652c36346842717660cb41ec8b0d176f112c2374b0d884e2ecc19683d9022211bc11383d9065a109c201840508920ddc7b98247161a06cc1434bb5893a388c02682d4966f112c192846e85d33ae41748edc9657182c3dc87b70dc220b2590c6e720f92c6e213871f0d9a1e8a0e6c0b10399015e2c5806900ad2c367ce80171f6606cc33f8290959b1524399870b14052b060d983769573181c82f4a478dda0c42522c5cb0b8e161a346c68d194504866c98dcf0242386a4d8cd931b12045c6d349ab89961472289c6050a25264e20482d4931f182c13f81dd0f7123461a48378915b1a6c3c9486d8daa1ee2420c69f05191f663408f470ea51eee11982e08a5701a429546cf861a0c1c341806904c51ae6148828900d238d2346c45f005d19e639d83948b671d0427bc1a7075510a646e85868717183c22d886c8473036c4d586d501ba0bba036c74d0f7500be03685ef085200ba036c23910f601b41f1838a80db08e4172842b005e044427b85b301ae0a8c2148767063e2fec51e8a41162e1c542df86bd015e29b44098843056e0ad4149821b06fa0de40ba817d0806042c053802900da2eca2d9c02f0bd610a227bc4290bce0a8c18f8bfb162e310c35e80af16ea29b2214c42b20860a8a172c417082a2b4a11cc02f0f560b941f183df04710b9627b8313005e04445388bb30d9e28f452082970d9a1b1c3688f7305461c545bc81bf1c32100c1a4842905c913de215802f08760e2c1f187151ef21e9458b8cc30b76105c0ad880d101e3d6c470887108ce13dc5b185fd03320ab40f38c4301ba0a5c35c8c7f07122ecc3d781bf06461b54201830c89ef290451e83e316f22ecc11381bf06fa100c1a38109131d10a65c8830687170a8c01743718bb6073a1b5caf1082e2c3217fccf7162d0a8e3df8cdc83031c6c0c0837c8477109c3ec8376844301cc0dc416f8d7a1e8a036c24f010a0c447eb828c805f00bc7688cde80cb3f5c3c940318e763b343d2402f805e00c4021c7150d1500c60178715085600c458d8c4700862ffc057831f0f4a1af45ba88ac8087291c522871507c62edc18f81bf0d9a1b1c1a486450d2a1e4a018c42b005e1c541f18111063e1e942dd85c10bd600c4021817502fa083406d845b13561ac47be82210211010e1be837b0cca100c85786d2806300bc18f81110d9a1b1c10680db072a1a0439889bc805f010c0e0842902f200bc1a283cb0cf20ddc33482130062114445c840f053a17bc32681df03ea012c11d824d0c4a0ea40c2819f0346065439280291486287c7b8895b145e16542a085f108720e82018c02f068a010c1e586790dfe05e42148377038217bc32681df03ea02a455c90490d7a0b444a988d1081e11546708c4716ce333c5ff906701ce0a5441e8841107e3d6c423886110e207a40f18b7705de0bac2e685a90b5e19dc404877d0abd00be66f8ed119ba310c675892b008605e40fa84290bde077c05490490d7a0dac17f8111066e1a2c38f870f14e207040e4835101ce00c41ef81b1036e) (ReplayFast.packedGroup 6 0x3e0a135c06f085e09aa086c457021a420a135c26b15ce3492135c06f04d62b9c58b8abf08ae070c1918795052e00bc0dd88e5048e103c7be8b0905aa08a46308c7f083617e4220838f10192c2612388e503762afc0178c61083617e4584880c871f0cf422b836f071e057c1da89f11a912c2663f81c308ae0a5c207824706460444584834f1633007c00880d29613110419e84570f2a1c1c37c838f07661e32573c26b00de256e210816691e71bd4753426b99be2c5c621826b00de23cc5b381991036203c01788d71986056c20d8c6091e709ac5b145f98836360c47942ff8bf2350a135cbb303f23494621895b04d601bc2178247005e318418c82fe94db203c6c142ff85fe31fa4adc1f9194509ae1358cde91af10bc12345b39eea360a135c06f085e23941238ae703f2114c0e18f7d130a328c0cd83d508a6235c520895b0b6615c45368409069609dc13581090372012416a4ae780de0c4c0fc842f048e2394651819b15be235e0178c6108262c5c6618ccd19aa06ec2ee80b102b605b4406881310221ff443088d695bf0f542b88a6d04a62c2246bc19b0f2a0f5422985f90a8221a446b80dd0256148c26a8cb50ac21bfc5e84ad38336235a561c213042a0a22536c7410f2126165388ca291cb179c85448778dfe1e8a42dc16d1ae5211602080d284730d2c1d5406f84723b44037823916322e145ff8bdb005e2f2c55f8bd51c3621ec21d802f17962b4c20d846710de21c442b880f02b6360c5f68bf303860dbc016818517ee1cb443b4393876a0ee4631416187763202037cb19022208340b08ac316322e644c2802f170e08e408884570676339c5c68435076a1734438806f14d905860b08b1686d70ed4706429385f204fa0b0cb19047234240b0887b194600bc630829305ff0ed417f4293805e31341b5880f10e20e4c672416196322e1458c8239052634240178ed117c234941b781c30bd6132c30685cf02c2115c08690831ee20be442286e5069e0c341ff8d5e908b1c1c37b878c85272c64088820d052608e458c8ed11a490a4e68483eb05250e4e21d885a852708e4768829285f317ac5734293963208e422b81c3062617ac017860d06de04342658bbd030a173c29f82f90526320c6328ca7076a10d42e6886f10e2215c40788770a521c9468c8cce852700bc6308795163208e41c9843b15be0a4c18886d5108a216e65d8859876a31fa422c43b10de21c4470880f20ee16a43d78c7f0e5a33521c9c79518d6327419f84410e5a17e442c8393108a0a4c18886d50f5e23943ed8580908b02bc0dd884490b3216442d8a6d11ca0a4c67eccfd0f5d0be617c89aa9a570a246ed828e9a331c4c3c64d0996320444673820c99fb1b541884ce7957e08e264bc19b01d9304639f80349687086c1b34b19847210945d9816788960ca47d7415982ce056257cc44b06520f9c237425984b20c42578c3e51a1108e611c8bfa856f10943d242398472044415b820c95bf02bc0dd8ade95cf1b2c38887a080db115403640358bd60ccc3d286c50d9600d256fcea310e21734422cde310890f3e22483cf08dd0ade56f82b7162d2b7e68c8c42856f00bc63082b71885254e0b6870106c90ade11c8953089e182c3dc86d5150e0adc2218b6292a7337c14a823916ce29b440d819916c508e611c8bfa91771c4c3c947f18e261e8215bc29514da3ad2120c5630f4108e60fc8953005e044419b82b704722b9c56f8af9052a10dc57885cd048221bc45d884701ba1fc2578c3bb076a2c6433c8af084832be421b8295005e2b9c20c8d551aae17344378871108e219419f8af103362d0c1204239805e318411c8c429093119c3ffc3bb076a311433c8c1084730adc0fc8239117603744248437087a1ffc5cc4849852a254c53688490fe31fc41774a6d815e203c75185ad20ed22ee0d880ec84730adc0fc8111066e254c11c4845815e10740dd9077039616b41aa4239847210dc6514239872a1c9406d86d5052a02bc20e81bb047241dc0e585ad1d46212442c887105de0374076818503360d542338f6718d508e614a845b101a204c423884304720ac4695835b06ae355c43242b7805e31840fc8953056e2c5c6218a6d052a02bc1d9884520ee16b475188710b9a2e641f58d24908b29b414a81bb07661064406880f10e217345cc8ca70f2a219419f87ff87a631aa15bcb17188602bc0dd8111066e254c14a8a6d19ce17ac42287ff056e33f46f18de48fff29b414a80af0376106483b81cb0b5a3a8c43888bb06ab0d6c1aa87ff056122ee53685cd19450ade05781bb083200bc0888813101e210c43882b705621af43d08d250e2622ec695816d06b6173464b4d2b9c8e34ac6f148bb80923e1c45d4ce794da0a5405781bb0832044406b8cfd1bca339c6f1c4191bc529b621b8445194d211614a80af0832254c2f583330f4a1af415b88450fbe29b43898d249d4f179c3914ea3883a06ec407883f0fa2072c73ac3570561398634f828e9c83061470fce1f0749388e18483d31c3f10243124ba188aa2e82120c295086e0bac3e88241067a0e0a70dcbd5076a2f6a708c34b0c490bf617e83369c1b10d42e64df1901a2044432885320a50a9e15388649bc7203440988651086369a6edc04520dd369e1fb835305610e3e42b886505260dbc0868185060e09041c743f9854e)) (q (ReplayFast.packedGroup 6 0x3d6c470884703ce1ebc176818520790a4e01a829307f61eda145c1bb02da37c46c142618d16410482442578bce19c43d241dd82da35ec6c1419f905e19ec73341718e02216a0b0c0cf155104ee12680ff060d049e19f87d0819f016c5d94081833e095c1d6406f833e0eb202dc05b062601bc0938ed1130a108c578407d84aa0a3a02dc02f073e077437a85f90ebe01bc34590490cc20704093860b0bde3b44088816100fa1edc3d9840508661b84373817104c22a1c34590490cc217bc2188e210d7a07240da81b1036e077c7018e1d015202043b1805b0276153c2a980cf176a385a130c39f150e38520b8c5110f960c1203ec6610bde10c40e486f10e46153c0bd81df01021de40d881b704c22a1c02dce031c0e382c70e8d9302aa00ec02d81711fa21f9403e849f09523dac70b426184c240747ea828a8ef31ae433e86a117ee024c13281b88ebf049c305806f038211543db87b90e961b8421885ef1efa24ca37ac02f03ba049c2fc87831da201bc34590490cc210c40e0812702220cdc46b875f059e0afc3bc8059036a06ac0d9872320f61bd4207845502c201bc34586f3209219842f7839f0382049c30587b30f9616242888509097e1a844138d6b07de045c719482796ca335c640818d1d051e0e2fc806f0d16412433081dd024e04443788723104e1de60bd875e8d23113c74d45e98bd21a421f7c3ef1c521de471343ef8efa38f2182c9d9185219120eec1271da200bc093806f07de17bc34590490e221c1c1828bff07d6311c088812700de07041cf878307de1a5444888590c160772448c06f0382049c70a8e210c161ecc7b886e1140e1914707838713ad1e0e4ec860b04fe07763d98f7103b90c1638387110bde10c439d87370f061e04690808103be06cc448828f0d8e0c1471a43ef824e3b441f74a739c7630ec71243ef87de0e7c543485992b2039c4d743ef986631141f581270f221a5434d83ef0c0e1b845ea89bc87df0e7c2fc8bff18fe310c21e8c450daa00bc539881f1eb6212c43782ef07de2162623c3eb0f212166651885908cd29ce63f8c43087a29ca622c1271866223261dc3871c2530ce2fc8111066e2ffc03781270e621cdc1f5842d18221a2c82486c70ebe0c143c082c9036638d4146475f885a17bc3af90489363116c0e0843113610e7e0fa806e82bf0e7c0af46138c2608f433287a2918b3dc446285ce98530c14011810e98231b3438887a297ff2e840934bf785120a1c04986a097e70d741ad8e5097db070c7be8d3c97c30f44237415f82be2f6a116c3df045a02241434bdb8df20d3a5e5c33f171b10fc6bc4ab3837606f455945698bce15a25c2c1951c210d5638d88a283a706ec6f1835503a52b7e225832515cd0bfe22082fe94e3039c0964199888a0662093c127176529ae212887b8892429a424c33f10b51ffe21288e4824f049c6818b8c8ebf0b3c0ef42b588260d92093ccdf171a00bc093885900de049c3ff8b8d056a1a2c383871108622394824845f022231fc666875f10f6235c14b86c7176a330c4de869504a20fac1478093196a14f45e5475f805e318419f8413148228f434587070e2210ec233886f1eb6215c1f581f516c60ab437280dd1dba0c2c3d6902a856b1a2c38387110dfe0c8c18984310bde10ec0178a3d18c2290463f8bfb08260cfc2e6886f10e221cc7ad88510ffa0d940b281df01520fac0fa8b630bfa0ab40f386e501ba06140dc875f0a2d049e3ff806f0d161c1c3888451038210c47be904907aa00bc5208b85024e2f84228824d07aa21246958a6b1fae0c22093ccc30d7a114412683d506260c8c5fd86d301661ac414f831101ba07d45b182ad1036207c41f87fd056a04ac093821b0a4601cc68d47ff971a00bc3ff885900de2e34538843b005e2b7c630485990b231823ffcb8d08be01bc08887ff0d161c1c388904907aa290451e8c4317b62f8636389bd0f9a2b3a5edca3d20921af43458711086210ec017884917f600d466180b320ce20f47ad819903ea2d8a56fc1f50826310c5b18cc508cd1ffe824868b086217bc1ea81c1066e0b2415f82cf03be06cc0d587ff15be32b47b247ff87aa06ac3ff879097ab1ccc2a485849797148c23f8f028fa30a5420c87d0971b17e46514b8587d610c401a8c11159f1a543c8492b87aa1892456c6050a3921261ea869504aa0a3c1448045047d0ace41f87d106b20aca3ffc271075917e6100806e864310bc190426b876a2362123c42f081d01be1358ed1176601bc2178b17170a04441068b8d170a09ac037802f048e318420b85f9159e2044407886110e230a42ee87ff082e2e1c42485e7188a30cc0b6870110b63dbc19f8d33187517e618c8437082e00bc5c385e70bf2203c4388467125622b40b0492b882e10dc18c880f10e2119c1dd867919b9212633c892b14e22122123c24700dd216e20d885a9733037464b485b90b6360a4ecc0210036043a456c92b0836116c0e18f7d07d60e5447287310bf2203c4388467076a27644c7871111592e1e22d81c31efa2e1c3d34b8d970a328a5c3c6c7188d2e165d9826b00de10841968af096cf10f48084b098e9a3c5a135c26b19bd1bee37d854b069d2b9e1f4846e872735c43d1426b97662b9c1358b8482c30584628839318990586584839302c12c2665283b718d50e3e191824d08a2) (ReplayFast.packedGroup 6 0x18bc31b86a10aa228942f88699084a2be42a88027003a0054011820703f2080429e810f0bd626ac3d2860503de1c540c145f18ba618bc31b86a10a3e11e423d8a6b02a60cb429e85eb0b9e17c430b88b5101e08044ce89410a52246a01cc62f08ee00cc2b48637093e1a845d089df0c5e11dc01985690c6e127c350803909ea009c00e838103f206a44898a35031a258227ac47716fe21ec1b9862f006615a431b849f0d4200b4252851f19e227e43e08a530072154451a8a250be6174c30b88b31eb613d45d089de89eb0ed43f689c712c20c7c5fe81f709ea14f25bfc4770c5e00cc2b48637093e3d5a489c02d1d190dce317863719e218f41b9487b805a3c2a34cc63d0c6e1bbc2128af8805b00cc23b887b0d3215a424f862f0c6e1a9435084a90d0e129467889130b2e16744f88207005a14f24f8c59713f228d43e0803914a5244e23b805b040e27c423281531dc521ee23b80330ad2127c31786371eae1a922b4cb7f096612a478f45518e2615a2252cd55094900ce6de80331af6129c6df862f0c6e127c350878119e2244c241c4830b2e28d2241c63d0c6e18bc1b9c641137900ce678863d0c6e18bc32085510066165c4de4033806615a451240339b0e372c6bd85591b3a120c2a7849f0c5e18dc23b8b9f1b8e1a94350875d0aa215cc01380150c820dcc0c183eb1b5e1e343ad83811f42368413d8da9040200ca1b9c75d0c6e19041f08daf0f1a1d6c1c08d9104f60dcc6d4887b006536466d78dcb1f4236826c3cdcb1af615646ce854f093e18bc31b8477173e371c35286a1094a33c431e86370c5e009c00e80150d16060c1f5831f17fa10ac2f580310a7a1b4c81c8fb32061154651a847b1da633c46bd8551094a11dc5cf8dc70ad2361c24f862f0c6e1a9435087391b2214c402d4d9194a61f044fc84250bd61e926c3ca2508fe28522b4c47708f615a22a8cdc308ee11ec2b48d7b0aa228926bdc4771b65244e23d8ed28073182c01c402d946a00b4512405b80b6244a6bcc4a71b7d33c66788d551af233b46b94d7999e2355423b86871ae533c667884a51ae711e423d8d72894b36f423b8f2b094a3c72678c4770d0e33c26b9c61b0c32173a6aacd5508ee36cc2508dba9aab12a46aa4d69868a109c81b403988f600e26afc0b12019356623b8d578d3e024c2604d5588ee12bc78d4d4d89761aa26a4c6290c661b4a6a1ca9d12e1341e2a18d0720391b7e39088a2844b0d6c01d822500d6194478f86df1e7934fe2b590270ad919ae39e858480a7014c33588549a7b2aac699c525198d34ae7cc8616826b04d47224d219802312418a8ca89a3701a40228269012934263338cba911f223c40b850099cf1aa403d867d0d49339621585e32085236e22787b6906316ec80e41ef837207bc0d4431d90620c72311c96f12e20ed44b6451b8976146a01fc03f0aa20d7431188da8d333c2c78084a91b5901ee3c0865d0d361a6432c9049063e0e7c60887a305f21e842f18ba3158a2e245d58b7b174e2ecc2ce816d016a11fc72d807b1bed16ce2d98466995f17fc80e45c38b861872626cc4d1536148454f4c4d8a4e149465748d3883e313423741d782a6051c0eb462391a6188a66bc89f0c2d333e2f08f490c39331621287a29977177c7af48a3868a0f2c4514cad8e2a3142462c4cb0c1e070c21180db072a1b2c36286e71189329e2eb8a5a994b11643da44cd8d8a1332650c6111fe1327620d81ce992f10c469f41cd8bba073264ac3eb17a10a8e3e082a2982310bc6084905887e24125c2c3d31709050e0a18d588cdf0f7c33747f3853e1fca426c1051a99103620680010d7a100416d40c3909a030a32bc41d0cad30262208c08990710fc2238c168f77196c3dd4c81887610dc21a8c1698d710740e84c658bea17dc5924bd387f60eaa0c0c3e303012f3e008800d17a52e062808bce868f05d41a34b618bea17dc2f98b6094c717d42fb8a62823b039c5c041158236046408a811d1b21231e3028586824704940918d86904f170c41344fb89f6231a631cb7f1b79314621587a895a7114c5694c4d88060fec1bc4c479f821472622c01f002203525f6c21317d930ee2f787a89867175c4584c2985a241c25ffc41703a12dfe5bf8f3297db085c16b4b9f9b7a2dfe2558f1c96bf17542e98c8c96b31af400043478a960d1a581c5d70baa174c5814b5596b216642cf8b5496b32d642c88b5e96e7259c18d897096df10ac83e87a896cb084c10a828c953b084c54e4b298932004c3224af18fda27b2558cb290a022ac2062c0c500512b2e1a28455074d16363328fc8868f0d1c2c64aa5808e1262007c00f001a043a471c42711c52a7610a8286952f198c24a48c78cc6231a543c81903cd29a60228ba48fef0d143fb4a6782fa05d4084482f905e32842cf8c9494cb35a46f247e581622b2a3bcc7790fc926161ef8b9e90b32a7455285a3152d1f965bf885916e51de63f2877882d3089c0b448919d7a0e1473f485b8cee202242cc31714d120be2cc85911935209e2e4851c8fe3226c2bd47798ef2299a3f2c31b06322dba3c1c5f30af51de618a8a648ec7190431b875680fb0f5c046869500f91d7e2de86fc8deb360c2fccef10fd9144622d8bec8847179c30583030f421e9c33883fb0dce1ee21cfc5e70fe10a4e13f860b05261b1418143058bfa))) (q (q (ReplayFast.packedGroup 6 0x2d141008c6d018e2a442fb87c1190e03245eb8ed11826341c08e40c9840231b41018c7f0f8632143e08c8703b2276c13f8a28818f0804636820318fe031c064813302921f043459049190e198428c86d2992f080c63f820118da276c3e08c97190d341e1008c6d103620fc83386bd209133c61dd8c4e975b039c0c281e2973f0bd43db4b918e921d0c3224b7f8bee04725b7c0af16e241e2595c7390e0e294c5904b298b22150430b8ff30abd2c8630387b2961b3b446094a878a663f6a3f3c7e7039d29c621587a494cf180c2f187b705ea1ee2419c5db106515ee2bd8a6718fd15ee39285fb0a8216442e9857b16ee2a4437f8715189e20cc0ff8af2906705b4419457b8b22150440e87db0af5299e2fd8ce5189e0824548811d1036203c6c1820315e5294e37386e10c89293633e86f90c89290e1c483851d7d290674083871ce528e6067890e810f022c0438028946b1e942dd85c10f6e3df409f4a2f91ba3b4a4e7c42b0e2a273a514c42f064230443d386c70c890bd634087a70d620bd2512c73b0c4101d639d8074943f17fc7fd4a158bee2a1c30b45198c16133c3708518918b1d5c3fb875089f7013427d849d0cce1ea200ac0151189283600a8b2891c700544714a07802a2dba4fcc01514cd095e00a8256852700541494423802a108a0c9c015032500d600a80348dcb0054372483b802a20ea384c0150e1127c600a8b20931f00544c749df802a347a4e3c0151655042e00a810a821300540844101802a0402078c01501e120b600a882c827f005409f49b5802a281a3e6c0150f99263600a8faa9283005483e491b802a40ca469c0152049222e00a8e048ec700545c84671802a19c2286c0150a190bd600a82f48c8b00543224029802a00a209ac2cf02691a6630387390f6518de02384968c5f19cc40445ab86460c9c04a44c58fa221c225ec14901ad120e00a82db05ae02747df40c580f61a9205fc015017e031223dc535098911e606e898c804f21844454015804e005424189b488ef180c3d943c788aa1ee2048c44901210a162278fba8493112c1928f8281230f1c43c4015849229042418091002a41420f6c1bd0f2a111c5864091949a1ef4529403988963e5a013c2491481008e2d58868803b1c5446940158122044434c8015090611dc01384bd097e092452086370c5e26d4351827705060a14529847908f60074305844f072a145423781ed07fa231c1d38762802b09245208483136a08044a080910222009c2968023002a034c48d8483142a143c376860b016229344e381f90071271e1248a411ba633cc4e38f7092fb1f740f4491b94a61a661248a410f561ef43e089f9149a1a644be4091804e024429a891a812318dc3178477097e12f424186a30122246a016c3250059271e2cf85e7144900e601385350072246a4dac9f90f8629324d5c3d520c921ee20f887a933b16444b0ccd71b0509f60c68cf6803b182c00e8479004609f2489c889116d22fe21787a6912f116c18748199032185a43dc3dd08dd21762218a70906f176c3808f6e9067360c3f3d0230abd1da628f84e68d13079c7788d828d0f113c187464b8bde0524320c43103bd18f63ab87b68a37107c28d45f18bd62ff22acc88909cd0dee215837a8aaf0cfc1db872917191546391868a8a370d141e3837a89eb11241d344a587c2089c1be4483804e35644be43738e361f9a13eced110b909ce70085590399092601382258a660546300814f8bc6187205dc5e31ff9016e29984bc804f009c506403992c2039c4da40338bfe161a013c0330416009a019c033090611ec01c88c6804f009c4fc402d8896225a013c027093e007400a8273005a009c0db827308be00cc013847701763c046b181af029e35cc0d98e550aa605442cb805a82a300cc11285a313e20542112c477143e341c5174151806611dc5218a390b3a341c51440bb88ee1df4232824901763bbc2538ee28177127c00a815104f202ec13e84a71d5e3b2c0d781b31d1e39941c2822506b620d213ec4771d523c7c76181af03663a1c13e8e58849318dc317851b050211dc7718e9f035e39ec0d98e4b02aa01ac1ad82491fb909ce019802704e6129c2508f2d06e60a0c1428eeb08ca3c221b9c03304e61284013849f003a005404a84a51e1211940a68eea84e711dc0198027093e007400a8373012a12941398465029a3b8a252c1b7004d0dce1b9847705060a1413983bd88ca3b8a1b9c4771e3e12b478d427388ee3c0204dc5ff0c3900e60d780268067009c01980391d9209cc785826f1dda09a475682771e6611943bd83c5013500e60138039036e3c2a01cc0391d5a00cc01383731d5a11dc78e8465035e06cc7468e63070a01ac1ad8bad07790dce77682831e6606bc0d98e8d1cc609f630f8f630f9107be0d78e8c813706cc731403988ee3c74019802705023ccc2518f2b029e127c01384771e3a00cc1408f3309463cac339864b04fa3c2c6ba81af036635cc7468e630a7a018c30f8385007a20242698833106e3d847cd837f117e122c04d85570a8217ec31e86370c5e19044de86890c2e1da43f888b28067127c317863700661a94799403388ee3c7400a801d004e127c04a84a3029e3caa016c14f0129009e24f86370c5e11dc01985690d4a127c23b8cf1094a00cc3438569005a0dcc5bf84f50072) (ReplayFast.packedGroup 6 0x39b4750885b1c7d00ae4d98999062a27d2002c005005603641fd821904260f7438a837881b30a9c01580050896112422783fb0c72190c10c82130ea611344d189b901b223bc1ed8d1091df08541ed838c81b30c5c06c8980889b00ac1ed8643000a113c22486390ea60a9c01583fb042a08641098377089a23bc54e81ad071b23c41c68a411ced0e361c68a431d7123c67708a431d0123be10a897f0e4e3b8452181ab1d011136002844b089a25a44b3831711dd113654e802b042600141fd821915810a9e002844913b503664ea891e80570014226802b089625244a3894b052a1064224894d128a10cc19f844f12ca1e544ea88ed041608044ac89210376205483c402b800a112c224844f089a085400d8213004203644e589a313ca26e44c0802b07ca2754087891f01ce0c5c7058e0f1c2a0e14703835b035a380a06cc0050896006c010844d040e043c0de844908660a9c478820b0402260c4e980d9033224743de890e81b30cfc3ca881b0fa20362478c1bd040e0a9c002844b00360084226810f0892004c10080d1130623c44c488f911ea24ba4c1c013004203444c388f7125a23d618b80e71a0923c61038795037a0014219833f11ea206c0cc88f10ffe265c48548f5800a10cc3e887ff13290a9e002844b00421e542248433002600941098983134a269c47a8419067e26bc3ff8201135a060c49480d10a5202bc0b682a6935f112c4db87bd041626ba4eac08d0055274e4f087bd13ad267e40a900e854f20346ea82a71bad265e19f81bd08321e5414a87d110ca206c40681991b06081c4754995800a112c227844d1346261c4a38983132a24946c1880d1eb6066410388f081b3267c3de8996800b004c10b801b043200842128c97081e000400286bd0666036200bc2150426005a477c20711dd00ae10a82130055274610b821908422fb45ac840e93531b442178bec931711342128f7c92af25b40b6892292ab0c6c4cc495187d6241e0468a9c9203245c07389b290831cb45c644f5842a086427a40b7840602da2d5c925016624d2263c5390c3902de10485e303f602dc4e1863f0c7218c400980250c86131c2d588eb04be2a1c4838a0d120213b40c1890b02da11fc72947058026008406888d70e0916ae4e181fb016e131c1048013004a008412f80d3127a13b40c18a11016237640b68a2089db18fc31888e5073e10bc36944c783c6097c49e83d713b6178c263902f0dfe1c4c1148a20898f0fac31f86310da60e7c3d086ff045225d20f1c20b13e902de1d989c30bc6085410980b71242078c1fd88e50f4a255437f820b129e0ed44a689450ae2255c2a088330b2625441d4c0931081078e10583b3129e0ed44a68945043208541d483a7035e0854109828d0b561e0481740b7938602dc512820b03c502de10583b3098e08244e18013004a084c01084ed016e40bc46b842f0e26034c7be818313ea0ed468f8389131602c449e498b842a08644e88a19074e250e0c28d5a871333d41ad8cf8816f13b41058215042e250c4ea85fd088e274c498898b139a106c05780b7101a3d6c4708d5b055a06641c480dd19fa26a24e9c3b513b502de1d9801313a6072c0b280b693ab27f41da89e49287004c276820b0766085410c83a7075206ac0d780b70b56004c01080d107660cec4ea8d0112e2259c4a18975063605b46eb49d58bc618e43188a870d4916ae2f1863f0c620854109828d0f021e8412f86d289db082c1d982150026086447e891f076a10e42fe88f9074e06140d581e7016e347a263c9c3004a004c1fd88e50306178c7ed820904160fec4728643004a27a42a685e30f4e1af420383b30c7e18c400982170036084c010851f0c32173c26384ed01a614cc36982d51a3e28ac4098817111228c40d481b90b562bc41da89d511f22ddc4d34af195e22732518ca25127a28842ed8a31123e286405884e8946306f43ca85fd0b7215045184a2b93a62894228893d1b0628ac48581991359347e40d880f1442360c49e49e98bc60fec47283b3042a17fc30e820b0ae2274c4068f5b13d1274e68f83b5125e360c4e94d1f9262360c4f549e9842a0ecc2b8820b086618c40098d1f13b60ed449889fd13d617f40b681e7070a097c29988551c8627a423f89e68ae3068c2b84d1f84161cbc0f1c1e3076a27d2683c7131ebd02de2f1839f0e2615bc3c9856d016e170a680c21504260a344914cf1842a084c678835b1a6a0e1469c4cf19a4e0e146914c97838210c47be483586b620d43e44bcb9296039c4d24b0d87f60e9a4a1c967015e248a46dc943015e267a424c3b5179516962df86ba8af720b400445198e922c82114c3b51091048e0448229050d046e39085a4822b046c08a81231b2e047c6e844cd861a26d418340178512259a006c017001a034a001c60500050dce2ca8d0083030dcc7d1818083c7031c5798c6d03c631f45a28209152213345bb8b0c899b206c4078be304be31da0f1c6030e72236c63680c715e60e545a28417061e1164609843304122a4407380c715e6097c2c58c77030a056c77881e283b3276c514894119e232120a4c29f099903262988502818f031c64b8b44818f0804636820318fe031c4ed85ef0862077c0bd8c7b0f821f0c3459049190e321433087071da22cac3058a53182631f42bd87b2818f080c63f80a9192e)) (q (ReplayFast.packedGroup 6 0x5c2f580b9015a043430684cb0b9e033c120850505d21e74012833703bd0096012864306de2ef40d5856f0a990ba606c86c88483005c2f5810d0c1a044405b80b9015a132c2e7863100260ba4278824110a90ba600b8111017204343068ebb1fee0bf40efc8f112f1060e0d8828c821b02dc08880b9041a0a9c0bc81ab036a06cc64b80cf021a060c47881df03c71b2422a80c683bf044410a8381071a1b2422c87b11a86188c4ec81e312d1060e08880b7019e045664b833708b21b2205cc8fd01720ca44bc40b9822223e447e8469192e10947be801706260e0c0ef8631042a004c19a80b9036606bc1418093022a13d40c182e90eba1ffc24d88030a3e0dac1c48cf1130e24b45e58c328713351c6968d671ac21e3c6b2436b925e02bc4c442e98222276446d83ef03b324044ae4183822227641098cff19e60e245e540b9822223f419a88f913b2109419985eb0f4a33b405c8b6509e214b431c86310026009410986a10eba1ffc38a8781030607640898d1d1a1e345c6868d150952141a0ecc215042633fc67d8d0b07121daa00bc63f0c62005c0ec842508d23df42e086d320b90766174811103b206c400b836f066d076608882e90e76036421881d90856116c3208383002e0c4c10a821706d623d409580dd148e0cda174c64105d202dc088820d054e06d42d58b648e770e0c364c85b13e9190600b8111067516ae31f88d520910e0e05b811114710ba60d982e9002e06dc0398313016e045415381d906d604bc1c18a0f0a4e024c50043838a4a148c0498a0886d7076405b87fb101e0e0c1b589bf130e41e44964383941e24d44c885d718d50dae3fe88730ff6203c05b8307124a0dac2d5893686d7044410a8219041a24c41c1836b125d16ae21288f90072248449485518bee1b22183c41b02b50ba600b81b700e60c4c05b81b3022a0a9c491897712e625b42eb841b0a4a23aa00bc8f1002e06cc0db8115000a2dcc109896712e625b40598ddd1bae0d6c6f241158432084c405401791e200145b980b70222004c0128213002e17bc2f3820d12ce25d408a842b0f3e060c4ab873a802f23c40028b73016e044410a82170426005c32081d9041a375c6ee897712e2259c4b989230a4a30cc06e811507f610ac183896d12d20d6c48f411581b20ba200bc01702290ba64bb89710f82260208ac8f1000a2dcc10a81b5035625bc4b389730166299200bc005016e044410a8219002e08340da8382802f23c405b8111042a325c228845313b204540bc81b502f606ac28f83ad05d2005c3c0868a802f04440028779002e25dc4a2896912e602cc47742e98c62190c2a841e386320ba470a40b7840602dc0f141df88da23f20ecc8cf0b5502de05b88f71da207ec088845f016e076446b833703be25e20ecc11108be20c44ec80b7127a105c47b87051216178c31f8639042e0864524895d142224045f180b119e6373c407833710e210bc23387a5081e0ee422a81d8921b2fc45f140b799ca02da485c21704260c4c47e810d085e0b5247ec2170426109416a800491f3070c4c548f7949e1efc52448f58a4a2842477cb7f01ce1f72476c4170bba073a475c8cf19d20742467c0af01622642418c439086e07ec4a4463d8a8220ca226c1bb10de21c4432880f055631aa015c02b11ea29220d4c31508cd03660e1863c805700ac1e988ed089a23ac41880d9005618e446783df03510dce0c683728353009400d81a9041223dc3e18a2d13ae1ca40c685571d2e16644df48ed8eba036401586310c860f4c1ef81b10e4618e4321901d11de162a226c8eb0eba20c406c802b000a18c4321894f07a60f7c0d88209139a26ec39189ef0aae27b42268607203923ae0fb883191e2245a06cc8f101b220c40fb81fb121d20c647587c3106123ae06c88f511e207dc48e40d9906223d4478802b07660f4c1ef81b5149223ac34580d90f8626fa06cc0d911da23de3e1895891db0cfc2ab88ed0f8624da476c17111fa179c2b685430f8628b2475c203041223dc47c88ed11d60cfc2ab8171121a32ec4854947862a195a48fc4370cad23f63e18a1c906323d4478802b000a27ec47e81f7129e0ecc1e983df036206d40ff89cd137624c419f855702e227b44f58543106215b247ac3eb005523c601583eb03bd216e3e08a4e8c7b116c7be41df80560f7c42d811100560ecc00286390c8606c40ef88f113f626ec4e68931067e05c44f588f5041a27bc3de89fd08b6183c80e863c91eb27344dd89fb03f6253c2ab8caf13d923c608880130042077c068893d13320c6c0578de683bf080c0ef80cf0bd31f0c52441df8056216c00281f5036a044431880130c8600844fd89bb139a253c2ab89ed0d161c8c21885ef209217a479f81de91df181c3a9485b87a600aa39dce3f1bae0abc727402b8c7218c410a821300562fda226c7bd13f90a9e2f7864081b31f0c4eb402b95861a7c54e8005042a25440d981af021a00ac06c89e7054e0eb41c689cc854f085410987810e761ce41be89cd13da02dc51c859711223b6206cc21301b21e0439d837d13b6270c1da82a6805700ac3c0800501b204364fa8955122d036610a83ad071a276a015c0050c7e18e410a86430432084c1be878d016e1a2c1068383021a1d6c01586ef0ae6270c06c82a79dbe3a741b08e4681b32fcc10a82131d32) (ReplayFast.packedGroup 6 0x1e841fe86cb0d8a14342bd8e090c7117962f28899102e360a485c5491405241e3dc83af07f613b42e789018d661e9a0b8c33f076e05c247bc6cd0f511796099847108ea05b42b044938bca124a42dc3e30f1904ce42d813311ee24e2325c089170a021401045818af23c9a099c133127d0e6e0c687ed07361602099c133040207663e089f682672944480813282bb06ac153413381aa17bc30581d911a5035630585ef03820a4c345904904fe1b94383871109921cec36485cf0a9a007c008815d054e035432581330a2d240683a820111a523f647e8a370b3e286a47ec5990b22289a47cc47108ea174c2ae48f7819e07fc488417b82f60a9a47ac5ef079913de22d874d09ed23c622d876091d7216c51f48db8636005a469c9f70f86292a307c5e703b113ee307810c879b182c0ec4059886217bc27d82a700a2016424e86630a090dee1e6837a804f11c423a8473004d200e23a8802804f176427280270ab9216e105885b13ed21ce21588368927132c2ba8543038e071424981a12039124e1988021092615aa42dc85b04be284a401c8031cdd216e1128a0b040624fc42d852310e51db62388f250eda3c7a467c3b9128d233624a8a970cce1e8243cc407080219c243ac4590ce11c0638088328d4f0d141e586a690e711c42398be30bba357a42dc209123121562fe87ae90771ce476944c78bc2131a2bec475031a15f445088230fd920de22a86709063107c5d4482d88561c54018480b868a0f3449d846b10f107ce08081f285830b0406a437b868a0dea401c47308ea219a385c52f11990e962f187a885c30c8c1d242b58d2a089c7ac82b505c20a6c38580288eb3178c3e687a70f420fec21586670eb23aca3e6c4f1152d1eee2fa85f716b51ec62ee88b0821b113c21285eb02191e7e14e80a68f3b100c7bf47798c0214bc7fa468d8d621a320a2c1450082080c70c424585c6018412244c98cc21acc0144005800a1322086c0050219076600281d883bf00140ef41f1800a07c20a4c005029115ee002857a810f0014043473b800a294a384c00517210bd600282f48dcb001451446c9800a2caa338c00514cd120e0028482817f001405f4015800a0052322c005140d190e00289f884af001412b4293800a0a4a211c0050845064e0028192806b001401a463f800a1b9231cc005107518c600287088bd300144f845ab800a263a2b2c00513bd08de0028236821700140854109800a0422080c00502011436002882c89db0014499413f800a04fa235c0050f990cc6002898c842f00144a04213800a246a0a9c00511a5051e002856481a70014338402b800a1432014c0050c890086002802880273e143d240078aaa00ec2d5400592f200141f580130f3e17a2002c00712f2241c0024013800e25e401580130042051c10082071352034a0a3c00711f904f62158722815b0f8c4e74017882602b2003c005002e001c0a382090279051e234846b1ef904f631f86390c62190c3644007802e001c002813d02a618fc31c85c71f6a1bbc1958978802f182c002813d02a63aec003c007002e001431f863100261b4c24c849d09da0cc41c485e8800f00140a3800703af17ac06440178ef200140eb8007800e11a4235873b20b9001e0028147002e0c4c3cf8006802f085c1098016800f41242f4831f13ea17a431f86390c62190c50880071da21b2636489bc800f26cc51e84370d922e844cc893d1386001c4ed45e993ea17a43ce479f841200123bcc00502a600143bc832f12f11e76318863f0c72190c4de4779800a051c31f86310ef21b4a3c7c0b516ea14023bcc5eb11fd1dae0b2856c8e7717047be47059eb62dfa002c005122d1b7e22b82468c83181433544c9884a00d2034c069008a19a4264462382aa017c3e341638696058a2d5c1550ca915c639a834d0755157e2ed816d0abd14b603d8d848a0f179c27a4505886230ea27ac65b0cb21e821c6c60707190dce21f837288f705b441b438d83462c2209dc4510275026e2ef809a8713177c5434219843229321c1c3d70ae10dbe2f38d0686d7108459b435588561b7a194c2831a990c160638af28517107414542fd888a0c12159c4190565074e20e81d2818721d4061413b865604ea174c3ed1b4d0ad632c87ba84d70f8c1aa4241885e2e1a11bc455138d0856047847a8293181c11b8149172107c63038b910f6d078e3de8bba83bf181c0ecc425089e043208ac543118d043e0c288c6821b2e7c1e140d9862e23ba068c7250d2102de1a581951d1502b621c826b0fd9006e1da833f0569005e21782dc800f0ed432b4005816e0444009801b000a10bc00b8c971efa070c05689d106260e0c196832511ae001c47a8973128a248c012c0b111dd005e088801708d223f41008704802f1cec002842f016e044406c88d7002e113c22c8a3911ea009405489f512ba26cc05cc31911dd009600288d7085e036408880b7002e113c1068a3911ea1a2c22c80b90c62085c321821305aa0a9c19c81b3036a05ec0bc8b650e461a7c3c0853d042a078c0ec8a72802f001446b842f01b202dc08880130036325c7be820d0e0a00dc7d88a39121625cc4a28923064a23d405888ef000d001608880130042005c0688c97004a11a400240b9803600840f8810e804b005c0ef80b7019e04440098021022a034200bc0b70222))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc38888f682bb06c43c840c18342065c060815c8a0b17bc21685e90dce141447d82f5121525162cf8c3492830c6459c493f8632312249ec525191d24e62f7873d0dc90ec61a283b0926f1c547bc4935986a167c62449338a923e02498c43b088a30222a5c54b118d24be39e858a83e7115c0f9492d8a921622494c73311f5249e41388c692270f7c1918227010a41b2066c1a11225030606080cc8e471b34391492599a6167465c4913832e0082475c44917c1007600e89130036113c7d88bb0803b006c2128adf154e006c49088d712462c4c5ae83e90ffe23ac6658c3d06262ec45bf881b101e360c62f82270039248e0fc801a9243080400d491d879a244a48cc67b051d244e66c87bd19b520ee1cf8d190d8a11aa411c46b0f19006e411825f0035208e64f801b154e208c7688cdb198220ec3df8cd890773b4466d843b0bc6339462f820316262f8c406880f1eb621c40fd8b5d055a356c06e818512260c4c5d8883b0dca1bac6a249138826119c1da8bb118fa11444d5892b049a0ff420482f5062123f621788e4914311f444284e69047327c00d8aa71046330461e843704062c4c20b8be3101a203c7ad887108ce228466c87bf07760ee466d8c5f10e631f2450cce518be0ed463e81fb144a2d740cc8cda81ab10c447280d48e6f304409f437f8baa167423f86171226139a00dcaa70036033a10fc83f082610dc14a8e750fa1033606680208037006c47c40f1843a087c31340758bde05e438a83e3195a30a4153401b954e006c7688823193e1f0c5898c3d19b2105c03a8bf920f20a544078b6f174221c435e8c7d1c1a0c7c1da8c5e80eb235c60888eb08b611d202ec15506fd006e553801b0b56327c14988a0803717bc5538c9f0f86336400d88fd00b9006e345871518be1c4c66585d303ea2d742fb86ff104630f44778b7f0152206c7ad82a710a222cc0b286170036167463e8bb119661a7c03a405d88b210c40e080430e6e1a2c82487070e22352431c80f11d8201741a78c45054d1cde218868b05f200d4383873691fb304437283210e6f18e439b8ca486ff06441bf800a8e631cc431c48fb8d9a1b1c01448f991f2327a3f1c3d50e2a1f8a47cc7c119b523ae61e8b13198200945ae48d3993e22863e18cd8913b1144826488f8d0a1d6a41dc83b17f1221e296813e90fb30f418b8bf890770c6c64f4823987a0c6464f481788360742012c5250049202e37f85609007192c84347dd864a0f6c5db46278f06189a3ebc42703860d140cd845315a62424321880a8fab3bc483c47b98f7202cc0588ad08f732fac0578b048c471ee44124027804e188a005c02700151f1e01387d68f73009c3e34627804e189a3c1c0270fa909b6013826c8edb02c42f24129855a3fe409446918fba0ab22f2c0e702561fe43fd8f5b110a404c08e45b9924e23122d5c525198115f609782e7025113ee35e878e89c710bc3384495982211d630587b70e6216aa239c45710f911c613f86e487eb152401442b79642146448341fd85ea1612099c6070265076630385430bce1e843d3871d02670fec20081f10d6e1ee208bc6670929009e23984e3089e045c2f2802703b223ac09989630bee1cec31a863b08e207c451388fd146e16e42be82b713c61434766411788e623ac2f2802709c6113c08b84fb072a1c9437081f11466284c0fe89190be61494348413383f2138a08bc95f09c6113c2f28027022e1b840f841179466138c22781170e4a3a6a08bc8eb0bee16642be84e3004e04cc2eb81bb08ea1a44401878307ea0fc444e88a1101e208c0e881e9022e08dc10388fa8d2323ac2cc86908bcb138c828847394a2076447587bd1495009e27186290c56009c238c42504ad009e475802708e2167c511447191d6009c30a862b0c52138c0ec81330bae11c4239842504ae289c2dc8cc50d7a1b3436589a1111e285a2dcc13311d6175c37f82170bca2722013c62b0c52138c0ec842504ae1db45138027198a085c47c89c8804f18ac31484e3084a095c0ec876d144e16e409986cd0cca1b2c33089a1142e02d4013816502da27241ed837c8edb138c40b8cc50cb2198c3b648178c5618a4271842504ae288c10b88f9138916e627188eb1076138c50984250bd61b2c3d344e383b2234c475439b8bce034c3d041d98736076440b8a51026623ac2eb81bb08ea11cc3ca85f50b7107660ec87ff14460e6c52881331b06076447585d7037611c423a84730f2a17d44348887138a0c7c5fe86bd0bd6284c271883b8a4a081c48c41d9873620ec47581d913fd1d7e364875f0e75223e44784e28d2304cc47585d708ea34ac3c1439b923a20ec4fb868714661a44392839b03f2257a1cdc8eb0be611d41cd469190761a444fb491d974227721a6c34d117920ee47587c11076294248dc73d0f1920ee48e87391076216c4e2483b923a23ac3e0891b061e1cbc4ee83fb026608a437f87a50b7a20ea48ec91d11d61f0409984751466288c52885f30b2223e44e28bfd063e20b42f589dd142615f44af839501b61c943588783027e2274608880f0a02266a47cc8eb0266360c0b6881110c223e248ec8eb0f822944472871307fa0fec12e891d1a3214b42d5491d87d625ea48dca51061e0fec4728a22922f1cf43998028922302a435e80c8921f14c47da485b8e2a216a44cc5e70f4a) (ReplayFast.packedGroup 6 0x1f643c18ed302d2092e2a18954832f09240608421065a0f3c1f3869f1f1619a462a862b0536000c26788ad12721e0c0cb424991ae184429e8249035e10a2124c0c108420cb430883e508de101c227853d0c0a11a446188dd1cd23d1c4b986b70ec62462016ca7d0059067e7d1865305ad00b63028517118623744b940118182067c008824b003300641b581b108420c94475858b072e0924768875280330dac2258325052e1084275802d0d0639c43ee88eb1a82162c00c8bdb148a103a125c0c112b6067e46b824b0182067c1b6424b8c1e030410081f91f6210cc202824b0b4a067c82c801119c2003c7b980dd08da2da42fb81e91036203c30980a5822a0c7405280cc8c272c746338d83060e32f2236c7bd08d9183e06083e5033e092c132c8ad0b9213444638fcd04ca0332234c53d0a2d09961328122857720646418a14846b11a42c541f1865a108416482bb03e241743d1840f046a08c4479436da0a2183a0f8c2c9057607c430942db819a231a125c0c1033e4144196860e83e30db43d1419f818210840f8819f08de113c16d867b11d600447a386ef1f021ac476985bd20b9067e16d80c100220f94457819f08420f94302844f0f6e092c3d142db818210840f888eb05b51e0e34189b512be3eca3a9c1b10b1624cc463460f8022078a16dc0110c1e078c060820103e2183c30280111cd23d1c7c082db130a1d4c0d78f1712aa162216dc683136a3ecc00682da8c1f181406081f100221084227846f03620f6c463901d12a90b763de8c4a85b7108416d84051f610af621f8a148467038c06f878283e30044060832d03c6181406081f1089e1edc3708709040208cc58c872f089e10840ef8b1b0b8238da119c0c1065a108415e82350466184a15ec0c108421b3416e41f18182108414d82bf0c0a07c437786810f4e16f42c241f1880a0a6c15d82bf057a0a640f886e7163618143db80c10c0a0044210860f0f4625540a388c7035606bc02a80cc83c7078c5dc475387ca0a3a2d2c001006e15d635e87ce863b179c2ba42e38baa174c65f42d98cb20b62036c60700d909161718385063a0912249c5251a661ef466444698a921d4a1c9c8df11561ea20d2c6050925058e0d28162802303042108adf0021065e0498e6080230304210801108d211bc20288d70c2218142d286fb032e1a4c5ea896511f60e4a0cbc53d032d1bee2d280c108420044234846f080a18444b881f91822235c34f86950a7a1b9437d8ce105b61b1c3cd89170f191bee46186e48b4b03043ff88d718220044210846908de10145da861112e207e42d287910f26315439e82f50e2a23ec6b882db1aae338429e88c288db33246348b6b18962c7c5bf8ef1060d11a61f480c082bf1e8c494878c8023235c06084210c221814008853d17aa1bec060861111ae004429e83e90c0a10842d2879105ea1704234815e802303042368605065a10842348d890022065c0af86930b821b920cbc0c5121100463028c110b4a1e443c982f5122e1c542e0829b12c2057c0088019032e25dc6b740c58e7a0312484c78d1da6196c2e486a50cf6144a1b6c36d081d057e5ea815f0df71a4c37288fb0b7a1e8c3c08ed282bf30443c887930e821cf448b871512121bec0af88c68b4b30443c88c550e7a245c47d86e505361692316c62d0c6a1a924bbc1c51cf925d61f38ace903317dc40c8b7e8cd30f9c7c58bd10d3e1ae4334891692e71adc3774971840203024b7c9170f2125b616d866505a91bee2a486fb121200a24b3c5251855258648b8bdb1211253e2928ba68b1f175c2ce8960885b10e418c8970818303042168519952a14163e18aaa885b030454a87c10ebe2ab2060c8d70182150c282842d10ee181c21785e703b21e9436380d303fa1462282c0c10f861f042168ce3085e179c0ec87a50d8e034c276c6e70a3110b647e80c18a0a24f45af80c1085a21dc7688b1b12da259c5a4897712d110b633580c18a0a253c43b872f0182314c6548c9915f605c463640c192aa18140e0842d0bde1a2c2e7907b09da03042c7494f92e614145af896f0ebe32ac6298afb1692253c4068f5b12ea356a4bbc5f7103125ce4b9819d12aa231a4b9c19d129121de65587bd195114163e187c110ee25cc282866b12f114163e087c30086338c282868b20921464363821692e719ac6718b1b12d919ae3028acd17fa25942de866a90ef1f043e1887712e625dc4bcccc71a662da458e8ce301623b4405c8c4892ef1d7c6348cd316d62c7c6c1880d1eb63d4c4bac185129324bc4a4475f8e720c3c34c840318221d7c238497390ee1f043e1896f18ce2da4671841308721cbc76880c7127e31241da897191b22dfa4b7c9390182162a43bc7c10f8607d45de896f0e5e225c4b68c8519a2319c58e86cd045210bc43b496f98d2334c6648b1f1896104c6c1852501620c6421b8813101e1ff4438812b08ce03741da84b5190d25b606d83950e861cea4b4cc1b16fe2d224b3cca90b3e326208dc5e70235259647d831e92c701ec3c9495f801a0b6a4aec709164125662928b068c8b17ac322495794ba167c52c49018c720522276c90109d9255621785bd0a921e9439187a68dbf0a5c36f4951992202c457e494f860e32740b68c8c929b011c46f494b9b062a2a4a4c8c70b7a1b924a3c1c51a7523de1fd82d48343)) (q (ReplayFast.packedGroup 6 0x203c0e781cb06c60d942d682af05560aca1b4c60706cf14c475d432f920a413c74942e58c1603fc172414d9c8e05346cc432b8d8a1b2c28643278f4a1e9c330823685fb14c43058eba85cb1bb448742b588be134c00f42a385ea1eda00cc4310bde412c00c429b862a2fea115cf5b12861892109c4fb063d007e00f8cc282bf0cac24a400b8e56002a07bcc4317f631842628c7e803f007c65140f38d8e01f200fc01f176501f638a83d71045007e0ff81f708e201f407b80f316c62c5c63f82a307d6007c0af8c60803f1c544898213094a007c0ba40f78656023421d81f703fe2acc3ca82e505460fac5fd8b63162e02d42fe85dd18d620344098f5b1112356c0f4818501ba387c63f818d19aa06e40b280f718c21c5418f87931fae1af43778cb50302333423f87690a2d03de2ee80b518d6204442987df076a0cfc1b183f90cad01f604681ff03ee11c415183eb056a0cbc1158b63162e310c03e8c7f02be318438a80f70dba06fc3638695069200a20afc8fd199a10bc37a822919aa1bfc0af407d882e023419783eb045610bc03e87e318c20c9c406881110a623f43728ccd0b7a16fc0b6834d005223ec14d87a30d760b5c37f86d504360da41b3846507ee0bf2193c42f11da360c0b28ccd0bce1c4c277856d0a8a23ea15ac43b0f2a2fec58b8c43052a0c543c781d30d7a1e6a115c69b04560a42091c41b12a503de1f1832f011a03da079c327049a2e1417083d301e503de15a86dc81e703dc07981230041057e48d815e84270c9c14b82128f370c7c630417d8846239445d83fb1fae29d203cc26d00f105d60ba817d0041040e7ad81028e6f0c7c38a83e30d8e1cdc3c642139226084a3afc543129512561e98e1e88e3328c238849513361e6c66f86050ebe13b44678ccd19ba31fc0b88c611636267c3d989a18e861c2447d8302933f1b842f4873b12d71c2448548cf885e0764363825685330a6481f479b933611c424a8cdf03ee25ac76883e5119d1b263db85e920350f9618787390d320f941fd87891fae1e8a24ac72f19bd11c64cf81ff03ee2c5c4d089a319be09fe608842f04fe125423884030dfa0c0c36487a28dfb16f436388fb0f361cdc37e49a399aa07dc66e8b6318fe0dcc2ab8ccd0ece31824d0ccd517f62d8c3808c7e919f2fec66e8c7f119e310a4cfc99f1742337a4cfcca3133633540fb899f085e337466f82370c5218ac58d825718c21654666499f9a4a3b4411b8cdd17f611b462183150f1e195c35e83bb065a31824cdc1ff162d1c062fc85008b2b15042ca8700846308c40104671885619c24ccc50d0c41210619f8840932f11fc6fa49958e5a21224c8c0b51a261402262c437076a0cfc26281a883a7177405a81d30cad263e18a8016931b15a46d9476d8bba1db22d4c5a912f9262e39c858a88ef1ce423b498992ce29fa4c3c7c1191d26165d08c7c9307304c4c0c78f17ad06a620a843703511ef663387bd18d120c64188b1e92ff3b44602497b8e5a33da2bbc0c10aed25e62138715063e30443638a3491bb0a7446e42e985d21f421bdc71506f525de62e87ff18cd25ce61887ff187d13ae2758c8e92e32a7c83b8bee92c31ef4663495f92122a524adced110b1255e57d87c3163925565ee87c31801252e2f3908503b122f62a488bc906b20d45b543d987b200e249ccc0312671f045ee492998061ef460049199de241da484c7c1155923ce126828c91bb11445d448b788762db2457c5ef2092352421048ab96921f045b548a996d21f0c5a4488398da1f0c64248598c2221dc15187c319c50f9e1f38afe906b1ef45b448318f7a2c723ecc52515051f3e44f85748f8f14042908cd685bb0b7462447b18f8e220a3d4cbf502e22f5a39ac6bd0e691e0e28080b516e11d8e0dd881520ed1d4e2f781de8e6b1bfc66246fb8ffe2c0a377c53508511b6e38a83dd0f191b2638380288d6f148465c468394b6140453b43938a4a2ab20eac1d5016202cc56441d583aa2952028c05107250f8618d87b0856b0f8415a4675807a22a2329c5f30ca50306060804f8222013a062c0c50d5109a6224883080d309a403446698efe20d200ec00f00390d3639a834c85c30a5c17045a58222169232ac605188d113620e844c8187105406146538ba62ca2309c03b0ca9183e20e8b6e8aeb175c30b45138cea1b6a01fc777007d00562f3801489d71f0c663402d8a2e00b43408a2e893b10dc21c8b3a88db10dc21c8b3888d31af453c44218856085c3d2440d8f1e2c7a203c5d50ba632f21f3c50117bd0f9638886c8879f14d428b43998f8631221cbc76718a50db65c08aec865b10ac38f87a2864b085c3d1421384263dca18ec41d03760cfc4cf42658a6a144a0cbc5d50ff61ff444288b709d216c430b40c198360c5c5ee404f87320c6c5e24019847e013c02582a68023181418e9016801f0304210800f064a112c237816707d20062000c0010aea1032007c00f002229ba052c4431509003e0cb80c103f2003c7d88407014a1bec00880c103f208047d8844f14c610cc2028ca7032e003c06e832d0842298446b81e919c2206c7ad8f7312da203c4598955093a099404988c7097e061428f8a151546167c4a5895684cb2164626861684932ab43de8aaa832f065c12480c108420cb41e7800307ca024c1008fb104ca10142278e691e8e) (ReplayFast.packedGroup 6 0x2ce418f86bd08561c543d285eb07c6306c11c8bc515c230ac41682750a02260c2fc8c3c84a714841bf422d808602460368075167202443b38934812308b416e8c49089e081c20f80cb07b60a143b38c35187a0dcc609834504ce0244129874b0e8a0cd458d88e284cf06ac2b2851a84a7107c22780cb04d20d141ed828501222b2c3a5825304ce22941bc81750542085a116c2010bee046c11682dd15c2181c103810d001e30ac3ec8617116a203c2808bc4845b175c2e98ada8437203c27084d703a20fc4433409f87960d1421581c102f20a9c3fb83770e06027c16040758732306a036c06d00ea07e460d41d7913e41e2036c06d00ea07e462941978a4a3162084c0b1015e2f22046c5910f9d01b60fb81f9011a01d40cb8767152a01b400d81090b321d742f9842708b6070c17e821b01b60e54275893d19321b9c2f480b10aea16e43d188b50d7a2a34407888504e6139a084c1d7195102360cb8075011a0d1456983cb0c8610ac49d8236811b01b40eb842b0436036c1ca85e9011901b600781f9066e01b41c588f1068e04241168b9a832f07dc0cb42218e5a31b20cbc075032e07e443b419783f201d465583e30686175c2fa82ab001e1f5c00d8767063e24dc54a8c6d19321af44c3893d0e5a16440588617032e22cc45a88e11136203c11042ab868615dc499831f05562a52110c2ff08160734110857c868707e417e43418b22166458842fd83ea2bea173c5eb17fa0922171c5eb11ae2ff4494421f862e087a15ac5270c2d0aae14a82a98d7a183a151c5990b3e2c2a0d3c31515a901b622d84b500da13dc3a681a707620f240c7416f882a0c54694407583ee05bc03a839882df01d40b7826b8f86319a0b7c07502de141210dc42b0a2105be215807508be05bc00e821b0ece07d43e182e30be6117c2758cd11a7a2c745f1859119ad05be03a87c303ea0c64215845f10b2255458e80db043e17a40b7421b8a2221620e7c3370d7101d610d80751512073c4844075843601d43e0827f18d101d600e8075126e073c13587c1163d09ae3e085d70be633242928be3101e1d9c45a829b19a5086e10d8a8304362a240fa8a5b085629dc4848511063e13ec54f421b843630140fa8ae108be175c135801b0be62f1483c880f116a2ff43b385eb186a259c14d426b912e08e63e08c4a843708e410d82390f820c6421b845f04d6006c5e68c69052a41e410f867901b60e54406880f0d7a313c36a86e70dc21c94423889b10e20e6c17681a918ba0e14205429b8b22185a135c89718d108e61f181f50e2a1f045fe831f0bd608e40328b1e84732ff42f5831f0d7a1f0438a83e30632087c601806580ca036a10fc2950c1d08761f1871b04d6228c3c9878d0692360210dc1f515d1075e1ca845b07c611d438c8962839f116c4bc417781ba30ca074c5fd0f2a110c14a84190a0220347ad88e110ca356c156833d06860d040c283ab0e4a1ebc36c86d705ce03a20abc195047105363408028819717042e382a3075d00b629a802c80f3101420483d3074d007e03c80cb040e007a065c0cb0da2075a07ec3fd161903ae1a581770a8d03a614a84190f06264415686bf043a03ac074862680f301e41038ca281f7176c1a288a506f2059437f87e6811b1b843d188e90da501e6046807918fe03f466f82b5198617ac5fd81ff162e0bf40de843b0f2a10541da833f108233543df8cdd05f203ec233828b176633341f58713073e1e34362891681f721bc4388865101e360c666836f02ca072c15482aa80f301e415a8cc301f603f415a8cc30bd60fdc5b182b5198601e407e8cdf18c207fc58b87bf19ba0d946668d83101a3d6c1568d5b01ba06140af8bb281fb01e415a82e5198503de1fc88990d8a1b2c38686390af501e615a8cc300f203f45b14079829a337c3ca8079056a330c2f581bd07ee03da0a6c2b519862fec621829b00f231fc0468295086e10541498cdd077206a44378f5b02061fb406e836919a901e603c808d83ee2d8a03ccbfb18860a5414d8437082a0ad466185eb037a073c66f879503fe2c5c03c84671a060fdc1b28c61199a360c406881310ca210c1a9847a80f32fec14d82b5198607fc58b8795037a0a5421b84150bd621bc4388f5b10ca203c41f82ad1ab6055c23d80e901d6086c03c842b06aa0f2c4528371199901e65fd841505360a5441f847b101e14c451d811118c22ecc10f835906ae08741a98d83011a0f4c0548079199a23fc0a685671b610bf61fb8c60839f2fec62182950536105415a8cc30bd607fc58b849508560d541e58ccd0bb60bf4406883d039e059445287a7043611c217ec49507960d1415a8cc308aa2fec621829505360bf469b4495856a330c621829b17f60a4c66e8437082a318424a83bb08cd125615a8cc317f6310c14d8455052a21bc43682fd81ba0bf207ec0fd092903ee07d84958c1a0d9a23dcd6d12220ac2091c47b0fc2048a238c6bd1ad90dc60b2837087f31fcc44c839b0e3a1ba42bd425d85f22394389839f07fa0fec12e86c5027e00a43da867b0f110fde5fe8d0286cb0f5c17c883a843f203c63581cb0b5a087a1b1c5eb0d8a3d443d0847d101505260a486c50d962404384870f121505262f58c510fe6191438f86e902910ace30385eb099614c41b4894701f202fc28184dd0d8a267c4ae42ab90a2))) (q (q (ReplayFast.packedGroup 6 0x204440781850dfe21a443088b50aba185c28f84d5130e17ac17c83630f4a11ac1fe8bd2842b049c63681ff15f617cc22a8ba11952166430582370f6e18a4315825d18a6165464c839b0a0e0cac3318c8f042a0f0c644838717b909761e5834508560cb438f8d30824f07fc57d81bb183610f40fb8b490fda063440d881d0fb60e5c12e8cab0f2a1cb42058c990ece23f4629812717b9097640d880f04ba323c13f8342872f1fb440e87db031a17cc6548729208a155c1cb8c9884bb09742f88c991b06314a12ac3ab075a0ff412a8034865f110c19743878bae1f1a061c7ed1eb621bc40f884b1042063421c8315052a06a406182eb0b6e35741c38615074110161d88c52880332642c78c5287f332642c88c9e87ef323c2908c8887e3334c0b68c6887cf24c460f843d18e10f662908cc6878710bc2f3832685830f2c16042738ba609ca1d8c5f110b10ebe5fe885883bb106c0ee4399883a26421c5c6b71991065642c8d24827f10e40ca410d8ae6043207cc0f9027d032e20080ca8387070c36f42998e6622f20e8c35103a102f605e829886ff113c5734379920e1eca085c10b0f390dc6212800505f20ccc362869312dd0d9e19f830486b317dc34443578b5e157a1aacc9b08fe322a1a9c5910b3233421a5c3d311e500462658010810311ac04043438a022f720cac4470886307a001c4cb128e000a075c19501d5055e47283fb068503460688b3881030f5c040845102ae00821a1c713084611d4331856e82732af409c419d924618240ce901c811f023c246853b097d0d061e9906482470cfc1db8122834f069c57043258f163f5c3d9430380860832134cbfd0b8216ec2f8831f0e2a1e343c9807b1fae0f0c6a486d30c761ad4134875a85ff1f545bb42fd81ae2132173cb570b222d7216dc3e308560b041bd42a386820a8c58a42c1868a31d40ba828d838e2372127c24f05190aee1f38c9283af075c2ba428f98c626342b48d7884a3094434a828e856b0c6c5bd42b38d2e1a740144235846a161a154c41f07b1085e34f829083a3074410b82070039085e046806d03a204345ae821717f21544154421783a2043410b8cc08553081c55342178be217ac48e410d83a204340468217056a081c15984d3023608042fb85d505760aa436d831f17fa1c5439e86bd0b7e3a441608a7717ea02c41298be5192a2dea160c4430bee1404406847911590ace10083db089e181c14282070f6e0c4c00787490576009453b8295083a0acc35e87828577296c2a88ad4856b081c007421783a202340368201042e20d4103831f0cd6298435e8ab5043e2cb210bc20107b6113c3038285040e1edc5308313001e1d245968295156a183c35e82b2821b085c0e8808d040e0432155c96119910aa6124892901ce124c18b88b0821b04340078201055220347ad8b7f153d0aa658385d712e10436100810d083e0b8c17385f106660a5418b82a9106109f613e8cd10b4632c213ec59f0b3a32da11cc3171d25085e0e8806d042e17c45a8421796a220d4086c60702190746046806d042e074447c8c9f0be20c7c0218cc10d7a2c4c3c7873717f107462f8823908860f8c566842b0e2a2ff418f866b1b1209d434587930b82174435e8d4908ba24e432c8029052a1ad4207833d03a21f042068cc883a306f46478cab15f602d43ca841d102a074211cc3e311561c5413a40038a62000a10bc08d00da234c42c88a904fa08e43e181ff163a0aac27584ed05661af43c7895516361b1c47d821712d50ace2158303064908e622188590ece326465485d30b3e07fc57d82ab09d613b4159850104722552159c5f7101a203c7ad88b503d2079c30b80dd030a14843778c8885570acc42c427d8c2208340078955115221642f79049055609f428242aba09217bc007895510b22a5413ec55109d61b14276842084732c6c4cf89a1164103d62a186050a6a023c25f849105b6134407a85148007023c00184bf01f203d411c41d58bae174c587413f8c0a0d9a068cb49062a2cb2048c59101a10236602809100da04fc04681d4845b1cb413e41d583aa0aac2eb82b51672081c20f800f045a087461a422d803a111c2c8831f18222a0c363822d142a01f40c68c12856b0aac2eb81d5167a0c7c3ff85f1182219ac3638c39185e081c620807d07262a142c88c17031a0aea155c04315c109ce2ce82b484cf1f644c4422d8be2259a0eac2071672075418f8bfd0be235242dd85bf1d222a0c6a985d718962f1448c82ac83ab0804570408d81221cdc04640d1831a2852046c13f0122081c10086870eba01b4046822d0bae03444b981d504ce41dc4068f5b0fda09ca133c7ff150107563ff8bbe81a3024409f8201040e01b4046822d089e21ec19a85f704ce03444168a7b0a9e113c43d8207066a0804308831f17fa1c542f8882d0cde325406b8c0d12ce13e4605853d03aa265a068c591087e06340688cf684cf081c3438aa717820c7c38a85f1015e1af464a8c2704a63082116c68714aa2b7411682670be2256421f818d0ba6164450a408d8d0e2c9c59a8aaf14be1ffc2f885f30bae41dc5998967011909ce3ff882d181d099e3ff8ada845b20b456c413f812204fc1164239891e008209fc3e3027e08e460d413f8e2a2ff44bc831f182216ec20186c70dfa04fc3c5867b0f6508b6048806d045a) (ReplayFast.packedGroup 6 0x3d6c5bf8c15186e10fc087835881f3000c3d4907901f22034382826681f317dc05781d701b2251207ac0f510fa03e20a4c72f020610944758313079a179c2f580f9165a2d5409f81d70be62d7209fc52516a103e60e480f50f7216ac4778c3c81eb17dc07a80f912ce0c1c40788b50aea16442cc8c368207000c08188f514b5040e00183cd0bce040c553872f1556000c099caa302e22a42081c003155603fe0018595154503d608e8ef101e903e66168595184903d620d815b05fe03266c18be8817f1bfc0be407f876a10b2037c00305e500b62098d508007081c3088003032a000c037802d0f86336403f80bf0192049a05fc02d000601bc3e18cd90e5e220c1da807f11ae255420a843503ee22a417283691892348406e81a9052a040c437407f800601bc05f802d000607fc4ab806f0f8633640fb88a909d617543978883086a181c27680f50bce150c0ec875f119e01fc1bc40f58bee33441ac8d83030a20344078f5b116a07a406e86ef04fa32dc1ec8616819305240e8402d805a01bc00180bf824e023e4ad81d0805b01bc0018c9f0e5e181c0ff802d12ae220c0b88c990bce150c3af813303fa0ada016cca90007023c01687c102ba000c7d28043075e0ec43b38715063e07dc33583e3034e16fc6648cd30d7a22ac49c87930bee02d47eb825304ca32e2001c0f50bd60be41a8815d005a1f0404781ff03ee069c45585d7087214c426580f90c0a0694001894719a60fc449280bf1b060d6406488ff10220614362847d10c2245c2ae853f0b1103d60ae802d0f82023c66481f7115610e40ff81a701fe03d466940ff8bee360c1ac880d030a3d6c0f480dd0dde1adc2c78cb8815b0a4c056402d811e01bc016815d080a323c62981d100861d9c38a831f03ee19ac1f18afb19321af449c8793016a03fc5a68fd704a60f3c644402d82ba023c01682f90bd607fc57d81f7099603e430281a511562d344a38c99017e360c064880d0d8a3d6c48b813f0b1224bc1fa402d811e05740ff8afb005a23f464c81f711562d346c1880d1eb6252409fc1850346079c21f8c6c805b023c01680f58bce1c4c1cf854301ea4022016c02d02ba323c0ff8afb1272023c0fb8b4d115603fc280880d1eb60d446558d5b030a1bbc1fb8212805b057449c81ff191e023c1a88afb03ee22ac09f8501101a3d6c5a681e901ba00b41fb82130bce1c4c805839e82bb023c18783fb0e721a644c58215006a19ec0ae4215811e02b613f83e4811f01bc47c808f18be3b440e8408f80de23e404780ad02df0a4c66040ad815a3b4461e40ad83fe2c4c056827f17f102b621b83150cae0ed44c2408f993e01be308816f00de081c0ca406f840e05bc037808f02760b6c3b381ff02de069c0fb88ab02be1f0421c8cd3015a321a0afc57319560fe464c8c6d088e08b209dcfa518a5023e0ff816f034e057c38981f7115604ec0478365042a1f0464388490e4a2eec1f58d18842b179c2eb8cab191231b422385970fda0634396881b0742203c29f876b193904ee0b7806f02be179c47e8713073e04ec3e08bbb07d6325445d900901fe3f5c413413b82de01bc0af88fd11ca0ffc0fb88ab127207fc0d38c8f0a0220347ad87ed18da04ec5cd415f83fe05bc0d3806f0be607dc45582150f8210e46698359015a360c0c28c87101a3d6c0f480dd02be2eea10accab1932111c37a8c6d07ae0cb2109c4011911069e58f87c115f505be768806e824f09ac62940f399321f0c668406f840e01ba05ec557177101be0ff861100de1f0405e819518962c7c21b812719a607dc45580ad190e05bc7d283b1063e097466486bd0f1e03cc49c416f8a8216442eb8611032a1f042f98d8302da05f44098811101e1bfc4218861116a157430b847d0a3e05bc2f588d711fe13f4234893882df0e2c64a8bba815b15042c88611032a1bd40c68fa5015a0e82093c1ff0f822c7c30881950ece23f41cf8fa512721af418a878f19920d94643801703ee22aa05ec06f0f8607fc05e8c49163a049c64284550c1608dc3db825d0e4a319c0b78cd108460f0c35e86cb18021e3c275416f8be616442a08d830fe22032093c06f0f8602f40fb8b6903fe2c743f6881b101e3d540b28bb90c16049c66887670846319c42480170e4a34843d9842f0d8e1b9c12b41278c161fb440e87db031a1bd42058c670e4a10ac1ef86c90f6502f603781ff03ee182c1498ba104fe02f4068c46d034e055c068812702de0c7c38a83e30d7a084c2c883250e4a33dc0c6898118ed084e5fa878f197905be62c8c4f0e022f32093c127101a204c4078f5b108621c43f68c7717ae31ec05a81a902fa0d740b740d181a22d441098b2c834f11b41828b0f156a069c0c68591002e33dc5748725063e1c541f1832482fb164431e41758ae62d5c173863d167d055e59c8c13011a1bd461a41279b0631ec4c78bf481a3105c2368b4516ae034459f83b50b6502f60ab81b502f902b6392885a80df07fc2f985730c222bec60d812718da08540ca83d703ee2d241a1840518a6323c1d7876706f60d142de83f9069a02b405e896502ea1cfc12d806e815b1c545ee80ad070e0d8e64a8c88868732ac2228611032a0f5c0dd89f3065a23f4472836517ba0fec0748c8e865b32ac3ca8611032a175c0dd85f30ae632641fc85411b060d6431e816d101a)) (q (ReplayFast.packedGroup 6 0x10940b38005019220347ad81f9017a2c8c07f8bb101f2356c0a482ac81ff253c01840f980122eea05ec0390ffe10940b38baa800b07e43ff83e90022109400480050bd61e9437f80bd17ea360c0be880d101e2fe47ad88b506e21cf42c58185165a17dc6ad827317cd02f621285eb0f4a1bfc19986bd000a07e43ff8011001241e4307880d07e63d6c5918c6503ce06145d5817d125e2ec201cc42502ce00240f1401580220024001801510621ffc0fc8b0f0ba600e44ac8ae1156a2c1c40c85510b22007456a40398012005441881f907d2004421288d706660be4362803915c22ad45bf881f10962b54073844508320c5c14a81ed067a0cfc18282eb089211ac697403980122c7a00ac011084a002400181bb0bae00e43ff81f9017a03fc07c816d1b062034408880f10c222d408187950bea00545968b510046007200acd83101a3d6c2eb8b7f04ce00545e241039b06203c45a85d7020604fc598800f003a2d8414d41039b0620347ad85d716fe099c5e38015802a007207cc0090f7630d465e8307101a3d6c07c40ff801203fc081813f00622dac3ca8b3916a22d7414a8445063a36245a24103a0f220347ad800316fe099c0188103055a356c61e814981ba0614087c58b118e249c2de82f48207002462540ffa0f220347ad80090f7630d407cc11d16ad02f601c81f90ffe0fa4212800311ae001419982f90bd61b143d286ff017a2fd40be8bf9122e25d419a846f0b1610cc0c28359164502f621285eb0f4a1bfc19986bd00721ffc1f48011043e41e4408880f10c222d461a817d017a09cc2ce8356817b308c1b88c3c80730044212800905ba00e41558307101a3d6c5bf80a583f220d201cc0090666235c35e821f125100461008009000609241f48425002200e453740118006002412481f914c2296c3ff80f91b06203c45a881110c220340b68ca7037a298c00880a5153e02f400e801500461e541c940bd800629da052c0090006296c12481f914c21ffc07c80a5030a03fa008c0110006002412481f914c21ffc07c8d83101a106c0de8aad0f2a2a0c05e8a9081ff002400182490ffe03e421280050bd61e9437f817d125e2a9a052cd83101a3d6c1ac8d5b014903e60018aa280230a940018009049207e453083e9089229ac189833501f22a7c556800300222a0a07cc00505f218cc07ac695009d03c63f28bd881db2ef400d402d876a00b2018c5f3006103261839079019103862f985270b2e185a05ec29516cd008e2c885410046185a027c3d708d61e42008c1bd052a03a4107839880133b440088009000602f407a80f1072a036c22d89b1052609fc23a8337009e035c03d871101c214947e38de90a1e03b2070c0db0daa002433c89b1160e30ac63b80e117dd03d605e80110012000c541843701e226c433c8a5b15220ed4149827f153e15dc32b8a7681e3004406a800881db03b40d88792817b004400480bd01aa036c36a86791362306c57d8c6d01c209fc5ee40d58006184406a820c817b004403fc003152901be001820c806316440eb401183f20804008402582563fe40f24011801209fc768800917420024212837f06261ffc008868708be1d743d587c511ce232c0128b1315aa2ad45708305161e00c40738443031a16443cc832f0a2633da012c7ff0d0e01bc5ae8c3d004a05ba037c35102ae01bc59681750e6a087a037c2ff00dd01d63718631110e1e32037cbd717ea1bd456a403196fe206c22181bd05fe0d9c3e840158be62672008c201000629840048687154e296c21287ff15461bd40be8a910dfe00c2004c009000602f44d8801100361cbc0728957003a036c36a8955110603844ad807480233b442f980bd001226c44ab85d701ca004446b824109d6179c292830706a6335a008c0bd001226c44ab80db0daa0394001857712aa41e440688470022312465480e1052a10dc4418b9905dd00462f980bd01ca00244d889570f8616642ca81d71932005449e40099da202f4037868b209219842f781c1039222a407280030012006c00e872f002232a46248305082601fa008c8a901ca0d443e189551836154400884ea801301bc05e88a901ca002446b84eb0a4a17540788ca9189202e440c80a902f60d4a078c7c30b32206460d4009801202f4001857700de10c42f788a91952005c1938882801302f40379049115203943e1855712aa25a460d8c6d0aa2207c073844309d6212c19582390daa0022037c0bd00dd0396001851881c310f419f841b037641e40578295062e20344098b67108e210c2db87970f3208e417682b101ba03840728211048603b4078818502b102f60fc88f5089e03d47d88b2301f2113c07a80031f62007407f80bd190903fe2ab8b8e81f303d407c83d106d503e607c8ab5000603d400e8b690b2a0f0c5ab40f9889e03d47d88bb901f203d400188d7003a10942cc83cd0786174408180ff062623aa081c95910322b8207fc595186a009465e40f9800603d452d8003003a2aac1e180fe81eb3b4407a80f911ea2ad207cc0f901ea040c08788f51639043e00183050aae043c3a98920821f2b845898ad503be15442f58b0681f33b4439780f5020623d41e68ab515c217442f385eb0546256440c40f59da2040c0a483cd0b7a179c2f580f5168a2da40b88b5681eb175c0e4800301ea03e409c8817101a) (ReplayFast.packedGroup 6 0x3e0048005000618440f0800f032a00741818fa4803b0014007800918a618440ca8043007100560048005127a17c4629400f8012003c0f080d4801f06f4004800500060394093842b001e147c292895b09d602340e888d70bd6039c4aa8337064e220c0618396801f002400281270ece000c03784eb0baa003c21c80f3002a255c04f808f11062554048801c802b00240728005016202e403e400f801201bc27585d5000a049c3b3800301ca00940478059001e20bc40c8014811f002400281270d161c3c82481c109d610ac07282a50aa222bc1308d49011a0a7c55c88c5194901be00480e5000a049c46b895500de255c0bc82a70152036403ec95b011901be0048955000a049c3b380f301ca00c404740598012255201cc0031fe100960018ca10013002403785f1004a00e40fc831f0e2a010c02c8767000601f40078b610d7a2ad45ab8b510162094c5a78c95164501f6004806f0be2009401c81f9063e2ff42df85bb0e2a010c1ee807d089621ec18987931fae04fc55a8b2d1aa630ca03ec06f00120f74002810d04d101be0128059014900e6012800303f22982012c00900de0f745fe831f0e2a17c42df807d0fba02fc3c98fd702420024037831f0be200e403e87dd0e2a0f7402c80bf0f263f5c20f844b08de0c4c0218bfd0b7e16ec2de85f7004a2c7c56a8b07088e02cc6a9897c804b17dc463851d030a037461980251f8e2fba03ec009007201bc5fe85d10be20c7c2fb80590ece00140e8810d011a2dfc40e87db017e2c6c363807d018e20642928cc9197a31dc2a0818d0e5a15fa063c00900de0c7c002810d017e1b1c58d81d10e2a0f743b385910db61e4c10c81bf175500e6004806f07ba00e4001804300b21f742f8831f153e2ff42df85bb0e2a1e4c7eb85f7155a1a0c223880d1eb6121c28e4039800600240378059063e1d9c00281d1021a023422180bf16361b1c03e80390c2a2ab45518a91120625ea01cc009000601bc002810d017e2c6c18f86c700fa07445fe85d10ece00e205fc3dd04d101be02c80090ece0014001824904020f6c05f892905c60dac00e849300de023205fc0590012000c12482011062001483c880d1eb62dfc04682a903c502f630289270dd608d202cc009083e113c06583db050a016422783db12f21a1c134406f83aa0d4c40c405980b22c6c0f890510aca234439d40599da2002400183db050a00140868335089e032c20f83cd0c1641442b285eb0f6e1b843738cc50b721b4c1178a0480732a8c54889030b220af2004c009000a07e459f4023967e004606d86ed00d900260028003084a0024008802311ae007401c8591032e080400286fb10322b7c046403980221d740028976804700440118005084a2be45c4402384020024002808d16fe206c407800515d241e45e64011800a1ef47688009000a000c046801111ae007462c85250baa20642c8859912ed00460048005011a2dfc40d880f0f7a004483c88f515d10056768808c802300145e64009800a000c5444005800a002400180151272003c47c85f311ae18440ca88fd1822004420380230b22150402c87c11992149401c8617034e22cc45a85ef0d1641247ad88950dca1bfc363855b08fe07d465c88ab0d261fb4027830480b300240028003002a24e400788f90be60044308819511fa008c2c888d7127a00e40d3868b0dfe17bc19090491956101c60886530c2e059445981f5054e3d6c4558969059e0b0c156815f08a2037426640398f9e360a00ac009000a00544558059007200440048005002a22ac20c8611032a175c83c8811101e214c45a80bd0f2a1f042fa806f18da0cfc2208763052a306c05f893d03ae2ef447c83f901c21c4c1b140bf800a0024636833f0bae00443088195018e008c0b682731912325437f8b430012184400281950022175c063802304e632241f5869f0f2231542f582f9017e1b141d4896f111d031e00880090c2200140ca80030e26067464a80e1191102fe22b801100121844002819507d6000c1cf87a100461bfc139817d1912006c04983a90ec20bdc10b406f817a1f0400880390012001400a88ab054a000c0cd845300de24f455f8ad30aee05da05ec01120f2203c43880390012001400a88ab19560c6c0168c870336114c0378cc90a4a2ebc1f0406f80121844002819507d60be42f5836504aa008c23587410d8a23e405f87a080b307d40d340358b2223e200cc67f075900562fb80090c2200140ca8011002a10c4345904911ca198435e8023007200643e08035191e016405982531aae322201ac0090c2200140ca83eb11ca000c36280350d2a03d40af806e803300243088005032a00e41f580150862239401190490d7a1a2c3838351054a006400885f7000632ac18d8439017a09846a48cc90992149405982530aa225f465c8c4b01ba024c34f83a9115a1e441a5888e817b0fac824868b0cc210c436280350d2a03d406388db00df25bc00d4039801200145dd87c11735008e002800919321f04669401583c21844002806e80230014004800312bd00161008005084a00540b38ac4800b109400a81670896004401c83e90ffe07e4573836b0626001405e8b2d17ea05b4064880f116a2044430880d1eb6175c0dd80090bee2df43ca8d5b055a2fbc0c280dd0046043c5fc40bd802200e41f4836b0ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x10d420b846710de034c0688cc081a73d6c06387ed00d9034606380cb995e06ac1b740c983f6031a05acc8f18ee331c3b3800b018e07ec5a887bf0aae33240128cc080db07ec5a8403180da29840fd803080db00c41058a95016a2ab403687bf155501b600e8a5b016a2ab43ca8a9508720324018806d15220ed44208aa7019632bc55182290dfe03448178a7681a30ed419f81dd0bb60a2c226802c8197032405a8aad00da2a4454a83b510822a9c00e8a5b0bfa10e40c281ab03ce0dbc40d8a6d154501b600e8a5b016a2ab406481bd122a0f5c0368aa311ca23f41b283fd07f629dc54f868301d220345378a831eb6250c495406d87ae00c42f1801d14b602d455680c91b0620347ad8d5b055a061406e804f14ee29bc03680cb1506419412680df1255032e00e8a5b016a2ab43ca8a9508720324018829503a60342027c3d70dca0684319873f0032013a05aca95019200c405a8aa701962aac512906904062a4452d83b501aa00c418783fb0806178c14c80e50f4d032e05a8aa7019200c400e8a5b0e5e009409940b58062180c54a80c9003a296c0658aab0776155c2ca8a911546178c0a98621078e1d2c3a2861d14ee035407b86e30c722a7c25e839b01a613d433180b50ade06d46b540d594ee2a5421c80ed0061032e00e8a5b0062180c0648a251522212437a872515461edc1fd88e48193032406a8aad0196002a06ac0310016082c54a84390406296c07180d51556178c21588750f4e1c84387883715462a441b983b9154e039453b80ed8aee195c06840e589da23ea064c0c91529038e018800b01b7178c53840d58016339401840d184be2a7a065c0310f7e339455540c9841600c205fc20b191d02e606480b903f62cb205cc0bf17ba10e405c8ad5082e2fe42fd80c9041229dc06d8bd707ae034419d833701961144126800b0bc603544068f5b0fea079c070c0dd030a0d041d380df87fa0bd43ce40d582b6360c06a40db882e03243f6881b101e056c12f8bee81a329dc5ee8439019228941eb8c0319ca002c5bd80d11036203c6c1830701ab2fd41b28bee81a317ec3fa819903ce03747208bc48197339406440bf8416032205cc01d040a0322059c2c11149029e1fe8992814b12e4023849a803f1dfc068400f8aaa184a005c00b014e2cfa005c0b918a6032c0058c5f003e319c0078c5d016600962a185e30bfe21e40ec875f0b9e1acc3848ffa801f032c2f1801f18ce002c62f85ff01aa2a240528ae90172314c20b84390bb60094634872f189e0ee430e851f017e301418c80e708ce22c44388bcd101e235c00740bf8172007c0128ed118d1009663387bf18a5007e06580d51512029457480b918a6009440d880f17c6007a012c0cb0016317c0128bcd017e31a46ad818501b324bc04f40bf8172314c06a8a890016317c21c906913162eb4602402581aa2a2405c8c53014a2ba4065800b18be097c62c8be3101a211c21c802518d241a423b8c050daa02fa012c0d5151202e46298439014a2ba4065800b18be097c62c8be3101e21c42e683b306362044430881311121ff405885dd0bfe356c0c285e3195e053c5438c5d0a3e315c23f8bc3025e139435e80730b6a1e840dc86ff0049002e06a8a890172314c21c80a515d2032c4e085fb01b231a406d81990fea1fb40f38c0501ba037c0718c4f030a0624300845104be31645f180b11026203c3fe88710f7e319c1eb857101c22f3418d85cd0bc6053c543851f18ae04bc03b800b07810386602845101960a5c608809f0c7e096206dc0b918a6035454480a515d2206c4078be318b2097c06540d98bf6035454480b918a6029457480cb0c06036440d880f17c6316440280a515d2206c4078be318b214bc06540d981aa2a2408e897e81ab0824065401f84be3162001c003003d034600186ae819f000c2d340cb80063182064c00317f5031e0018cc28187000c54c40bf81ce08e205cc00304163182059c7bf18d1029e00181fb18c10296001820318c1027604e8131108902460068784811f023c048409f8bc61b92048c4591d65023e3989060811b197c14086a480eb0fac03a407f8e2640241cf407d836e1e4a037c0030406033a036c3131c3e15da01cc0391951019615c87ca80b3176460c404380863b6c3bb8efa80871dd43b98ed880730c6c6004035849a388a017c003005e2aa2018c003155100960b2856080470c6421b88d916ed0076101801580060582008c003019d003e5f18c5880131bb422c87ee800b109c1e5828d05820d144528c750461000e3088005001200440ca8003008604ea001c005001e002400888ab00da18440ca8003002a1f044848fa5034e0ec43b3831f0bae105c6648cd30d7a056c1c980b11026203c44488b509d216c45de80350c2d0056002800f00120044455806d08ae18440ca8c53075e1c5418f85bb0b7e0f8c00a8c1103860a5c0838b79069207cc08084cd03260b3c05340158012004457d8005003a18440ca801518a61d9c64c800f115601b40018939006203b200ec00900fd00460078005002200744d88043167d004601280230be20c7c38a873707c601940018009004a008c38a801107c609d400d873717fa16ec41687670be23b440684023801e00140114025801e002400288a912b601b200ec00f001226c44544011801e002400280111691) (ReplayFast.packedGroup 6 0x5dc0bc8297085e067a006c01102fa05dc0bc842f11ca21d40c94009802205f410180d502220c4c02080ef01ae003467080a30012054402582d30326186c472811101aa0104008817d040603bc0a88bab19c20c4c06b800d014600240c9804b05a6143c2858e19009201343008b190b4a40b436686c70b9e1bfc3e5854d032e04dc00580d9171e08a456240d9973a2e4c08080c301b1065e48b819397362eec3df8bb88097035402081110022080c077831301ae00340518e19009610bc16b40ef84be0042020c011040604440778041012a1c2c00641899c5e38ac0af8e30824b04fc5d540ef862605f40088203024a05e40a88177052e0444297800d1a820fec2d281890c02046430d8193205a1b340ca830b0a3a209c13180ef0d0a15ac2c28bab003604fc6de41958a121f2c31f4193862605f40bb8179052e00441018111001a35041fd87a682a305440084125802205f41018d95024a0444189817702f238b40c48e2f00de38aa0c4c29709e6067c00683fb1a8106066fd8df902be37ca0bec20b002102863008ebb01422b5a0bdc93f195105e67d68b9a82ef0ad45cd4167819e3e440b340f38a660052019c0f3006500162288004829b1bc40a64175838e07140434171808e03220b7c047092e177c69f416d893e12220b3c49f0909033e24f80ce80df12a40374161895601ba0afc4a700dd01de03b806e82bb148c037415b8b4201ba0acc4a300dd055e240806e8293166c037413f8b2601ba09ec4b300dd04ce256806e81c7137c09940c78ce6031a059c3cb0165018603080e281b732041f340a58cba0292001c0db000504ee3388002826f339400141338376086a015c02b003504c6250806e824f01d419c41238f4e04f43d041218e6624b208ec53311862a1a087ce7b1dda15e477a410d8c3a0052084c5e10029041e300801481e30b4436940ed81da03c2081c67b1fae10bc47d86f30f4904065ca8abb02da2e0a07fc2b3052102d626c806c805f237c05a84988007000c01740bf898602fc03740e9851e01ba061c47f00dd0016083800480df01bc644820b040e030a037c01504be005407480750062040c639806d00de005407f8153197103fe0378cb901fe32dc03a8101002a117c22a8671001604dc6118be50776247a081c417086a03fc65b83b902060c642338871101e2f8c03641038202308a07fc0f901ee2c04080801501fe2894639807508be04dc54d806d17c6203c438802d19ca315a080ced101ff32e4037c01500de03e612f801481ef080c00a406f80de1efc65b40f5816201b2037c7ab03f608245a7806f006103ce2de85c281e3295c7e38ae481db042444040d99cba1eb472f406f80da32e40378ce5001604445808be3101a203c7ad88710332308c5d18d5b030a178c22f83eb01a631cc3f6802d003603647bd40e984062c02064c4991a12125a061c0110185031e3f5861e806b114401a40158006005205fc0bf0192031c6de40e5852240d414340e38cee3fb2070cfc701e202bc57b40df86321efc62540138f4a1e9c009872281ab07ec0fb801481a30f246b440c9817e031c2568dbe818f12c42578f32817f36ec79584b31e5902d633383a480eb0824001406d818e035410480bf198201d4063806d0016323c66387bf1992032463b80b5197a0dcc5a8845b0ce10326063806d10e6002a05fc031191e01d466380e3018e01b40058203160e323c35380b5197a176c2f1842b0176036c0fd88750f4e147c3878b511856039c18c88b101ca2fba03ac0c701a201b61a8806d017e031a036c00b018e0824063803104062c1c0368cc1019207ec5a8843901c2331c03a8ba701d232f46c1880d1eb62ddc3fa8c2b01ba0b8406f40e9818e289466480ed18560c6407440ed91fa037a074c795087206ec0cc881b11fa20fc5f780af05d103860368cc1018e07ec5a8803108260eec3df802319923b4461540c980da3304063845f04062c1c63b83b500ea331c05a8123197901b6063806d01c2032466383bb018e117c1018b07082610e42338871101e360c65e80b5071a038e3df8cc881c30324063803106360c645f78c2b01c2332422c84e281c31efc66340c980ea0ed40648c7681bf2fbc20b80c703920444057831b01ae07ec5a88ba707aa031c2f18a25199201d4069881b101e360c0e58cbd06be0d6c45d87131bda09ec6f040d3849a11446ad80e10559032606380df018e0324068cce5001503260d180c70bfe1d0478b8cbd070607ec5a88a251992360c4068f5b055a031c0fd8b51174e093461580e7019101d606380d30016178c0fd8b5101aa323c21c80750196080c1048cbd160e00c46c180d1101e31dc43881a30b9a03a203ac07518ee0f5c0714075818e080c5838cc101aa07ec5a880d3001601d437a8cbc81c7035464780d30016104c06381fb16a233041048031004630ac1018b070872178c5128cc901c632f46c1880d101e3d6c4388d5b0b9a0614074c04f17dd038e0638a25199210e447288fd07fa2fbc2e6886f04562e9a06fc203160d035610580c681a7339406340d1818e360c114880f0dfe21c48178bef1c1a032203acc8f160e037c03a80d2819308240184075818e035400580c916a20824068803119820c644ca8c2b174e332403a906081ab0f8c06a40df87660ed400580d5974e060438d8bd081a7)) (q (ReplayFast.packedGroup 6 0x16c0db811f00ea15cc2c588c70a561a141d1839d0b92031c06280691e15031e14e879f05960c32062c29d05ee031473f4069853a025c034805f1c5e0bdc77680c5848e05f2034c3811cc600f40aa8191100e3f441368675041e3ab40348f3881533c7402dc0a900b606bc05488c70b7a06fc25d810c815306bc2c58021018a02a2057c0af02660802057cf2d02623c7a054c1b3011206bc010800100ae231c2de81fd036e03dc03a81bf0ae6043405784d3012202a42a9815f1d1e3c346fd8ecb070a2a3c0588aee815f06bc46385bd037e04340d3806c81533c7c7808e870c5e3b0a047c26f1a360ef41e28ea8811339640af8e6480cb2f740578afa8043001c0d38007021206fc0864007810a0224049808f004201940db80070f221cf43c9800101ee047c03a809f026e035c837884d039d023e0d7854a807f193c7858e8d018e3b22014c6491e023a1c0638ec2800f06bc0df80650242053c0d28093011206cc0648001010a06dc07b80d5023e01d405386950052133c4608947004206fc09080a70d2a00a415084cf128e0a0414180ad0b161e041be834f011e1a3404e810508ba001c77982470aed001e140878106fa0a0c03981c30aee3b5474f8101000e00fc0768dea811f162c3c087a0800f023c73c8e49000e3b9a032c093035e07ec0548093011206cc0648085035e03dc08f8075118e152c1258065004102a60a781b30126022404281af036e03dc06a811f00ea0d1c03680db03f604b406481fd004204ec28f807300ca00c41138427111608ec16b8ceb06fa02a40a283130dfe0fbc09787fb040e04d45ab420782b6016209dc1fd01862d5c02084e1041212f40a28227084e33ac1f78031026b039c61a412d819207f40fd80210a3e01cc0328227084e222c11d82d719d60514137818916d200c466880e70bb230741038ae281b702140448347004206dc0d9814f0126032400081af01ee035408f807500e604d40e381a50a3e06fc0fd84d100ca173c11384270a920ddc20188fb0276162c17a86850a3a0a2406e81050626036c5b48031025a17f4671413580da021404483470042071c0db81b3029e069428f8093019207f400081af01ee035408f807500e606fc2b981fb09a2173c2a48065044e109c1bb840311f604ec336858b05ea1a1428e828901ba04d408283130412036c1058b570186056c7628f051d12202472d420b806204b405885fd163d019606b884d0aee0192104c2090efa35aa104cdff0ef637ba103c2890626081c0978aa117fd081e054823b0271081619182fc84070544077420182b2057c78d41ff837e05742c241fd8a8607b20fdc15d0b1507e603a833a83ef3bac0988ee280f7196c03d878c83eb32640f9c0c300d9056678e8f2b02b23cca0f8cb95027e2e5a00acf9f002905c60b88014806700cc00a416f82de00520f6c89300290286050801483d3089400a402f805e00520f2d02d0029078e2638014823b047400a402b80560052064c0c9002907867f480148197032c00a4025804a005204fc09f002905160a2801483bf20dc00a41dd90ea00520ecc7590029075e3bc801483ab1c2c00a409b813600520e9c3890029074650f8014817702ec00a41cb997600520e2cccf0029070e817801482a7054c00a41c19d2a00520dfc5ff002906f62ef80148377180c00a41b58a7200520d4c5370029069e2978014834b186c00a41a18c3200520b0c1a11dce05846d441a1827a057c6d1419f802a0f1c358899880b7016c00a40e9898203a20ceca870029065e05386a083273b8c776806f1b49006609e8eee80270c8c6a240018346005403a8193032e053c6c480190002004c105861b0a5e18144668065085e40b43d388fb0de224b2032c3370021004e0d18015029e362400c820b0c3614bc03a819301ee233400984bd109a019419d864b01d101960a780150a5e186c0c988cd0002068c6c480190021004e00a814f1b12186c0d181970c0a0014217824b0f4e16243a388fa8003068c00a814f1b120064105861b0a5e01d40c9831300ca000418980f7097a05f442688028003114400088b9052e10bc0094065862600540a7861b0a5e01d40d18197041618142bb8001085e40b43d388fb0de201920cdc1510061065e3a7858a832b3a7c77f8efd1ca219a476f414f802a18140a74193834604520bec1770061006635483d3014e057400c86a082bb029c35540f18cca03c2020cf3500823c820a8c15d00d9047e105801482231a3c00a400d87fe0fec006830882032fcc74f400d8a1e0032077c0750061029e00a86590cb61a3a051c17b0061023e74f82831b3d012e31a86291a92048a024c5e3002901060af8f3c806f030c2ae40119dde3b8c0af8eec801b0fec7e5400982a2004429981510626002401b801102fa0444006817702f20a5c30d80490082346c05382d507f6091a024c2970c02143c36783fb12da06548164041852e0c2c1848a6911ed0036008817d001201040068bab011e3ee40518049009601b406cc0c31b69028e06c8db302be36fa047c17902ee004408883130d52339c16c808f1fce028c09f801b0b16036407785530356366a077cdb9100236da06cc11f00de37ca051c31302ee0b647f381790d52023c67380a3023e37e2051cdc910023732025c11f02c237da024cdff023e371a020c3130a5e) (ReplayFast.packedGroup 6 0x2c41838bdd02ca1a4400580d102f100be3ae807501ee00a406a811f011a006c3be876507662c7c655846508c611841dd8bbb00160d1432680030856334c2a08cf701f606141ba82270c4a06e419b800e805300cc3be87710eca1dec1d981bb0eba02ec01487b302263d3c06681e301b500a602480d50eba353c47480291e9a05340e087a703ae06740088051005e25345e74029809200a2019c77d0ef61d7408f8ed100ea377c0248153066e15dc77d8029833a0572013c075018900766bb8d75027a33b2008c0870352018c01380e900220c4c04381a9034a047c00e81b7035e035401980291d1a119401f80410f261e4401d8b9b169206346368035009e15da020c01101d206dc0198465023e32a401480e9036e04c4019403f81d206dc0198465023e00fc3c98f390ee232a201fc11f01d206dc0198465035e3a3406a8b49031a31b40c589f315f606a40188e6302aa01cc28f86ff007e326431e816b008232a41df8ba110be218c655826d046602ac09440418ef63ca40d381f4807f047c07481b7006611940d78e8d01aa2d240c68c6d0bf62bec0d4803100820c4c0f6853f007e32a43bd8f29034e01b405880e30302206c048814516ee387c60d403f81d206dc45d402981d206dc01980d5035e047c04381a1004e00440d48089027e052423281250af200fc096804300b601046548c990e3603ac38b800b06b601140af8b9b011e00a2022c0e9036e00cc1898eaf1a36011411f823d00f203f476582a5010a120c122818880b7047c330819f00b6017c2358ca880bf18cc45d8fd880b7047c64c4043823e1e4c2b78c9a807f047c5a4818d18d900ee3588042804f06cc074401181d206dc01981b3004e3ccc013805b010e004408f81a9003604fc07481a91e3e00ec757835b00d620ac7c78fdf007d00ee78f803d01d2346c0418279008a3b2c79e81f914d201f4108864f058e0624033818101320494270805e804f0ecc04381a9023e006c0748011004e02240a4815f00763aa468d808304f20114790807d00ce00a201dc0870352047c00d813f01d21f241ad803b10563e3c0b98155007f06bc0924027823e03a40088e63007e3ab410787c9104a07bc7b08f1d007a03a430f8ec9028609bc0c0812705ee062404c8026807f3c741d980e90022021c0d48d1b010609e4022804100fa019c098803e811b2da45a487bf16d5022e6e2806f1e7501f603a809480d3041c0f0404791fa1b4a00fc0310766047c1f183d701ee2e6c0058b8f158a104c677400f801e012400f40438cc2053200fc51f0191003e0db800f0366011c00f80f30085011e02184b71dd5010e02181a71dd5010e0db807d00d206cc023816f092e15142b184991f4600840d9837d0c523a7c0078e4b0a5a1d5c1c0819500860d84633407d80ea047c010817c80d30044007c075023e05d4045800f00fa01a2007c08b036e06cc0d78e4b021e3bac33e815d02e21e04046875d04ee3a7c049809b1122003c73d409b80763e8477940939db2003c73b408b89763bac25c81af1dc612e40b08eed0aa600f425d808b012601d400e81b70136191c0b6887f114e033c32c81c50efa1dbc05a409b9dc600f42a98eeb021e19f403a86a30eba026c0b380a109b6379a04dc55309a604240e281e30b8a13fc0a08e9f0076059a03ec0750a3e047c25c80a50cba01f404d86ab02fb006c0d7810e82eb008400d40698a3e01a20b0c1b31c95007e77b8ee51df23b5c00f8e4c823b0124466410b823e0cec0b040b78eaa114474580b7023a042a0b8c4bb19cd058e0ae80cd111905867e38de682b3030c78240b58cba196c7838659016a3c62089c04902261e9a007c155001e3bca09dc439116d04d608f813380ea006a098c77b1e6504b679d8f2702be3d02092ce8f02be3a1a050ce19014104860fe8115035a03a208ec7550d021d4437c83a682270fec74d4105844232aa03ec0f9008e18dc42784990e2e01f2080c1c31fae0442076c6590d4a070c6a440c5866e15dc062405f80be05543d8848a81b719ec7eb809f019a143c08e401980323bb2066c67b032d006600c8da48193041c08640c78da60afc12340c582c23ba477d806f1b5502be78e85811d0d02a607b8844810f02bc0ac406983ee3bb202ecf371e4601bc6e0405380a6021c02e867d1b8a0a0c19480750042047c19d801b11fa0492029c08700ba19ec33e806f1e8a3c9c4358dfd00a63adc03480870cfa01740378f2710d637f40298eb70cf63d140ed80a91e861ab43288223055e1b02054c1bd020e19f44358dfd1afe18cc03a88d5059a1e9401882c50226142c71c40538cfa0174043806f1e4e19ec029827b06020bc43548427111a074410e40878cfa3cea034c4d309e23d0c3288223055e20a446486c280c7047c00d405d8cf601d402e81d70335017633e8f3080b70224735403380663c3202bc1bf019a160c0e382de80673c040af8f0a8043015c03a8021008e06cc02d81af0066015a02dc171174a0752019c4b70065015e02b805d00b606bc0db8e8d070a3c2a02bc05b00ae3b2202ec05700b63b2402d81af1d1a02a40d981fd00ba000407c806d018631ea02ec063042202a402d81af036615cc2a58087012e398c01e805c80af00840d78069031e10a401081af00ae03cc0004069835e008402b81b302c6000404381750152))) (q (q (ReplayFast.packedGroup 6 0x340e981331da232a403680d5027602341018417012a0054406880f00e63d6c43887ed0fd2119c6428185076606e40bf8bb9049a02dc8324015810e02545508082801b04cc00381d30406035400680f7037a0324062876708461af4007801516762d4c5a08ab70f1e0254597880f02a621c40168032802b001c007849d001a03dc06285fb002a30b462d8089002e028c63c815301610056003800f001a03dc06280150162021c0a98aeb002e2bd200ac5fb000e003c24e800d01ee031401d80a302a602240198017180d003e07b80c5169601b40558018801b03dc062808d1952002658e8c490112033c03640078036001c06580f701f2047c00a80310076003c18980ad019a074c004806901f222ec47287131a32010c1ff800d02021bdc44e888e801f005407c806901ee047c018803b026603540e98009005e007c008800f0e2e159c2b18fa302de126403c81f90372034c1278fd2805f047c10180f700da00d406e8031010a00bc04187fb101e0aec5588447007d00be029802f073d00fe07b803100da02143fc87fb1eb6203c3f687e906da06146f3807500f203441388067007d00d6018807f0ff6203c55880990575005607c806d011e03e407b8085017e379c07c80f7017e02140e982030012047c03c81f9073e1af445d88e51fae0a0c13883fb07fe0c4406e807f00aa22843fd400783d2006c07c80f7010a01040048203002a00d405f805f00ca001c041805d018600846c6400781ee021423280c7000e362a032c01b01f203dc01a80bf002a0214029405f81f2080c07b8035017e00540428041023e04cc047804700ba014c041405d8ff6203c04a8b0e808307a408f8041026603e400a80f700da02140188c99008f04fc0618df68083047c05c80f9002a03dc04280310042015200dc1e901f2017c004804700821e4400d8695013d009e0458f268037010407b80090f2201ec352862d0f1a1bfc08f813711fa013c64c801b02661504013404181f2017403781c3013e0194020406f801200542968aa480bb03e402e805f91fa005202ec0e90f02070a02acd8f00a737cc0378df8808f035407b827f008d014604987ed1825011e47e80f903d2005404f8053008e027c34a8baa808f027c0f480f9002a04dc029867d023e070c028804f003604cc02381f3015d011e04f81e901f200540298695023e06bc02380b3024e064a029c00900a5011e0f481af013e0024023832304a1011e0f480f9026e06ac0d7811f002a00140e1809f00a2013c00d8133027e304400480470326119478540478dd618cc0a582c9109a01540408009008e014e0208790808f014c02e87ad171e2c9456386f51715006e31980f9023e3624010892f0e7a35f432080e90b96017c34a86550036064c09382fb008d02e6079814e811f023c05c4025809202ec0ce802481a707e4479807880eb03bc03a810a81a301d410240a980ea02a2067c90d01dd024603a8090819b05dc07740c7856a03ba062c17b01dd030607a80ee80ef01dc077402b80ea00aa05fcfc701dd02d606f80ee8047008c0774039807203ba059cfad01dd02c603a8138815b030407740ab92a203ba052c23301dd028e4be80ee81432174077409b928203ba04cc69101dd02565f180ee81272ddc077408f863603ba044c0e701dd021e05880ee810b01d406b4083825e03ba03fc12b01dd01f608c80ee80f301d419b401981de307400c80e7088616a200cc07501de028c2f28c1c801f003c00c4071820e3fec0ae806b82420042033c1ab066206cc03840658f020572022c3d30089012e024804a80c70124091405f8b7a040a02dc44710a901660de8d4a80a30124190404f809222fa023c661018d011602480d28087012403f403180ea038401840418e7a004201fc3d30c9606e2012c025015a058c01081d901d100ee03a811f1da20cdc2bb80f701ae379a019c0750a3e2bd460a80a3168e1db4549401f80121e4a00ac00903b6045c3c94009802a00240db80be8013069c03a83eb07ae00c40368009003d00be083868d0cc6011c3e64027972a2e0c0f888331575006e00480ee800701d40018030802b1e1c1f580f901da0442002c0490191000e601831b195500060008005004a0004768800500021d743bd87650efa000c3a18749023e012405d802101e6069c0b188cd004e23ec45f4003837e1ecc7a7816303c602ec06d81128003006c002877d0ee21dec3ae83b3000200cc08f8c6d009201d407b83b701aa00c457d8b9b00160084046811b0006005464c86610e1e00ec60d802917ba0194294880d1eb6356c0c2819d01f207ec017403b993206fc086851f0332206c0ce80f900da07d405880588067047c655402f81ae37fa014c6c70646089c07f80e480030014024819d0001006e00281bf0eba0ecc22f846507721efc1dd807501ee2eec643800b00622c7c0248001034603541a28015021a06d4312808d0d7a147c036876d18950016014800500360ee43df8c868037047c01480050eba31b464f83b701aa002c046876706e63262002c029023e01243be87650eba0ecc03a80f701aa00c400d808d005e1efc2238afb006600140058b9b01a6206c4078307006b03e40364005868a193400a842b000a02cc64c82c119ee0614312858d037100ce60d819901ce206c0ce80f9101e05440368501039a) (ReplayFast.packedGroup 5 0x47c003808c8003001407b80010006047c57d87bf163e0094768813515c2022401183ed082207ac0ef8304800700240f480f9023e080c001800b000a10e40008ed100da02b432b80cf01122f12005c1c9006200ea001c00d001602b40668003191e2f74280880d1eb6001c6ad8185055a03740228c6d031a02f4099400b800e00140e48031040632ac04c8089088e0214000806d13e62f7460d8501101a204c7ad88e110ae1ff46ad8083030a01dc5cd804518da06340c387270266029402d81fb1072082403083df07220cfc005400d800a10e4006800f000201b432b8c02801f1efc002400d800a1efc001400981f2047c0f48009009e001c0028163004a01b40158087029200447b58df8801300140f48009054a01b4043804f0d8e00340078021036606dc0d7894d026a00046f78e571e0a3a1407880a9007a055c0c581551d4a025c3e9820f0c45003e0028007009e10bc0f28df91ed603a400086a902ba065c78583d307be009c83d8071020a327a006c005000e05240ad81351932150c0ff8017022a06c41044009801210bc0ee8153001a0144012802a801b206c407809500d900260028417087210bc004800d00da1efc02781e503a6177404380950d7a1b1c366870d04062034409880f04ae3d6c444887109d2119c2d880b5177617b431f80dd00250036000800480130014024806d0f7e013c064819d010e025466986bd0a3e204c0618558800b002409a8007023e32a40078005034e002408f800d01e6001c08e80d5011a058c00a400f800a069c007806c802b03cc008400f887217ec00c84170036005400280f30bba02544068811101e3d6c43088710bda079c03e818508ce0ecc0dc8165001e04fc2a08036803700140d3800d01e6047400a806d001e04fc06c4015800e03545b4800501e6006400a813f001d006607b801a802b00140d3806d023e01cc2fd801d003200140d380f3001a03dc0d781b70c6e001c00a8c9b06aa011c7448085013a02440c682e118dd005600280f30a3e0054007846502b10076002851f000e03140508c48803300140d380c0801f00340038cd0801307a407b8007003207ec0ff80d5032e18d433f86a9014e058c07c8203001a012c031824b0d7a047c0468021036205a401483130012003a00dc0071639006607c800d00420474074400d800e2ee40e9800d000e150c0ff80f903a2231c03581af003a01640d58fa30396051c3428182802f150c0de81d1118e01ac0268056801b03e408f8007026600347688767002e0c4c01c842f009e0794366870d0c7e11cc0468ca919c6002c4ca8bb9071e321200bc007002e03dc58e4017800e)) (q (ReplayFast.packedGroup 1 0x408f8b490002000c07b8ab4800703e4000806d010e02544078871000a2d140018153007500160028001082e000c21a83b908ce3b4404d40038002) (ReplayFast.packedGroup 0 0x1aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29420 : (runProg 6 (evenMask 217) (s29420,get4 s29420 0) p29420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h20 h35 h56 h64 h76 h80 h99 h103 h108 h120 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4554,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7019 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3639,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1031,Z4819,Z1031,Z1031⟩,⟨Z1724,Z5699,Z1724,Z1724⟩,⟨(R u113 Z2612 113),Z7341,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4010,Z340,Z340⟩,⟨Z1187,(R (R Z5153 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1973,Z6062,Z1973,Z1973⟩,⟨Z2962,(R (R Z7688 u35 35) u99 99),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z501 76),(R Z4310 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1360,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2215 u35 35),(R Z6638 u108 108),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R (R Z4658 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),Z5545,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z7116,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z4873,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1829,Z5740,Z1829,Z1829⟩,⟨(R Z2675 u120 120),Z7508,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z366,Z4122,Z366,Z366⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5203 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2041,Z6154,Z2041,Z2041⟩,⟨(R u126 Z2991 126),(R (R Z7736 u35 35) u99 99),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u76 Z547 76),Z4359,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1403,(R Z5375 u20 20),Z1403,Z1403⟩,⟨Z2256,(R Z6799 u108 108),Z2256,Z2256⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3530,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4696 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1566 29),Z5576,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R (R Z7206 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1127,(R Z5081 u20 20),Z1127,Z1127⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5803 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7579 u35 35) u99 99),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4176 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1260 29),Z5244,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),(R (R Z6367 u35 35) u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3035,(R (R Z7785 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4453 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5425,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),(R (R Z6852 u35 35) u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,(R (R Z4780 u56 56) u120 120),Z985,Z985⟩,⟨(R u64 Z1613 64),(R (R Z5643 u56 56) u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2553 113),(R (R Z7257 u35 35) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z303,Z3880,Z303,Z303⟩,⟨Z1148,(R (R Z5111 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1943,Z5867,Z1943,Z1943⟩,⟨(R u103 Z2827 103),Z7641,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4240 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5302,Z1327,Z1327⟩,⟨Z2161,Z6494,Z2161,Z2161⟩,(R u64 Z3057 64)⟩,⟨⟨Z724,Z4502,Z724,Z724⟩,⟨Z1454,Z5464,Z1454,Z1454⟩,⟨(R u109 Z2357 109),Z6956,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4570,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1493 93),Z5521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R Z7059 u35 35) u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3672,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1037,(R (R Z4834 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1736,(R (R Z5713 u56 56) u120 120),Z1736,Z1736⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7355 u108 108),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4016,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1196,Z5162,Z1196,Z1196⟩,⟨(R u103 Z2006 103),Z6078,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2975,(R (R Z7697 u35 35) u99 99),Z2975,Z2975⟩⟩,⟨⟨Z525,Z4322,Z525,Z525⟩,⟨Z1370,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6719,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,Z4664,Z921,Z921⟩,⟨(R u93 Z1532 93),Z5554,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z7122,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3732,Z247,Z247⟩,⟨Z1098,(R (R Z4894 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1833,(R (R Z5747 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2679 u120 120),(R (R Z7522 u35 35) u99 99),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4134,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1232,Z5211,Z1232,Z1232⟩,⟨(R (R Z2053 u39 39) u56 56),Z6186,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3009,(R Z7748 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z564,Z4378,Z564,Z564⟩,⟨Z1408,(R Z5389 u20 20),Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R Z6822 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R (R Z4710 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z7228,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z288,Z3813,Z288,Z288⟩,⟨Z1134,Z5088,Z1134,Z1134⟩,⟨(R Z1894 u39 39),(R (R Z5813 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2770,(R (R (R Z7598 u35 35) u99 99) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z394 80),Z4198,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1287 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6410,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3042,(R Z7801 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z671,Z4459,Z671,Z671⟩,⟨Z1441,Z5434,Z1441,Z1441⟩,⟨(R u109 Z2322 109),(R Z6865 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R Z4788 u20 20),Z1018,Z1018⟩,⟨(R u80 Z1640 80),(R (R Z5649 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2557 113),(R (R Z7263 u35 35) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z3922,Z314,Z314⟩,⟨Z1167,(R (R Z5123 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨Z2831,Z7646,Z2831,Z2831⟩⟩,⟨⟨Z466,(R Z4258 u20 20),Z466,Z466⟩,⟨Z1333,(R (R Z5307 u56 56) u120 120),Z1333,Z1333⟩,⟨(R Z2183 u108 108),(R (R Z6534 u35 35) u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3061⟩,⟨⟨(R Z748 u16 16),Z4518,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u76 Z1458 76),Z5474,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2362 109),Z6974,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4606 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨Z2435,(R (R Z7098 u35 35) u99 99),Z2435,Z2435⟩⟩,⟨⟨Z186,Z3691,Z186,Z186⟩,⟨Z1041,(R (R Z4845 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1753,Z5722,Z1753,Z1753⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z7365 u35 35) u99 99),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,⟨Z1200,Z5175,Z1200,Z1200⟩,⟨(R u103 Z2019 103),Z6118,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u126 Z2983 126),(R (R Z7703 u35 35) u99 99),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z536 u12 12),Z4334,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1382,(R Z5360 u20 20),Z1382,Z1382⟩,⟨Z2243,Z6723,Z2243,Z2243⟩,(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z4678 u56 56) u120 120),Z926,Z926⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5566,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2510 113),(R (R Z7139 u35 35) u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨Z1116,Z5062,Z1116,Z1116⟩,⟨Z1837,(R (R Z5770 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7534 u35 35) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,⟨Z1241,Z5221,Z1241,Z1241⟩,⟨(R u103 Z2060 103),(R (R Z6198 u35 35) u99 99),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3026,(R (R Z7774 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4404,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1412,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6836,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z4719 u56 56) u120 120),Z969,Z969⟩,⟨(R u93 Z1590 93),Z5603,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z7235,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5847 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2780 126),(R (R Z7602 u35 35) u99 99),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z398,Z4214,Z398,Z398⟩,⟨Z1307,(R (R Z5281 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2150,Z6426,Z2150,Z2150⟩,Z3046⟩,⟨⟨(R Z695 u16 16),Z4478,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u76 Z1445 76),Z5444,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2329,Z6893,Z2329,Z2329⟩,Z3323⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3615,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1022,Z4799,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7313 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3990,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1175,Z5133,Z1175,Z1175⟩,⟨Z1962,(R Z6002 u108 108),Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R (R Z7656 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4270 u20 20),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1348,(R Z5314 u20 20),Z1348,Z1348⟩,⟨(R Z2188 u108 108),Z6558,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u80 Z758 80),Z4536,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z6986,Z2382,Z2382⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4618,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),(R (R Z7109 u35 35) u99 99),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,(R (R Z5734 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2668,Z7489,Z2668,Z2668⟩⟩,⟨⟨Z359,(R (R Z4035 u56 56) u120 120),Z359,Z359⟩,⟨Z1209,Z5184,Z1209,Z1209⟩,⟨(R u103 Z2027 103),(R (R Z6134 u35 35) u99 99),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2987,Z7724,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4354 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1396,(R Z5368 u20 20),Z1396,Z1396⟩,⟨Z2248,Z6753,Z2248,Z2248⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z4684,Z931,Z931⟩,⟨(R u29 Z1556 29),Z5571,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R Z7143 u35 35) u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1121,(R Z5073 u20 20),Z1121,Z1121⟩,⟨Z1860,(R (R Z5785 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7567,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z384 80),Z4171,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1252 u120 120),(R (R Z5231 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2067,Z6350,Z2067,Z2067⟩,⟨Z3031,(R (R (R Z7779 u35 35) u99 99) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4418,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1420,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1420,Z1420⟩,⟨(R u45 Z2312 45),Z6846,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z4761,Z980,Z980⟩,⟨(R u93 Z1594 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R (R Z7248 u35 35) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1144,Z5103,Z1144,Z1144⟩,⟨Z1936,(R (R Z5857 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2805,(R Z7636 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z429,Z4234,Z429,Z429⟩,⟨Z1316,Z5295,Z1316,Z1316⟩,⟨Z2156,(R (R Z6458 u35 35) u99 99),Z2156,Z2156⟩,Z3050⟩,⟨⟨(R u80 Z712 80),Z4496,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1450,Z5455,Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z6906,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3632,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1027,Z4810,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5677,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z7333,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4002,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1181,Z5143,Z1181,Z1181⟩,⟨Z1967,Z6046,Z1967,Z1967⟩,⟨(R u113 Z2934 113),Z7661,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1355,(R Z5322 u20 20),Z1355,Z1355⟩,⟨Z2199,(R (R Z6582 u35 35) u99 99),Z2199,Z2199⟩,(R u64 Z3069 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4540 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z7002 u35 35) u99 99) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4564,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1489 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z7041,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3641,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1034,(R (R Z4822 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1727,Z5701,Z1727,Z1727⟩,⟨(R u113 Z2614 113),(R (R Z7344 u35 35) u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4011,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1191,Z5158,Z1191,Z1191⟩,⟨Z1974,(R (R Z6066 u35 35) u99 99),Z1974,Z1974⟩,⟨(R Z2969 u62 62),Z7689,(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨Z510,Z4314,Z510,Z510⟩,⟨Z1362,(R Z5341 u20 20),Z1362,Z1362⟩,⟨Z2231,Z6658,Z2231,Z2231⟩,Z3082⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z4659 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),(R (R Z7119 u35 35) u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4885 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1830,(R (R Z5743 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2676 u120 120),(R (R Z7513 u35 35) u99 99),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z369,(R Z4126 u20 20),Z369,Z369⟩,⟨Z1228,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1228,Z1228⟩,⟨Z2043,Z6170,Z2043,Z2043⟩,⟨Z2996,(R (R Z7737 u35 35) u99 99),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z548 76),Z4366,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1404,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1404,Z1404⟩,⟨Z2259,Z6819,Z2259,Z2259⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,Z4700,Z954,Z954⟩,⟨(R u29 Z1567 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z7217,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3797,Z285,Z285⟩,⟨Z1131,(R Z5083 u20 20),Z1131,Z1131⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5807 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2757 u56 56),(R (R Z7588 u35 35) u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z391,Z4178,Z391,Z391⟩,⟨(R u29 Z1261 29),Z5253,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R Z6374 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3037,(R (R Z7789 u35 35) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4454 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5426,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),(R (R Z6853 u35 35) u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3586,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z986,Z4783,Z986,Z986⟩,⟨(R u64 Z1619 64),Z5644,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7258 u35 35) u99 99) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3881,Z305,Z305⟩,⟨Z1154,Z5112,Z1154,Z1154⟩,⟨Z1945,(R (R Z5870 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2828,(R (R Z7643 u35 35) u99 99),Z2828,Z2828⟩⟩,⟨⟨Z455,Z4243,Z455,Z455⟩,⟨Z1328,(R (R Z5303 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2170,(R (R Z6498 u35 35) u99 99),Z2170,Z2170⟩,(R u64 Z3058 64)⟩,⟨⟨(R Z745 u16 16),Z4503,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u76 Z1455 76),Z5466,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6959,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 (R u76 Z822 76) 80),(R (R Z4575 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1494 93),Z5522,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7083,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3674,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1038,Z4835,Z1038,Z1038⟩,⟨Z1737,Z5714,Z1737,Z1737⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7362 u35 35) u99 99),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4022,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1197,Z5172,Z1197,Z1197⟩,⟨(R u103 Z2007 103),Z6094,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2976,(R (R (R Z7698 u35 35) u99 99) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z530,Z4326,Z530,Z530⟩,⟨Z1374,(R Z5351 u20 20),Z1374,Z1374⟩,⟨(R (R Z2239 u99 99) u108 108),Z6720,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨Z922,Z4670,Z922,Z922⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5555 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2507 113),(R (R Z7128 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z249,Z3733,Z249,Z249⟩,⟨Z1101,(R (R Z4898 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1834,(R (R Z5749 u56 56) u120 120),Z1834,Z1834⟩,⟨(R Z2680 u120 120),(R (R Z7531 u35 35) u99 99),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4136,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1233,Z5217,Z1233,Z1233⟩,⟨(R (R Z2055 u39 39) u56 56),Z6187,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3012,(R (R (R Z7769 u35 35) u99 99) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4388,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1409,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6823,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,(R (R Z4711 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1581 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z7229 u35 35) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨Z1135,Z5091,Z1135,Z1135⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5839 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2777 126),(R (R Z7599 u35 35) u99 99),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z395,Z4202,Z395,Z395⟩,⟨(R u93 Z1292 93),Z5265,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z6414 u35 35) u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3043,Z7806,Z3043,Z3043⟩⟩,⟨⟨(R Z692 u16 16),Z4466,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u76 Z1442 76),Z5438,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2324 109),(R Z6866 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z4789 u20 20),Z1019,Z1019⟩,⟨(R u80 Z1646 80),Z5658,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2558 113),(R Z7272 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z317,Z3978,Z317,Z317⟩,⟨Z1169,Z5124,Z1169,Z1169⟩,⟨Z1950,Z5990,Z1950,Z1950⟩,⟨(R u103 Z2832 103),(R (R Z7652 u35 35) u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z477,(R Z4260 u20 20),Z477,Z477⟩,⟨Z1337,(R (R Z5309 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2184 u108 108),Z6538,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3062⟩,⟨⟨Z750,Z4526,Z750,Z750⟩,⟨(R u76 Z1459 76),Z5475,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6975 u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4607 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2446,Z7099,Z2446,Z2446⟩⟩,⟨⟨(R u76 Z187 76),Z3694,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1042,Z4846,Z1042,Z1042⟩,⟨Z1756,Z5724,Z1756,Z1756⟩,⟨Z2662,(R (R Z7366 u35 35) u99 99),Z2662,Z2662⟩⟩,⟨⟨Z354,Z4032,Z354,Z354⟩,⟨Z1201,(R (R Z5179 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6122,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u126 Z2984 126),(R Z7705 u108 108),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u76 Z539 76),Z4336,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1383,(R Z5364 u20 20),Z1383,Z1383⟩,⟨Z2244,Z6736,Z2244,Z2244⟩,(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R (R Z4679 u56 56) u120 120),Z927,Z927⟩,⟨Z1553,Z5567,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R Z7140 u35 35) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨Z1117,Z5068,Z1117,Z1117⟩,⟨Z1838,(R (R Z5775 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z7535 u35 35) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z381 80),Z4152,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1248,Z5228,Z1248,Z1248⟩,⟨(R u103 Z2061 103),(R Z6206 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3028,(R (R (R Z7776 u35 35) u99 99) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1413,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2304 45),(R (R Z6839 u35 35) u99 99),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R (R Z4720 u56 56) u120 120),Z970,Z970⟩,⟨(R u93 Z1591 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z7238,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3847,Z295,Z295⟩,⟨Z1141,Z5097,Z1141,Z1141⟩,⟨Z1924,(R (R Z5849 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R (R Z7603 u35 35) u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z399 80),Z4216,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1309,Z5282,Z1309,Z1309⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,Z3047⟩,⟨⟨Z696,Z4486,Z696,Z696⟩,⟨(R u76 Z1447 76),Z5447,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2330 45),(R Z6894 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3324⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1023,Z4800,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z7320,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3992,Z329,Z329⟩,⟨Z1177,(R (R Z5134 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R u113 Z2927 113),(R (R Z7657 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4278 u20 20),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1350,(R Z5316 u20 20),Z1350,Z1350⟩,⟨Z2189,(R (R Z6570 u35 35) u99 99),Z2189,Z2189⟩,Z3066⟩,⟨⟨Z776,(R (R Z4537 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1474 29),Z5489,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R Z6992 u35 35) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4651,Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),Z7110,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R Z4864 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5735,Z1762,Z1762⟩,⟨Z2669,(R (R Z7492 u35 35) u99 99),Z2669,Z2669⟩⟩,⟨⟨Z360,(R (R Z4036 u56 56) u120 120),Z360,Z360⟩,⟨Z1215,Z5186,Z1215,Z1215⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6138,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2988,(R (R Z7733 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4355 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1400,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1400,Z1400⟩,⟨Z2250,(R (R Z6755 u35 35) u99 99),Z2250,Z2250⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R (R Z4693 u56 56) u120 120),Z932,Z932⟩,⟨(R u29 Z1557 29),Z5572,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z7150,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3765,Z272,Z272⟩,⟨Z1122,(R Z5077 u20 20),Z1122,Z1122⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨(R Z2731 u125 125),(R (R Z7569 u35 35) u99 99),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z386,Z4172,Z386,Z386⟩,⟨(R Z1253 u120 120),Z5232,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2069,Z6362,Z2069,Z2069⟩,⟨Z3032,(R (R (R Z7780 u35 35) u99 99) u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4426,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1426,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2313 109),(R (R Z6848 u35 35) u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z982,(R (R Z4764 u56 56) u120 120),Z982,Z982⟩,⟨(R u93 Z1595 93),Z5622,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R Z7250 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3866,Z299,Z299⟩,⟨Z1145,Z5108,Z1145,Z1145⟩,⟨Z1937,(R (R Z5859 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2808 u39 39) u56 56),Z7637,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨Z2157,Z6462,Z2157,Z2157⟩,Z3051⟩,⟨⟨(R u80 Z713 80),(R (R Z4498 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u76 Z1451 76),Z5459,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2336 45),Z6920,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3333⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1028,Z4814,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5689 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7334 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z4003,Z334,Z334⟩,⟨Z1182,(R (R Z5144 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R u113 Z2939 113),(R Z7667 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4299 u20 20) u56 56) u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1356,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1356,Z1356⟩,⟨(R Z2210 u35 35),(R (R Z6586 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4542,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z7003 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z818 80),Z4566,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1490 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7044 u35 35) u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3661,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1035,Z4825,Z1035,Z1035⟩,⟨Z1734,(R (R Z5702 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2616 113),(R Z7346 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4012,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1193,Z5159,Z1193,Z1193⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨(R Z2972 u62 62),(R Z7690 u108 108),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1368,(R Z5342 u20 20),Z1368,Z1368⟩,⟨(R (R Z2236 u99 99) u108 108),Z6694,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R (R Z4660 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5552,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2494 49),Z7120,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z4886,Z1095,Z1095⟩,⟨Z1831,Z5744,Z1831,Z1831⟩,⟨(R Z2677 u120 120),(R Z7515 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z372,Z4130,Z372,Z372⟩,⟨Z1229,(R Z5207 u20 20),Z1229,Z1229⟩,⟨Z2045,Z6178,Z2045,Z2045⟩,⟨Z2999,(R (R Z7738 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨Z554,Z4370,Z554,Z554⟩,⟨Z1406,(R Z5381 u20 20),Z1406,Z1406⟩,⟨(R Z2266 u12 12),(R (R Z6820 u35 35) u99 99),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z4706,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1568 29),Z5578,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R (R Z7218 u35 35) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨Z1132,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1132,Z1132⟩,⟨(R Z1870 u108 108),Z5810,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2768 126),(R Z7590 u108 108),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z392,(R Z4190 u20 20),Z392,Z392⟩,⟨(R u93 Z1281 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6378,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3038,(R (R Z7792 u35 35) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4455 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5427 u56 56) u120 120),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),(R (R Z6854 u35 35) u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z4784 u20 20),Z988,Z988⟩,⟨(R u64 Z1624 64),Z5646,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2555 113),(R (R Z7259 u35 35) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z306,Z3883,Z306,Z306⟩,⟨Z1155,Z5118,Z1155,Z1155⟩,⟨Z1946,Z5954,Z1946,Z1946⟩,⟨(R u103 Z2829 103),Z7644,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨Z1330,Z5304,Z1330,Z1330⟩,⟨Z2179,(R Z6506 u108 108),Z2179,Z2179⟩,(R u64 Z3059 64)⟩,⟨⟨(R Z746 u16 16),Z4510,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u76 Z1456 76),(R (R Z5469 u56 56) u120 120),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2360 109),Z6971,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z827 80),(R (R Z4576 u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1496 93),Z5523,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7086 u35 35) u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u76 Z184 76),Z3675,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1039,Z4839,Z1039,Z1039⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R Z2652 u20 20),(R (R (R Z7363 u35 35) u99 99) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u103 Z346 103),Z4026,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1198,Z5173,Z1198,Z1198⟩,⟨(R u103 Z2012 103),Z6102,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u126 Z2978 126),(R (R Z7699 u35 35) u99 99),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z531,Z4330,Z531,Z531⟩,⟨Z1380,(R Z5358 u20 20),Z1380,Z1380⟩,⟨(R (R Z2240 u99 99) u108 108),Z6721,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z4674,Z923,Z923⟩,⟨(R u93 Z1534 93),Z5556,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R (R Z7137 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨Z1107,(R (R Z4900 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1835,Z5754,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R (R (R Z7532 u35 35) u99 99) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4138,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1238,(R (R Z5218 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u103 Z2057 103),Z6190,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3018,(R (R Z7770 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z593 76),Z4394,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1410,(R Z5400 u20 20),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R (R Z6830 u35 35) u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,(R (R Z4712 u56 56) u120 120),Z967,Z967⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z7230,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,⟨Z1136,Z5092,Z1136,Z1136⟩,⟨(R u109 Z1905 109),(R (R Z5843 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2778 126),(R (R Z7600 u35 35) u99 99),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u80 Z396 80),Z4206,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1293 93),Z5267,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6418,Z2133,Z2133⟩,⟨Z3044,(R Z7820 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z693 u16 16),Z4470,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1443,(R (R Z5439 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u109 Z2326 109),(R Z6867 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1020,(R Z4792 u20 20),Z1020,Z1020⟩,⟨(R u80 Z1649 80),(R (R Z5659 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2575,Z7308,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3982,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1170,Z5127,Z1170,Z1170⟩,⟨Z1953,(R (R Z5994 u35 35) u99 99),Z1953,Z1953⟩,⟨(R u103 Z2833 103),(R (R (R Z7653 u35 35) u99 99) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z478,(R Z4262 u20 20),Z478,Z478⟩,⟨Z1342,Z5311,Z1342,Z1342⟩,⟨(R Z2185 u108 108),(R Z6542 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u80 Z755 80),Z4530,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1469 29),Z5476,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z6979,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5529,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2452 64),Z7107,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z190,Z3708,Z190,Z190⟩,⟨(R u29 Z1044 29),(R (R Z4855 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,Z5732,Z1759,Z1759⟩,⟨Z2663,(R (R Z7368 u35 35) u99 99),Z2663,Z2663⟩⟩,⟨⟨Z356,(R (R Z4033 u56 56) u120 120),Z356,Z356⟩,⟨Z1203,Z5180,Z1203,Z1203⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6126,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u126 Z2985 126),Z7706,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u76 Z541 76),Z4342,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1394,(R Z5366 u20 20),Z1394,Z1394⟩,⟨Z2245,(R (R Z6739 u35 35) u99 99),Z2245,Z2245⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R (R Z4680 u56 56) u120 120),Z928,Z928⟩,⟨(R u29 Z1554 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R (R Z7141 u35 35) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨Z1118,(R (R Z5069 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1856,(R (R Z5779 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R (R Z7536 u35 35) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,Z4154,Z382,Z382⟩,⟨(R Z1250 u120 120),Z5229,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u103 Z2063 103),Z6238,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3029,(R (R (R Z7777 u35 35) u99 99) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4408 u56 56) u120 120),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1414,(R Z5409 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R Z6841 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨Z87,Z3570,Z87,Z87⟩,⟨Z971,Z4754,Z971,Z971⟩,⟨(R u93 Z1592 93),Z5610,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R Z7239 u35 35) u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3850,Z296,Z296⟩,⟨Z1142,(R (R Z5098 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1925,(R (R Z5853 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2787,(R (R Z7634 u35 35) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4226,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,Z5292,Z1310,Z1310⟩,⟨Z2152,Z6449,Z2152,Z2152⟩,Z3048⟩,⟨⟨(R u80 Z708 80),Z4490,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1448,Z5449,Z1448,Z1448⟩,⟨(R u45 Z2331 45),Z6903,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3325⟩⟩,⟨⟨⟨Z148,Z3618,Z148,Z148⟩,⟨Z1024,Z4803,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5675,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7323 u35 35) u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3994,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1179,Z5135,Z1179,Z1179⟩,⟨Z1964,Z6034,Z1964,Z1964⟩,⟨(R u113 Z2928 113),(R (R Z7658 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4286 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1353,(R Z5318 u20 20),Z1353,Z1353⟩,⟨Z2193,(R (R (R Z6574 u35 35) u99 99) u108 108),Z2193,Z2193⟩,Z3067⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4538 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z6993,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z4654,Z900,Z900⟩,⟨(R u29 Z1508 29),Z5539,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7111 u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4865,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨Z2670,Z7501,Z2670,Z2670⟩⟩,⟨⟨Z363,Z4038,Z363,Z363⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5187 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6142 u108 108),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u126 Z2989 126),(R (R (R Z7734 u35 35) u99 99) u108 108),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4356 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1401,(R Z5372 u20 20),Z1401,Z1401⟩,⟨Z2253,(R Z6757 u108 108),Z2253,Z2253⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,(R (R Z4694 u56 56) u120 120),Z933,Z933⟩,⟨(R u29 Z1564 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z7152 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨Z1124,(R Z5078 u20 20),Z1124,Z1124⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5798 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2734,(R Z7571 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4174 u56 56) u120 120),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1254,Z5234,Z1254,Z1254⟩,⟨(R Z2082 u120 120),(R (R Z6365 u35 35) u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3033,(R (R Z7782 u35 35) u99 99),Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4432,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5416 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2314 109),(R (R (R Z6849 u35 35) u99 99) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,Z4765,Z983,Z983⟩,⟨Z1604,(R (R Z5634 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2551 113),Z7253,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1146,Z5109,Z1146,Z1146⟩,⟨Z1940,(R (R Z5863 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2809 u56 56),Z7639,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4238 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,(R (R Z5299 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2158,Z6463,Z2158,Z2158⟩,Z3052⟩,⟨⟨Z714,(R (R Z4499 u56 56) u120 120),Z714,Z714⟩,⟨Z1452,(R (R Z5460 u56 56) u120 120),Z1452,Z1452⟩,⟨(R u45 Z2338 45),Z6947,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3635,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1029,Z4816,Z1029,Z1029⟩,⟨Z1712,(R (R Z5694 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z7335,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4006,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1184,Z5145,Z1184,Z1184⟩,⟨Z1971,Z6055,Z1971,Z1971⟩,⟨(R Z2942 u125 125),(R Z7670 u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1357,(R Z5326 u20 20),Z1357,Z1357⟩,⟨(R Z2211 u35 35),(R (R Z6590 u35 35) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u80 Z811 80),Z4550,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1485 93),Z5500,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R (R Z7007 u35 35) u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3424,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4568,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1491 93),Z5518,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z7056,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3671,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1036,Z4829,Z1036,Z1036⟩,⟨Z1735,(R (R Z5704 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2628,(R (R Z7353 u35 35) u99 99),Z2628,Z2628⟩⟩,⟨⟨Z343,Z4014,Z343,Z343⟩,⟨Z1195,(R (R Z5161 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1976,(R Z6074 u108 108),Z1976,Z1976⟩,⟨(R u126 Z2973 126),Z7694,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z524,Z4318,Z524,Z524⟩,⟨Z1369,(R Z5347 u20 20),Z1369,Z1369⟩,⟨(R (R Z2237 u99 99) u108 108),Z6713,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4663,Z920,Z920⟩,⟨(R u93 Z1531 93),Z5553,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z7121 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3729,Z244,Z244⟩,⟨Z1096,(R (R Z4890 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1832,Z5746,Z1832,Z1832⟩,⟨Z2678,Z7516,Z2678,Z2678⟩⟩,⟨⟨(R Z374 u16 16),Z4132,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1230,Z5208,Z1230,Z1230⟩,⟨Z2048,Z6182,Z2048,Z2048⟩,⟨Z3006,(R (R Z7739 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨Z1407,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1407,Z1407⟩,⟨(R Z2268 u12 12),Z6821,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u20 20),Z4708,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1569 29),Z5580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,Z7227,Z2522,Z2522⟩⟩,⟨⟨Z287,Z3800,Z287,Z287⟩,⟨Z1133,(R Z5087 u20 20),Z1133,Z1133⟩,⟨Z1871,(R (R Z5811 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u126 Z2769 126),(R (R Z7597 u35 35) u99 99),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u80 Z393 80),Z4194,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1286 93),Z5255,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6406,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z7797 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4456 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z5430,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z6863 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z4785 u20 20),Z1016,Z1016⟩,⟨(R Z1627 u16 16),(R (R Z5647 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2556 113),(R (R Z7261 u35 35) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3887,Z308,Z308⟩,⟨Z1158,Z5122,Z1158,Z1158⟩,⟨Z1947,Z5958,Z1947,Z1947⟩,⟨(R u103 Z2830 103),(R Z7645 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z465,(R Z4254 u20 20),Z465,Z465⟩,⟨Z1332,Z5306,Z1332,Z1332⟩,⟨Z2182,Z6510,Z2182,Z2182⟩,Z3060⟩,⟨⟨(R Z747 u16 16),Z4514,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1457,Z5472,Z1457,Z1457⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6973 u35 35) u99 99),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5525,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2424 109),Z7095,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3679,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1040,Z4842,Z1040,Z1040⟩,⟨Z1751,(R (R Z5721 u56 56) u120 120),Z1751,Z1751⟩,⟨(R (R Z2653 u20 20) u56 56),(R (R Z7364 u35 35) u99 99),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z347,Z4030,Z347,Z347⟩,⟨Z1199,(R (R Z5174 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u103 Z2013 103),Z6114,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2979 126),(R (R Z7701 u35 35) u99 99),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z533 u12 12),Z4332,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1381,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2241 u99 99),(R (R Z6722 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5558,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2509 113),(R (R (R Z7138 u35 35) u99 99) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z1114,Z5059,Z1114,Z1114⟩,⟨Z1836,(R (R Z5757 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2693 49),(R (R Z7533 u35 35) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4142,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1239,Z5219,Z1239,Z1239⟩,⟨(R u103 Z2058 103),Z6194,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3021,(R (R Z7772 u35 35) u99 99),Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4402,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1411,(R Z5403 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R Z6832 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,(R (R Z4718 u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1583 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z7233,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1137,Z5093,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5846,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,(R (R Z7601 u35 35) u99 99),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z397 80),Z4210,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1304,(R (R Z5273 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2136,(R Z6422 u108 108),Z2136,Z2136⟩,⟨Z3045,(R Z7821 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),Z4476,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1444,Z5443,Z1444,Z1444⟩,⟨(R (R u109 Z2328 109) u125 125),Z6889,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1021,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1021,Z1021⟩,⟨(R Z1654 u128 128),Z5660,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z7311 u35 35) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z324 u39 39),(R Z3986 u20 20),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1172,Z5131,Z1172,Z1172⟩,⟨Z1961,Z5998,Z1961,Z1961⟩,⟨(R Z2835 u120 120),(R (R Z7654 u35 35) u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4266 u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1343,(R Z5313 u20 20),Z1343,Z1343⟩,⟨(R Z2186 u108 108),Z6546,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3064 64)⟩,⟨⟨(R u80 Z757 80),Z4534,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1470 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6985 u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4611,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5531,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z7108,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3710,Z194,Z194⟩,⟨(R u93 Z1070 93),Z4861,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨Z2664,(R Z7381 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z357,(R (R Z4034 u56 56) u120 120),Z357,Z357⟩,⟨Z1204,(R (R Z5183 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6130,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2986,Z7710,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z542 76),Z4350,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1395,(R Z5367 u20 20),Z1395,Z1395⟩,⟨Z2247,Z6740,Z2247,Z2247⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4683,Z930,Z930⟩,⟨(R u29 Z1555 29),Z5569,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z7142 u35 35) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3761,Z268,Z268⟩,⟨Z1119,Z5070,Z1119,Z1119⟩,⟨Z1857,(R (R Z5783 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R (R Z7537 u35 35) u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,Z4170,Z383,Z383⟩,⟨(R Z1251 u120 120),Z5230,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2065 103),(R (R Z6258 u35 35) u99 99),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3030,(R (R (R Z7778 u35 35) u99 99) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4410,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1417,(R Z5411 u20 20),Z1417,Z1417⟩,⟨(R u45 Z2307 45),Z6844,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z979,Z4755,Z979,Z979⟩,⟨(R u93 Z1593 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z7241 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨Z1143,Z5099,Z1143,Z1143⟩,⟨Z1930,Z5854,Z1930,Z1930⟩,⟨Z2802,Z7635,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),Z4230,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1315,(R (R Z5294 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2154,Z6451,Z2154,Z2154⟩,Z3049⟩,⟨⟨(R u80 Z711 80),Z4494,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u76 Z1449 76),(R (R Z5450 u56 56) u120 120),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2333 45),Z6905,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3327⟩⟩,⟨⟨⟨Z154,Z3620,Z154,Z154⟩,⟨Z1025,(R (R Z4809 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z7332,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3998,Z332,Z332⟩,⟨Z1180,Z5139,Z1180,Z1180⟩,⟨Z1966,Z6038,Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R Z7660 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4294 u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1354,(R Z5320 u20 20),Z1354,Z1354⟩,⟨Z2196,(R (R Z6578 u35 35) u99 99),Z2196,Z2196⟩,Z3068⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4539 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1477 29),Z5494,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z6994 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z4656,Z901,Z901⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z7112,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z4872 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R (R Z5739 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2674,(R (R Z7503 u35 35) u99 99),Z2674,Z2674⟩⟩,⟨⟨Z365,Z4046,Z365,Z365⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5189 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R u126 Z2990 126),(R (R Z7735 u35 35) u99 99),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u76 Z546 76),Z4358,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1402,(R Z5373 u20 20),Z1402,Z1402⟩,⟨Z2254,Z6796,Z2254,Z2254⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R Z4695 u56 56) u120 120),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5574,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z7203,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3793,Z277,Z277⟩,⟨Z1125,(R Z5079 u20 20),Z1125,Z1125⟩,⟨(R (R Z1866 u99 99) u108 108),Z5799,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2753,Z7576,Z2753,Z2753⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4175 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1255 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R Z6366 u35 35) u99 99),Z2083,Z2083⟩,⟨Z3034,(R (R Z7783 u35 35) u99 99),Z3034,Z3034⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4450,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1436 u12 12),Z5424,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2315 109),(R (R Z6850 u35 35) u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z984,Z4770,Z984,Z984⟩,⟨Z1606,(R (R Z5639 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z7255,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3875,Z302,Z302⟩,⟨Z1147,Z5110,Z1147,Z1147⟩,⟨Z1941,(R (R Z5865 u56 56) u120 120),Z1941,Z1941⟩,⟨(R (R Z2810 u39 39) u56 56),Z7640,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4239 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5300,Z1323,Z1323⟩,⟨Z2159,Z6470,Z2159,Z2159⟩,Z3056⟩,⟨⟨Z722,(R (R Z4500 u56 56) u120 120),Z722,Z722⟩,⟨(R u76 Z1453 76),Z5463,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2356 109),(R (R Z6950 u35 35) u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3637,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1030,Z4817,Z1030,Z1030⟩,⟨Z1723,(R (R Z5698 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R Z7336 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4009,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1186,Z5147,Z1186,Z1186⟩,⟨Z1972,Z6058,Z1972,Z1972⟩,⟨Z2946,Z7675,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z500 76),(R Z4302 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1359,(R Z5329 u20 20),Z1359,Z1359⟩,⟨Z2212,(R (R Z6594 u35 35) u99 99),Z2212,Z2212⟩,Z3072⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4551,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z7016 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3401⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29420 ok29420)
