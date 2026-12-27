import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s35647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577798361) (lf 1130522266879852612) (lf 57349)) (node (lf 1302559) (lf 810737553593761820) (lf 108864805060676) (lf 1302559)) (node (lf 12953575607) (lf 112160387203096) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 8265006131814288850990) (lf 761931) (lf 761931))) (node (node (lf 11208417415) (lf 3227925) (lf 6125057697579801018376) (lf 11208417415)) (node (lf 24741897609229) (lf 131952334995496) (lf 8560118003799113007142) (lf 24741897609229)) (node (lf 44535120453641) (lf 8855446047466539712540) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 7896107283534492270646) (lf 942183) (lf 942183))) (node (node (lf 9597722761) (lf 3506497) (lf 7305658327697637818380) (lf 9597722761)) (node (lf 93091568025198314593337364) (lf 963877535526600768) (lf 9002983999846767853648) (lf 93091568025198314593337364)) (node (lf 121510062301381) (lf 819749693805658152) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 8855446073854818779212) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834823) (lf 3285391) (lf 9076843000750429503508) (lf 100615582834823)) (node (lf 11511025036863824265240) (lf 1080987068958376032) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002018649834406036) (lf 1144030862041055272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211053) (lf 1130517865612050452) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1204359) (lf 958573) (lf 1130534362313244752) (lf 1204359)) (node (lf 1400995) (lf 963856087936163868) (lf 127557308317776) (lf 1400995)) (node (lf 581699) (lf 7084261378811794538524) (lf 581699) (lf 581699)) (node (lf 2056395) (lf 8265096203806836424750) (lf 2056395) (lf 2056395))) (node (node (lf 10268778629) (lf 3490079) (lf 8560117987306438590472) (lf 10268778629)) (node (lf 15906349229) (lf 1080971124496269356) (lf 9003074048749571244070) (lf 15906349229)) (node (lf 119310502125765) (lf 8855211861385427648542) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 9372026953419035902006) (lf 1925283) (lf 1925283))) (node (node (lf 12013723795) (lf 3375437) (lf 90169483231246) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 954873083104755784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 1144009971319816232) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7315742795) (lf 9372026971011221946454) (lf 7315742795) (lf 7315742795))) (node (node (lf 13745439023113) (lf 3391869) (lf 9076536757075279380502) (lf 13745439023113)) (node (lf 516139) (lf 6420178589958019465240) (lf 516139) (lf 516139)) (node (lf 119311441748167) (lf 98967589650476) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 1130538756467507222) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483200005) (lf 8523751521) (lf 1130537662861443182) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 918821190502998046) (lf 135256305746036) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8855211860285916020764) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304989) (lf 7896071253637961613364) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217674757) (lf 3440941) (lf 7969930263337716285448) (lf 42334217674757)) (node (lf 131403384971407) (lf 1008905279020490804) (lf 8707908139066776682552) (lf 131403384971407)) (node (lf 119311039013001) (lf 8264961087021922041886) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 8265096213702441074752) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670547) (lf 3473751) (lf 8560117990604973473806) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 1080976073842098252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1008906378532012072) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 1130534357481406472) (lf 7315693613) (lf 7315693613))) (node (node (lf 101715094462613) (lf 89620398538776) (lf 8560262110191096102934) (lf 101715094462613)) (node (lf 2056363) (lf 6715389545532692463640) (lf 2056363) (lf 2056363)) (node (lf 53332287348821) (lf 8855337969871575646252) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662549) (lf 15838961772) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 9002677715489687502856) (lf 1543577607)) (node (lf 57727112241189) (lf 107214597963816) (lf 9002893903664964468772) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 105563585773596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587295) (lf 131953475846196) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3506487) (lf 90169349013516) (lf 112710479093893)) (node (lf 7717969971) (lf 1008906378532118582) (lf 8707908145663846449220) (lf 7717969971)) (node (lf 44535388921925) (lf 8265060166213724373022) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 131954818023496) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 134150351650836) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 17046986878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 1080973869248479272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856897071) (lf 1130534357749841932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253979) (lf 10939990040) (lf 107763280150566) (lf 253979)) (node (lf 12953559197) (lf 8855247886883911794712) (lf 12953559197) (lf 12953559197)) (node (lf 119311441764505) (lf 9371954890327439704108) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577880279) (lf 1130533259983028262) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 155655) (lf 16443580601) (lf 1130537660042870852) (lf 155655)) (node (lf 86441664369572064459407374) (lf 864776894858919964) (lf 129755526299716) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 116558433779736) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 8265042160611307880494) (lf 1827037) (lf 1827037))) (node (node (lf 1122313) (lf 3408153) (lf 8707601867903835865096) (lf 1122313)) (node (lf 11068532865973856059428) (lf 878301994438541356) (lf 9002893904764476096550) (lf 11068532865973856059428)) (node (lf 48933703852101) (lf 819741997224230942) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 7896125297933001785398) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1712271) (lf 3227973) (lf 7969876222341210996748) (lf 1712271)) (node (lf 99517816152213) (lf 1080969474624847936) (lf 8781695132953935151192) (lf 99517816152213)) (node (lf 130305886822541) (lf 963864884028997672) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 131955623329876) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118208171532435) (lf 3195253) (lf 101165136543766) (lf 118208171532435)) (node (lf 12416639157) (lf 1144046257687216240) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1080987063388209192) (lf 1761367) (lf 1761367)) (node (lf 7584211025) (lf 1130534358286712852) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1335435) (lf 2089087) (lf 1130533263338471512) (lf 1335435)) (node (lf 24741763391493) (lf 1144000075715338268) (lf 127557845188696) (lf 24741763391493)) (node (lf 1630403) (lf 810733698323644444) (lf 1630403) (lf 1630403)) (node (lf 6510321749) (lf 8855401021365870575662) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 3227941) (lf 7674728314962298044424) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 13087653934) (lf 8707746009480191049784) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 95668115193886) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 8855337980866691924032) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46730922074131) (lf 3178833) (lf 118756785979406) (lf 46730922074131)) (node (lf 1499191) (lf 1008916280780783688) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078755400) (lf 12080021544) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726091) (lf 1130484879457419272) (lf 15906726091) (lf 15906726091))) (node (node (lf 48929945346057) (lf 3506557) (lf 8560117995003019984918) (lf 48929945346057)) (node (lf 11584834534455200006170) (lf 774702701744554008) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804250415303) (lf 7822239236948668891180) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 16845832248) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 10000343173) (lf 794689) (lf 6789032397843495747592) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 954852741804097566) (lf 8707610890496253411364) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 95667980976156) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008927826794610844) (lf 109963242962996) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 10537246859) (lf 3408175) (lf 8781623031379431981064) (lf 10537246859)) (node (lf 1433773) (lf 1080962874132160564) (lf 7969885260326791331908) (lf 1433773)) (node (lf 7969930299079227113608) (lf 7822284265248361283614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 8855401031261475225664) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525703317) (lf 3211609) (lf 82473304375316) (lf 117108525703317)) (node (lf 135802102669491) (lf 14227767363) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 918839882200645672) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 1130484879725854732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007063) (lf 810731500307120152) (lf 91270471270436) (lf 119309428007063)) (node (lf 4362575925) (lf 6641611576436974796824) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348761) (lf 8265060173910305767468) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 16846323828) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 90169080578056) (lf 2617368583)) (node (lf 31338833158153) (lf 109955995164712) (lf 9002902910864219226148) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 109961632350236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510288977) (lf 8855446060660679245876) (lf 6510288977) (lf 6510288977))) (node (node (lf 25840603750411) (lf 3277113) (lf 108861046964236) (lf 25840603750411)) (node (lf 12282388627) (lf 900825483422752832) (lf 7969930297422576746566) (lf 12282388627)) (node (lf 44535388872717) (lf 123155906297886) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 8855392028460266979400) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 3342691) (lf 9076536755975767752724) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 1008922871206674499) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 963882476215304232) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 1130511268139532302) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 954846689523949592) (lf 127554489745446) (lf 1269907)) (node (lf 864795044384964764) (lf 8264961083723387158552) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14564384969) (lf 7896017207143898185774) (lf 14564384969) (lf 14564384969)) (node (lf 17114783927) (lf 1130511270958104632) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 548875) (lf 135256306679992) (lf 1130531063107223622) (lf 548875)) (node (lf 999886538786652302) (lf 918820090991370268) (lf 114362497499206) (lf 999886538786652302)) (node (lf 17114325167) (lf 139648178307096) (lf 17114325167) (lf 17114325167)) (node (lf 1810587) (lf 8265060175009817395246) (lf 1810587) (lf 1810587))) (node (node (lf 9740205143286557491204) (lf 3440925) (lf 7969741112153366380552) (lf 9740205143286557491204)) (node (lf 11068532865973856010252) (lf 900827139401121836) (lf 8707800042780114944038) (lf 11068532865973856010252)) (node (lf 48933166948361) (lf 963857187447570462) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 123157516910646) (lf 1876163) (lf 1876163))) (node (node (lf 1712265) (lf 3162439) (lf 8707754992490189996044) (lf 1712265)) (node (lf 101716973625493) (lf 1144019866924638272) (lf 8781713156148537688168) (lf 101716973625493)) (node (lf 8707854109071898132620) (lf 810743593928343592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145191) (lf 139652339056726) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782145159) (lf 3162487) (lf 127553416003606) (lf 118209782145159)) (node (lf 106115288703129) (lf 6420169582758764707864) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 7527055302971760164908) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584161873) (lf 1130494776001740822) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678942) (lf 1130538760896692312) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 810734798842003486) (lf 129757942218856) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 918820090991149084) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 7084369478396991160372) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3162407) (lf 8781532959386884407304) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 864790088998453300) (lf 8707755016679445807160) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 8855220868584682405918) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 8265060184905422045248) (lf 7047258181) (lf 7047258181))) (node (node (lf 46730922074117) (lf 3391829) (lf 135249460641806) (lf 46730922074117)) (node (lf 34638441930791) (lf 13691543628) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353741) (lf 1080962874132037672) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444023324234301610) (lf 1130494775062216712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846101) (lf 3473791) (lf 7305793441184017317910) (lf 48932092846101)) (node (lf 1548443) (lf 918817891967893528) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 105564659515436) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 13288128539) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 7969633025762309292040) (lf 11074117765)) (node (lf 127005875364007) (lf 1080953531370700830) (lf 8707691955289546227748) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8855220867485170778140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604055) (lf 8855337974269622157364) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 3391797) (lf 9003056017858387312648) (lf 112710479093899)) (node (lf 1581229) (lf 864791194952532022) (lf 9002902928456405270596) (lf 1581229)) (node (lf 8560262142083443753096) (lf 9371810767442782191646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 9372026958916594040896) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626117) (lf 3391835) (lf 90169885884436) (lf 99516339626117)) (node (lf 101717107859607) (lf 14362894422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1008911876090232872) (lf 1744981) (lf 1744981)) (node (lf 1080994218402152620) (lf 1130504670935449612) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 119309428007049) (lf 864774695835664408) (lf 114360215797796) (lf 119309428007049)) (node (lf 4094074925) (lf 8264925054926368129048) (lf 4094074925) (lf 4094074925)) (node (lf 48933972287513) (lf 123156845821996) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975260759) (lf 747687700647411739) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 108860778528776) (lf 4765048839)) (node (lf 10920940896786378440740) (lf 1335336) (lf 8781623046772594769956) (lf 10920940896786378440740)) (node (lf 1035945575395639430) (lf 8855355975473992138780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 7527136373262611120182) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480971) (lf 3440955) (lf 129751768203276) (lf 10671480971)) (node (lf 64325255864371) (lf 12885426211) (lf 8707836089169320017990) (lf 64325255864371)) (node (lf 100344237589254090412032012) (lf 8855392005370522796062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 9372026963314640552008) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447049751) (lf 3260777) (lf 9002839851673342902292) (lf 47832447049751)) (node (lf 31339772813337) (lf 1144030862041055299) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 14227767336) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788374758) (lf 1130531059349127182) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164998020038606860) (lf 1080971123154092056) (lf 107764488110136) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 7896071238244798824472) (lf 4362592287) (lf 4362592287)) (node (lf 14564368585) (lf 100067235512366) (lf 14564368585) (lf 14564368585)) (node (lf 140204310421687) (lf 1130531062167699512) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204357) (lf 134155989614776) (lf 1130538759688732742) (lf 1204357)) (node (lf 303139) (lf 954852741669879836) (lf 130855172161606) (lf 303139)) (node (lf 12953575609) (lf 8855401009271242670104) (lf 12953575609) (lf 12953575609)) (node (lf 1826971) (lf 117659421818926) (lf 1826971) (lf 1826971))) (node (node (lf 9740205152083657170948) (lf 3359007) (lf 7231952413996934955016) (lf 9740205152083657170948)) (node (lf 12684992677) (lf 954857689941966892) (lf 9002983976757023670310) (lf 12684992677)) (node (lf 57729796874249) (lf 7084324430306089467934) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 8855392018564662329398) (lf 1892547) (lf 1892547))) (node (node (lf 82814444134824463330082835) (lf 3293511) (lf 8707908114877520871436) (lf 82814444134824463330082835)) (node (lf 134702859460757) (lf 13422362659) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 11677319208) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638241481) (lf 8265105231896812109908) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026202252887867526) (lf 3449251) (lf 135249997512726) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 7379400274593406222360) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103366625961301253300994070) (lf 8855220876281263800364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194349) (lf 1130522263792844822) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 1130538761970434152) (lf 4630585349)) (node (lf 810742502000967812) (lf 864777994370547742) (lf 134156257230956) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 1080949679992406044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 8855256909476329340980) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 8560181037701221892104) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 12080930868) (lf 9002947957855609290808) (lf 12819226791)) (node (lf 128107668906181) (lf 9371756724247253647390) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 123158187999296) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657363) (lf 3539285) (lf 8560027918612425900046) (lf 86321931657363)) (node (lf 30239992635415) (lf 954875276826345539) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206729) (lf 918834384642424872) (lf 15101206729) (lf 15101206729)) (node (lf 7315742765) (lf 1130517864806744072) (lf 7315742765) (lf 7315742765))) (node (node (lf 10330573028832560988180) (lf 131954482479139) (lf 8707745990788493377558) (lf 10330573028832560988180)) (node (lf 1564827) (lf 1080947480969150488) (lf 1564827) (lf 1564827)) (node (lf 9076770979996205891734) (lf 8855301941074556616748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852679253) (lf 14496235547) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 7231790284410349322248) (lf 13221798021)) (node (lf 1035927981061849222) (lf 94560953106467) (lf 7305793448880598712356) (lf 1035927981061849222)) (node (lf 47833655336967) (lf 98966515908636) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114603743) (lf 8855355988668131672116) (lf 17114603743) (lf 17114603743))) (node (node (lf 11611119757) (lf 3359031) (lf 6051171644292049518604) (lf 11611119757)) (node (lf 131954281660588) (lf 13087719478) (lf 8560262135479863541828) (lf 131954281660588)) (node (lf 15772262603) (lf 8265042151815214858270) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 8855355999663247949896) (lf 7986815079) (lf 7986815079))) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 118757188632596) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 16107462768) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 13422362664) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080994217999302828) (lf 972862741059141644) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7969822186296669536392) (lf 900827138058944536) (lf 130852890460196) (lf 7969822186296669536392)) (node (lf 499757) (lf 7379508360984463310872) (lf 499757) (lf 499757)) (node (lf 12691792317210438467608) (lf 9371900847131911159852) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 129751499767816) (lf 13355786375)) (node (lf 15772000427) (lf 116561319460904) (lf 9003056033251550101540) (lf 15772000427)) (node (lf 57729259987013) (lf 131951865233436) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709958062288) (lf 8265006136212335362102) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11745353871) (lf 3350935) (lf 8560027917512914272268) (lf 11745353871)) (node (lf 64325255864341) (lf 954868679756505152) (lf 9003074066341757288518) (lf 64325255864341)) (node (lf 114912724082885) (lf 8855446048566051340318) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 139651667968076) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879251) (lf 3244397) (lf 7674737328758622568468) (lf 118207768879251)) (node (lf 35737953542185) (lf 1080981565829988419) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206549) (lf 17046683688) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788341934) (lf 16845537300) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 990878240020267148) (lf 734173611149213724) (lf 127555697705016) (lf 990878240020267148)) (node (lf 8523341879) (lf 7822320290746845429784) (lf 8523341879) (lf 8523341879)) (node (lf 15101272217) (lf 9371765740242601426990) (lf 15101272217) (lf 15101272217)) (node (lf 9372058511608756486326) (lf 1130537659237564472) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 155653) (lf 16577798329) (lf 1130531062973005892) (lf 155653)) (node (lf 10551816850382935736334) (lf 810733699330375708) (lf 114362363281476) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 7822338305145354944536) (lf 12953575599) (lf 12953575599)) (node (lf 761883) (lf 9371810776238875213870) (lf 761883) (lf 761883))) (node (node (lf 13355901063) (lf 3277077) (lf 6789140484234552836104) (lf 13355901063)) (node (lf 59926403964965) (lf 139648916504616) (lf 8707691956389057855526) (lf 59926403964965)) (node (lf 57730333745223) (lf 9372026939125384740892) (lf 57730333745223) (lf 57730333745223)) (node (lf 942187) (lf 8265042165009354391606) (lf 942187) (lf 942187))) (node (node (lf 1171597) (lf 3547567) (lf 8707610877302113878028) (lf 1171597)) (node (lf 93091568025196665124454420) (lf 1008911880586788928) (lf 8707908152260916215888) (lf 93091568025196665124454420)) (node (lf 130306155323589) (lf 900814488306286632) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129453998121) (lf 9371954907919625748556) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118207768879239) (lf 3408241) (lf 9003074038853966594068) (lf 118207768879239)) (node (lf 11511056563710483300376) (lf 1144037461594194016) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9002984002601856041108) (lf 1008923970718318632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 1130522263658627092) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1335431) (lf 893021) (lf 1130537660848177232) (lf 1335431)) (node (lf 1466531) (lf 1080953531236483100) (lf 129756331606096) (lf 1466531)) (node (lf 614467) (lf 86871887822876) (lf 614467) (lf 614467)) (node (lf 1663131) (lf 8855392014166615818286) (lf 1663131) (lf 1663131))) (node (node (lf 13490004101) (lf 3522847) (lf 8707691939896383438856) (lf 13490004101)) (node (lf 15906218125) (lf 1144008874291871788) (lf 7305793459875714990136) (lf 15906218125)) (node (lf 128106595147973) (lf 6641611579735509680158) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 109964048269376) (lf 1990851) (lf 1990851))) (node (node (lf 14161207443) (lf 3440973) (lf 91268994875406) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 954873077803057219) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513262256791060552) (lf 864790088797028392) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7315742763) (lf 9372026976508780085344) (lf 7315742763) (lf 7315742763))) (node (node (lf 31337759301653) (lf 3416479) (lf 6789149499130388987926) (lf 31337759301653)) (node (lf 516123) (lf 7084261376612771282968) (lf 516123) (lf 516123)) (node (lf 135804250415315) (lf 7896017206044386557996) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175177961) (lf 11006148635) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 4630683653) (lf 8523751489) (lf 1130538762373087342) (lf 4630683653)) (node (lf 1368103) (lf 10940039198) (lf 6789149506826970382372) (lf 1368103)) (node (lf 112713432342661) (lf 6715398554930970476572) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832804045) (lf 8265006135112823734324) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3457325) (lf 8560226073697495678984) (lf 42334217805837)) (node (lf 131403384938639) (lf 1008913530995081268) (lf 8781713129760258621496) (lf 131403384938639)) (node (lf 128107132035209) (lf 8855256897381701435422) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 8855392024062220468288) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283283) (lf 3490135) (lf 8707691943194918322190) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 1144026466477916236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167571) (lf 1080963973643681832) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 1130537656016338952) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307280507029) (lf 107212584583192) (lf 8707836062781040951318) (lf 119307280507029)) (node (lf 2056347) (lf 94568200896536) (lf 2056347) (lf 2056347)) (node (lf 48934106603593) (lf 112161729380396) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662517) (lf 16846258284) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 82472499068936) (lf 2617319431)) (node (lf 31338833174537) (lf 105564055535656) (lf 7969885242734605287460) (lf 31338833174537)) (node (lf 127008023060679) (lf 7822284264148849655836) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 139650057355316) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3522871) (lf 91268860657676) (lf 112711552966797)) (node (lf 12282405043) (lf 1080963977066709046) (lf 8781695121958818873412) (lf 12282405043)) (node (lf 59928551710789) (lf 8855355976573503766558) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 139651399532616) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309060) (lf 3195235) (lf 135249863294996) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 17046683715) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 1144024264971190312) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574767) (lf 1130537656284774412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 221203) (lf 10201096216) (lf 108862791794726) (lf 221203)) (node (lf 12685058221) (lf 7379517368183718068248) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509769) (lf 9372026947921477763116) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880247) (lf 1130534359494672422) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 286727) (lf 16443449529) (lf 1130538759554515012) (lf 286727)) (node (lf 105014031999119) (lf 878307490923020316) (lf 130855037943876) (lf 105014031999119)) (node (lf 12819292319) (lf 117657945423896) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 112161863598126) (lf 1810643) (lf 1810643))) (node (node (lf 22541666164743) (lf 3424537) (lf 9002749773083725561864) (lf 22541666164743)) (node (lf 11068532857727317475340) (lf 864785697394393132) (lf 8707755006783841157158) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 864777994169024542) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 8265060179407863906358) (lf 1892581) (lf 1892581))) (node (node (lf 1155209) (lf 3260741) (lf 8560172032700990390284) (lf 1155209)) (node (lf 134702322573461) (lf 1080969471201927232) (lf 8781713147352444665944) (lf 134702322573461)) (node (lf 8707854109071898132676) (lf 1008900880973791272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282128667113555558440) (lf 139652204838996) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488007) (lf 3228021) (lf 108861718052886) (lf 100615985488007)) (node (lf 106115288719513) (lf 1144046255204073539) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106587207) (lf 1144037459110920232) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584194665) (lf 1130537656821645332) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1597579) (lf 8523800687) (lf 1130534362850115672) (lf 1597579)) (node (lf 55528357437477) (lf 1144021518205829148) (lf 129756868477016) (lf 55528357437477)) (node (lf 1663171) (lf 819740897712603164) (lf 1663171) (lf 1663171)) (node (lf 6510321741) (lf 8855446057362144362542) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3260709) (lf 7969876220142187741192) (lf 1138699)) (node (lf 1433647) (lf 1008901980485607470) (lf 9002893914660080746552) (lf 1433647)) (node (lf 114912455614601) (lf 7822203200455068467230) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 112163071557696) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3211601) (lf 127552879132686) (lf 46731190509587)) (node (lf 31339772796967) (lf 1080973874818842696) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 954862082686615592) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726059) (lf 1130485978969063432) (lf 15906726059) (lf 15906726059))) (node (node (lf 48932092846103) (lf 3539325) (lf 8707691947592964833302) (lf 48932092846103)) (node (lf 1564861) (lf 783709901133512728) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 8264961094718503436332) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 13153894427) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 8707493781512778776584) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 954849988058832926) (lf 9002758795676143108132) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 7822203199355556839452) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826911) (lf 7822320306140008218676) (lf 1826911) (lf 1826911))) (node (node (lf 11610988683) (lf 3457327) (lf 9002983960264349253640) (lf 11610988683)) (node (lf 1581231) (lf 1080971125033140276) (lf 8560181070686570725444) (lf 1581231)) (node (lf 8560226109437932765320) (lf 7896071241543333707806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 9371909865326282195008) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190661) (lf 3277145) (lf 7231799298206673846292) (lf 99516071190661)) (node (lf 105015777091751) (lf 14228676692) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 12885426216) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823949) (lf 1130485979237498892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 819744752580083736) (lf 101166076067876) (lf 101715094446217)) (node (lf 4362575917) (lf 6715398552731947221016) (lf 4362575917) (lf 4362575917)) (node (lf 48934106505241) (lf 9371864818334892130348) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443416757) (lf 16509747227) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764852231) (lf 3260681) (lf 91268592222216) (lf 4764852231)) (node (lf 57728185999397) (lf 109964249595944) (lf 9076689887159191650340) (lf 57728185999397)) (node (lf 963880284776317062) (lf 7822320292945868685340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 12986944728738600517712) (lf 9371954894725486215220) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25840603750407) (lf 3309881) (lf 114358605185036) (lf 25840603750407)) (node (lf 16308953267) (lf 900827140743299136) (lf 8560226107782356140102) (lf 16308953267)) (node (lf 59928820162573) (lf 131951999451166) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 8855401035659521736776) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 3178857) (lf 9076545763175022510100) (lf 47830836387863)) (node (lf 1515577) (lf 1080980469741125716) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 1008918473160097832) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203907735727) (lf 1130512367651176462) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 963853888912908312) (lf 129753513033766) (lf 1269899)) (node (lf 1564735) (lf 8855256894083166552088) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 9371756733043346669614) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 1130512370469748792) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135256306548920) (lf 1130533262130511942) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 10940022812) (lf 118760544075846) (lf 999903581552459926)) (node (lf 17114325151) (lf 8265096191712208519192) (lf 17114325151) (lf 17114325151)) (node (lf 1827027) (lf 8855355985369596788782) (lf 1827027) (lf 1827027))) (node (node (lf 9740205152082650513412) (lf 3473693) (lf 8560036922513145774088) (lf 9740205152082650513412)) (node (lf 11611234469) (lf 918841537910636588) (lf 8560262118987189125158) (lf 11611234469)) (node (lf 57729259970569) (lf 1008893184392364062) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 131953610063926) (lf 1876131) (lf 1876131))) (node (node (lf 114358739894408) (lf 3211591) (lf 7969930265536739541004) (lf 114358739894408)) (node (lf 134702591025317) (lf 1144021520621748288) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854107422429315212) (lf 819750793317302312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 131956428636256) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6715326495144419672198) (lf 3211639) (lf 129752439291926) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 6641530511643681980440) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254295) (lf 95669054717996) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510992464) (lf 1130504671606538262) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 872488965) (lf 1148555360443678910) (lf 1130533264412213352) (lf 872488965)) (node (lf 99517413499013) (lf 819744752982736926) (lf 130857453863016) (lf 99517413499013)) (node (lf 46734143692805) (lf 954848888546983964) (lf 46734143692805) (lf 46734143692805)) (node (lf 761941) (lf 7527091336166825705524) (lf 761941) (lf 761941))) (node (node (lf 13624254603) (lf 3211559) (lf 9002893888271801679880) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 900818892459933748) (lf 9002902921859335503928) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 9371729702649489375262) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 8855355995265201438784) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3424597) (lf 6789140487533087719438) (lf 46732801155093)) (node (lf 34638441930775) (lf 13690830915) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206733) (lf 1144013269854748712) (lf 15101206733) (lf 15101206733)) (node (lf 1941613) (lf 1130504670667014152) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846089) (lf 3506559) (lf 7674728322658879438870) (lf 48932092846089)) (node (lf 2056381) (lf 954846689523728408) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571270) (lf 7822284272944942678060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 13288824902) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 8559928836122088685576) (lf 13221601413)) (node (lf 819750800901554310) (lf 1080950779504255006) (lf 8781478931584518651940) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 9371729701549977747484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 9371846808334429126708) (lf 6376054815) (lf 6376054815))) (node (node (lf 10537246853) (lf 3424565) (lf 8781713103371979554824) (lf 10537246853)) (node (lf 16174817453) (lf 878307492667850806) (lf 7969930296323065118788) (lf 16174817453)) (node (lf 7181279307) (lf 109961766567966) (lf 7181279307) (lf 7181279307)) (node (lf 15369543845) (lf 112163608428616) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670533) (lf 3440987) (lf 101165002326036) (lf 117108525670533)) (node (lf 135802102669479) (lf 15033720928) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 1080969471201902632) (lf 64327403610181) (lf 64327403610181)) (node (lf 8855504637150434525356) (lf 1130511268005314572) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 828746454143238280) (lf 878307490654584856) (lf 118758262374436) (lf 828746454143238280)) (node (lf 4094074909) (lf 8855220865286147522584) (lf 4094074909) (lf 4094074909)) (node (lf 53332287234073) (lf 131952938975276) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975260727) (lf 828752495148040219) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 114358336749576) (lf 9597689991)) (node (lf 3154485291) (lf 548904) (lf 9002983975657512042532) (lf 3154485291)) (node (lf 1646665) (lf 116558702215196) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 105565330604086) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745222795) (lf 3473723) (lf 130851279847436) (lf 11745222795)) (node (lf 64324987412517) (lf 12886237248) (lf 9002983994349209714758) (lf 64324987412517)) (node (lf 100344827885064449117683724) (lf 8265105202209998159902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 116561923440716) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 7305793440084505690132) (lf 84023517546404981246148614)) (node (lf 35737953558569) (lf 1144030866671910996) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307415701) (lf 14362001448) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017710) (lf 1130533258372415502) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85837127663780156267462668) (lf 1144003925751349272) (lf 108863999754296) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 8265006119719660945432) (lf 8523358271) (lf 8523358271)) (node (lf 14564368537) (lf 7822239238048180518958) (lf 14564368537) (lf 14564368537)) (node (lf 140204310323415) (lf 1062950674377408539) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1335429) (lf 2089211) (lf 1130522267685158992) (lf 1335429)) (node (lf 319523) (lf 954848888547205148) (lf 134153707094086) (lf 319523)) (node (lf 12953559225) (lf 8855446045267516456984) (lf 12953559225) (lf 12953559225)) (node (lf 1728715) (lf 123156980039726) (lf 1728715) (lf 1728715))) (node (node (lf 10268778631) (lf 3408159) (lf 7305739390291907379208) (lf 10268778631)) (node (lf 11611185293) (lf 1008900885470511148) (lf 8707908129171172032550) (lf 11611185293)) (node (lf 57730333745161) (lf 7527046288075924013086) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892515) (lf 8265105215404137693238) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3342663) (lf 8781713105571002810380) (lf 10134659219)) (node (lf 134702322458773) (lf 13423108168) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 963865983540641832) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145161) (lf 8855401042256591503444) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 6789140491931134230550) (lf 7896026205551489900678)) (node (lf 499755) (lf 7526974227183351070744) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 9371729710346070769708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 1130533258909286422) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1409392645) (lf 1040497) (lf 1130534364192292972) (lf 1409392645)) (node (lf 1026919682631049378) (lf 878307491057238046) (lf 135255768875116) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 1144000075715117084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 761885) (lf 7527136372163099492404) (lf 761885) (lf 761885))) (node (node (lf 1155085) (lf 3457321) (lf 8707754990291166740488) (lf 1155085)) (node (lf 11745419407) (lf 12080144436) (lf 8707836081472738623544) (lf 11745419407)) (node (lf 119310502109321) (lf 7084369466302363254814) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 131954281152576) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190675) (lf 3359063) (lf 8707601871202370748430) (lf 99516071190675)) (node (lf 65424633159703) (lf 954875284275494988) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 12214255656) (lf 16174948553) (lf 16174948553)) (node (lf 7584194637) (lf 1130522262853320712) (lf 7584194637) (lf 7584194637))) (node (node (lf 10330573028832560988168) (lf 734172511369134104) (lf 7674737329858134196246) (lf 10330573028832560988168)) (node (lf 2056383) (lf 1143997876691861528) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061472918) (lf 9371810775139363586092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 16846094424) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 7305577260705321746440) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 107213926793256) (lf 7969876235535350530084) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 8855247889082935050268) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15101321375) (lf 116560312827956) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758603405) (lf 3408183) (lf 5534689831825006821388) (lf 13758603405)) (node (lf 1466419) (lf 954863187500105782) (lf 8707836088069808390212) (lf 1466419)) (node (lf 13758980235) (lf 8855337962174994251806) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 9371864833728054919240) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 127553281785876) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 16107044931) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 954873077803057192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 1130522263121756172) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850667656) (lf 918823944382414872) (lf 134151425392676) (lf 972878684850667656)) (node (lf 499741) (lf 7527082313574408159256) (lf 499741) (lf 499741)) (node (lf 12691792317210304249880) (lf 8265105209906579554348) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 65427854778423) (lf 1130517866820010022) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 130851011411976) (lf 10134610055)) (node (lf 11745452171) (lf 117660831105064) (lf 8781713118765142343716) (lf 11745452171)) (node (lf 40136939708425) (lf 139648446742556) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709823844560) (lf 8855301946572114755638) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 96217938911371) (lf 3375425) (lf 8707601870102859120652) (lf 96217938911371)) (node (lf 64324987297813) (lf 954870336271843392) (lf 9003083073541012045894) (lf 64324987297813)) (node (lf 114912724082829) (lf 9371954882630858309662) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 8855392030659290234956) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 3260781) (lf 8560181044298291658772) (lf 87421443301511)) (node (lf 35737953542169) (lf 1080981571400237142) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 963886874261880872) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144045712696983726) (lf 1130494775867523092) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 990895282651873428) (lf 711654507528044572) (lf 129754720993336) (lf 990895282651873428)) (node (lf 4228243487) (lf 7896107267041817853976) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 105564793733166) (lf 14564270233) (lf 14564270233)) (node (lf 16577896681) (lf 1130538758749208632) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 286725) (lf 16577667257) (lf 1130533261996294212) (lf 286725)) (node (lf 10551960982613777399830) (lf 819740898585133084) (lf 118760409858116) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8855355973274968883224) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 109962840309806) (lf 679963) (lf 679963))) (node (node (lf 13356032135) (lf 3162391) (lf 7969732104954111623176) (lf 13356032135)) (node (lf 59926403915789) (lf 139646432993320) (lf 7969876236634862157862) (lf 59926403915789)) (node (lf 48933166964745) (lf 783713199668396062) (lf 48933166964745) (lf 48933166964745)) (node (lf 876611) (lf 8855337975369133785142) (lf 876611) (lf 876611))) (node (node (lf 1171593) (lf 3178821) (lf 8707691942095406694412) (lf 1171593)) (node (lf 93091568025198314593222676) (lf 1008911876090257472) (lf 8781713142954398154832) (lf 93091568025198314593222676)) (node (lf 114912724033677) (lf 918828887084204072) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040712) (lf 9372026965513663807564) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782161559) (lf 3482023) (lf 90170020102166) (lf 118209782161559)) (node (lf 106115288719541) (lf 1144037459110920259) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 1080981565829988392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211049) (lf 1130531059751780372) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1597575) (lf 892989) (lf 1130538760359821392) (lf 1597575)) (node (lf 1351717) (lf 1080949679992627228) (lf 130855843250256) (lf 1351717)) (node (lf 680003) (lf 8264852999531353325596) (lf 680003) (lf 680003)) (node (lf 9224371956932425629850) (lf 9371900848231422787630) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3178789) (lf 9002839845076273135624) (lf 110511187370117)) (node (lf 103915460010125) (lf 1144008871808360492) (lf 7969876246530466807864) (lf 103915460010125)) (node (lf 110514274869385) (lf 6715398556030482104350) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 7822320312737077985344) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 108861181181966) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 954873085252239432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1513271052884082760) (lf 900818886352863272) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7449960523) (lf 1130480481410842632) (lf 7449960523) (lf 7449960523))) (node (node (lf 48929945346069) (lf 3441021) (lf 8560036930209727168534) (lf 48929945346069)) (node (lf 417835) (lf 7379409281792660979736) (lf 417835) (lf 417835)) (node (lf 119311441748119) (lf 8855247897879028072492) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177937) (lf 11140382747) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 4630814725) (lf 925793) (lf 1130538762775740532) (lf 4630814725)) (node (lf 30239724216359) (lf 10603749406) (lf 7969741127546529169444) (lf 30239724216359)) (node (lf 125908377215173) (lf 7084333436405832597532) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832803997) (lf 8855301945472603127860) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797112474035109892) (lf 3506477) (lf 8560262102494514708488) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 1080962874132037667) (lf 9003074058645175894072) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 9371765731446508404766) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 9371900858127027437632) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 3539287) (lf 8707836058382994440206) (lf 86321931657349)) (node (lf 101717107957927) (lf 1144026463994478659) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 1144014369366392872) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 1130538755527983112) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 101715094462601) (lf 774708756306296856) (lf 8781623039076013375510) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 8855211858086892765208) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 48934106603545) (lf 7822338316140471222316) (lf 48934106603545) (lf 48934106603545)) (node (lf 134706483601589) (lf 15973179502) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 7969669054559328321544) (lf 4764803079)) (node (lf 57728185999399) (lf 109955994943523) (lf 8560181053094384680996) (lf 57728185999399)) (node (lf 118210990497927) (lf 8855301932278463594524) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510338137) (lf 8855392017465150701620) (lf 6510338137) (lf 6510338137))) (node (node (lf 7527046286980775231620) (lf 3178809) (lf 101164465455116) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 1144014371850010678) (lf 9003074065242245660740) (lf 12148170899)) (node (lf 51132727140421) (lf 116558836432926) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798663) (lf 7896161336625625464904) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3228003) (lf 8707601874500905631764) (lf 1237015)) (node (lf 9076626847213796245654) (lf 17047249022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530389) (lf 13690830888) (lf 119311307530389) (lf 119311307530389)) (node (lf 110621361578709332567834670) (lf 16845488142) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1286299) (lf 13087473688) (lf 114360350015526) (lf 1286299)) (node (lf 12685058205) (lf 7527091320773662916632) (lf 12685058205) (lf 12685058205)) (node (lf 15101272279) (lf 98967723868206) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 1130537658029604902) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 548871) (lf 15638143161) (lf 1130517868967493702) (lf 548871)) (node (lf 122606218043535) (lf 900805692213452828) (lf 134153572876356) (lf 122606218043535)) (node (lf 17114325175) (lf 123155503644696) (lf 17114325175) (lf 17114325175)) (node (lf 1810635) (lf 7822338317239982850094) (lf 1810635) (lf 1810635))) (node (node (lf 40134926082057) (lf 3375389) (lf 6789149491433807593480) (lf 40134926082057)) (node (lf 11068532865973856059404) (lf 864785690951942188) (lf 9002902911963730853926) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 900806791724859422) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 8855355989767643299894) (lf 1925349) (lf 1925349))) (node (node (lf 14026907785) (lf 3293509) (lf 8707745985290935238668) (lf 14026907785)) (node (lf 103916265447589) (lf 1080971125838446656) (lf 9003074076237361938520) (lf 103916265447589)) (node (lf 8117504253868195217548) (lf 1080958476085461032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960348811304) (lf 123159664394326) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 118208171532423) (lf 3277173) (lf 114359276273686) (lf 118208171532423)) (node (lf 12953526455) (lf 1144046259834699888) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 1144046255204073512) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129722695761) (lf 1130538756333289492) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1335443) (lf 14093884494345342271550) (lf 1098997064119549979) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 107212987236382) (lf 130856380121176) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 864776894657396764) (lf 1728707) (lf 1728707)) (node (lf 794717) (lf 9371954891426951331886) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3309861) (lf 8560172030501967134728) (lf 1006739467)) (node (lf 25841409253391) (lf 819754092724666420) (lf 7969885253729721565240) (lf 25841409253391)) (node (lf 128107668906183) (lf 7895990176750040891422) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 7822338327135587500096) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3244369) (lf 129751902421006) (lf 29139004497941)) (node (lf 31339772796951) (lf 1144024264971190339) (lf 31339772796951) (lf 31339772796951)) (node (lf 132505178579145) (lf 963869282075574312) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943819) (lf 10402988040) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759285257) (lf 3383707) (lf 8781478923887937257494) (lf 31337759285257)) (node (lf 1548467) (lf 810731499300388888) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 8855256905078282829868) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 13154607172) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 6051171642093026263048) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 963857187447791646) (lf 7305739405685070168100) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 7895990175650529263644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338135) (lf 7896107282434980642868) (lf 6510338135) (lf 6510338135))) (node (node (lf 13758472331) (lf 3506479) (lf 8707908112678497615880) (lf 13758472331)) (node (lf 16174817455) (lf 1144013272338382900) (lf 8707755023276515573828) (lf 16174817455)) (node (lf 8560262138234951729288) (lf 8265006123018195828766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 8855446067257749012544) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235077) (lf 3293529) (lf 7674521155976508391444) (lf 117108257235077)) (node (lf 105015777091735) (lf 14362632278) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 954868679756480552) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 16845471756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119307280490633) (lf 819738699561877528) (lf 107763145932836) (lf 119307280490633)) (node (lf 4362575901) (lf 95667712540696) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 116559775957036) (lf 53332287332425) (lf 53332287332425)) (node (lf 1103514964915290292) (lf 16510050422) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 101164197019656) (lf 2617434119)) (node (lf 57727112224777) (lf 112155286634531) (lf 8560262117887677497380) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 8855337961075482624028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025179345) (lf 9372026952319524274228) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1215988393071165446) (lf 3359035) (lf 118756651761676) (lf 1215988393071165446)) (node (lf 8929043885775664726162) (lf 918839882200670272) (lf 8707800060372300988486) (lf 8929043885775664726162)) (node (lf 59928551661581) (lf 139648580960286) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 8855446071655795523656) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 3211625) (lf 8707691946493453205524) (lf 47832447000599)) (node (lf 35737953558581) (lf 1080980471888609364) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 1080976068271767592) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773485231) (lf 1130517865209397262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 1080953530968047640) (lf 130853024677926) (lf 1286173)) (node (lf 4362592311) (lf 105563317338136) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493385) (lf 7084369475098456277038) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577650871) (lf 1130517868027969592) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 1108019664322756792) (lf 1130534361642156102) (lf 1106053)) (node (lf 999903581552459918) (lf 10469531676) (lf 127556637229126) (lf 999903581552459918)) (node (lf 1581121) (lf 8855392002071987912728) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 9371864819434403758126) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 8707610875103090622472) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 11544059948) (lf 8707836071577133973542) (lf 11611234445)) (node (lf 57730333810761) (lf 1080950779504033822) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925351) (lf 139650191573046) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3227975) (lf 8707836057283482812428) (lf 1204243)) (node (lf 134702591025301) (lf 918844280247222339) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898083468) (lf 864786790262095912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257865) (lf 139653010145376) (lf 15638257865) (lf 15638257865))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 130851950936086) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 6715317487938654404632) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 7895990184446622285868) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1130511268676403222) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409359877) (lf 1148555360443547838) (lf 1130534363923857512) (lf 1409359877)) (node (lf 125906229502117) (lf 819741998096760862) (lf 135255500439656) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 963856087935942684) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241820701) (lf 100067638165556) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3227943) (lf 7674737322161552801800) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 900818886352986164) (lf 8560226100085774745656) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 7379508364282998194206) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 116561118134336) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3473749) (lf 7231862345302922264590) (lf 46732801187861)) (node (lf 31339772698647) (lf 13691805772) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 864791188308672552) (lf 16174948557) (lf 16174948557)) (node (lf 7584194667) (lf 1130511267736879112) (lf 7584194667) (lf 7584194667))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 7969876227838769135638) (lf 10330428896601853558792)) (node (lf 1564851) (lf 963853888912687128) (lf 1564851) (lf 1564851)) (node (lf 8191327264458147414166) (lf 7896071249239915102252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 16845946950) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 8707502788712033533960) (lf 11074183301)) (node (lf 1035927981531652258) (lf 1080971123556745246) (lf 9002839860469435924516) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 7084360458003596869660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523603999) (lf 7896125296833490157620) (lf 8523603999) (lf 8523603999))) (node (node (lf 11610988677) (lf 3506485) (lf 9003074032256896827400) (lf 11610988677)) (node (lf 1974445) (lf 900819985864613942) (lf 8560226106682844512324) (lf 1974445)) (node (lf 5167996939) (lf 7822320294045380313118) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 7822338331533634011208) (lf 1892455) (lf 1892455))) (node (node (lf 117110136348821) (lf 3473755) (lf 107762072190996) (lf 117110136348821)) (node (lf 135802102669463) (lf 15033172035) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 1144019866924613672) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080994218401956012) (lf 1130512367516958732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 972861642219094152) (lf 900809545872900120) (lf 127554355527716) (lf 972861642219094152)) (node (lf 499765) (lf 9371729699350954491928) (lf 499765) (lf 499765)) (node (lf 12691792317210438565960) (lf 139649520484396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 65428660084791) (lf 1130504672680280102) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 118756383326216) (lf 10134560903)) (node (lf 11745468587) (lf 1597480) (lf 9076770951952484466724) (lf 11745468587)) (node (lf 44535120453701) (lf 117658213859356) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958095064) (lf 7822284278442500816950) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10671480967) (lf 3506491) (lf 135249326424076) (lf 10671480967)) (node (lf 31339638464533) (lf 12885450816) (lf 8707908146763358076998) (lf 31339638464533)) (node (lf 100344827939107644646129676) (lf 8855401012569777553438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 123158993305676) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 3342697) (lf 7674728321559367811092) (lf 87421443301523)) (node (lf 35737953558553) (lf 1008923975214694486) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 15033172008) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080995317913796782) (lf 1130537656418992142) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 103914386137229) (lf 1143997876692082712) (lf 114361557975096) (lf 103914386137229)) (node (lf 4228309039) (lf 8855301930079440338968) (lf 4228309039) (lf 4228309039)) (node (lf 15101272265) (lf 8264961095818015064110) (lf 15101272265) (lf 15101272265)) (node (lf 140204310323383) (lf 1130533261190987832) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1597573) (lf 2056435) (lf 1130531063778312272) (lf 1597573)) (node (lf 1351843) (lf 954870333855924252) (lf 135253218738246) (lf 1351843)) (node (lf 106115624304824) (lf 9372026936926361485336) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056403) (lf 131953073193006) (lf 2056403) (lf 2056403))) (node (node (lf 13490004103) (lf 3440927) (lf 7674674271766769500168) (lf 13490004103)) (node (lf 15906218149) (lf 1008900880973979692) (lf 9003056034351061729318) (lf 15906218149)) (node (lf 99135164195684672269221896) (lf 94568603549726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990891) (lf 8855401025763917086774) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3375433) (lf 6051198666989325418510) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 13422362691) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 1008901980485435432) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110461640) (lf 8855446078252865290324) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7305649325995941199894) (lf 7896026205551422750854)) (node (lf 499739) (lf 85772107743256) (lf 499739) (lf 499739)) (node (lf 103367511405016791359471638) (lf 7084360466799689891884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175194345) (lf 1130534358420930582) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2483134469) (lf 1040481) (lf 1099008059235991579) (lf 2483134469)) (node (lf 1026915284114751620) (lf 900806791725080606) (lf 134156391448686) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 7527046286976412385308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305045) (lf 105565196386356) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3375405) (lf 8781541966586139164680) (lf 24740957888523)) (node (lf 16040452263) (lf 13087703092) (lf 8781623057767711047736) (lf 16040452263)) (node (lf 128106595131529) (lf 7379517371482252951582) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 139650862661696) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235091) (lf 3408215) (lf 9002749776382260445198) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 963882476215304259) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16175079633) (lf 954863182198259752) (lf 16175079633) (lf 16175079633)) (node (lf 7584194605) (lf 1130531058946473992) (lf 7584194605) (lf 7584194605))) (node (node (lf 10330573028832560971784) (lf 702645109250031640) (lf 8560181045397803286550) (lf 10330573028832560971784)) (node (lf 1466539) (lf 6420241640352802766872) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 7896107278036934131756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 16846225512) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 3350935) (lf 7674512142180183867400) (lf 1105927)) (node (lf 31338833174565) (lf 98966985670696) (lf 8560172045895129923620) (lf 31338833174565)) (node (lf 12027664485213765386246) (lf 7084369465202851627036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114587351) (lf 117659824472116) (lf 17114587351) (lf 17114587351))) (node (node (lf 13758734477) (lf 3424567) (lf 6789077436038792790028) (lf 13758734477)) (node (lf 3691421747) (lf 954863182198366262) (lf 8781623064364780814404) (lf 3691421747)) (node (lf 1053954476615417994) (lf 9371846796239801221150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 117661166649416) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309074) (lf 3408225) (lf 129752305074196) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 16107724912) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 963880277192015912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574827) (lf 1130531059214909452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 972878684850651272) (lf 918817891968114712) (lf 135250937036836) (lf 972878684850651272)) (node (lf 12953559221) (lf 98966247473176) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509781) (lf 8855401020266358947884) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798700558169410289718) (lf 1130522264866586662) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3490067) (lf 134149546344456) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 123151745089571) (lf 9003074047650059616292) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 8855392004271011168284) (lf 48933703852103) (lf 48933703852103)) (node (lf 843877) (lf 9371810780636921724982) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3408193) (lf 6789149493632830849036) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 963875884313002048) (lf 8560262142076933308496) (lf 93089501971846011145191444)) (node (lf 130305886871749) (lf 9372026940224896368670) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 8265105227498765598796) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 3309933) (lf 8560226080294565445652) (lf 100615985504407)) (node (lf 31339638497305) (lf 1144031961552699459) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834406084) (lf 1008922871206674472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 1130504671472320532) (lf 1974385) (lf 1974385))) (node (node (lf 990895282651873420) (lf 107212853018652) (lf 130854232637496) (lf 990895282651873420)) (node (lf 8523341871) (lf 8855337958876459368472) (lf 8523341871) (lf 8523341871)) (node (lf 8265118743802991411352) (lf 7822284274044454305838) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16577896665) (lf 1130512371275055172) (lf 16577896665) (lf 16577896665)))))) (node (node (node (node (node (lf 90119) (lf 16443580633) (lf 1130534361507938372) (lf 90119)) (node (lf 10551960982613777399822) (lf 864780749122306076) (lf 127556503011396) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 9371864807339775852568) (lf 17114341567) (lf 17114341567)) (node (lf 12765570287955020955674) (lf 7822320302841473335342) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7305658333200028598407) (lf 3375385) (lf 8560027915313891016712) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 139651063988264) (lf 8707745999584586399782) (lf 11068316684945203691532)) (node (lf 57729259986953) (lf 810734797835272222) (lf 57729259986953) (lf 57729259986953)) (node (lf 942147) (lf 112162400469046) (lf 942147) (lf 942147))) (node (node (lf 14026924169) (lf 3195205) (lf 9002839847275296391180) (lf 14026924169)) (node (lf 101716973740197) (lf 1008913531800387648) (lf 8707908156658962727000) (lf 101716973740197)) (node (lf 130306960629957) (lf 954857684640038952) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040680) (lf 117661971955796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 100615985488019) (lf 3178869) (lf 91269531746326) (lf 100615985488019)) (node (lf 101717107974297) (lf 1144037463741677664) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834291348) (lf 1144031961552699432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 1130533258775068692) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1204363) (lf 1711431637323710524) (lf 1130531064315183192) (lf 1204363)) (node (lf 29140078370853) (lf 1144003926019784732) (lf 135253889826896) (lf 29140078370853)) (node (lf 1614019) (lf 8855148809891132719132) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 8265105211006091182126) (lf 1810525) (lf 1810525))) (node (node (lf 13490135177) (lf 3195173) (lf 7305793433487435923464) (lf 13490135177)) (node (lf 130303739076749) (lf 11678277678) (lf 8560172056890246201400) (lf 130303739076749)) (node (lf 119311039013063) (lf 7084333437505344225310) (lf 119311039013063) (lf 119311039013063)) (node (lf 1597603) (lf 8265042170506912530496) (lf 1597603) (lf 1597603))) (node (node (lf 1220629) (lf 3490125) (lf 114358739402766) (lf 1220629)) (node (lf 9002857885867424645268) (lf 963880284506996808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513271053890756680) (lf 918833285130780712) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16040960235) (lf 1130481580922486792) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301641) (lf 3473789) (lf 8707610882799672016918) (lf 31337759301641)) (node (lf 417819) (lf 8855148807692109463576) (lf 417819) (lf 417819)) (node (lf 122610110881991) (lf 7084369473998944649260) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145169) (lf 16845684774) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 9463472261) (lf 925761) (lf 76974940848136) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 13087522846) (lf 8560036937906308562980) (lf 88858040197222780681601030)) (node (lf 117111478853765) (lf 7527055294175667142684) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832738461) (lf 9371810779537410097204) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797121270128132100) (lf 3359023) (lf 8707836055084459556872) (lf 9887797121270128132100)) (node (lf 12953444525) (lf 1080962877555081268) (lf 7674737355146901635140) (lf 12953444525)) (node (lf 8560262142083443769540) (lf 105563719991326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 8265105220901695832128) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 3178841) (lf 8707908115977032499214) (lf 99516339658901)) (node (lf 101717107957911) (lf 1144026468625399884) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309199059) (lf 900825483422728232) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873101) (lf 1130481581190922252) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119307280507017) (lf 810737553325326360) (lf 8707908120375079010326) (lf 119307280507017)) (node (lf 1548349) (lf 9371720692151699734552) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 7896125292435443646508) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547861) (lf 16846274670) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 8707538817509052563464) (lf 1543626759)) (node (lf 57727112241161) (lf 109962102112296) (lf 8707755005684329529380) (lf 57727112241161)) (node (lf 127008023044231) (lf 9371810766343270563868) (lf 127008023044231) (lf 127008023044231)) (node (lf 6510338129) (lf 8855401024664405458996) (lf 6510338129) (lf 6510338129))) (node (node (lf 1171471) (lf 3211577) (lf 107761535320076) (lf 1171471)) (node (lf 16308936883) (lf 1144014369366499382) (lf 9003083072441500418116) (lf 16308936883)) (node (lf 59928820162629) (lf 117658348077086) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 8265096218100487585864) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238247673875) (lf 3309923) (lf 9002749779680795328532) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 963886874261880899) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 954875276826345512) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735787) (lf 1130494775464869902) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302683) (lf 954852741401444376) (lf 118758396592166) (lf 1302683)) (node (lf 12684992669) (lf 7896026202248525037592) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509721) (lf 7822230230848925761582) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 1130538757541249062) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 155659) (lf 135256306680024) (lf 1130522267014070342) (lf 155659)) (node (lf 855771350710796430) (lf 900827138327379996) (lf 135253084520516) (lf 855771350710796430)) (node (lf 12819226783) (lf 131951596797976) (lf 12819226783) (lf 12819226783)) (node (lf 2056413) (lf 7896125293534955274286) (lf 2056413) (lf 2056413))) (node (node (lf 9740061028098481635332) (lf 3391773) (lf 7674593206973476683784) (lf 9740061028098481635332)) (node (lf 90673421238057828838834188) (lf 878307491996762156) (lf 8560226090190170095654) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 10603528222) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 117659958689846) (lf 1990885) (lf 1990885))) (node (node (lf 1712269) (lf 3342661) (lf 8560181039900245147660) (lf 1712269)) (node (lf 103916265447573) (lf 1144019869408149568) (lf 9003083083436616695896) (lf 103916265447573)) (node (lf 8707800064226900869260) (lf 1144008871808172072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960214593576) (lf 131955757547606) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 118209782210711) (lf 3309941) (lf 118757322850326) (lf 118209782210711)) (node (lf 12416639129) (lf 702645107438092312) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 7084333445201925619756) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194641) (lf 16845553686) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1597587) (lf 140204310257855) (lf 1130537661385048152) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 774706001822973982) (lf 135254426697816) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 900805692213231644) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 9372026949020989390894) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3326245) (lf 8707745983091911983112) (lf 9597722763)) (node (lf 61026049777679) (lf 878301994975412276) (lf 8560181064089500958776) (lf 61026049777679)) (node (lf 119310502125705) (lf 8264925058224903012382) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 7896125303430559924288) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3375445) (lf 130851414065166) (lf 46731190542357)) (node (lf 65424767508531) (lf 1144024269602144328) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432137) (lf 1008905279020367912) (lf 14027432137) (lf 14027432137)) (node (lf 16040943787) (lf 16845438984) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945329673) (lf 3441023) (lf 9076626829067826954262) (lf 48929945329673)) (node (lf 1548459) (lf 900803493189976088) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 7527136367765052981292) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 16845930564) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 6789041405042750504968) (lf 10000375941)) (node (lf 100617059360903) (lf 1008893184392585246) (lf 8560118002699601379364) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 8264925057125391384604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338079) (lf 8265042163909842763828) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049483) (lf 3375413) (lf 8781695088973470040072) (lf 95118293049483)) (node (lf 1974447) (lf 1144013269854871604) (lf 8781541999571487998020) (lf 1974447)) (node (lf 8560262142083443769480) (lf 8855301933377975222302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 9371954901322555981888) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136316053) (lf 3359067) (lf 9002686729286012026900) (lf 117110136316053)) (node (lf 135802505339063) (lf 14362001475) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 963875879145439272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080994218402152652) (lf 1130494775330652172) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119309428007061) (lf 864780748853870616) (lf 108862657576996) (lf 119309428007061)) (node (lf 532541) (lf 7895990173451506008088) (lf 532541) (lf 532541)) (node (lf 53332287332377) (lf 117659287601196) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 16846340214) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 107761266884616) (lf 4764917767)) (node (lf 57728185999369) (lf 112163272884264) (lf 8707836070477622345764) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 7896125283639350624284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 7379562420672666271798) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1215997189164187654) (lf 3391803) (lf 127552744914956) (lf 1215997189164187654)) (node (lf 1482805) (lf 918841539252813888) (lf 8560262136579375169606) (lf 1482805)) (node (lf 100344827939109294114947140) (lf 8265096195010743402526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 9371954905720602493000) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 3228009) (lf 8781478922788425629716) (lf 47830836371475)) (node (lf 31339772813353) (lf 1144030864524427348) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237781) (lf 1144026463994478632) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452463) (lf 1130522263255973902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606868) (lf 1080947480969371672) (lf 135251071254566) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 7822284261949826400280) (lf 4362592303) (lf 4362592303)) (node (lf 15101272277) (lf 7379517380278345973806) (lf 15101272277) (lf 15101272277)) (node (lf 140204310421719) (lf 1130522266074546232) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1138821) (lf 135255501242552) (lf 1130537660177088582) (lf 1138821)) (node (lf 8191210140077751713934) (lf 13087506460) (lf 129755660517446) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 9371900836136794882072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056415) (lf 116559910174766) (lf 2056415) (lf 2056415))) (node (node (lf 9740205152083657170950) (lf 3522845) (lf 9002758780282980319240) (lf 9740205152083657170950)) (node (lf 15906218155) (lf 13087637548) (lf 8781623047872106397734) (lf 15906218155)) (node (lf 48933703852041) (lf 1144001175226744862) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990887) (lf 8265096208204882935862) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3260743) (lf 9002983962463372509196) (lf 1543675923)) (node (lf 103915996881045) (lf 918844288233209928) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 900815587817930792) (lf 1712209) (lf 1712209)) (node (lf 16175145189) (lf 139654083887216) (lf 16175145189) (lf 16175145189))) (node (node (lf 7896026205551489900690) (lf 3277175) (lf 134150485868566) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 7084252369413516525592) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038939215151174) (lf 8264925065921484406828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 1130517865746268182) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2483101701) (lf 1148555359906676926) (lf 1130537662458789992) (lf 2483101701)) (node (lf 125906229436549) (lf 864780749256523806) (lf 130857722298476) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 1008892084880736284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761933) (lf 8264961099116549947444) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3309863) (lf 7969885227341442498568) (lf 13624270987)) (node (lf 11745452199) (lf 918833290969448500) (lf 8707800052675719594040) (lf 11745452199)) (node (lf 114912455598217) (lf 8855247890182446678046) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 117660629778496) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840614172431630340) (lf 3490133) (lf 7305649321597894688782) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 954875282128011340) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 900819985864507432) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315742797) (lf 1130512367248523272) (lf 7315742797) (lf 7315742797))) (node (node (lf 10330573011789929414664) (lf 1597475) (lf 8560172038198548529174) (lf 10330573011789929414664)) (node (lf 1564843) (lf 1008889885857480728) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571222) (lf 8265006130714777223212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 16846028880) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 81372987424776) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1144001175226966046) (lf 9076626836764408348708) (lf 1035923583015338118)) (node (lf 1630279) (lf 7379508363183486566428) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 8265060178308352278580) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758472325) (lf 3522869) (lf 9003083039456151584776) (lf 13758472325)) (node (lf 1974465) (lf 12214362166) (lf 8707800059272789360708) (lf 1974465)) (node (lf 12175328511995280900106) (lf 7896107270340352737310) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944167) (lf 8265060189303468556360) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283269) (lf 3539291) (lf 108861583835156) (lf 117110136283269)) (node (lf 100617327796375) (lf 15033983072) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610133) (lf 918844280247222312) (lf 64327403610133) (lf 64327403610133)) (node (lf 1067481769849749676) (lf 1130517865075179532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850667668) (lf 900803493190197272) (lf 129753378816036) (lf 972878684850667668)) (node (lf 4094009373) (lf 7084360455804573614104) (lf 4094009373) (lf 4094009373)) (node (lf 12691760790363645214744) (lf 8855392013067104190508) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 69826975162455) (lf 1130511269750145062) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 127552476479496) (lf 11208302727)) (node (lf 11611234443) (lf 116559171977256) (lf 8707908128071660404772) (lf 11611234443)) (node (lf 48933166964805) (lf 123155772080156) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958095056) (lf 7896071254737473241142) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11745222791) (lf 3522875) (lf 7231862344203410636812) (lf 11745222791)) (node (lf 64325255864357) (lf 13087801408) (lf 8781695123058330501190) (lf 64325255864357)) (node (lf 100344827939109294114897932) (lf 9371909846634584522782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 131955086458956) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 3195245) (lf 8560172037099036901396) (lf 100615582834835)) (node (lf 31339772715033) (lf 1080981569252753494) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510330671253) (lf 16107044904) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144046262788374702) (lf 1130485979774369812) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 846763051944411276) (lf 1144021517937393688) (lf 118759604551736) (lf 846763051944411276)) (node (lf 4228309023) (lf 109961363914776) (lf 4228309023) (lf 4228309023)) (node (lf 123709622395033) (lf 8855256906177794457646) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310192311) (lf 1130534360702631992) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1138823) (lf 2056427) (lf 1130533262801600592) (lf 1138823)) (node (lf 1368227) (lf 963859940924637212) (lf 118761215164496) (lf 1368227)) (node (lf 565315) (lf 711654505716105244) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 139649654702126) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3473695) (lf 7969822176946659196936) (lf 110511187370119)) (node (lf 12684992653) (lf 1080958479508570156) (lf 8781713119864653971494) (lf 12684992653)) (node (lf 114912455614661) (lf 8264916051025648255006) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 8855446061760190873654) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 3342667) (lf 6051207674188580175886) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 13423370312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 1080959575597105192) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449976939) (lf 9372026969911710318676) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 3375485) (lf 7969732112650693017622) (lf 1253401)) (node (lf 516147) (lf 9371648634557661675544) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 7527082324569524437036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175194321) (lf 1130537656955863062) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4630618117) (lf 1040449) (lf 1130537662727225452) (lf 4630618117)) (node (lf 1026919682161262724) (lf 900827138461597726) (lf 135255903092846) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 94568469331996) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305037) (lf 7822284277342989189172) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888517) (lf 3391789) (lf 9002902895471056437256) (lf 24740957888517)) (node (lf 16040452239) (lf 954862087988478004) (lf 9002983986652628320312) (lf 16040452239)) (node (lf 128107668971721) (lf 7527091324072197799966) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 7896161332227578953792) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3424599) (lf 6789149494732342476814) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 1008918473160097859) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 963870381587218472) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722466349) (lf 1130533257969762312) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122774184073) (lf 711652308504789016) (lf 8560226081394077073430) (lf 84122774184073)) (node (lf 2056371) (lf 6641602569237720039448) (lf 2056371) (lf 2056371)) (node (lf 1777753) (lf 8265042159511796252716) (lf 1777753) (lf 1777753)) (node (lf 13724904574675183108148) (lf 15838576667) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 8559955857719852957704) (lf 1006706695)) (node (lf 22542605918217) (lf 107214463729704) (lf 8707745998485074772004) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 7527091322972686172188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14967038111) (lf 123157382692916) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3473719) (lf 9076473701182937939980) (lf 95118293049477)) (node (lf 3691405331) (lf 963870381587324982) (lf 9002983993249698086980) (lf 3691405331)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 123158724870216) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 130851816718356) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 17046683683) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1008916274136809512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929839) (lf 1130533258238197772) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 237595) (lf 918841536568459288) (lf 101166210285606) (lf 237595)) (node (lf 12953559213) (lf 8264952076524132401176) (lf 12953559213) (lf 12953559213)) (node (lf 14564384981) (lf 8855446056262632734764) (lf 14564384981) (lf 14564384981)) (node (lf 17114783987) (lf 1130531060959739942) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 135249057988616) (lf 13355835527)) (node (lf 1417261) (lf 123156241842216) (lf 7674674288259443916838) (lf 1417261)) (node (lf 57729796874311) (lf 8855401011470265925660) (lf 57729796874311) (lf 57729796874311)) (node (lf 827427) (lf 109963377180726) (lf 827427) (lf 827427))) (node (node (lf 783713206178758790) (lf 3440961) (lf 7231871351402665394188) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 963875879145463872) (lf 8707836094666878156880) (lf 93091568025198314593337380)) (node (lf 112713566560397) (lf 783720896249823272) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 8855401037858544992332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171548823) (lf 3162479) (lf 9002983966861419020308) (lf 118208171548823)) (node (lf 35737953443865) (lf 1080987066810892384) (lf 35737953443865) (lf 35737953443865)) (node (lf 8117540287063797563540) (lf 1080980466318344232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 1130511268542185492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8117414155484147122316) (lf 774704902311346204) (lf 135252279214136) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 9371846792941266337816) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 7896071250339426730030) (lf 778333) (lf 778333)) (node (lf 16577896633) (lf 1130517868833275972) (lf 16577896633) (lf 16577896633)))))))
set_option maxRecDepth 524288 in
private def p35647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5614f82950789515e9b18912a8ab0c540af545392b222daa24c91928921c12a28c6150a15513e356870aa89b21bc47c891b27dd512ea23870aa89325644b95447a79e25aa2ddc41f0d76154c21d45b98b72184c2dd5371810a4dc2a22c5450b6d510e3d686cf0d5151062aa843aa87f1b3c2b893d492c3109c4b0543d867650a24bac8f912ea1c1aa1dc6e50b2a1182a1cd40900ca50de4b9809510db25644365435838e01d405443678df201e4237436586ca0ed41b353c784324f1aa14c21b285150ce10d833704ca092c9f0870c916b22d443dc99510f550c62d5846ea85f006400a8192a85b00540ca542b8436098c12493e7012950a636e806d049511a62148468864f01fc2364323864e0eb419154278c7a195c3395361810a4d82a12c1490c8a1602a11c849107e362aa10c60f0c12103441a419b8336454c0d791f6833706b40d99158832f066c0108196a83f1fa49cf541da83a507c8ea826923f1507e136826f2395507683b906d04d641a2a0dd05720fa0bec8345419843a014411c5417a82e45648fb81a3231d505ea0b915303564522a0bc1b1034a4622a0ac11b02b1504e29b94118bea19e2a07c63d0bda19ca3acc02701a24ca23aac7590d1a1d52a06c3b3075620daa05c9a71187261446154098db61c2aa03c27305690ec63698240869f15a4312421587620eac32d821486930d3c1a483c4a80b10241af540382360652a00c16b19bd117e210845ea7ff23e44ba445f88be1c3a9fec96b133624449f7422d843200f4142822ca677046c0af49b583ce4cec312425b8df6096a33dc4270c7a18fc22a46798cf6182433c48f7936a0ea448188f6935f26bc46ec99911b9117e4b593cf08bd07f60f281fca7f7196c33945478a8e1ed24c4c99d13114fe6110827700614f7603293dca7ef0cdc12553f580461aa29f9c6e927dd4fc637b8774a7df108422f53ed857a1dd29f5c42100e211824c6c98113194fa610f86f70d514f9e3bc88648b4b048c2d2854ea7cb024c453c8a727c7267443353e18ef225aa9efd3cf12514f76210845f27b7024c9ecc911133621929ebc9a51267266449953d5884e12ec0268452a7a71aa440e87b10c494f4600988a51336212a118c21926aa08c221cc41f0871116e210845aa79f266c48853cd866e34da9e5c21904591ebe40e87aea793107c358848b08710a5e14b83c48f5f1ebc31253c785ea1acc020822ea78b1ac4247870aa7870e04458899b11c94f0608d815aa77f19842098836a643102c99053bd8c8610fc28647f7903619743fb8834a77707841fb816904091806203881b0fbe20d2109c1e7042513de32c93b889e713cc30084f6a773206c2038836a76f166c767c85f1139058e0b18ecf10763b320b1c847107e3c8a0aec15d0032058a9dac21d00961b44189823ea767015c227485190ce213e0098851109d4ec639684dc88e3020c23853af90361f7c41a86130f69222e4cc888a88e310a42d886f908e14eb6362844ca7571b1c38e53a98d6608b29d3c21f04ad4e8e10f93a2a74b087c37e8256a7470d4412c53a1871e205a9cfc40d106515d63cf87768acf159c2ba8624a707087c3788256801b00340009382a73b190c288539b8f9620529ccc2e306c14e5e02b815ea72b4e34473494b933625aa42ac8551296175a9c9c11b033120e640d883891d326044744253843e094a235c42908d54e46213821d00b200c24c7c4a32711235e9c8870a8013002400088d690ff267443f497f933625fa42cc859131d4e469c6896ca71f1b4c02c845091af04dc46b85d6a71b2674453446b8b56129c235538b89524e26377937aa70f15545fc48af80aa0c6c0af485d90ba22ba0f5c031017307ac05c538585720adc1e253838d621c2c9a5843aa70326044a5537f885211aa9bdc42908d94dc6214937a91334dc444c537d9036096c37b86fb10714dee37e846ca6f31bec12c5377843e096a9bac11b03254dce1f381faa6e326b44ad536f82a60504018414d827a053401841fb8c8a07ea9b6c42908e14dae21486fd08e14d660f29358a6d3087c37e825aa6cf242443ac99510e94d5e0f29356a6cb04dc48588839302220a4bcc99512f1252631f850c91af252443f486390c6235a9b1c99d120d4d8637e8258a6bf25e44ca8908927726b449d535d911e257245fc9a3117d250e4af894290bf217c49f535b9286257c47053598c8e4d5e1f081fca6ab24344ac88aca6a7175c9a8c907129326744a440e38c8e038a9a7c8d313322242419c81b10654d36385934b920e26744b653498e4e1d429a3c8d3133226929a2c22723954d0e345868d0ee126a643089a8a6830da41de82c4a67f088411183c4a64b0fb4992533d91fa223e4d1888ea677048c109533991fa23464d188d0a66f10ac2168624a66b150c2cd533388521bd4041846ca6630b8c997c27507c60f12996c1df0c7607ba995c3e5028e4c52994c1fd03f20f940af4def87de0fb46f75327856a0e941a0532585ba0d02991c14f03b94c860f3817d0425258636784528ef3266c45847778eee1a543bc484d909a258434448cb930a232a463c9ad118d4c7e08d8030a63b079c10a531b8a8a16024d0c9a313414c6647d9317935a2262450c95f1141038e0f280e307ce07f2430c861112907ee0f2814903f54c560f281faa627078432783f10409) (ReplayFast.packedGroup 6 0x2f72a72c11b28060664a5ac40b2967196c98e54998c820f940fe549386521fe2a43c64103f1519632c863f0ced510e07788b504914ea69d4926308fe49b2a1dc6130b0150e615e94338dee4e9aa15d42b24c611d492d542b891211f492c53c3855e526412640139106004a9d4c49508fa49929bec6fd08dd4ca6377846ea64b1b74a1949ad80c650aa4d1c487287126760f293288dcf1b74373499b8dc251924ccc4b92965265e03193c2932b01c4a49429f84ca0a7a4c2c21f26f9260621394fa92d3120ca6049678dd652da4b2c0632969257e036948692b3109ca214957884250ea4aac219275107be0ef81ee84070784101420783c2081a117c219045d07c60ef81f083e7077c0f94435883e10d221bc41f086d10f620f843c926f0db4992420983c20822102c1e10409093610d824c848f086c123446188421182124c21b0491240e24794e491c7240c47148a39206228a44bc903112d04664af8118924f257c49b48f992be249a42dc8f910b521be47c886e90af256442b494d92b2253248cc959123121e64ac8878924b261449248bb930a22ea469c99911a523c64d188f090a7268c42948f3935a23ca46cc9ad11b1254e4c08996925b26544964873933a21ca425c99b10951a264b4868892a3259c344494f92ca1a22303c9570c0d247e4a9860691eb255430348f3929e181a478c9510c0d135e48f84d6875323d41d448ef91e20ea243ec8f30751214e47783a8823321f408c401390a6004a425c84b0025215e42b801290b7216c009548b83ca522aa7fc6f508d151f6035947ca9fb19049fd54278bba509aa36c07128d90d9e214836692c712144b1432788520c9a1d8c21d0761151e40e8546845b1ae411645a5885a16929f9c07127e54ec621593b0a78f09ac9e353b3884e4eca235c08308d54eb621393aca74702049d153ab8de24eaa092c1e902491ed640e87b484fb088413e4831903620c241ac81b106920de40d883684ab087c12a44dd885613720fbc1e503ed07e60f281f883ff07940ff4241843a090211fc21d047d08ee10e823a847b087411e444f884e113a22ac42708a91cc640f873088df10a423742ed84460bb22a7c42d0a9d08e610e82388423079c108421783ce085a107c1e7041d11462138450889b109c226435d81020d722d8c6f90b6151ae040946aa8ff01f4a3f47f7881a1fda9dfc81b277d4da60429368a71f109c9c754fb8a0a1142a7cc3bd076e0d8212bc0310d32095aa7bc175006153d60788030a9ab123ca6a424b8dba086c9bc824a86170c2c1e2545582365152a79c96d10fe04daa78c077043e0aec12b54ef8fda2052a76c4af26f553ae252937aa9d316ec9a885daa9cf1dfc3825441891e5102a72c0432881538e03c94e18dea4deaa6fc4af085216a41b354dd8e4e1d3a4a5d45727dd22c636d88b112965022998c4092661225644a83a912be23d2a6dc2ef02bd521603b9476917323e445c491184ca5212458c21b084222c4488824b08c20ca42c48198a9b3073402494d2868b0d141e253e1a7c21c22a6bc04d097650d2a6ac043278a4d2ca20542984ca50a2a69c07701511b9e13286e726f34f84385435d843e0d749bc54d1843e0d4c37d825484b3087c12c8257068a4e123acc6470eb151de10f94769263268c4985441883e1ac4a2054cf80c61c2ca5e94c6a99b4cf420b54c5884253122bbc08526d50d3e2bb834e8877107c21d54cb8436092aa42c21b0dba5212a64c6db27dd519610d947d055e5192a26c6db2899096e040821f06ba096a9b0c21f26c1531e01a81af012953162c88460927f181c49f899912a54d861a89360a98702cc31254c18d5e5022a3bc6fb28ed52fe9a59408a7ff21bc9ff8708a97b4ffc437549583965252a18c083286115962b286248b6310a404185b108dd52ee3218580a9731bbc236c42900f211b2a5bc79d0e3952d60d682f9278525de4ce8976a967013436293d50be602a2a58c6bb0ab21efa9e1c263066e4f0c37354af804e03faa56c1cd2929519e3629466a957196433b54678ae6519a476c9ad11da0ea2a54c117034a15540218136a94f0f8c19254a5a91a51f2a51d49f0121524e2c89492a9431b0439387950ea5527e43788f912361176210845c8d3b1a743ba54938842098c3749493066a51b2a4ec4290dde12c4236549b843e4d82a4cc8b501dd525e3f683648b0f06fc05445838b06182c2c35495809202a2229c42708a5524ea298460a9230abca47d3ef291b03bc43d8914a91719140fc54898d1a1dd2442c99b1109521e33f867d290b0cd412546e784361b9aa41c71f0e89520608b8172a8631bbc21484ad286151fe15d9382a8a7514c48c547d8dc24fbaa3dc7df0d51258e03294628543128c38e429785420a5a486c99d12c61a2242cc859121926464cd8990a8f320ac3b253f78436018c373c6e727ed02663938752812f025c0008098a8ef0d4c12c5475883e00e421d54738e4e1dd29c9c1c1272551c63ca86eb0ee9519e2139466a7c7223c44d4907a7c6241aa37c0390b75519e02b9466a8db086c374824aa8d71bc49d15469843e0962a33c4b908a5519648c94530491518e21086e50b1e1182a30c2bd2705517e209945d8cc2084aa2dc9730e1525d64ba88b8a8530cd417c93c32851516600a80250d9e15c4229429f8dba0cd4a1493e1289d)) (q (ReplayFast.packedGroup 6 0x1e4a4e4883910622aaa62c147297f0f943239314a90b1acc3855457808a10ec117855129b54d9e274816f26ce031aa19c6dd04ce092228ac06304ce531a287c50f0c1a14529fec0432a114ea635894bf02dd44f608d94f528050b0e16194328b2b44f42c88594a6d7547c0b7456f8db64ff22b2c56f0ac924ae358950d02dd24a603794c4808f011c8904525807e13a4292892b12524d8c9e793a8a4d7046c9cb51678df64e9a4a9c7dd12a625c2605c3dd063d24569a5867c8bab25b438240eda8ae51f2023c5d526d601ac8e880ed008e01dc23991d3098a12ec8ea91cd0db61ac49f793cf12d650e4382878723b121ee2bd84548bab4dac03591d108ae03b402384730b7e245421784c710f65214a3591dd2a5e518c3348917270217542a9916690f7011c076936b08ae474403b85bf00d611cc8e5866910f647741ae952f230a029c0d58c0a90f7472c2df858f10f6067c0d59513230a53947864915922a011c8e684bd23a924569b5806b008e11cc36d93ef122a24b48e8804708e65544076807723a21e1c93555518cd2149aaa6c6950e9d49aea1c91d881631cbc058827ca33b49ac8ce536ba6d6473aaa4c9032a1b4d2c382536b81da01dc9b553518f9615f28b3c80923b544de27393c881db03b489045db8bb64d4421b4523a7e64f7c29140eda39203b48b39136aa13155421b5167808e13148e991d1008e086c034847327e654248b3891310e64d8c21080a302164384a8680ad007e13a4062884f086e07b408a855102b5459e23984c523a64fcc48b9381033e459c0df91850b2255428b3c6690bb617642a985550b1e459c3fd9168aa1b4544a8690e0aa1312f48e6525d8c7e19c289bc04701da12c48e740ed81da552402391d1226e4724239925d239e4fcc9e7896b23aa473435887910e0944de25d91d281db03b4890487ba8c6163c89b40eda392011caa485bf098e55348ea91d1008e11ccaaa80ed009a16fc43d91cf27e6245448b892d2702149c291878d09be54bc8eb95590ba921ee33491d081db01d408591cf08424fcc489891510f601a410d90e1015a03b4100819528060454a849150aab70ebc0fe55598d96154422a5555808e0714aaa55578d5e1c12aaac19f0b7e11cc8e891cf2a5e4fcc48b9553a702554633485d8aa9b55348ea554f8d5a1e34382554daa92011c23991d1239e472c9f98265279e25acaa5c7910cf924460368910aa93011c25791d3008e11cc8e8954902164754870816f09d2242449686690a45552602384a52399551e37a936caa8b24149e793f2a8971b6c9f786b12895550e20995418cc24c72a9fc6b10e1554f631f850aaa774d8c4b693c4aa2745448e581b123a544d60a181248e1b1abc385416f807e544a023c16f008e1c3489a9184aa471aec21d5135a26a2fdaa83ccbd19ae05a47404cbd82da05ac65e51359dba05b40b58e7f226a334aa82c16d08c153ee2b984528e1b548c386880d2396548ca95870d02de011c8c291d12a7650fca3391db064645440d194faa4eb1444932c6150ced497636e86e924c905be085816ea3430f8498a519f880a083a2cac59524e944f68cf858f234144de48b93810bb144d6205820ea23f0b94092511d9c3205c46f84b19aa0e47424a5c2e902491c36a95950482df011c8e8870d24ba07340e8953d2a5605bc86c9135223e44748999137129644e4403913d06460be42ac85f31c95252e037894a82df43848e880470e1a49740e6953d2a5647348c280ad007e13a40b741eb921219fc21c416f883e019c76e8b1916362c7c050809b03d6334c0b791cf1096216c482891b275154f6a95953ba39e11d48e655398afe54de30d850caa6b1854339494b807e544c36d894aaa6701dca1c525daa564744386925d2a6549ae2c8859324d554964968908a4bb50ac03c932924ba496c245926c8e1f228c303470daa4a54d40e681d1287e0c8c724870d239507ae108861303d51c368a882f923b519f6387867d0e1954d6a9595252a67011ca978edcaa6325ac382552fa39e474c2c89184aa5b15ec4b0552b80f24dfaa94c0792651549602695230d8a114c2f9952500f254120f5c20f04220ed41db8615024a07aaa93c661042d5496a9189992a464ca4a82d50523a1548e8e8952300f2541aa91d1d126fe541aa90c4db01714d062049340aa3b13a421c53a9887219f49f74047aa4201d49d4801903320654205951d008e0134a91551d80ea547499493a90092013400c91d12856071c0ca819908164c7430986090cb617f44038584aa3b548403a93a9003206640ca840b23a20134023951d2a47474498e86090c2a143476991cd09d24382a90c0a12751547603a951caa3f4d2ca8c551da6fe5446a8892650916496292ec495091249729d4c075275202a40e291caaa375464358804312da4d8c21d55198d621c22a8bd3df0a4d4ea6a1a93a8aa2b4fcca29946ca75347449d4807526fe474c8909505239e01ac76e858f23ba1bb41ae91c927e6245443d810b21c202b407782ab055e47644b3879d29114ea603a937f286a4ea48e991cf23aa3b746ac858f04ca47741ae91c8aa2713a49e447ad90321eb440b551188fe11d492e550f863215f2a86c03b0aaa13a421b550b8d961142a84c03b109d541e8ea847f239d54168e9847d239d540e167871caa03032401854fb85f2) (q (ReplayFast.packedGroup 6 0x22f647688bd05115a4e1c9841cad230204129568f8d9a08eab46c7e910695a2e45088ccad130914158568787c25902b42c3dd2c114d1e9a382fead0759f44d481f2ad0314c4a3256298c7a58a2493c3e108392186462886103e5235606d93588c0b0c0446788d511da249c302855eacff09cc146567d8e8618dc41348c191a62302b3dc76b283d59e62fc8678acef195c33b54058bde596a127c24f280959d6299961cace7041405c525d8a664972b38c0d5019600c2b37c6150a2159b6286966b8d96114ab34c14f0b01599e32c8674accb073c33a566391ba2272b30c6f704a959661f39658acbf152409243059272218c182565d912e24e2b2dc53d0cf15966320961aacaf0e5c20e56558a8a16d2b29c245067d594606c81f6ac9f19e4279c53d09e5593632b85e70ce9592ea9a8510ac93053c19056478622015411f56458cb64c8243ec2dd048a21f4b21c8cb056523de3ec82dd11ed5906200838d083958ce2079632ac7f1be423444f385a213cab1ec12d03dd58e6a179434a22b15142be44f389e60f7429996390c7a585488a8ef6ac771964b18561582aa4c5288ac4f307ba14ccb1c863d0a7244542df86750c260e4c20e83b50f960c7c9c7857ca22b14ccb1c810f0eaa17bc6e987432c2a4452b1cc5331dee14cc29c84f30eaa0e4c088810f2c2e3c24b1c87431ba558e67708dd318f258546bb843120964e3c88656379266156ab0fc0c32c3d58b6a0e8d76ac57195c2f2867491ef23dc41644f38a6613cc77b56118c824682279cdd30a6614e428b8ee11cc20f4431b87432c223c2421887bd104e269c49284f30176585cb0a5611ac2258dc6e985330a2e18f4b168e6107a23a4c16e8c792c2a58aab14c6572c5158ae0ef863d1d263c5c1fc87430c6e58c42f786132c561edc413899f059623b41398e1cac5715f42c0842f024e58ac27956379ba614cc29c85170cb258bc7708ef718f2585473087432c3e58c4784561f886258d4b0f84f291eb23d4277563587a218c4061813503e558c62f79630ac6703e4a5956318c7a19d2b17c6412c5b0f8408781fcac57587c0f956298bba19d2b13d3432bc958963788254ac471f9c6ee5621911206d2b0fc9251125587626e8624ac3703640fe4889911e2222b09c05504715846087961705a20444299961118f2584c08782d102221004299838d083a0f743aa8d772c32374c77b904b81861d0c82590fb04d24412b0cc6c70475585e3209356ac2b374c77b80c318f1584eb0a960d2c2558561f096138eaa374c77b8c7901861d0c88c561188020e3420e83e10eaa35dc6e98ef718f2030c3a1910504de412ab07c23b04721a2c00a93a6ac1b19040fe560b81064dfab04c40107161072b03c063090a1ba404a93d908c158160df9402a6a706c42aa804326a610eab01c6c7009608f2a94c4b12a515806ad682f7272957fe0d695832bfb229c04b42b586620ad298fc07b263d57ee08f8030abf31ba4124411d823a0bb2a57c07b295e067215ac2b5119621f2afbc659106957d603f94e0a98f0c440ae5441806a531c4839440aa471564a9142c380fa0b0aaf9c9732be31b7438555ef85de08baaf6c2ab0ae957ae36e93c48d3b1a5c34e479b8f361c72af4c0510479579e368823aabcb1bac38e42a18d8a0a82ae5c6d32b9556d602a95b4a8af1afca2b55e3802a08fa998c6d300b24cc218bc055062e08e41f39414abc30154368831b047d577e49e8596abbb014c22754fb894253eaaedc6d300b21152ab3c86d2acd576636d8487006e1acc9ff55d78e5e09f2aeac0390129574e019805f0125574608d831102bd573e2d584a126f95736189823eab97016422955c980661b5cae3c78727ff4ffc04955c589f21404ae1c5a70b421892441c883045d516e436945aab830abca1955bf8366025aadec49f130156ee2b993b288bf1b5c3c3845eab731b1425a8980ab6f0164aac552d80ae54b24c0c053130123d649288f4ab231b14ac855b58d8e0c4411f55b3810a263aad6c2f72b5956c60419388ab5f1afc21c55998dde5662ad6c6bd045d547635f951cab531b84ad455ab8f4e12d438e55a980664f72ad3c4d90e615696377871cab470b8c1b15395a72a0e02441c883026d56865dc883b1775567e3718248ab3b0d9419a8d36ab37021412c53e78dc6018c157809327ce0922accc4a9064d565e0409558ab2b564c12c868b047e08f41838293270a0f141a58252ab270a641868238ab23128c228558f8066562aac6c6e100ca00ccac493eeab17017ca3e9589a7b20242152c30d0549561e21c934b0e11561623a93f2ab07010c17a822eab0313140259434aaff01b419a94caaafb11e4037944aaaf724cc48f5569808a11e4ab4822ea9b7536c4b6557985c610241b155778c1216daabac68b26f555ce06e850eaae305e4092556f80ea0714054556d809601dcaac556b8d8e08f2ab4d38d12da5022ab3c9730cf955963098672aac7011435f956105ea2176487885d045d5576aae822eaac3155421d555f8f96160aaaed39507050a961528238aab31bc43639331a8d24e9c11f933104795556369823eaaa3130caa4c7a70e3954be369823caa3f1ac4aa45513853608f2a84c1a529eb24a42c8885590aa245aa72c04b0471235e9e386b311ad4f0e37193c2a9b74e341174be786ca06ac19a8be6a93b) (ReplayFast.packedGroup 6 0x5ede13c95a6af6b23ec20b57b388160f12a89c0512a2558561f29614af6305c4bd7c65304095eb60a78582af570ef415448f986120aa23dcc7b91219231647c88c4af330f9498a456f88ea15ba292c4750a495dee23c977aaeef126cbbb54538dd2514a9c3c491270d510e0349442ae4b1b74b9256dd83ca5b72b80c0632e0151062479440ab371bf4acd54a580d6529222fc47f08bd55a635f9568a75311fc9d4536b89164daaa25c47928951d6600b8758af1b1914bcc57718c9a5e32a73c6d729cd5cde35e9770adeb0194b9b56d787aa5b5ab1ec0352de957ae1e9963cabb30994af5451589361452ac6c4812b1956ae36295aaab8309b4aec556180c65702a8ec03d2a39078e02195608233078c08c44d78846135aa14c1a328515ea61eb96e4af0f0f6cbc355af808a56baafcc0712bf10a8637782a0a8df1244a3755238086548ab4bc1c12d2d581603a9604acfb0f64b3e561b87ce586ab0ac6452c2953ee02b94fa854b014415255cf8106573a4abc06f12ad5e9e20294b2af4b0f840fd42418d9a090243dc6cf10f554be02c952ea6fb02149be43b180b20ec2bd1c40502fd5b9631c96e4af4318e4a6696e4a6df4c540fe80af26dd5e7e319812f07b607babcec659081a20d2bcdc63f0a6219c2bccc1552f2f1f2c2c0579581b25a7abc9c0db2d893d6e3f483628ed71dac9df4f599eb63d6431253b7a76e0812009c0ad0076004abc8c65302d60812bc7c65b0ced5e362e09334af1719842098834acd31f2cb34578982fa102c1af57878c7607c2bc2c7e710255e0e32381fcaf0310443b58832a8f71f94a3d577f882619849df88350ed251eaa93c4132a4d5df61f68273082e0ea4153c32b0561090602882a70481141e27e85070c495dee01c86b113461b6c3589409007225b44b59363279e10ec2e284608ecb1c7c3b25779806e1acc4d1543380c650cabbbc6b12a1a51baa2bd363271a515a43dc05710f5539e35694e6aeeb12f4a5c499980ee2662bb9c075023606fc0cc54539252514cabf571f8f325c7abb8c2fb045d5c36365970caed30abcbb453e1a7c20922bb7c7710fce58fabb6c33504955d9e35f976690bb1afc022885caecf0114bb3499b80e2266a42ed52305f62172bb5c0450d7e4f2abb4c33b1be15bee36096faa7eb00949fa576788724d549e55707896a5c1abb2c619077220da9c3c1af270d57fe35f95feab071afcac14173914a22140b957638d6210e2bb0c49f2e0d5d7e24f975d8a064e3abadc389072a065aba3c0512e8d5d6602a969caeaf0164b4e5755853a5862ba9c98d0f7d5d363cc974caea301f4089574f81fe044aa58c04f0225216642c94b0ae9b1bdc15e9472ae9706140eb57498f461bc4b8e57478d9a0a9c11e511d855e4474654574580965a72ad2c7a30d825692ba1c15b06495d063798774ae7f1c74b9ec6950ea15a7614e969cab9b1b44ae657098af65c22441c6bd05f6220ab9dc80d064155263639548ae7321d443448a7914e4f1ab9bc47b27dd5cd637a879d05415cce35f804527cb4f949e5573184de069c04b572f8be2133ab96c25f01255cae3718787091609849b55729ab9a08fc1888580a8870abc3719442840f19541035727802a03faa92d52508715c9635682670e1152460359490a74b02149d2572391fa105aae4c4990d6609b4ae45721a8ee16daad4c4812b51004e0098136ae3f1bd4a39571d8d821c72b8dc7e70b6526562428994ae3306a42c89606ae071b2c02684b72e055c5e34f86910a7614bc3a956d782665b5aa38c72728e110de2fa8d6a82574d8c427812b086d5536360954d0e393ece7d6847b1f655c5637093dcad970154b655713a79e5c462c48460ae1f1bac3b8570b8d965c2ab86c4b30a0615c422655d980ca5762a47c06b291d505602b9414ae17140c04c446180ca1182b84c31b02c15c1e3659702ae0b1b2c25997038a061142b80c26303660252b7fc2af1c155bf634a8756adf71e8438e56f98efe1c1aafed5fd04595bde25394e0adeb01840d0808eade713b42498438ade31cec6d256ef88725bb64838092a97b52f404954818b120ca403081a129015bae2d48362add3516c04948558b1e2154a3156e78dfa021499856e5818607c2b71c7470e961aa2b70c6cb0d9215f2b6fc81f0e5a1892b6ec645016e02bc31283b303f9557e317963c82af055caaf418d8312063401856cb86365b2ab6dc4270856142a0c7c40b0cbe063c109439b881605f4107417f8cbe05fc10942918816062c107428b85220e6c1454797a5aa430c23d92ea81331e5c04c56d98c2a144428680572cd55b5e31987bd104e4f5cb6a45a38b461892b6ac5430b8a157ab69c5ef0cf15b460a38322ad9f0f2cb3f56cda11249dc1339248ad971b4412056c988225b1e3f3865d10695b160a4948aad3f0f94b4f56c38d9e203ab5ec76b2d795b060c181daad7f1964b5ec411106d5aee320932aad73036c0fc56b78bf2596ab5ac4072d595ace37d8254ad631ef418056af872e249ab32c64107c24c5420386592cca1072b56c3dd07221072b55c07d04a55aa6139873f01860a32b53c273048a0acab52c5330cf15a8e46982fead43101c20e569f828e07dab4ec6cd04795a6e1eb96350f7a225c4d5967cad33047c3d8854ead2f0d440409374823b1ecc08e569587ba10724d7c9af1059)))) (q (q (ReplayFast.packedGroup 6 0x636617683c4b1af635c6e847b382421ecac6bc2271cbd1ece3d982ec984b077c0f08c2481c3191c0a280e0b1ab1f2cb2448f784e623dac69c3791d7120b61fc882cafef0dbcbfb58d19b12089c6ef58cf844e3742c66c2dd313d632e1e4830081c303840fc53d38df24f4ac64c4310ab5631e09996d4b033227446e9818b18b09cc1e88852b0330b741b89818b1870f54413588386e20c02179c8bf10a60bcc14457dbb1061cecbed5883b106377ac60cd412aaa360a679ccf3181962fe1b697c8b17b1364ba058bb8d9a1d3ac4fc3d3313e5ec2c5cc019089d51163f39444b16f0f7cb2056b186e20d0271bc3d3025a38dcaf5534f87a65ec49a796b0935f0bac1b0434387f226bc1a158b586e20bf2416c65110590bfe16e836d05fd62ce4b78744a11b0e9416d908cb16362c478a589f826a627ac58ce1b0ec63c4aa22c5df28895a8e0b581b8935b121437489ac91df5a8c47758af8dde1aa2c56c3ad06c55b96b3f97f32dc961d646988eeaf1361d444842c19cf2211c74f40b5858202d247bc3f50ec6194447b508d86c2090c159417d873605f48469788b1571b1c11f58a985d61f042a358a7856e53e2c52ce691cd720ec73558a3809608faa4bc7ed030a525c9d2983aa27309a489c56b1826a5ac2c50c79d277d5ec61e98635026a07baaaac3f72f6120e6b59966110714ce602c95549c6f224446982fc85ff105c99c82fe97bf2f7c71b837d17d12f7e1bb836f17bd390e7218e3706f239e2721c36f06e6390ac4fd34f060162763e386a8a0a718ec1ed90532f0d6126c2491f8b13718542865899885a109c2be476f87960a223b6c76d0edd625e1e5828cb12b00540ad58938642015418f58918caa0ffc102420787fe081ac47c897128962261f29888b11b17ec268588babae012c18e5889828e57a4b4f5813b02639e45f983771aa1621e1bb9188b10b3d0c4108f3eb1071d0c7804de190763782b9fc6c12e7d620636386c3064561febfe8eb899e705b40b48cf2b0fb1b243a8587b960620fc5c158798cba20e2b31d6630679575e18e9873047941ae3668750905b1f64416418b8316061c0185069a0ee41ac1309068816b02d4aeb5877913a61d644581b8abd361ccaf4831cb0131edcc04568d881a5a32c39c31d0da20c82c38c40b06c161be0418198b0db0f64146940ba816209abd9c2e32f6560f632985c5307961ae31b873b104d61a6024815ab0cf5fcc146586584e60a1a98dc5df2635618e2fd871b1031618627395aeb0bf101498e585d8c86142ac2dc891111606da428c8510129424ebf98286854f226c44f885311960a9a829c89720a54236bff836299f70fec1fe8cfaa1034234840826b212561660ef8894b0af60dc8b38362b0ab1da4419580f8ece603a196c32d11d9614e30e860f0afd614644988c3051560bec17906d23be099c8fc584f8a864ede32993b6911322240de584b8c6a612a4b7c97912dd613631a83cd309704bc0f7584984c2477a127c181049d611e09796d4b08b1a6434f8770b0870074017815ab083101420e47738dee1dcac1fc3b5083960d6c1a889ca65b0f6c99647e18a961f843e197e0b07b150c9db57d1a7465f44107583b8bd616e2c1cc479216960de171835eb06b222c0dd50539356209a827c21300f64c72826d04d209e09ac82957ff8df65ffac19c54f0c4938b641d8e2cb06360c41348263239160c6835825d20d160bec17826504c641dac17d1e904de41aac16c821214958861ed9621265960ae46c888cb05317acc0a582784d64722c12c2e30fd20d82c11c075033160860409438b03f5984b598832b03b01dca34581b8fd25e2a99ac5c5266960660b48340b02f19549dd5531909a54c2c0ad6b326d2094c04085b8b027604c1bf83751a81604e5f48373176d60461618360a64f19849df978b04264c743ad87cf02ca039c993580f8e8e569ac06c7cb029e0c8abd5c3e32f560c72c05c75b283d5dfe9df87672efd6026112831e930b104c3308984b00f0edc15458058392084ac01c2230fe960062088661277e0afc98e566f8c1259babffc07d274d08d61f182350f920c7a158c1e1262e231c15888ecaffb20fc78a54f782f653dabfdc7cf2f15597e11a94258f920c8a98cc1752cbd178698c820481fb17842a2942481f703f407d57f98466052c19157f7848a477abfad6cf2fe7230c44957f18cc24c829afd35f0e895fbe09f815100610ce620682e30e365f64a0f87e90672205c3fb87670ed25e2c1b083630bf64fd49f4802f03295f0632197c0afdb0c8ca978582aa8306641094985930a01f4aa054898d165222bf5c6f72fd302049d357e7877a0ebc18f40fb81f600c2bf2c13b006126d610989b503315f8e5f48e9b02d63302bf0c2e70f69216642c9522afbf00d4beec1ad04de268a5c0c31f0642015411e4b7f96fe2e0435457db8e7a3722becc2e70f864ebabebd41d1ae91fd6172803086731f2440842b185620ce410147f18fea1fc2891d22123a209848f25121a2464484130912aafab0fc41f68cc0afa70144ab557d180fa51a2be7d7ab06495f364bc88a8af9725ac9e7947caf934c6420b57c780a61152be2c02703311ec63d886a8af8701dc12957c1887e142abdfc0b504f95ef6bc59741277d5eee330841310711dbe3b786a8af73211c78947f18fe21aa29b7c64526dd) (ReplayFast.packedGroup 6 0xd7483381ab1a0e11dc85d937d25331fb4a4d4d078aa653a229fc28b0d821b1c40187fb1002341c29f9273a05a445c13490caa22f2084939502d90424afa6afc8212531341e14586c10d8e200c3fd880124de4aec196825d21964a5403b82cb22cd209619690cb0e43042c088850e8a7f20843c7811126010cb6937826925750a2e36286c10e2e1b1c38c88030ff62004380828b065a10ce299993086670084c4a432d8e02200437687fb10061a3438c86c70e2e1b04362828b0d560cb4199883b108a357c6c587e71b06170c6be86430afa184c16598de8667137cc9b84330666341a219d30d108a1cf41688d0a86671ef441d88452b410cb638088010ff6200c38c86c70e2e1b04362828b1b1244546bf88010ff61b0436287170e02200c38c86c70516358429f99370866137c3e7883d1b1a101c3f487e71a86361419687bd2d2a34c2196c5430c9a18b436086c70d564c348169273257e209488b88a912f20ccc2af892f11e60cb439082830e890cce09382f5310234c2196c93b2ee20ccc19651178a86560c117976b0abe0b74141892f127623b41999770a22b190c2be861b30ba043c2894d07904249bc95d80452b5a4d5421e453f8b9a171c6bf91151b090a2e1458d071ac2362429f85c71b0a1f9c5d9c83d1b1914fe6838bb3326e35846c485190a7e20842769301021e445a29fc53f25fd56866c58d2f080e5a52683c8451ae92ece6b688451ad50a2e5d99479327264cc1458d271ada359c3de8d070e7a34141ef9657080e20ec6b74d07a61a20ec2e18d6f0fce35a2145d9332cf2145ca3c86372b42101c27b96650fce10743ad83c707be587c6bf8d2b1866341c39d80c30f26260c44788bf134207cc14582fb30d5587e21899370b8634b46c28c351a121cecb0f55a1b2665684218993d1b1a34cc39d87bd25c95686ad08d7eb27b20ec27959399ac2355c6ad993b080e5ad4b32841d1a4a30bc1ef969b1a052ece5d98d611aae1ceca3c8d5b327235743f3993b9076358ac9ccbaf2dae34945dac3dd322a10725d9d4791aca2ed46bf8bb30e7648ac2e58d7b0fce568641d8d80976b10c4c9b85d10b862ed43f395a0b26f4b7c41092dab26b2ee46bf85cb0c7a15f42a28d84a197431c41090cab2676454b5654798c7a51e2c98c63f28a219c2a3cc57d0c2619d288ac64322291b7e36f9478b25f0e5cc315919a65a4f8c1025841abd64f8cbc8564985c60e1cb2458258dde11a2899c715098d41368269132abc70954129868b2bc55df61c4982486730e2419c577984da5de23acc1e50eb108261fb8208a6330f84c20413d827a4c62b9bc0412e6d557e1e9955e919b2334bbe48b180e222c2095c41f025521f61fa887ca27b01ec89e589987f237b2afdc5ab32314d463e5989902ae4d44afd8582af8f1f2c22397c70b0164b61f983ef07da37e2c95d905218242ac24590c4b2530c7ca96831cb24f0f5c0f859258466016ac91c5fb0bd611bac06c3953019648600f801501c9095e10f8256b23f5ea46d35571827655c2c8ec5710641646e1f89790b233020c23752438dfa1aa2284c50924854abe1ae85b2a137426423c909aa54f4a9c23d92aeaf975f2ca7357cfaf9e113ac83d9052156641c86259178c3618342c05915876a0eac18f5913828e0772c88c4ed21d5643e2fd84ce8a93132c21384410d510b962a482e48a8f0b9c2a357b383ce5ecac86c1b3175d642ebf79314b2130f340f85905b20a4b6423d92eeb20f11e485b5905890e124c964590380ca512aab8c54d2ae164069c7844d27661b3c19158ff8d861b1c18f58fdb1fa113a5f8cbf117de172475f4bf18b9e17045f857cf80b25f3abd0c3d72f4163f61f2815100a607dac7dc39503b9600e1f2980306420c7c10e97eeab8341cc91092112b824742c7cc45100361aa289ac0d700610b961729134b1ef0fec68a58498d261a843ab557185ca55c2b7ec68b2df9151e3e28546afcb61248e557c7828600c2949d1eb246209848eb5281af76104c2d88212a4db013cbf250c1a5d24bf424390c0a48f1b2c22652438d965f1a843c0492fca02a202dc14b00b5226644c8204a103421c923924304c209b48405247a10e09bc1329080a487420c1339242a10f421c923825d04d24202923d28104be4282843d24f248e098c8435245a4da4914130826d212149168428267248949b693690c504be4a4abe7c3e300a6015cbe758f58d9a0c8a99fc3e503ca1fd699f87f507895e0e06d9782aca70fd4b2958f38c9a165abe2c01f2f8963c6bd893e32aa96276010801502c1080e1fd81e104050826329817104111f063e0989cb0a3030c39f98512f51495e929882b24ad63be1d58834adcb030c39f96e4b1db0fecbc858eb917e0a22c74d4190a1d639e2f9814d03b90ab66c4837d1835080e98b88d911da080c156833cb1cb5064b0981f69183230417e58e39cbe37441138d74b1c31cf4b6b57e38d821b244084cf399e65f8ac0cc3f73031637e3ba93b8b1bb19140fe58db86b20f128a0c8212325390e7218d411a5e0db46a8513981be05140fb47b38826606cb63819886b30d643d94295af160f84c2084130cc2084c1aa904f2a864efc0f2881b0f660f1405a829503ee5b1c9c950618f7a04d483047b1a66e1ec4312504da09a09bc89c5133a2664504136904ca27f44fc89982612281)) (q (ReplayFast.packedGroup 6 0x1b1c38b86c5205a0c042a8980d02aa35845dc99350ba636220aac8010d8a0c040ab87fb10061b1c1918155301a1b0438c8717205a049c19f92ab107e2f7c23b84912566233c8524bdf879e31b477887e9265a3a1444783ed2e450cfe40083010ff6200c363832302aa603436087190e2e40b40938821107e595cad0833f17fa31b43f48e8502da46acb10835d260124de99e932c919f01e4054433f9de2172c60e43018e2e05341808e451a62233c19f87170e320c04b2b8e50919f0dcc71c87e9107e39b219fc7170e320c049388e50860320043fd88030e321b1c38b86c10d8a05343e783d51d6635847548379205a3c7477487bd255649542aa883f1de256843f487e71d0a0fb416e8301119e236449b833f0b22097c959952917bd3c7642494791dd93ace40087fb10061b1c38b86c10d8a053478e92bf2cca3acc8838821222e0dbc17b8e7b24de1fb4c2e5117a05a122424892b70222428a883d11705ee208492f4eb39d660dbc73d87e91da220f4883585d9d92171c883d4791d993ace950902d220e4aac75984910c866174852810d0a25599695f87fb10061b141bc9167257e0de4b2bc8010ff6200c36087190d8a40b43768821255211dc24892b108da428a95fc8010ff61b1438b814d1aa62124a3c8d88a4e31b1440187fb22cd3c763fd88030e2e1b140a68f1d1aa635fc3de92711a860db48b3d2ab10021fec40186c1205a11dc2489166a4e31fa486bc83f1b193c7678e88010ff6200c38c87170d821b140a686ed21ae49c476187bd257e0dbc73d87e91da220f42198ecca57f40b423b8491256611b45ef527190021fec40187170d821b140a690d706f240b423b849122ce208495890a3107e54a43f38f02a2cf1fec40187190dda4acc23690a4a1af435c76183792133445c9554f1d90021fec40187170d821b140a690991d8635fc77d8379220e40b478e911790424aa2816d02d25753c7640087fb10061b0436291070e2e11dc24888212562428c41f95290fce3c72883d2c5257e4aac244849109da4ae4852810d220d42663de909921ae10c47598379107e4afc78e85c32cad435e3de99372556170c1bc836f1d921fb473d50998f7a354c6b68431326e4aac2e1836d1b0a1fb46a1508fb1a239a278ecf0508623c7a6afce9908623a325efd0990aa64292390c63d0af914fe12e908e851749bc3c09270829b0a2c36286c10e2e1b1c38c88030ff61bb4400853f0e4205342a88f1d21ae593c8b38d5f0ba22f7a6afd02d222e09746af80772c470b2c9d3516785a2044404d82cb0216459c28797db0b9a40b4b0fd11704ba357a86bc8010ff6200c38c86c70e2e1b04362828b0a7e1c840a68f1d02220b446e0874321ae3b6292cc8212166498413492aa9e3b49cc1688f1d2c9e5f6c2e6961e9e3b0b44939855108663c747768ddf0ba22f7c0ed8bb50b6239a492c822729d13c762e68f018b8220f4ad0414d8e4214fc14586c50d821c5c363871910061fec400814d24e60b447808dd71dd210cc78e85c71e361f9c88ac83d1e3d3c0616891152c465f6c2798f00ac4744541689273107a588c3a18ed91e0a171cb2bc7e71dfd588e6e08de30b8e588ab0fced90e863702ad0cef10fce3baa92cc491090a4a8c1349258a5ff4bfca74825d305953a6410908aa5ff2084859909708ee4df485f4c0b8fd23a120a6c7210a7e1b1436087170d8e1c64349869110061fec4008c0b0222053497f86791e39302e390853f05161b1436087170d8e1c64349869110061fec400814d25fe3ba460a85d3205a0ddc1be8e991cca0b8c60552ff8b060124054802102162ed40ac83e131b90536088809b05a20414085850f1bae160c0a692a101720edc1d7841ca543186c306857c9baf375c3a18efa8e4314fc14586c50d821c5c363871910061fec4008720a4fb1074b2084070ff13c0e73687bd1e3d3c0631e95650af92096950927c8e430b443908bb5104a53a47818f0125fe2ff4937925f09224222781ce5117c2023478190caa5ff3c041138bc49e033c0c1be92ba904b2ed416582d10222042c33c88251e020ab497f837d180a2f145fe82270a32474297fce591ca22f8428c85d325fd0ab61568e689e034aec78092a8904b044433c99330136459c8eb92c3104a4aec780d2b7220a19a42748f00904b4a8412e82f7252a4a443348e688e43209439094e983b60d749aad3012112428c12e9094a6034c04134826324914c06928825f2505209688a8433104a2f7c98081111e054c06287810b1e0741e40d991fa97bf305460d85cd17f914fe14586c50d821b1c38c88030ff614fc5ef8f0326021c8486a50d78216143a781cbdf0d8a1b04400873d05a210cc4228dd09b8720843c090a52116435c12e82bd212d2f7e5ef873d0e76370a118c2310879370e1688dc297bf14fc14586c50d821c5c36387190d1a200c3fd86ed10024c0486a8f0317bd4a86962825d25414b0e954825d250d3c0e04d81110596459c3ba8f0326aa097495b878925854d568e8878924f53c0e94f878925212f7e98090d5022219e4082884510762f7c7818eef0a36488a5efc4070fd21f9caa1841d19e6065c1ee8bdf23554c06980925f24a249f44228491007206cc683530184d2097c01b92a9258a4a0c248884506ba341c0d491aaa1ab4354857908921462114022825d212a) (q (ReplayFast.packedGroup 6 0x922934c0330d5a5bca930c4ed0871496e7ed8fd71fb25d7c7f0506b903e41aa92cd00f200240ac37a90aaa4ab207c3be877f1e7e41ae14e906aa41b124caea51cb8b521fe28e2d4472059470e35696f8a35746ac800848b203546ae24784951ffd459e36994faa22f16acb0551078fd616ca86ad0d508fe122c7fe50d5a01a11e47ff50cb8362175a85fcfeb00e23f52859c1bf267542ae40f881d043a109c36986a8a14b1ad42a984e70869427e35886af201114aeae5852b2bb514a627386b72a4a14a284cc06b2991419e33795c2a05b1ac423c94089e3b0f840fb400188ea139c35b93ef000210e242cc2f910b13c063c1871f050a1d12776c6432a6e161276cc31128313b3636e93e09d6741a4136826723913a6602494b084070fc41e482dd082e080c47d4e85825e5e24c25433f867e1bb438e4e5188265ab2722c4071069370e32d8405042535fe0b493bb06e261da636c0390d6e10ea118c6bf04612f7e028829b047a1a2cbf4495f84ba514a2c3c0750092161a473d38d2b59239619a838111ca239c3bc895e91cf239c47289890ef22f7a340c6810f7d1c8606d850e8e330b54b0140ef815a0abc07746c1806e5cb22d7c29b2a5d0d060d485910bad0cb614d97d282ab1ba49f5414d829a1fec362833f068216bc0aa88212419055623b8821243505361a0828b065a0cfc0aa814d0d8a1b0438c88030dda1c849548dc30b6254a48dc87ed0fce60746bf8c6c9b874b3423e811125ad3706194981c8e430d04145833f0d82122423b85af0e4135fe19a928698db34d44218d4497bf1efc340957e8b5f1bb4145871908d90d061458c6d068220043fd86c11b810d0640086c10d8a055419f828b068211d4088921e86834b6c3c7811125a50a2e196833f02aa1b1436087170d8e1c6434688030ff61bb440083410b5e0a2c855925b25b64b7c3c0803725ba56b4bb788a525921de43ba82ab057a57e4942428b90021bb4401868d0e321c5c36086c502aa0cfc1a085af065a1b1c3fd828b24de431c986803708f64bc42d891c3034e5804194833529364a52145c8010d820d043fd90cb10021bb4401868d0e321c5c36086c502aa0cfc1a085af065a1b1c3fd847b1b8200e42d8976f05161e048e2930f034e5804194833529364a5a2d7d2bb254a427c3c0847b257a5dbc9564341865a0cfc0aa814d0d8a1b0436387190d56200c3fd86ed068216bc85190af1076211c23b8d5521761fa42d88d352936419c19a90948b5f124484c925f25ca06cc4238037220e55721a0c341090a124441d88471042355496887e708d10d0641d88471042355485987e708ee58fc85f432d867e055436286c10d8e1c6440187fb10022f7c2d78341065a124486a92ff29d21fb412e88211b86605484b432da4e60cb486545af97be05540a686c10d8e1fec37688010b5e35fcc0e87e918153706978882125e535feb0f926f04ba4a52605c847104b20ec75e45af97be05540a686c50d821b1c40187fb0dda20ec42385af104a497c961835d00ee51a48dc87ed0fd23b2ca94859125992096410878124c24b9c12e9533251116be0aa8bdf067e1b1c3fd84770b5e20843c0882524d24bec12e95332519209638c86ed08d916be19f84770d821b1c40187fb0b5e4be460588248b5f0cfc23b848902aa211c41d88450d82154c2d7872182224bb22d7c14d0d8a1c5c3fd88012a521f9c2d781630e423b125efc7fb10061c6436386c10d8a0554400902d067e42642488d7f08ee12243768bdf08da4ac25efc82125722f7c9594d7fb05a43526afd8312396477c12f906c98db1c64a5c4c0ba53254a25efc0792715233e11398508b1b104c109433f82aa053438c8301908e3a8a0abd6330ee905560a687170e3205540ab8d611d520dcc74287e9046b20fc778415782aa0c0440087fb10061c6436387170d821b140a68235326e1634467815706fe0dcc5ef8c0b0b8e0cfc60a947918350cfe40087fb0d821b1440187190d8e1c5c0a68235326e0c0446781550b1a055c1b98bdf301a0cfa605cf1b301a30625efc5c31d3a1fa441f8f2082af055c2e18ec8919f20043fd88030d8e1c5c362814d0e321b041808155046a64dc467858d2fce0c8c34986910fda1f9c5ef81570b9a17447668bf50cae06fc33a86790c1618342da80792b32043405c908697bf0dcc41f8ea0919f64dc1a0858d9aa6233c6c285c30b8e16346c448cf8fce435a2c6d935301a35fa1a0d25924be09a485742c18c7e58aa11ac14d10021c5c0aa823506823aec16087e909c720fc78b42c186e615446af8849107e0b04750863f2ccd0d0638b8d76846b20043fd88030e321b1c38b86c10d8a0534180815502ae08d4c068d7f06e60cfe74c87e9107e3c7a11ac8010ff6200c38c86c70e2e1b04362814d060205540ab833f046a1fa486b837f107e307219fc37306ea2ee211acd4306fe2faa0abd9151aa63b0cc06815717ea02341bb8e7b0fda3b242e590cb015201d403b983682ab0cfc3fd88030d821b1440087190d8e1c5c0a69099205a0c043e78ea902aa3ba4780883f1dda56847788c0b205a17145fe96d118da0fb441f8ef10cb2150c31983cf0646049c2a992c5046a497476c423583be1d0c27184ed1b8207cc11a888d05b62364479858d06810cfe3fd88030d8a595c8b3415590021fec40186c10e32) (ReplayFast.packedGroup 6 0x21c415787830e3e25fc36f48b980961a1423980a9129e109c348823f022211cc1d983bf0d12435445c8807202225ee80184752039253e239804b01520f0431083b3077e25ec4c5925b2356253c99c525b8c420f04239804b12f6262c01380a90d0a0ecc1df821d0d1252b40e8925b2ce257a411c525b8c420f04b39897a9317043408380b892f7012c23983bf0c3a0874018897b131546ae239804b01521a14307861d0d124ce4b3495ca93171a1423986210c1e5d14088810b0a224e3c344c6891316403c23a901a9317122423b900c8d133ff47ff847d20011a1623983c10c42183c1df861d043a10a43448685009601e496f97450222042c082851101724e3c01891ab12f750d4a568124929f50fc45c46898d124a642148473103e18841e186170c1e08744a790030da64ce49c795cb24864f4c7ef90392eae2604819897b0d6a40dc2b8925b204d2606310860f2eae16bc288497b929e4a64344900321561bd481a861708520874307881f0c420f0c36993d32072490c7ef86d52a5e09fc23995cb271e4ce4baf898120663d7438f898b204e496c4bd9036a4b70bbcaf083131f0a3fc40d7899692f700cc10d855109be0bbc4bd498b929e4a6434490030da611cc4c08f5d006642ac37a90352ebe40cc38f952f043a490c7ef821b0c2e10a4307881f0c420f0c9e990392b9615449c784df0daa4ce4177827f0ae240dc4bdc7ab00231efc4c3898b109a21d400880c6929f1a2423984990936253c19d870304de099c4ba93711fad25d62148457103e18841e186170c1e087402c952f0da64ce4855938f2b9609fc92193d305de1bd426f855124b63f547f38fe32b9a520c7f2897b0f565d4a4a9c0852ded0cee2148457103e18841e186170c1e087419d952f0da64ce4855938f2b9609fc92193d305de1b5437a84df0aa2254c4ba90212056410c2b890410f561efc4c38779287a11ac7ce4975a1561b544ba87850e0d25d69c784df2a5e09fc4b6896b12ee1de44ba8d458e3e1dfc3a2497592ea5d5c80f49758c2e10a410e860f103e18841e186d327a65d7c91d9029287a11ac7cd4953a4b63f8c38f877f3166470a19dcfff200225d4804833b1fae526c042937d065253842c485a9200e402c36b8d450f56254a19dc6dd00c64b748038d4512d61de4a65832908d6472c7ca833b201535168e1899292eb10a422b881f103a0874368880b24861aa49468fe91fae4b7436a89750f0a401a4a7c68908ae11cc356894f1ffe264e8359004929f4ce4ae587cb25491a16344929908e63cf479a93392b961a1435787cb1e851a163448f3521561bd47a084732b9615449c784df26720bbca97827f25323cf44a786850d0e264c79c84950f0e3cec2b88f430f7e262c4bc87451a89264e4a786870d123cd485586f51e82087436992431e6211ccae585510daa4ce417792991e7a264c4bd897724aa26344b6870704ca1efc79983131e85253e10e86891e6a1b4c9218f31043642ac37a8f410c2e10a4307881f0c420f0c9e98f450daa4ce417784732b96016494c8f3d25ae3ce4baf89931e7e25ec4bc871f11d2253c3d58f432bc2573479985711e52099419b838103623cea96bc21b08e6572c2a890ab0daa4ce417784951e7615c47a187ab0f7e261c426871f1a8b5d5c79f4993a1561bd47a0938f09be54bc13f92991e7a5d7c79f925529051a26214881f0782188440e83c30c2e0eec30783bf043a4b7c249868924864f4c35486f51326020c03f80791e560da41628f271e623d14bb48f4093274b7c249821d0d12490c239848f09164b5c798821b103a207c21486a90dea3d0430b860f0c420f0c9e98f451e723cec36a86b1083e0eec1df846b26fe3cac1b48589067635141328f3310163d0c3d587dd1326243438f92e5a0d63cfa6a2c81b1056351296bc21d08520f0431083bf0c3a012c11e92d7286a52b409280312ce259ca96bc111203522e6a5681d106411a2696f848b091e124c217847307760efc36886891e7246ac811804b00f202a4a1a94ad03a23e5c7c092d71fda50a47ed46898da21b3434586b1083e0eec1df83272aea0174041808500f23cac7988f3b1e7e3d0c79386dd25ba3d0438f82af0d123d14402835f23951a2610d87ab06761a2445c824ca5bf3ef494cc21d0d8e4a6296ec81f10361bd43cf8770a397207440d86f923954b5ea4d96eb26f94b4603081a724194b169a59522a58700e489b5243903e2074214924288b7163c22d52bf8e6e001448652bdab9615ccc8e52bba05a4ae69a592a884830c6c12052b3a0021ff480552ad80aa5742955c4792a454aa6358849328e94a9635686af207e408cbaf901682cf059c42740ef80c603ba94cc81f103a10a4c57506b8f4a41aa94bc11b03860662946c81f0c420f0c30b860f20163ff421493d2a51306cc0d68f82a50b1ab44d15273806600d47a4525980b25c228b3cfe1247640a4031849b264925d64ba93f692cb42ac3698427103e18841e186170c1e08749e986f512ca410c3bf923a92cb42ac37a842f24e640ec7f186ad00c61b9c239849b2b9649648b385711f12259482052738da610bc3bf878724b6407c9fb95bd093e22dc7af95cb10da00cc939902922ce15c47c38965207d49ce24d9700a4e300cc049526f8daa206c3be906b1fea1dfc3c68ff71fda513c4b587792bda))))) (q (q (q (ReplayFast.packedGroup 6 0x350e342877d177607244db880b0dca0da4307861d206e3cf46a18905279e11842c48f230b0a591c3668f6b904240ca791c53d0bf9350e35d83692a4651d47c2855125592eee7de83690dca1ac4382896b279e255c7c7497f80161df4372868506d2409c80086b112fe3e64a24895692ff4004005877d0d0a409c36f8d431e7600e43588369177625fc21c906b0f3e4d8c814902b17bf25b4a734bbb8c2e115c3e7861d0b661b9440d95191ac635744b587d90ef251b469b83511fb925fe31086170c1e18741338fdd274641ac3458765a052544c7b546df8dbe3eea373cf231aa91b7e3448bbb00161df437283690d621b9c36f8f6d0e0a25b44b59363279e25fc4ab8f93136e3ccc01c826720d61e7cbb18fd51fea3fdc27687651ea20aac5ef4f6d8efa1b941b4826f0e0a25ac9e789571f3a3cba36fc6b10efa1b941b48f6d04de1c144b593cf12ae3e743cf86de9edb20ac3cf8ff68dcf1df437283692a3225ac9e789570dce3e4c4db96f51e651b9e40d8d7906d21b943be951912d64f3c4ab86b10dce25b49b1882b1ed93e764db8f8e9f374f3cb7a4f918072024a7b6c36907660eec7b6883f083a351a7b6c81b0a6e1304a118f23059a41ac3cf903b1f3a3f8c7a08bdf24d23d825ddc00b0f9e1a148008bbb10561e7c8034f23907a35425ddd0031fd23c8c1b48bbb102257847bf4f2384de044479a4bbb9036358c26085fb1e6a06b45dd4f1f86c2098c9e646e780e21b9a781c2650ee63f726a1c04b20021ac437283690c1e18749da857d205e1c144b6896b26c64f3c95589571f063e6418890b28017002c34449939fbe1f3c1dd83bf1fe20d8413183371a85002e00589932056401c781906b20753c0e35886e506d21e2c382896d12d64d8c9e789571f3a26dc7a09269021e3d823b9c81f10360af43b949938dca0da440f881b0eee4d0c3b882ab0dee3c0c4b589931fae1ac4382878b20d63f824c9c6e506d2264c38294090f16099c08892e49e073c0c4c9c6b10d5a264a781c369279e255c3bc86e51e0601c4373943302223cec799906b10166212781c3691fba3f5c7c889b71e6241aca898fe11e9e1e2ca869268936f012c260943480171a243c284570d0a002c3458689136e1f3c1b4860f103618747b688112c8e16144158ef11e3e17ec2fa8c1d1e46212476883931cda3c0c0998f8a9edb115c3428689136e202c1b483b30776206c4158ef10bea3c8c424841d1da126de3e78369103620ac3c28ef1099a203c9da88168ebb3fd41378f3e8d131a147de400b8d0a207c40e881b043a1d7400586a9003a08f47b68689136e41ac81946898dca10841b4881b1f361ab43444f9b9016578408892e520d60a6c8028ff51f0e49cc35897dc9edb087440e881f0d521a147de881b06d21084372909f0d561a263bf86890bd22caa355d06b1f85002e34286cd00163f0c3bf8fbc80171a143ae86d10d9a1a4435586e506d20ecc307821d001640cc802903f0e0a25b44b59363279e4aac4ab947d1f0e3e6c7b980550386046c03d8031015e3d7c01f843b0aa207f49e0400b8eba0da4005881b0bd220ac778400b8da21aac3ae868506d2002c4dcc821206d002e38f86e50842206c382896b279e25fc4ab947d001621343d58f9f1eea01ec4dc87d11de21d946c684c105563d0c9d38f4d84ce3f924dcceeb08c213047a1400b8dca1c144b593cf001653223aec6e50f9e1a1422b842106d2185c30e9027200216cc358875d0d9a1b44814902f0efe1c7c3d5870512da25ac48693cf0436255c7ee881527463e623aec6b106d2207c40e881b043a1aa434486e1a0d640a2344c77f0e3e26e45c68b7b0fa254c2342c81f103a206c10e86c70d123d3425f853b0a5e14e434287150d521dc4370902920561d7481889b790561e045c6475d8ff6208481746e1843a207440f86c70d5200ac9fa860f003a62ac9a8881b0ee2019486a91ab25ae496c370842106d23db43ae93ef169626dc48987bb0f714b5e803903b0aa62cec39d8b6ca35746ac82187fb208146ae10e881d103e1b1c354881b23561fec81f878124b72e3441e8b7ea35748ec822900b2bc23e342aa878116d9435622b86170c3a1f3c2c785b316a1408613193f69edb206c5a38b730e76401481485550aa63e1caf0903e9ed713b47ac4d179ac635843b18d169ecb3b8c3b18ee09e9b0424363879b06d21e9caa4810f27561b547e38f651e9a3e9c05694908d1341ac0888f3f1e6a1adc34498848f431c5435446df90563d02344cf3506d257844038f291e7620243fd8f331e8a163c9a94685903e1e843a743698d123dac99c84732b960da434286df28ce3ed479784851f753dae1b4868513173ed4797847b1f5d1e6e375879a929f22e4310860f20d60cb428948b98c42183c28697470a151b7e1d9860f077e18743e5973b0b011a267de868506d23ed42438f2e86d30eec45c80730c2e01d410b80770d0a11cc1e083bf0c3a044436f897b0d12253c363880112ce0da42de82c5131611d47b68fdb1f2e4474810498b87820eec1628617042e3f5c7b48f95223a401a4bdc981271d253e86a897a8dbf044434286df0d8e1b4c86a90108dbf1a14ba29013117201dc7ec80731ed60444806804b08e61884307823d04fe0a6c2888f55271e13ac056868921aa3ff4808803f1002259c0639019202a) (ReplayFast.packedGroup 6 0x1aec81f4217ab6a0da430b83bb10360efc30e84c52b02358ca568baf100216f403983631aba085c69b8cbd0fb23e827b0c3690d0a5d1c79f806500725bb4a3a4f5186d23d2e2738f238be2355a76ad2b929811e8653787a08adf15bc4db4c178766183c18881cb02ba042c0fe49b780163eda344c03f24c115be00680550d12139c274856f2d3a25fe36386e7aa263d7a342c6c706d2207c7928f5f00721d3c3ca97151ec115be27484e70d0a1b7c4db8f5d1e4a01942b7902c8dbf161c4bf468589ce13a436f80550016115c26384cb039a1b9c34293c112ff26dc7a5806f12fd26deba38fc292ff512c7ae4685abc2015430786850d22586c11e46e78c1e584cb0d815c8dbf5784005845706d2591c18886cd2c2640fc7af81c9098e073c06c815c8d13002c45c8d648d0b0ecc307809d300603240fe400192da25ac9b193cf000111862a1957b2da9116e7fc8a6f103e20741dd83bf043a1b1c35486f10dda0d847f29045066e34e2006c00b1172115c1b48f8108c2355c22d800d1ace1a147c184c90aa64ed47c5468586d2355c40d880b1f161ef469385f507261b9a22dc00b1f0222e4307861d0b0a614c368880708b63e12230c4e709d23e1cba38f4888b7207c36d95131e924dac3be878d0e9e3e1a006c00b11723e0422d800d1f0611844038f852752544c7a4446180163e0422b8369103e20741d983bf043a3e2c19081c9047e007402580510d523ca42658f492b521bac7c4445b8766183c1df861d0d9a1b44c398f871f1616142738d670f7a349a006cf7d0016115c1b483b3077e08742df9853001a1b4436398731f16131c0e4400d8b7e115c40f881d0c2e187400685b31f1a163c53d8d5d070344cc354400d870216440068f770dd20d747bd43818b7e614c22b881f103a185c30e83810b6a0d747bd845b02aa3e1448c89732bb1116e40f881d0dda1aa453c87fb0aa63e2a1c0ca7b1aba1aa437684c6801b207440d85890b223ddc1ae8f7b00e24fbca8a8919065225cc3fc95d90dda3e12005c369001625fc34486db001a57847d793c529aa25ac9e789291eee0e047c6835d27e63dea1c0c6db08b5003634486db12fe002c2df868508ae0da440e860f1036187410e857d213e0034804870b12d625c49e788e912523e544db85571efe1b7c2668f350392258c23082ef0622402c2c485c51fd2305c1c0868b292526de2df861d0c1e15f41b48d5b02221332006c68912fe002cbbd85bf0c3a183c2be86db06d200342a985551e863e2c36f93c51f3e25ac9e78928801b1a244bf83690db60034a25497f801616fc342845706d2207408884cd12fe400c79e8065136e1b44af098531f0a1f349c381af0aaa0c4c0ec88551fe240e4131835d1fbd26de342897f206e41ac7b5497f8db60444005836912fe3cd41338fd7136e41ac803900529ce25ac9e789631252402c1ae8f9492ff25fc36d8685001616fc22b8111099a207476a8f230da257847a6c31330a61f32791d06b00161b6c0888f23207e3cfca378f9b12093c8e0888f2310423d347a14f23801626dcc4283691e464104a73896d12d64d8c9e7926928fa3cae7b181031ee93c8e36d878b2eed3b56799906b04ce1d747ea8ed51ff25ddc3be877f0ee63fda76ac5bf06d2188430786d12bc2544cc298f7d0a263b547a8497f8db61a1400585bf08ae044426683690c42183c13782651e6a3cc4972906b12fe1b44af0951330a63ca42898f251dab15542768ed492ff3cd41b585bf1e86154c1258f2b06ba2052004c1b10b1e002442a46df80960ecc30781bf278204340fe424b835653d2005c36900161b7c4bf86891eda40047f79031049609bc1328f3b1fba1bec835953329e240a481597cb1edd092e7f790310d5e1b6c386896d12d64d8c3bc93cf25563c8c7c18f3b04963f741ae957d1f31092e0388911049605547cc8f8f86521624bb94f6d9eda13044bf86890dbe3e3c83588210eb93e3e7b685f50dbe0ecc1dd881b083a1b9ea1186e69edb0eec1d986df083a1a240888fa906d2206c797826f1ac62eee41f8d468dcb206c37249b78f3e1dca4bfc00b0d0a25fc81390370ffa40e24bfc00b12fe1ac4959909e92ff25fc4b69363136e2eec7e44f238db65bd25ddc00b17753c0e03280351a8706b404a4c17a79e207c40e8a6b0d521bec9f98fd697771ff47e749b786d2400481786d12bc23e0c02184390ecb188430b860f0c3a41ac3b2497f8db61b7c1b4897f1fde1c14a04877d0f0a3c0c815497f8db61b7c1b4897f0e161b7c00589b70ffa3fea4dbc26f02221ff47a2497f86d23fe4385826f02223d0a36fc00b0dbe3f3a372cc17107a304a36fc8050dbd1b8684f86db28911b7e0058685204e40c436d87ff205e400481386b106d21b7c7c1952326c625b4382878b0dc11b7eb2386cd104240a20e4cd5b0f7a3492005c00b0a761b7c005897f1f5e202c3be86e50d0a0da45dd89b70392350c3588f230aa24ab47b68f431f3a25ac9e78f8e9f3b1df47c9c3690e093e3e37296f49edb1ac43be86e50ab21c144b593cf2dea3ca2791cd430d621a143be8bbb039226dc40586e508420da4307861d1eda591c2c28f231e863ca4a8695229e4751d4791971312093db635883690d161b349d18f6d1e8640fc7f2947526965c927b6c6b10f561c144b69363255210ec21a92bf1e7d)) (q (ReplayFast.packedGroup 6 0x1c041b48feb04de1ce4266879f1ac11ce680a879f06d2206c6b08d8d107a17d46c447378f161aaa370c3531f6e4b747e345d584ce018c76643539f6e0d4c36f81110dae1aac3bf86ad06d2206c39b85d526c61ce437085bf094e3ea41378d631ac20cec01c97630e86340c1698bba8dc31aac356800906d208743b9826f0e1225ac4b9877910da1b8480486d124864a348108fd68dc31ab41b480390d125d8c370902f0da21d92370c369007209bc0d989032e02483402f8f2b043a1b44af086e08ee73fa47f78ff9120657847be47399f6e0d4c39c87b70e02206239ccfb70d561b7c1a9877f0dae044439b85d526c61c7c35683690b7e129c7d4826f0676299453487b918d9175636b877f0d5a0da42ea47378d561ab41b485d51e6a1aac356873306d24d8c3448f252a261b44c4243538dbe044436b86ab0efe1ab41b4873712da25ac9b18779086e0d4c39c8f351e861a24a918f250ee63ca239cc43726c61aac35683690e7255847eb8fe50d12548c7a78f7b0ee70a6c76c47398d564d8c21b836910421ab439c4437903a1b44af084368e7340247ba868902063d8a39bc6ab0d5a3e4a39ac821202d1b9e9b18bde86a7185c30e86fd293602149b0835326f64db425385b68dc3490c7bd46df80123ed22ded70f20291616a9d85ba886f202c7a643818702341452c873710990e0639c874314da2132005d35f0d1100264db8369103e207440d821d086e002436386eb0b0a1aa2004c4370702002427384e90b7a1df400588b906d2116c8198f5f2a26040c3688f730dc242622dec00b1172206c36f8f5f2686544a004c4370702002c45c80090b7a1b7c81987731fbe1adc1b4881b26864fcca8989131eba4d8c34445bd8016002445c87911ded002600588b908b616f43be8437070200241b4881f10361b9c39a87950f42040c7a78267020a3c923d0cf671e8e099c0858f268f2b1ac436d944921311cd68198f5d2a261b444dc45bd8efa10dc1c0800906d2207c40d85250b7a1b9c39a90331ee23f7c35b8689057e01c448293cf0ef61bcc81c9463204e1e5440589b88f2b3f7c7f88263020a3cf239ac38106d215ba373c2bd0dee1dea2dec00b1172116a292c06b0a4915be36d892a886f3f1c0058381117215bc2de84370dbe40cc3c38ef7001622e41c084570ade16f41b484370dbe40cc3c38ee1099613a40858f5e8dbf207cc5d45bd801622e422d800b11720e043d4856f86d2207c40e821d0d8e15bc3548b1f166a139c274871b103e1d3c373456f8d8e0da440f87110e9e10dca898f5f09d21c54769443789ce1e0c77b4381801622e41b4881f103a206c10e843720061b1c2de90050e9e1e54803856f0d521bb43898381201516f621b900300163ffc40f881b0b7a1df43c1970f200d16f621b90030d8e002c7ff88b906d2207c40e821d0d0a13ac2de46859dee3b4c59a87130d5116f6a898f528b0b1dc42b7c71b163d10de0058fff11720da436d84371ed2426448c897308b6553c802445b903e116a21bc009086e3fa413781051e6910de38080090016115c1b4881b020a3cd426582671fae01f4a3b82c32016401c1c0c82b1dc5085e3bd9006801300247d7400da79e1de4210821b28da05543ea87d9109a1cdc6b74009801622e41b4881f103a08741c082170d8e002427387a11aad002610b86c707021adc0068043024e002c1b4843700121544c29843b101624144878fed279e21bc2b78f3900961314a1a88011f2e255c812456f80ca350a004c81d0f9a201c3fd880905de406c8128fed0aaa002221bc8212045085e1c0800d0086049c00588b906d2183c30e82170da2161421b86db0ade408c2ac8d670e76546a2b7d13726961a1221bd01d206e139c2ac8d66842f0e0435b800d0086002c45c842106d2207c40e881b043a10dc10b901d09ce29bc5368d6f087235b439a86a9120a1e0c36a8779206a21349f486f31fbe40e43e9946c842f10dc1c0800b1172085c273878d1ad9085e1c086b700160da4a898f57042e1a2221bc77d07020034021800b1172115c1b4881b2a2615bc80e84e71aae35bc263883d086d15be35b86db0e1225b49b191370d123d5a1c0c00b1172207c1c0901f08b71b3436f4381801a049c00588b908ae0da440f881d043a15bcc29845b0da216f44bf85551ab629e41c0497f903e207481490270e9e1c4438d8a6b0d5116f631086170c1e187436d94d5275240a4ba38f5888b70034093856f30a6002c22b836908b61c042638d5b0aaa1564817445b801a049c2b79853001622e422b836908b616f42ac8d5b14f2131c618897e8adf003400588b906d215bc76a8f2308b616f42ac8d5b14f230c44bf90329863207c40e821d2e8e1b347ae86a90e261d3a22dc1270766183c05d84e903fe359c6188559026a04bc81b8d2717620e5422d4f23801a002c45c8ed506d24ea481692c50b793b5636888071daa4ea4373881f0dbd3b5640f90330dbf0a743ab456f86d217c46ac4217a6c625b4816400d801622e41b4860f0c3a0034af0856f0afa26dc10b84e91e45085e4db800d2bc21874307856f0afa002c45c83691e96085a342c6db0f1a546210bd5e10b7a085c2a886850be21b7a342c6851e7e4aec819468586d25d1c7928ed51eb916f681f97471ec5085e2a895e100aa115cc55814f1ea2085c3428f612e8e) (q (ReplayFast.packedGroup 6 0x25bc382433b86d20014259938f042e206c3c2882b0a6a3bc210bc005215600343788fbc801b20140029339062620347de800d042e044497288211e85085e0029339062620144068fbd001a12ccbab836b0b7e002c855842f042e1bfc22b92a50676099c7f08fe30f0225d210bc00526720c4c402880d1f7a0034259975706d2206c3cf82171fc2099cc9d8d60842f001499c8313100a20347de800d086a20347de879f000a12cc1b482670f163582006c0052eae002c85586d526720bbc1b4881b20463f6c4bd8981203e409435787ab09761284aed8f39201a154413387bf001a261a005c0050a2e002c10b84bb12f5085e00283530782085c38093390f9620621a9c3c100160014369860f0c3a4ed41a943c18a2e00141c0c9812bb5085e0058005042e12f47de42178a2e1752005c005042e002c1c0975720250e061e08517000a25ec4c084a10702576a1e0c2170016145c00286d3084e207c31083c30c2e183c10e897b2eae404c79f8ff52532490c9e984a12066459c1378964842f002c28b80052156115c4bd85af13025d5caed8f3f1ebe085c7fa83c1207656a43ae826320661bc47f043c18dd65cba10bc0050a2e2604aed897b0be20e02005c00b0a2e001485586d306d2207c40e821d12f616bc4c08217097a1bac7928f4109d61e0c3424217800a145c4c095db0b5e25ec99c842707821884307861d043a085c2f884cf020a027405c97c6842f001428b89812bb625ec99c86d3084e207c31083c30c2e183c10e93d3094210da005c517000a42ac99c86d3084e207c31083c30c2e183c10e80890016085c4bd89810e26576c267838127a64e6a10bc00b0112145c002933905de42ac4bd89812bb60e0422d87830d56133c37a82168d571bac37686f1208640ac7fb8fe30366265a22dc00b000a145c4c095db070225ec22d90ab0da6109c10e87150112207c31083c30c2e183c267924327a6264c81c445b8a2e116c2eac97b000916f6b2394ba88b700142d78617000a109c10e86d30c1e207c31083c30112145c380800b099e4f4c39993390a22576c21bd39b0703001436980590c1e1874b944353ac8e1602005c0890a2e001400584b909422604b9795da842f1e343c1903480171ccc28b80052a5e1884307938f01ba1442002c3530a2e001404486df2532002c37e808526e24db42f484d08017002c36f9299000a0d4c1b4821720063f7c01c86b709ce018c21c890f10de024c1318ff1086e26e210bc00b000a0d4c1b4881f10361e3435683811fae1b7413380632e4a17544b582ab0ef2532c22d84eb1ea6544c081868b1ed2558410b445b86521b7c94c800501120d4c28b88b906d2206c6ab8d6f09a2472c80587d90bd235a21c0c35300161e34002836925864d8c4b69725070209bc7ea843708690e061b4800500160d4c3c68915258500263c38704800b001400492991e6e580c13f8ffd0d8e0d4c28b88b906d2207c40d821d08b6544c8098f550d6e139c344890912f20e043be87830b790e0640f881d29064054375879d16821aa2002c6df000a002e1a985171172116c7e14005801600147de8faf00960eec1df838129361aac03c84af29be02a4a1a81d106c51aae1c08079043a490c368949b0dfa4db4a7786170c3a4d84b9045a98eca42921c0cfc706a6139c3c686ad07023e9a21ac8211fc90e0610e881d103e10a437a86a90da20d4c28b88b906d21b741c0836b04ca355c25788188703087440e881f08521bd435486d106a60da41c0950d27910e061b48043007e0e04a868369086a15442d485530ee516a67f78c171f050e0603c84af295a042c7a44005801610a41a9851711720da440f881d043a3cf47a08f350d5a1bd420f84e70d521b447a186e11e4a1aacaa7896d12d64d8c4c89137214a548c21a80051e763ca43dc86830b523cc414d941906223ccc13283808b531bd4a4d808506524db42c485a90fba3d12355c6ab1e791b863c686ad02de4d8c4b687050d571b74798846d810a50e2005c35306d2002c79e8f350dae11b4792876502dd11b61a98f3509ce1d6c28b88b906d20f041dd951302061a2c3688f271e861b9c7698f3b0bd24db40428f31058a5bfa005c6e10d1611b47d7836906a61b84368800b0dae12bc355836906a61cdc373936302de1dce0858f628dcf1b9c852473786a6139c36b86ad06d240bc39b84350ecb4d8c3554737883e1b5c356871f06d2539c4b693630f72001489b46e18016012c11e829b009608f413f86ad06a60da43708f5309d61cd6a73896f1a891b86025823d04fe1b5c356835306d2139c6a289770d5725b4aa7400b80960d4c3c1871f06d2400c35b84e70d5608f4a89827f00163d72355c0790d161b44a76903706a6400c27387830eb61ccc28b88b90c1e1874813857d0aa61ea477d435380123edc1a986ab0dc2044479e46e1a5321cda355c3531f6e1aac00486e120221cd400487650e2a00247f586c70d56207c40e821d0d521dcc36380091ffa253ca898a6f09da3d523b9c21d103a207c36386a9003a55ac017802b27ea00241318fd90592095a3b2c3692a921ce67f583bb077e1bb437890191e3e3f62370d2991f7a0d4e1a98fb70dc21ce43b292dd1e811d9625594e31f8d1ce6004873782223cda370c3531f6e1aac00486e10e6e1ce439ac4370e691ce600490150112) (ReplayFast.packedGroup 6 0x5b1a516c2d715ed270e516862d13fa29844e18a7b07ee610452f4a978c9e291a548c1331afd29d6335935d2abd29b61fd984094d70ddc11382dd1c6d299605d992694b31f2c2f997ac8abf5ec4b2e855e941f10c48aa497f92fe4a9c85049df8f7a45824dcc7bd23b526de12291ea932f1a7c348842b084e191c06d85132c361d424c9c16922912646c3a82fc86430f741904989882605fa4c3c6472d712606171840d1eb525fe84d848709264a8a4bdc47b20ed25d683691f108f647ca1c8c3dd07225ab44b7c3b505a2575a190c2e3070a0c824b1c4052d25253e1c996949257283c58b80c315211e5659d812f13bd1e161b58810899b24ac57b84cd103a2d5a266c3970f2a101c20e83df152e29d44a787850f2a101c1cb841d07be21144b18691003a0bbc11f822723a619a48e884cd014e14bc087971720962d024b2c79f277d258e20396af142d1e563c2881d099a1e524a7c6d1163e24ac40e894f107a21142668b0d15962e344abc3dd07265a82285c69f0d2210ac213850b0a1a0a8c3a8494f960e2b0c26696b50f2924ae495881d0d3e1a6434886a31092211c2668b7e92572074368884916512456206977c921b03e43ba490383ca190436c48b990762cba42ac83f165d21363e68818903f207c5a087431541207e39d873d1525207633c85390f0b2c7c368c78502221b423eec6410ce91b4636887dd085211dc24492108fbb10a421386d1240611f490047d595de10c457d46d18f0a10a421386d10faa4b24977811109164ba2368c01d0d221b4411e84730d320b5438e46d18852484c3c284270da21f5608887d48da311cc34c86910e3a1b4416a8a968da311cc34886990e3a1e140888785004a109c3ee82cf020a042c3ce87a32706207414286d0903b444c23a91088fbb10a4213942b23a11f563ea92d308f24bf23eac47f08ea4b623e9d905090a126c24892ca8f7311dc24190ac8463011411847958d3e1a6434886a30f2a2dfc41d8b868f2b20f44228b8c885b197421647858f0a1e542428477084e41ba3d0c48f21711e563c287950852109c24892008f2b10a483847858852109c3b9d205242611ec83a44cd8852109c38d85fb014e13323b2c16b22911d76207931c8e7318fcb6d4737804a007405447358852109c39a920108fe481a39ac4750916485238ac12f22b11c4e24998388dff122423b90b48dcf14e433c442d885210b4b8d46e5824e4cb2370c8911266157236fc4eb24111b6640d8659266d1b4694a930b228a0abc55446ab84be479a21ec55908791a260b7848b2a190d2e36c848f2a3d0d161a583448d0b1a2c34a87528d0725b44bb89890e8a1a0c3df46218de21b14a8193828bab04cc0968c328b2734ac614812f1759164603b94948a57017c24c8092878701841e1445b8ef24f3ca8294ca886f1e346b0443580ca00dc9f2442f8d661c221e1c037034e09a404a43c1815a529217cc5592a460be49b243bf8d6e1a2210bc2172452487c23f92128703463c334918c86d344a4334912686a70d4c8c5859324390d4e2c8858f23310cee08b93d0866f4e3c06e952e842f085c91084832421085e24a847d2429003625e86c512cd002e022843a800b002c7db8005070241ac24f838102220efc1a9833b066e001499c82170626578400690ab2a5e09fc369842706d2207c40e8617103618743e595db09be14b488383c10eba09bc13286ad1e624fa47a0925529ce25bca4143c19ae20f041e1883b1b090f0e2e285c103ba2eda1e0cd870b82362a1c0c217000a0e0499c43bf800a0efcae584b51f790efe00293390f96085a1a9c337000a4ce410b83132bc242ac1b48f7d02223ccc1a981af1fe24a6437686f1096a1ce47fd90bf2b96154442a4353800a4ce410b831306a63fac24f83818f96572a1a9c2172bc2001499c83131efa3ccc01a8337035e1b4c2138369103e207403283531ff6258c42a891b1232154443789732bb6145404a85031faa1d749f494e71fed0d4e03282172bc2001499c83131efa0cdc85583690df63f5428a826724de559a19dc0052672085c3e5852a866f001499c82170f9600340029339042e0c4c7f795e12b96576c25b84b5093e14142818f3b204e403c8149273251209bc9424217801a3eec00293392a5e09fc00682170da6591c307861d0b0214acae584b7096a576c26f85050a063ef424f842706d23cbc939881f103a0cdc81f90171f161ab40d789a304ce3f949f4873520810cde1ca8f790aae06bc3724217800a003410b95cb096a206210bc005042e12d419b4217801a085c40c4337801a206210bc00526720ecc1df8321029e54bcbae81110aa2003485586d505de0da494c86eb0dda1bc43d382171e663fac7fa8fef1fee3fec7ea84210e3e258c10d89131ff21ad43d5890c842f0efc1dd86ed0de20d8440d83370d56085c69b8baf1a2e0dd41638d46866f185c30e85b31e623d1479b8f3b066e163c74042178de21bb439c826300ca3f747f381b310a90036002933907660efc006821709664af210bc00b0676085c811433b800a15c41c04217801a001499c83b3077e1edc190857307010036006800b1f6d0036002800d103e109c40e86d327d24ce418980592e0a085c81d88212081085e00284b3271e137c02c9705042e42ac00686fb0daa54bc13f8369067648ec3c586ad1a8a)))) (q (q (ReplayFast.packedGroup 6 0x30cb414427877a0ebc18e428b8dda0a2c38e40cd803a033489a43b9803a034ca804229803a3a6401880c902b100be2ea8592804b2fc4012402b803250b2012cec11d8e17145f9401d804a28b400e8025885a2d5a00ec229003a4efc2988610803b142c36885ef0bca00ac0178025032a0ee44e98b0115f628ec0b5801d0ade1d3c505401d80560ee44e9850b0da217945808a3b02d600bc01281950bde11cc34f8691003a109c3209659133a2a3c06d8aef0faa1d5c3a191b88773142c29886d104521a9c34f86990d2210ac40d8659106e20c41dc87b1100219bc39a450b805608a40178025085a2d5c40e85f50bca17bc2df8aeb13b22c9c59285430a1628fc0ca83f102d64edc8ca87cf10562cbc351c6591061142e015881d0bea2bac11493bf10a910b6216802b0a1518460158af68c1f103441b435f88020d7a1c2c385273117de8f7923f055e44c220cc3d730950d7e1c295a285db0ffcbc842c7a1e64764142923684af101c419402b80560b5c5ae402b805621145ab402b858e1844307802f0d4600ac1c9838d05da106420d82cb151100ae40e82c70bf217d439b86410c7e18f434f86990d2200bc012801d00560d7c202841d07be1d5c11e963305ae095c38e881f210227f21afc81d0bea1a64348835f05ae1c721afc81d0bf217940178025032a17dc11484f70d321a8c40887f924fa10041d6962306bd17de16386410ade18f4348801d0d461f341ee896f083910a623f8499214d0b1e214853d058e207401780252f1e19dc32b8a17148e17e42f7856f032a2794554874f169510a640e85f70cda28b42fa8737045213dc45c8429084e262c4a793368bef20742fa822909ee1a6434888b90e3a1cd22f6c0dd0a1915be40e802f003a17e42f7815a858f0b5c1f09617021e19dc30b86572c820b2c012802f003a00ac12b86912c2e544c08588d52cb21a7c3a9881f045213dc40e86990d461fe491d85f5143a1c7420c9081150e29ec3ec8a6084531a7c34c82c70bda2d5c11489030eca2bdc2f68b570452240c298c83f16c908a616382290bda2d5c29887990e7108a611482d7058d08a657b82290ade17b45ab8a55103a109c2f79843107e2d1c5158b73165e17dc4fb4229845229d22b7c5ed141d08a61638691004a0074213802b0f321e7416a9439047a03942b78a97045213ac273910b21fe098487b4229803a0b1c16a8691047a0094a1c879d0bda2d5c29e881d0852109c54982292a222c5c2f184cb0db3041402342298bda0b1c3be8429084e08a41428a5b04c243fc36c910094b717b4163877d0852109c885910f0db311d4294456f803a00ac0728691047a0b1c2f68b570efa3f0436c863d13fa296c9188429084e0984943928b220611d42b74a5b8852109ca88927724be499c2b790fa93fb007401580e50d2208f4214842714de27f453c8a5b2d36030c88c910d21f655a48884a9794de1d0c52d4a75858e00740158a7505aa039253ac2c70bda2d5c29e8691004a00743cc879d05aa50e453a8a6f047a448a53ac427138529562f68b57145b17e440e4a0f96ae17d440e47d58faa2baa4f8c245230d1e5686d84e922951dc6be4991a8ecb0b343bd475d81f21d722f6ca2d058d142e41e88491625133627484e721e10b1ec2284cd058e145cc2289030a16285c3b885f50ee261141638a750bda17e44818429084e2c7c28d85ef0f2a610c8aa847522ad17b65a085ed165617bc2fc89f11206109c5b698430bef04bc50745ed94aa240c01780250bee17b42f1984313e22db40ca8b7b025e1d9253ad8450cb21dc4017802508262a5c109450b8c7e142a163caaf058e61143b8801d0856109c0158a7512062a8407285332a792abe163869f0d221d42550c69f0d221d4440d8659154218fc337881f24452a8634f86910ea210ac21393370a26207c7e04a978bf21eca53ac4cd30890b1e5ae869f0d321dd4163884715ed270e90199112445253e2148427154122e645c8b2a92570f5cb7247718d3e1a643b8881d099b2d5c216c4cd08265b1c266981b099a104c330842d005e0094aa0490d8c5e29d239ac7350852109c901921108f248823a7c12f229113362668a2d121913361658407129e28b421684072d8e00bc0128195099a206c34f86990eea20cc49588370c324ddc01580ff143a007435182ed02b22a244e183df08360074348823f282e2004c1797e50222011c1bb874e95131a7c01583c505a209f250ec69f005e1a8c01581e507c20b2c20e82d10726265e13e98d8925721144f8474f955e29841138a88899b1a7c34c87e9283e0e349f68364885b13342168a2d0bf61a7c34c869108520074213802b0e9e265c486871d05a2039440f90f1242e482491884791255265e5168629121b21144248b0c8c53101cb57442d945a265c31485fb085a243428f8b1e921b28b45ae46298d3e1a64aa1890d277d10b62168b510b7e17cc3148a970cd6256c98b8a2d0d3e1a645239555143a1dd45654a1d8b7e17cc3148a970cd6256c98b8a472aaa287450b85bf0cd62574447895b262e17cc5a597b1157a0e3c4c082cb02ca4c4c57b4a1d8596212456946298c5e18a450e4b07890e42a256cc8012f152b2ea0f8ad89113612c0978888885b17ac216458d8f661632516c84914592b0e113804695532d440b589e495433ecc7964a5f8826) (q (ReplayFast.packedGroup 6 0x59e252ac01b005a18f43208160946f17e4b5b8a23908e2c3451189e5158e1964571963105ba0db49a78b6a9447211c5868a611445287e50f8670944f20fc5b74a1f8d36008c29b937a940f1f6455e49f985ba4d3a4e9c4110ee9273e31e85ef0ce1272e4dd86930d4a15443e6802d0036056434d80231396280450389f907e218cc3de8a55107e211c50f8a27144617944f287e713a6064c56949cb95721ef434986a50aa21f34011802d1396064c8a789cf02d22abc51b49cf95a20dec1cc9170939718d4bd8889112665b5444693170036008c4f289cb15fa28dc587883b0bca1fb4c488b0922fe06a44e980a920c1272ebd8888f11fa0f4c1bd989f073e105a4ddc9c71376273c3de8aaf107e272c4f289f2962f1a84014866d2ce92c4e5898b1722f212348b94b1788f612048ba4b13a0b6416423a905c8b2b16548ce9262961b2d844218b58960317d43734afb8cba511257bc5e52cb52bbe00d802d0446087418f831d0f96056a575c2af154d0bd617a93c703624e52569d37b0b712b2e10f821d21c2438c12e90e4956f2adc3de8b369373089c4dc4abd85ba5ac2354c6a9273d2abe1b698cc955305ac6c246ff8fa664ac37f8aa18f72429a54bd78926592a4e52c938f30192a3e31988f0881f196c4a740f9881e03e41074a898bf22982543c0f100391fce1f086412c1a2a1c98a4687a63a413c34347ef8fe61fbc26d4a879b8602bcbd342f385e6630a52ad6d514aa5e4253dc6591c8915f62c094150af929e632e883094eb0fc4539d877040929be320962a94c31904b33455f8c6a04d42af4a5b82d660f252ac9331139291e2468698947f0d44be14a3b9076211c6aa4a2da1ae354a15ad46d056a57e2515c6590eed2876052809f0061285e36d86b108f21c1221dc03f0875148623f852127be5322507c039091a018cb7740af815e013c00e4a0b892256fa4fed31d13ef0eac0fe49e58fd25e72005c6bf0aaa002a483c6bf0e6a241c00547af80fe4dfa2b3c7af0ace1f324ecc50f076247424e9c5f50e36203a4d6c7e92741004e99680132f0d262e2a1864d0b3125be32b8545220d253e31f85330ced240eb1885ef287522e60bb81810199226632788990cd51bde37b82bd068a095200ec01d263d21de00e98f890ab0074c85482b803a639a3fac01d0fe9207e00e933e8fe3007493647c5803a5fba3e0c01d0f81062e00e818a8f7f0074a7b476d803a1db207dc01d01f51c7e00e977e8d5300743f84687803a4dba311c01d28f5063600e818c8c370074b7145bd803a59c227fc01d227913f600e93f889b700743544031803a00c2189c48d30c10a7e36e80630d6609a401b829f29960c4c04a837129b657c2189c6b328b50a7e36e86b304d24de20a1c65d0fce20c2008c47f2a2e4262006d38f09b613fc26f952f04fe572c99c800d0ae61a1c00894d705ca4e4402e807700f201cc8f190e922ae462c892821b0076045c05680c710e229cc4254011801a1a1c9c784f909fa54bc00881432422485c838921509321e3416a8d608287572c9c784db09f213fc45c9338801b186c9c795cb267200340a19323029e0c4ca5d41438da6050c4819213001a41c414f938f09fe13e49088497175e16f4089947f23c50a7e0d781b322ae591c8f94143801a4e3c26d84f909fe188c02c95cb26721b4c14f9647029e050c9c887bf242641c410b871f321a47ca3dfd38f09f213fc415429fab964e3c30d93390f9652ea006c01d271e136426d84f909fa13fc30d95cb0aa24ce417780590da60874006829f015200c4843819f022a0b94ab894bb2c161f1490890e9242e085c90a91570d5200ec36a94f32a9d0a7e03b8075103e01e48f1918b242e085c14f9214801b4e3c311861b2b96190c02c9339000a5dd4ab691e30b7a215400286232eea55b48f184ff21d201cc89280ad2886003490c4687a71e136c27e84ff09be572c2a8952f04fe4ce417785710ae6253ca6b82e52722017403b807900e6478c87492172436455c8c5912504361ad401d8117015a031c43888771096263434387be929f572c9c784db09f213fc311933900b2004438f88b9a22e0b949c8882b80fe044a38fc00520e24854137826723e6478cba8959480230074ae58571271e136427e84ff0c36137c2a8952f04fe4ce417786d3043a240c40090e9242e41c490d921d2fc200cc35a87ab0d521b5437586f12432478c38f821b002116f6121938f09fe186c02c95cb26721b4c41588b90b7a240c838826323e656d4ae694ba920700749c784d926721b4c10e86ef0d521f8423448b98c86215402e8075103e01e403990e9231648548928335015a259c9e1921890ab59a4054482b803a090c26d861b043a1c0413285bd103e02a401882e52ae20714b0591f28b7b60bcae685bc903f01e48f993b50b79207603c94ea8d031abc340870c8e9f046c0e185ab30de020ca01840b2b9e1d3c1c493988fab0154aac47b18102082c1ad93748ecb1d94838847720dd1d96248848524011d3e2b981c324d51ce62b993968e6f01342274735806e018404a46d1823606fc02494568d831e1c34446a78d4e5bc46cf46a78e861cf472c469f836626b234cd51d120e49c2348c0630d81184615780691d99164ec6288fc8adf3c4470c87631e1d14c67b28e048a1715142ee857c885b101cc3c442b87b6) (ReplayFast.packedGroup 6 0x4874b8c922f0972519ca2c845322c649042a881a1022e220a5b5d3f324392d964c7921c96bb06cc0d6922f28ce458a5acc49116af20349174b51900e490242ec85d2ac64904403922e8da31ba403886d11166244ca658f8f02a916be137907e800354cc91f86d723fe09ac8ee974524761dfc2d784bb095e1304907921d244e000450b45af84d64774ba2923b08e654cc91f84c7096e16bca9794e7244e43d413f896d09d625dc59244c7a45e1c049078b510222131a5a8c4730956489c5a891ef0dba098413291dd23fe5d149da923b0b5249025a8c6b12a6648fc3c386d70d122d3608590f4969702bc8b14b4780f601fc1a947e3835e06a48b180af23310bae3f182eb06c513ee05984fb276127de108820f0c1227da5a1c45108a6140427c85630c492d0631295c30cda17f259dc019002a066259ac04b29a52cbe37586c7296d22d627586b9045a5f3478040ef855e03bc45a95f896571da4a0f4b298be6507c1c787e90ece1da43e088128e4314d439042ff87920bfa55bc06d156d16362c6815e931717044c5496f8bde25ba31cc0052dcd10ae31c842a8fab00143ea496387ba258a21ec04308791ee624287b8964f09bc9684b258d5a3512389c48b0e252c8636b91c2963f0014adb4b0d800a565a1c2c4010709142e31e850a95fb1314a6c498187122602577c1c125592b9623f909895c70014ab64adb8d8e628a3a4c7492f6d2b3625594e2936b0fd499342a787ea0a9a158c3f50561240682789b4919b24044664abf873e4232095c043025523de1e888f685ff0fb417f4ab784ca5db2551d2472f9d21561f28854953f09a4aff4a9ba1564cc2543c0052b292a0e330928094ef5854c7e4a51872a6352513c65d0fde20d250fc2eb0f69286620396c693e75174543954293db6034a978a5893c30fc4c7b42218442088c40d84070789264e1f898bf2aa921de1b682dd31950c7e1c4831e8ce3008c34d936d244e487c908858f1699055e0ab8af28a6f087c10e91ed23b209849194415871e525a192c12d152d055e0ab85e5082a264c19289ed15de0f8c1d581572d8e14dc41f8aa28a6f14dc20a8993064a27b457783e30756055c32b8a13003600a441f88472d8e2e24bcd8b4301ca6124541874301860dfc882453793da2782192c41513260e2429b87cf06d627b40ab8a13079a20fc43b832515ca1f2c1f694cd144d14de29b89ed02ae284c20a8993071220fc43b83250f960c54404867090ef195c011802d14be064c2db85b90c16287c4e94671843e08745b789f3150604bc8c0916b04c245a229bc9ed02ae284c20a899307121f9c3ff832586d6195c00d802d107e2c34572979b07da14dc5a1815b2f420c9455145378d421a6c34986a50c7a142c338853710ed27b60ab85e72cb6195c58687e713a50c96111821d294d055e53b865914265a340ab8a9b064a20d43e78a9f2c6228644f6884714a22ddc52d8b6a93db211c4f64a9f94ee19640ab84151326163401680232d1a06741ca86790222076a192c41513261964b4683ab064a0e5410e8223063a049c996888d108e4c5c5718a512aaa2dda192c3ab082a264c32c801b005a088c10e8aef153e1ffc192963102b52a7e32c89d28b1b19642fc858d31de2a7a2c6c01b005a08742fc858c953729dc20a8a9b132516362f7815b0b192a7e577801b005a088c10e85ef10165d0a54dd6b70cb2006c0168223043a58c4b2d815b0b1a20d41d58a99864a202c18e458d900a1ff4191415794ee055cb5b858c82af29dc34d93bf0d42055a53bc83f16c1299e2998a6294bb14f4a554a498cb25af251bc5e30cf128ce32793ba944f27ccc268b6e944705942cc4a1987e20fb45194a0187de5e82338c6570bba19c24f3c8052f15277e16e827330b1275654d8845153d272e29c940e938f0ddc0b489c5848a468a4e0d16d23060bdc8b249bb8a86157a4dcc21f043a357a3b9c5cf0e291756864909120a24474832415f932628dc34d8693043e006c011802d043a2c0405485d50c820f84bc191a12c5611440af936d0bde596c3b2871d14aa299a2eacb01137628dc349801b005a1a9410e81590ee61f342ea89c7138a279c4dc89c08ee72c04349801b0c7a17bcb1886790c2614cc228857e8bab00b400d81590d261a943e685d50ee61a4c00d802308e60234054845313a9175634986a50f9a29dc52e85d513bd26ee168899395e628dc3508693003600b4352821d1326190455c8a230f9a057c98a83e7130e1d5c4dd89cb14021d0c4e28133153128064ed8133166d272e8eb82fb247126ee8ae91610f7a2adc3a18a98932728dc349801b005a1a940ac8a230f9a26ec4c98a01157e04bc4e5858d107e2b324c9c993026604b450c4993804600b48b087bd144e27942c6819315b6264c5244a238bde596c5114ab3843e008c0168223032a61c40cc49d5843a41bc82b941b20fa156455f4773803600b40af86930d4a1f344ea8ab3164204cc4ef47658eca1dca569c5f508a526ee51b89bb13cd274e350869b13a51636011802d0cb616324e9c83513a620c2557cb0d161220ec5874a638c7e592a52aceb320d247a412f91d4946f28dc5578a55072e298a52ad6b7158e2abc2fc81dd14aa599c568ca8110762a0a557ca37155e0e5c5794aaf955e2b1e0889678955f5adc34d8693043e0874840871d0a72))) (q (ReplayFast.packedGroup 6 0x14e00691ef056a092483f80ef246a09b40294249809a12ec0e894d280a70ad4029880b2481014e00691ef056a03bc91a91632e6e2294442824900a611cc243921d26c2526c9be9481233109268b19737271a25b4077948524690036077923522c6086c00691dd04c2092419d907f086e4904b9b88ad10da1a4221bc80b05690cee8b18041056a013425d943f020a0744a6b80a9021629a492091312332017487a9737015a0cea124c00d23ba0ad407792350076014e83f804d086d00ee23980ef246a098412182b500c6121c24c921d244e00ec00a80532dee43d428a88a50ef2092408485f68a2b0ad48b19737045a4904b86923a80775d8491d803b050a0bd608790f480775d8491d80ef246a09848b1804104860ad47e68fcf12aa2294454877912f20924155803b247e17dc592862109be1a2c228403b8f3e1bd43ba84690d1a169c5a1400d856a03bc91a91631f9a3f3c02c86d32a2608f487a827f00760bd423995cb271e15b426f843720fe099c243921d001a570c3d79131222e02b48cc963d2e72031a21bc47303a202a40888079244e11fc90e42f580b25a7491d86d3047a0ad4077923505ea099c83f84bb02220b54913878d1dc10bd602c86d3047a5a7491d951321ea573492082b501de48d48b182f520fe12ec08882d5086e489a17ac6af00c600ecb7442b581de48d48b18fcd245e0ad483f849b0aae487417a91ff08da14548ee80592b9a18e492091ef0d5e099ca67451581de48d42ab921d08da48bc15a907f0936458c359826d0a2a533c8f7451581de48d415a907f04da1acc2ab921d05ea47fc2369163245e06bc24d803526c202148cc81d528722ebc030923f093e571c913446d8dba1b5c8f7846d247d0bd62ab921d01de48d491782b520fe126c8b1826f0a2a477414f88d705ea47bc36b8329247e0af49b4451581de48d491782b520fe09bc2ab921d0936458c7e6863923de1b7428a886d12e6513c33e923b2ebe1e449134557a2c648bc15a907f01de48d424d80650aae47fc137944d1e05155e07792350db6458c91782b520fe06bc24d80351f9a1b548ee80592b9a4904357855713465424133919923de020454346d5835e5de215ad22f056a477436a921d01de48d436d87230d66458c3a291ff168e24644b9870b0e0a09848f79533247e1e1ca7392272e0648ea5a3c0ef246a1b6c0268929233255bc25b8105165f489c57291308e8b09ac46b46d5a45e0ad48ee916301de48d40268723094a1d148ff826b11ae1b5440e474580f2042c87a8105226202b405486b300820864ab79199022e019c3a28261109f4dc48f7474594d20e3c427949b12da57c48f7472381de1c8c91a42b5a45e03bc91a82b50e471254341c111244d0ad691782b5243a04442528b46856b5d1491d86d32a2643d4597804d047e0bbc11e827f01de48d435691630db60444913878d056a47fc9da92410aae1a0caab42b58f1a1b6c3568fcb03621c144b6896b12e225dc3bc93cf11d21d14a418ae50e4648fc89882c323de0994a36838306560f3c15a4b47ae8a0134369823f2a26572c9c786430a221f2cc8b4b2f89be13ac9c784b7244d22069f991ee8c43127c19344b58ae2572a09bd371243903be09b86c5096a12e407792270c4241fc4cc8967287e47bc91f92410f12208491d87a32eae35dc8ee880d04ba47fa310d163026e12d40779227097244c401a8621110248742408b2f0dd61bc491f85f70f1238141678ee0965f12e4362880d0e3a47fc3ce8b5d1537562c91f48819f9a1bbc40691ff04c609a48f791dd010a2a6a310c4b5097204dc07792270c424874ad2880724762084920462189023562150c48127b903be25c9131101a47fc088907f2b7243d43d386c52b561e6c15086f1247e48748f7826301dd12d609b922f096a41fc25ec11122625dd490e86c5097a259c91f922708fa042c87a83c10bee01dc31044b5a45e04dc8b18035035e220489886c5165e1e9cadc84b50f360a8487a923f243a1214ac74b2fa262489c24b8b65116b017c0488865279e4fccac591ef28c248fa440d163245e06bc01a81372262017c44091990106020490e91ef090a56249f94881a2c648bc0d78035026e02240b281d5011248bc15f91dd0d6a47bc043825f0dde128c5d795ab092e489a35ad13100be021490e8353090a528a15fc01501120cb415f80870de256ac08942bf865a5a7422b86ef09465644ad595cb001a4e7209bd163057e01ec039807f00fa466483f921d23de068408b803516da477409b922f168e12145b993d902a904de00a98ab05de55ac13f969d247612e4a2c95cb271e2cbc920855109be48fc35a8781026e520c4bc8880857f22d48ee8059057e48bc25c95cb0ae24904b4e8b1f904248ea15fcfcf1f9a22d48ee898f243a2c7c8f7805922c62dbc83f8035035e1214b4e832d2ad662ac91d90f504fe0a641498b7310ce219443993cf02aa0d4c08492272b1a13ac91f80c7057e02ac07f820b0fe92dce031809096df16fc02c84bd01522b6cae583950f96204a45ad163116a51fc8f748b5820a41fc12f8b6f243a128cafa9599247e489c08190f5116a569491d4b6f80822dbc084922696af2d5c8ff4b6f820a41fc12f848102061a44b8a90f510ce48fc9c682bf28e208b491d4b6d820a41fc12f80370d8a005403d807f2332) (q (ReplayFast.packedGroup 6 0x591caed808123fe1544125919880e7056c08f91ef01de00ec3808089001a489c26780730ae6576c8ee415b823e47bc077921d007611cc006844102b6489c03991dd01f6591c03e808123fe44c48cc8ae527b25cc2039c11f23de03bc90e86db04da01ca0adc03b08e6003425985050a0648bc87a923b02b6477413695fd033e06a40b9919882b71404282803b0966110421f811f23de0224006805701f6591c010808103b626740ad411f807611cc00686dd04ce047c0b3886710ca4e349e781cf087e0864259849f0a0a140c917921d21ea48ec494822d23322bbc8ee42198076073c220811f001a0864b2391dc8433489c0b3886d12e6099c36e803b08e61e4421741cf82ce21b44b98267007611cc006887b24821abcaf84167807611cc0b3869123b905ce08d8057087e1414280899d2781059e08f80410019047e13386dd007611cc00691ff053e47740b3811f21ea0a6cb6592410e1a25ac9e7847327e6025c90e81b3094248ba0b3c6dd007611cc006886510da1de44b989110e1a4664920811b10f65b2c0719258823f018c239927081df021407740fb801a015c7e680fb04de09b48ff8a8723b903ee07d9439247d03ee077921d0db6087c044803b08e61c0400680571f9a059c91784cf023e47fc54391dd02e643d407d9199035224a49ec873481f7087c006805702365a5c1a88253055603ec1e0913082e7059c917803b08e60034282887b248225a4bbc896b0fc64f3ca3e913082cf019401d800d0ae612cc913845f2b521ab487a85092475047e00681b32ef2477436995132eb243d491d8033250903be01d84731f9a127c9139439247e1b5c3c3863923ba09b401b842f12e621b4295913105764e9202ec0af21e900ee00680572a5a4904357803b00ba03bc08f907f02ce477401b95ad271a25b40b9966b24762c8491f81cf2812487404294e0839f126c2438499245e48744a9922682e7059c8ee805d001a54b4920803b023e41fc01b95ad271a25b4455898d05ee15442b98681093648ba0b3c00d2a5a01741b587012b9615cc40a411f81de003402b8077023e477436995cb047e053c054411f823e48bc077805d00760034a96924102ce0034a9692412b5a00f45a64167a71a25b44b48136823f03bca6c800c81df0034a96924100ba1abc8f7811f0ae6572c8ee8167156e0a7c8cc907f037e03ba0b3c00d023e15ccae591dd23de017401d952d2482059c83f8487006e4874ad6874f114a46643bc891082cf47bc006811f0ae6572c8ee80572cd648ec02e803b039a03bc8cc891111664e341168b4c81df015c2298693023601d40778030823f01741b58701001a54b440a405d801a47fc02e804123b9017602e91fe81df015c9d987592781017607791ef00ba41fc006952d2482015c08f81670ae659ac58f41678076003402b922f02e646649b09697274602041a8868b2726114c32f8569220d047e0cf9779071e526c90e40ef80ba41fc01b803b001a54b492086af00c603bc0cf81cf245e126ca1b95f081df0034a968701101e03bc02e907f001a015c7e68fcf0ae64ecc229868b023e121c24c921d244e5714237411f801a015c2b9966b24764ecc02e907f00c61b7401d8fcd1f9e2ebc10c81670a0a13e4280811f21ea2d04116921d114a116c08d9198843341fc03186dd006e00ec006952d24821abc913878d27fd03be02e907f0076003402b802101de4874041919902e648bc2b987392766056c187978282e7126c0d48bae82cf015c2b987392766056c18785050a0207f2077c02100c61b7401b803b001a54b492086af090e2ebc077922702ce44c403d91990352116c91788a52bde1ce20b3c99b247e043c21a90f504fe0a14b85923a81df1b74039c0370541017610c803b001a015c2c8956f292a072c8f7919900ba01cc03c9131243a1084088810b244e43d423f8ae5015a00f45d7891302ce545201dc00d007647fc02091dd04da098483f859123dd010636996468077003402b826f04d6099483f91dd23de2cd436995cb029e08fa006c0ef246a0ad400691ff067600ec137826b04ca41fc8ee91ef009a50fc59a86d32b9608f411f829905925924be1403b8076487419d8041233201bc0b9800d23fe03bc91a9163086e4904bef942920fe47bca99923f0222117c9134437867600ec90e800d23fe0ad4077923522c650fc2b8907f2b96121c78188a723b90cee01d921d001a47fc15a80ef246a458c23984bb096641fc913826f1e06092643689732a9501060208173856a03bc91a86b30d5e477425a9240808300ec90e800d23fe0ad4077923522c65f7ca6b907e807700348ff82b501de48d48b18fcd094200ec8ee86392b9647bc2b892412852445c8cc403b856a12840b9800d23fe03bc91a916300821acc9e3826b271a25b401d907f287e49043838249233250a40d191ef2c021bf46e04249abf6044437a92270f0e48fa01dc173001a47fc0779235049247bc01d829e84930ad4250937082e700348ff82b501de48d48b18fcd0db61b7436b921d23de48fc25086392b9e4df4a9982bd23ba46642c4907f26d24f1c03081a1022e0ca40b9400d81de48d400680538db611b490e400d856a03bc91a91631f9a3f3c00691ef049241fc029803523ba016436995930c722a1c11e921d00fa020414984872262466437b81a11535) (ReplayFast.packedGroup 6 0x4aa035c03b20fe51ac8cc80610012483c2468041001a458c021805d8122219c9b1952301c5010601d907f001a458c0d681a123fe51ac8cc403b8012483c006916300863f34571807723ba4e0c155810b21ea51fc89880ad0222489c2749533247e00ec063828524765d2423984b10782487201dc4e90d7e21e443a897d12123c04a8e923b08e65d2201bd533247d0036378821f00123f347e7800d0b12017401b907f15fa01dcc0e80492a5248bc9c1840906a6046c0df960506ae00c427f931d04f6184c3048615078a02e40fa82292a1e4f0201bc05d244e00249078039091a00dc8cc806100764774ada95e123fe49040d386bb0122219c9b1843909ce13a491d974721e900ee01b919900ba489c006803b00d647fa01dc009241e1afc24680391f96069c13483c3120e219c43288690a864d8c9c693cf125a0c4c21c93cb2476137c27284e104fe528491f8789007651f429386670cd224fcc794037801a16243788081006e4db490e40379f9a02043ea91dd28d647fc37897e90082046c004920f00ba489c24680390112115c0328a4721ea013c01b80930992219c0e1945680bb00343788009241e02ac83f803900ba11cc25f84a9245e48741a9806528d60204bf491ff008206cc04a8865279e51fca30913128fa48fa02ec6f100ba48bc40392412df62c7a02ec0ab20fe0024907800d0b124df490e847b0de25bec91d821f1f9a0d4ca3580812fd247fc3ea8073008206cc8ee91312bfa0172055c00d0b122bf42619529245e161c1a9400d801a02ac07d907f0986164207dc009241e51ac8cc80ef12164e044068809245e490424881a90aa6175a077c009241e2034404922f28de4902055c009241e0034ada91dd008a51ac8cc80ab20fe2bf42c8922f08e612c490e806f08ba244c9b185bb01c7202492040ab801a56d48ee922700d70024907848d008a51ac8cc880d101248bc33492410352341a01bd2270012483c24680e2801b1bc4004920f23fe003483f803728fe44c40559227091a01ac02080e3859e5d2415e8d6124761e0c91f406b8012483c246805f00724e94bf4806b243902aea3f9131006e003483f91ff0de201cc9d297e904aa48748cc81a7015609a4aa491dc81570024907847b1aba10545d74073a3fe010409b86f10012483c01c847b057a1e9caa4923f0e3a4774a3e86c31226239c9204037801a41fc8ff8473006e487425684a9274a48bc0208009241e41fc0d992271416554c435403788e60024907800d20fe00e48ff86f100ca00dcbf4806ba332069ca514037a3fe003483f804108e600da020cfcd1f9e09a48ee80552ad662ac15c8309265d00de83f80650012483c01c949f0125003610f807700924e0c155800d0b0e046c23984b1006203cc90e80ab226201ac01b400d80ee4e0c15586f1303a1024024821f233255e41b182e9006202ac0068473096248740378037007751fc8984037a91a1172006c07727063f3457191dd15fa48bc004920f059204dc22b84770b72357472682271b7900260068009246a519c917803720fe041425e4009806e41fc01d84b7244e01cc90e804123ba038c48c89730d6611cc36d80ef23de54cc004923e81df00ec071891912e601048ee86b308e60984af840e3806e41fc01d84b7244e01cc057d21d15ca025e0829130808300ec2398073243a1b6c01b907f097648bc0209199125224644b984b7244e553cbab923a80831b4c01b907f007611cc039921d0db6003402b8fcd1f9e046c03a81bf272202ac02091ef047a08fc18b84fd06120f141ad87b12f8644c4155948e808300dc83f803b001a046c0df809724821abc03a847300e648744588265008247fa04bc57b115d01ce01b907f2eea129401d9234806f01cc91a80e3233200dc90e8083131d00de0068073246a00dc8ee95b523fe3f3402b80e323322c348f7826300c6086c08d9467245e06cc10e81271f963f3c210848501de44c403d80af003a43d405580b70066025c428869f2c0e219c43285890b1621cc3bc946d06520cc4195819d023208341a795db09be031406383d704e60ea2077c03723ba01cc91a8fcd001a015c0719199161a47bc3749467245e1214ada91ff04c6266c91f86eb065a56ac87a922700660a82071c00d00e648d4a33922f006e4774ada91ff1f9a0594071921d132a47bc3ea807d057d038e0068073246a519c01b91dd2b6a02240b281db245e47fc0d986c500ae128c4c795b32b2254b4229802123de49042a8826311ca0bbc1d880e302b100de039923501de487425195b323de00dc5b69388806f44c4039923501de487437780372b56489a01bc00d00e648d4077921d2b6647bc12f803728ce48bc24b93e72e6a48fa077c037001a01cc91a9467245e1214077825f04d247bc8ff947f28d644c48cc81a90d6a22d2077c00d00e648d4a33922f090a019422b803701de46641a981a9293e0252077c0ef23de0034039923528ce48bc242803728d602048ff81b328fe22d489840ef801a01cc91a9467245e121402b80ef244e56e4b8390f524761ae4142843481df00dc37482a080e7003401d8473023e47bc077921d0db6056c43d924100e612cc91780fb23ba09b4bbc8969036606a44b591ff23324f3c04083512e224e4a07dc00d02b600ec03984b3245e047c8f780ef243a1b6c23986d301f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213a038c00b246a09b4ba391dc80d3018c03091ef26c24662029c00b00a648d2025c00b246a0024a25920e808751f404b400d8086487400691ef001648d4004920f2a66042c0828111247e43d489892270f0e1492021c84f001b002c91a8009241e1b7400691dd0096010c13291ff276a5d14920923b00d2487403c81110152489c0e885a9245d01a6004920f001a477400592352e8a48ec08590f5077e24149e7810502222cba021c00d23ba010c02ed7452475010e00592350dba002490786b100861c244b69363077e2d32021c00b246a1e34341400d801648d4130800d12da010a006c00d243a00249078045001648d41309363271a5d8c4aa84df04fe01744b5877900e2024491d868500d2489c0b78b4c80d3090c5668327226201a40394091801648d4004920f008a4d8c89b868280e3002c91a82610012483c022938d12aa4d8cbb180710e8648ea038c77d001648d41308009241e1ac43cc87a5247e489cb95861121ea0404898405d801648d4021c009241e010635895f080770024907800b246a098435889192be50036004920f001648d413091c5001648d403894c880170024907800d23de00ec83f804100864774005916300ba0264a4a811100f2024204cc00d23de010c8ee803b20fe0104004920f098612c4048d227243a4fcc48993632a3a2d3202ec00b22c6010c8ee8041007641fc00691ef0012483c8ff825d012248bc02e84b1243a257c368919880bb010c8ee800d23de47fc12e800b22c6010401d907f0b0e0172048c04323ba00348f791ff04ba00ec83f800b22c6012402084c5286a0176ace9198801700348f7804323ba0104004920f001647fc12e885c801700348f7804323ba010401d907f0012483c406922f001624149e7805d09622daa02ec04100864774004920f101a48bc2aa8127101249042c182fb1c9620841c9923b1d4a1e8c4238ee880870174917880d008501b6076923e808700ec83f805d245e56048cc806d22c6045c004920f008601048ff81a305f22d42036c03b20fe0174917958123321314b018041001a47bcada81cd23fe0d9419a8be31a6e0dfc1688e6e80bb00ec83f949d243a580c10e8041001a47bc004920f0b7e01748b195b52bc2024492085890b721aec2a9815500ea046c48985bd26c6038a02ec05d0dd648fc006803b20fe527490e804100da0264083810d226217dc1e090f480db00ec83f949d243a010400691ef0012483c9da809e80bb00ec83f949d243a010400691ef0012483c02e95b5276a027c8b1405d80ba01b42df803b20fe527490e9603043a010400691ef0012483c8ff80ab0b1216e40aa8913122e4d8c9c080c522c6578408d92410b7a1aec2a980e3887643d2062c555219502ae01d907f0986024404c9162813f4904aa29522813347fc0d892270012483c2aa8043007641fc020832d2e8a133433485da812347fc00691ef007641fca4e921d0dd2580c56d83e3008200249078fcf2bc249042a9824b23325dccb0294f92f6501b601d907f0b7e527490e8adb05de010400691ef0012483c03a809f23320d4c2dc93f3122621fca5491632b6a2f9c8ff405d8d8e1c7401d871920fd010601d907f0012483c2398041245e11dca5c921c808311cc01d907f00824774025805d243a01e437799230151017600691ef101a47fc01d907f00824774ac09199066a01b4b01827f0d8e11cc004920f08ea1ba4913879b020e48fc2fb824d116625dc196974521ea48ec27686b70f02520a020c80d23fe11cc01d907f0012483c020921d08ea1a0a020c009241e011400691ef04ba00ec83f8079286252b4403919922c649040d181170ab2220a01dc009241e00ec8ff8b59007647fc00691ef00c600249078039008202448b181af00b90246020803b23fe00348f795b523ba2024004920f248251bc487886f0d2101ae084913080832d5c01dc00d23de018c004920f0072098c01d8041116e21b448c9701012a48bc0d3919928622daa01dc03b23ba0024907847308f6123490e92270dde5522020c00d23de098c0318009241e00e4b76803b23ba002490780390082487403591992862020c917938b28de489c92080910d6e48ecbaa831b22c64ff419684e921e90246004920f0872078c27384e922c648ec12090f480d700ec8ee800d23de098c0318009241e0cd4abf82470dc60aac91f947124760efc19690f4808300348f7826300c60024907803927b60034440403b801a47bc13180630012483c01c803b0082219c4329363271a4f3cbb595ad04fe01ac91380912b322daa048d2410d8609fc004920f2b5e137c3bc800d00e6026491d808f877e0bd2039d1ef247e17dcacf406b8012483cad784df001a47bc03180390d320c4c87a923b2942040c91f93e72261010600691ef00c60024907803b04c63e4201dc00d23de098c004920f007211ec248921d245e50c48cc8807034e0cd4b009240801b01ac020803b20fe0024907800d22c6010c378947f2262017c039886710d64d8c9c6938101de47fc04791dd2a9211cc25f84a9245e48742aa83412b164664c10923e811f09a4ac140738012483c048808f08e61244aa4922f23ba203413491fe80d700348b18009241e00ec83f9227091a01ac8ff8a9f23ba0104021947f065a44c487a805f015a13a4048886726c621cc21c80c50cfe) (ReplayFast.packedGroup 6 0x131425d873302160444287821f043a448c02a84cd16610036022801b004602a4b5b8023003602a4035800d03a2042c5a98acb050a01c2006c04505ae0414021954300461ccc006806b02160444167821f005a0874037879d283e06745a9838106d201c414282c7223a438a038c04505ae0b544248a8a80df1a6c011936d042e2c6a006c045059e1a8434d801b004601bc3bd865d0fce01c49bd80a90bd660ecab7800c80e3011416786a10d3601bc3bd82d7022201c4b6383ab0fce1fdc32e81052a861e74085821f004600b410e80a70bd2064c006880f0b722bec2db8399062a207430581ff0a1e284c02a912316a613343348b370e2a276a035c10502221ccc02282d7059e1df4350869b00460874023806b00de1dec3ce865d0fee1f9c039937b103a029c2f4800d101e0e6418a800123aa01548e9834b22a101ce10e91ce80e3006c01186790bce178c054406f822201143d4804505ae006c011871b028602a4b5b804280db011416b806c80d70444082821d008e011416b806b00db2bcc41f814316c101ae22b8111020a087402391d1008a1e7403586691632474c2f48b1a80d701143ce821d0222474408581050efa01ac27590f900224362035c045059e1a8434d877b008a2d4cb408b3080d301141678aea809f0f94bc1404bb0020b62022c04f0d361a4c10f802304460874557804b1602057c022871d07ba0c745689081022252b433c40618792264a027c6a10d36008c10e8029009e0b2c168877509ee4ee49df89d50c32197407f822107ba106c03089b90222011c1138ab880c329fc4228a80809f00b4352804f0cb2274c3f396310a9e01840348a6102ad01a640d866f0b1a079458b40618cb219e433b86410b19017626690e68097012c350869b0d261a945c1883b16fd013e350869b0d261a940278b03108e2dfa02ac21f043a47348f08261240d014e06197f52f5101464e184cd0dbd013e42488451611010e021987a8097211441e8b88808b0e4c0af4043909220f4587403baa5e01542c14037a9364aba006c8170f3a20c2005d6612d6620c2004c35b06ae0f12000c009241e002c91a80010916124c913811120fd000600592350002010c91382490016002401b800d008613442659227241e41fc01c8001246a14ac898807f008a018c8f786fd00750116005800d001200dc02184cb09a241fc02291ff241e48d459391990b5600e400092270a5644c404a9271033e06b487a8ab316950116005800d001200dc02184cb241e41fc01c800100d252f4005800900a6483c000953f2469010e01b907f0086487403280010095010e005923508da01ac00684a7245e002c91a80010012483c01b907f0072161492086b100864aa42a8945b006e41fc000800b246a0024907805f2882458cae9920d21ea067c0d981a9009e47fca2a91988087000400592350012483c358934c807701849b685ab233100de0008009241e002c91a803b24760444913878d00ba002c91a86dd0dae00dc8f7403b8d065d148ee8043247e54cc8f7803b001648d436e8009241e0114000800d00a249042c2922f095e02ba028c7990e4e00249078045001648d4364879100020024907800b246a1ac4ac3936b09be43d41518752808700249078001001648d435886d700a21c244b593cf0086489c02ed36b1699010e00684ab00864872028c00b246a1e1c3414001801a002c91a800900a248ec000923f00da41fc02e8787244e1304263406d80da47bc00592351f9a3f3c137826d23fe02448ee405d80a248ec03691ef001a002c91a8009241e01748ee826b23fe131c25784c1243a489c08590f52a3a14944829131279e0aeca648a3f00de466202ec05100b901b6005806d246900060059235000247bc036c26704c241fcba291dc8003002c91a8fcd1f9e0004048953323ba09b483f4051801a0024907800b246a1ac402891ef04ce0984132907f23ba47fc26393b5095e13040829241243a489c898878d09ce2b94292891321ea4d8c14d9419087a0c448b14051801a0024907800b246a1ac4028805323ba09b483f84c72a66042c260923f21ea489c3bf868880a300340008009241e002c91a86b11f9a01b4a1c923f0dae1dfc543805121ea54341df4001801648d48ff80010b5d01b600592350012483c7e68fcf003e005403e8077010a44c483f921d04de47fcac9807105360a4c87a86f700da0efa038d593047208f4183868b0d1a4e1412a827d06890036004920f001648d43588fcd1f9e003483f807304de099c13691ff23de47740298071244e024491d80970e0a25b49b1808e812f3f3c7e6800b246a09bc8ff826723de09b48ee80910f1648ea048c6cd053a5a7411d8017002a0c341838259270a1a5413e834504a501c6005923504da477413391ef00e21e1c3c6923f247650e400a969c80e3024490e800b246a014c004920f00721ac43448a1721ea25b40389363226e48ea048c00b246a09bc8ff805304da477413391ef0012483c3588fcd1f9e0214acd9439054a48fc36090f480e701cc004920f001a41fc01c800b246a25cc436809121ea025c913852b020644c204bc2f501230024907800d20fe00e44b9886d01224874ae99131064e1bf48f7806301250246004920f001a41fc0059903246901ce004920f001648d435894090e16487400592350dba)) (q (ReplayFast.packedGroup 6 0x19e42df8223041a107c21284212cf20aec13d91a107c2049cb2082bd8aba24bc49d829f0b2e07843ec8a3484f727ec4de81e104f50aee111820d03be0aec124822108020e34b2087cf02ca62b215dc41f084a108c0ef891f049224cc3ec855d025e273215ac223041a26f44e6813506be2722158c7cf04910a9631f8b330446146c16b8b5a853f1094211865111e508361068b492c762d8a13dc16b0441092621284210491091e33686412342585c0f2881b09ee13ec2b2420d84460834123865b018a58c450d424783c608341238b01084a108413d8a3d149627ecb0a83e12f4a28c4b2089bf146a172c0b683f9140e4d6c2cc427b84f60a7cbd28b48853f083450a427b87fe078c10682471602109421089e31692285458e816b07c2172c2cc96152c82251455d8ad711c6281a0f1c1e3169d091e0f186510caa28840628a4c841b083411185f9048720ecb27420d8446077c0f18b0104862d9c59189e9048e19441068a4b1b86059431d8220841b19441ff820d2f21090eb18865b0c76077c52281e3084a108c32a88f111360ffc4f19791169d08fe328822083c717940f1423d883e109421186370485078e0f1822384462bd20f1c6570fba195c11f8679143213cc13d867909e6286411e883b03c509ee41d8a28847b195c11e867484b3136402141e383be2c04596851b083e1094211873b07b613bc49089252c5223cc4d38b7103c661ac52b87bd12c62b3a121c73b11e909060ef8a14847f189c33a4221884a10841104229aa8657d454142238452088a11ec63f166508a62fc823e844709044f1883f1602088c114863f0a6659dca558b7d165a090c52b4229847a2c0458a8b4514221964b188228844708f4580865b04b22d145088a5f2c620a7c1118b3884b3196c31f853327f652ac4e785bf04b228a2114c229167109064f186411602090413d9677163a172c5a7429f962a172c59e42418c8208f413d9677053e17bcb2d94fd0482190413d86730c265964580842101b6298cb7087510d2a11a4909429f8c8209ecb3b823d053e0a94120cb3d04822902152c64104f62c0406d89872db2253a14fc21f04f708f42998b3284b3088c5b8424d88d24dfc125c68b002a1142123c2470ba2172c5b3424793d2170c4f542438b96090211ec23d047f211cb2d8b5a847b16fc41f85e504862df411e8a57048208fa11ec243107e08f45148641108e2e2c32d853d0ced08f62f7883f047a090e2fc85ef048616fc12389e28493059caef4247942a088c5a44243826e190432c881b0bca16fc42384df16f25a342fc89ef0482294c9df841328be2404be293b08483194c0c98ecf323508fe2fc89f4847b2dc42df85f9044627d2116c3cd06f65334af542298ba2088e20f84250c6a04bc370984c8443059c49e8598843f196c3208676843b298450a41ff8ca6078421284230b8a2a3c0ff421b884a10843ec859e8433078421284230c0e228c102420d913a217c0c941ff927a064a0facaf514322d3a0f1c65516c5073eb1b891e83271094210816b0b31063632f9654831735a4684873f1b0905ceaf5982b1579059e211842511e1057e38d852d09a1056e8f891f908f247ca02ec0af2ab602e2028c05100b9056632d80850425055e2819246829b0f3c1f8837505625ed209bc64114b904ae13d80b8823f047c0958b99026a2fe2095c12d026631aa08fcc5717b204bc7254119947628b208bc6ed029a5542083c6c90e52010a006c00d144d04060068b2881ff00344f940fb801a1aa2077c00d143903b600688b881c700343f740cd801a1a1a062c00d0fe502be00683b881570034066401d801a007204fc00d10a902660068548812f00344154095801a1fc2048c00d0f89023e00687c0810b00340c5407d801a1efa03bc00d0ed901ce006871e80e30034311406f801a0632036c00d0c3501ae00685bc80d3003427f4045801a2562021c00d09b500c60068030805310442068254804707dc0fc83ab00371824109400d94e2011416a8a95008a0b5c00d800d0f324efc021804505aa1a84349840f0ead00360068071001a008c0738045059e1a8434d801b2a861dec03492368047006c006804505ae087c10e802926aa01b43d3879d277e008a014c00d008a0b5c10e8111020a44ecaa1825d04c2450c8a380238086203433c401b801a01141678023005203fc035912d00e601bc085806b008a087400d879d00d20b1a039c06b001a01c610f91ea80df01ac02282cf004600a407f800d043e47ac006804500da1e74037825f20aa01a4869406f843e0874924913b00d249ea036c21f043a0152035c6930d42011416a875709be1e643d187a514860b3c011802901fe0b5c3be869b043e087489191210a6e2bcc553806d00d22124075936d23d214848f1401b801a006a02ad6cd005b00b494d825f219900b613682612129006e10f821d25250036006801b043e08746af880d14a9006e022965b001a011410f821d005a006c3d38a54805b011416b8043001a087c10e93bf0f3a295200dc04505ae010c006804500461a6c10f802d043a357c52a88030f3a1c6c9cf814326f60674338801b0cd20d4c5ba401b805a008c0ce8045043a087c52a879d059e00a407f91d30d561752006c045043e0874088810b00d6003400d86790e362d4c89180710cd20a14876401b801a) (q (ReplayFast.packedGroup 6 0x15847d5892f0cca23ca068c18d10920504068898901de193c50c8a3881df262432e862d083e10942118a1915f22bb451c8647298a078455888f30fce1ef44978561024e63bc98a40d1828216fc5a28b1116e2191c07093590b9a46840688b2d027203bc1cb96c1006105060a0862916fa17045b8418daf4a2124bc98aec80474dcc0fd96c5004628ba0a9c1fb2d8a008e1d683ab01a60324011414195fe170457c40b38cbe58542a2864503ca050498d93150afe07e43e383ab0766111c2b38213016601ba0a0c65f0a8a05040a9823f2dba01bc0188465031908fe32f85450c8a0794108931d13fa01bc1dd94c28037006c10ec83d041907d61f396508037006c5b181f503ff212410641898a9a062409f911e839f286457a41478ed2050a00dca15043a07fc00d97a526e607ecb6283ad0756034c0648023028e074c3168637167d051e05d81d3083e10942118147167e293c54e81e10ca61d0c479892109e9051e05d84250846193415881e1027b21244798921044103e60bb8181015d008e09e829100fa083a00dc1ff043a073c00d86270bfe180c316932b04f5006e00d8139028a049c20f84250846008c2ae892f126a24e449d892510c6051c05d80d901f2290411f8a2e81f3036406480bb03a60a4403e919f0562088407c8b3e828f051c09c8145024e074c1528a4f15820a7c11187bd15c2070443b931916090a9609c81450842262c0b28223109220f451c862914ad088e14889f68047074c5b48a4b0522550c111401b83a6008c5b48a4b00363c74124c84915f1006e06980c900360ac2011c1d300462cfc527824901a6032407c801b160909260e9841f084a5a7c0fb8ac107ce1ef454e855b27ae59f207cc1d3083e108c05d80d30192036403e8a9d01f21d0c55584f5118a5b3a011c2490c9a109421082b12d3e0ad449e859902ca008c15242b5883e1094498855b0f7a212455842b181a60324152807d28be20f44248b108493107c21284210846468478e86090176034c06480d9003628bc520874309ea248449d98f3107a1f3c7228a56803701f400d41cf843a07fc32981e103a6107c2128423039e4cac0a3969f2f2a189c05d80d311e624841c8822110922a7411f8b3e8443107c2118a8d047e2bb20e7c65303c209ec316824904420f840b882b1039e590455642b187c2582456e427b83a62da40e78ac0843b07fc323979311aa036c995898701c204e410e820d04f60a964248a38843b07f41d58291041e27f40bd821d00f90a4607a8290853f0e6c11e829181e200c213dc64d049307844248af91562073e20f8425084618cc3de81ce848301f4a2f41ff83fe278a11ec0f5052107fe50a820d03fe08f44248af4847b05ac5228165080a467c109860902064d5a111c83d16e107fe10681ff048208f41118a4526320dac10d883d084210943268599127a23445b8862d108a1914b0a822117164684567839d074e0b4c09382fd150a089c5524241841a088c424864d083e108451c862d107a08845888fb11f563ee42508228847f1d0c27a40cd8cc2033211ec223047a2124504423d93f618b411e8a290cc21084212864d0b322514471981b1c8a28143e7824907462af44b18a02847b090411f42238c9a07843168220843b185402e40cd87c2101406641ff841a20f40ff401b880a006c8d0421b92c60a520ffc1ff142a074c211863304362e1452b864d108a21245c58b1107c2258c1698a85159e2a94c72822702661ef47d1846084372914319841f084a1084bc587cf041a211442498f3127a24c42ae813304360b5c57a421b9616258c564420d83a62d520f1c16528bd074e0e98b63044629ec203820d03c6201449341e383c62852106c21d03c7078c0e9821b0ca608f413d829f041a05ac4fa420d8446074c10d823d04f6194c14f817115ce10040b2820d0c6a077c1c59609075a0ac41b1429f841a18d40ef822084f7194c106863503be088c1588a7a847b088c1068b010b86171459689d72d6a279455a98f115a9086e1118b01047a28f4bd3821b0b7e042433c423d841a170c522821b83a62d8c111820d0842370c0b28635083e109453d87cf0b3a24f4498855d025e04d44f196b51575074e111820d083e10940f18651047a077c31a829f125e074c10d85c3047e09242ae855b02ca1f6409381350f6e370c51a83211461086e3288167127a088c1068b01147a370c0b2823f0436171456a964513ad074e0f18651041a08f431a81df02ce226c14f888d04462c041ff979103a6275caaa97b115aa5a1455a41d3847a0ffc0f18651041a18d40ef816711365e4414f892f123a07b413d8223083e109421085c3093a08fc124855d011205940b887cf024e0ad41cb81d2847b285411e88d5044508f615281e30ca2088c1068b01047a2c5450885c30c82031415d8a4103fe277211ec2a503c61944111820d1602107c212823d03c20af44908923127624cc15f8641018a468451e81270b86157215fc223041a2c042128421141a27ec2e18a231b850af613d8223083e108c27784f10e760af211ec2a503c6194413d8223083e108c14f823d124213bc27882bd8e8602ecb0b8a2505a627fa152c633041909ee106863316022c7428b82a529562d8c28b82a504f6078a15dc223041a107c212842123420f840939609057909ee33b865b0c96) (ReplayFast.packedGroup 6 0x3a843a189b689770c5c50c84b1060e20f41688755086e21146f182730e860f6425b8c8307c259047508169048a464cb4891ea896f5ea40619866896b173c54843bb8a320eea259c10f244510062008bcc89630b5c18b4439887216ca256cca12f52309a067c4fd019d008e32180228723051c1c843c387a60f0a195c3e306550566205815882c70ee40b1439b87e20e6a255c4131369080e1b6820289530f2c46644a78c7a240a017c19f005d12961f783f307e232ca24ec3ef07e232c218bc849062d11861f783f31c290c5e230831708cf3aac232c5191d450c5e2308bed062e127438d85e908ca331c33483c108ce1fdc3f38143028e39cc407876708822a4471e44a3825a6462250c2bd1235127ebd48db0893b3aec28e8eaa88c3212423083c088db20f476244618c5a11845f68cc72d8e0fac3fb8e7302d222642e7846782863ad44228ebb028e1d9c1c844658c9e331a231d91f18b91186424831688bf2ef4bd48b9088bb6134784445b86ea5e8218bca5f078106260978e3e80df197c0c4831701a60324148806f0421112e3de837105ba04cc30243178cbe06240a8822300de0a4418b415187ca05440fb44478e76378a222c7631d750c5e98e83b7062e27f2220c7e10f92010a0f8c3db03e1105620a9828887b013422a423189da08c221dc60928a109de13b80b88873096c2da4425884a16da21ac43523a110de4228bb2886b10d484e825f24fd10d6134853e885f5f942178265304d10be8ea825d23d110b68e8842d04d60974947442da56a098493f4425ab6216ca0d8d22123ea09948f2419b8336415c83681b120e9108e34b871c88431eb442640cf8062033c05c441fb05e578ca0e4401a77637c21fcd34731850f0e16e812d31050f0641e8ebc877b126c24790a88777174c44c4391811e0e421dcc849107a211476843b398ca3b0cbcf8bf48753182c30487eb220e203c231846727110e9e3e4871710310e8ea1793c0873b11343678aa28723177c3f3880f0e360e421cdc3f307da33121c8c5df0a8a19743f38afb06d329e499985b286cb16dc2d9818329c10d461a8835386a611e44bd4353a42a124c8384351a402481c243906e869f0db44fc40b78e5a02dc26e434b8d1a20d41a0d741106d0cee305957686631cc4021432b877a23e2190c7970e262c1c963431d87e60ff4c4c43178c1a02e2189c54b0f69037e013854d2c39033e06780de861f091419e430dacc25acc2164309908a33f2183c83d108a307206fc0df006101de3ef807685fb04cc0dc41179026206408b828a85f33b743818d7285eb006c764883b1d950bae221850e85d30f9c89c42d38296109a15ac2b105690b1e149829907890afe09280308327064c229401b907e211c79040138036004a15ec01b10b50aee00d884a856b006c4a842b18036215a152c3751d1d0a7e1f883ef1959014602889c284f718cc3de98c284930fdc0b48247825e646211fd5dd2766521a11bc63b2bd508861bf837b1a59087616e96528433373c6b982271cb9083641e88451e4107fe4248eb683f717e4b3341e3ac22585c32081e51036196427b8a7b2956298427d82472d3218920e9c74300a5073ec0c93ba832700642a7418d872a597a01dc2392bce00ea0b3c6430156112ca9c41418df20632077c2372849038e139887c8037006c10e8b628037083442281ff041a006c326864f01de28e450c8a4c803705040ff80e3039e006c0ef820d0c5e108c212860711462d3caaa8a4481c703bc00d81df041a18bc0b3893d2f161f3c212842101c506369b6847100fe549a0a0c1ff0036083431781df15ae5a34c0d87f70c96059c49e818d16b65a3432586150c261fa4a10941f081a5e043b4876702810636106838f071a274457f8a390b92064a0a0c01b041a18bc1ed8423084a077c479888d03e2267c4ad892f01fe04f43db8827031a0504021418d8e661edc05d801b041a18bc20f84250e2e1b3c40b85130b7e19ac2ad84eb1671050617597e9135d04f64088717143e010a07fc08f10221c5cc54804281fb17cc1ca8a59301a1f2c369881330c601c454987670e9254ba071c1e30b3d0216042820e8037074c00d8b54819b420416a952e816710fc0af401b80362852006c0e3001a29e420886f50ee9008e21f852f2542143200dc01b107a008c05980cd01fa173c2e48b7114322d9a07ec9f513d228642e089ea819b02cc066884913a103362e78248816718b42df88490cca03344e88b110ba617245748aff016603f2066c3e12c82278c2df84250846174c2e480cd027a286452680ff15bd04f6212842314ae2b9c07fc1e10e1e4eea066c0cd165a02cc5be40fd95f605943168af5148a0fc4327821881df104cb638b4e81a3104c07f402381de006c41e80d101fa1edc0a084df0c5a107c21193732f4a5b1405d813d031a269c49284f50e86008a0c6c8492cfa2a3209ec62d084a108c0f0864f027903f606884df0c5a16fc212842302824dccbd281492d8a03f42c180bb10922bfc1108b110c9a171c490884515d223cc585844503c201cc51c414196e218a412440ef803620f42e6884901de06345888b2d325e21145c540ef803620f42a88849028216fc077862d031a2c44bd1839714ae075cba5864f02ca2b9c1fb8218831b18a457a40ef8f6e034426f862d083e1094211812710f6)))) (q (q (ReplayFast.packedGroup 6 0x226c98b88a1117e268442988fb0952625c3b7967d05be127c07580e901821af41588373115a08ba27ed7b106f2533227dc0c321265ea21b6c3ef06da0b742c9849e89d7576c15444dda5aa4bf424890c2896712cc5e644dbb20e1f4c55044c1972e2fbc09a8bd689671d8c60841e5981a13040f28c051076301c4f28be503c62e6c32c89572c622ec45ed8c0306de27e20f2c4c105a21d54607873b10760b2c0f28bc717aa24ac5808b9f17fe585c28d84b283cb13dc32c8a7b03c61d6c26d94d123d60794b4684dd12562e541228b8e89bb2f041228ba883cb255c0f244db880e3efc20e91fb078e0f740f2968d09b624ac1398b93172a21f45c744db977e2f041b78ba883cb2ef45c88bc9119e2eaa0f1ca7b0cb213dc40d81e50c82585c0f187dd295613ec2d144c189822fb2263c5e50cf113064238c0e861f1f9c351418f8992061c2588035031e13f4275830f12ae1302187c18f0436136c519889d11ba05a416e818f0596137418784c689fb00d40c79687030d13764228e1289b7211467144c9806a0b5c0c743178e2e010a0c3c035030e063e4248eaa830f061c4b181870962517c0b284070cc24c7416893bf016a1d6cbc5875d03ce18b440d8035031e0d641e283c730360c5c2e484dd05ae13041b883bb09b512fe1be83ba862f31bc6e38e0f1caa3a2418b8d68830f12c42038035031e12fc264839305ae0b2c1d0981f032e061c27588451c2613f46b644eb908a3a32270c371077513767198c5f07760df469c44c9831e00d425f862d05ae132426dc84518e1132626085c928020eec1be84c7908a35b2260c8451cb10eee1dd95ea897f211416b8efe80d3206c209866100d2517c82795432f8a2cec40f80b5277d061e0b6816b197d0546a2f823d2a86061c0578151052112c601a883d1df112b601a8eaa89434f8c20c4325864a223201ac84900690f261bd83c9082d127e1e583ef082d0a3e02f9732806b211401a828f1d751006446816d064b24ec99a428f851e00d4192821b05ed0c964228401051e00d40c782d11e1e172424f981b12c6517c73084b11d260594192449f8b9219344b184a0851f211401a8401051e3aec4228ceb108a063c1688755093e05acb4381971ba61d0c8c9449f87c2101c6ee82cb0e8659047148d85303e47ac1228e9c851f100401a828f08cb211475d428f88ca063c26d85c90c9a18ac147849f111e257425f866a893f2114256428f89b613044ab828e8743507c48a97eb13010a3e28e816b0b9218ac258849f1ba639841eb88933082230c1d0828e898321144ab85c90c9a1286277862b0cd62574447890d2f523692232c18f09b61724326862b316e255c23284a1111e2574335851d184e32dc27a8cc28943211427544658b9218ac0b584650c9a1474260889b111e127e28e862b096257ac730446591320fdc2634401806a0bda1ddc12d2f110bf61ee964085ef211441e8f16806b0bdc01a981b05ae063cbc587cf277e1d9c3b586610826079c40d862b28be0594be28b3b09ba0eec0349543209e240413e82910c8a207c0908bf1078a0f1c2008465110e38f473982fd1d69119649d97711d6910066ff8db51c8239dc75f83f504e6112a1ddc2f7006a0b5c3b582d51bf631840dd8db0839f127c63041bb87b61d0c13984b68117101c3f49641071a62b201ac2cf031e0bdc28481cf0992198c1b1819705ae145466385c905ae18ac73983f7113211946fd80350f9e613c9db8eb50a82140201ac62b0b920fdc44c84650e362bc4aaa889d10be222c44f88cb113624c445f83bb03c2193404587670ed2146475a8543309e262c54787db09aa13842ad80350f6e1e1201ac1b9037600d4094806509424fba045c71b0a2e20cc3d482d50e665bf46d880291a960f641398377048a12f4b3f82890376469404595c8839f063c17b82d71d6e148416782d70a2a331c2e4864d0c5638f47398401039e12d423287cf1d6a1c6c2f88399102d149616b8cc68a430b5c75b967b0fd2507c3b38769198e05ac3158dfb1c7a0fecbc883bb11363a8c498871b09f23ad428cc08f0a251426167850905ae063c0cb8eb70a2a17248c7864d0c5637ec6308cc708020fec23299190be204bc75a44018cd622644ad83fb262e100228ac16d02d632ea289c5f1101d142617b818f0cc614241b1c2e3081a1fa4a0f833907125e043b3876901fe17f41b145098c560b5c3f497811d6e31846638e3d14da37ea282c16d0fb24cd2281c27305ba0f44113830f31d6236a280c5f12f1913fe139860489fb0ddc4e242f785ae0f02147c0c30e86414c147812d05ee2a5a27cc7bd318d13d60b6832487cf22844d9882c864b0dc4192406987ce036403444f1aaaa369a277c84518f101a6a2f9543167601a40fb430f87ea0c3a213c293084d13ae61395eb196d0c3e1bb830e89cb1724b5144db908a3c3a264c2d71d6d0d8e40b836306c21c44bf44309907a0c2217ec37105f9131e4228e9289871d0c650418f831e5b2426180f790920f02079c0f301ee00c2261c2cb031d12d632784b489834eec74944bf8a3a33aa25ec3f52d4d0c5e0ef80e2831f0c5c50c818e897720f44228e2e831f20f40c78e1e8963147463c418f907a0c5c0c784b114320c264228f04831f20f418b8a19096212ec18484050cbe063c168904f0eaa094c21b88451bc6) (ReplayFast.packedGroup 6 0x3b9c74182730f7a40f443e401180220b446ba802d29ca041408898e30181041e083826b04ba4a6a083d27704ca4922016c01105a2041cb0c802d05ae1d54bed82cb26aa1bc412a97e901150476198811d04ca09bc84a411da536098c86640d981b20474134826b21990476851826d2581041e016801105ae0b44bed8755059635d4c7180d904761a2c346877504ae1fa420f40d9a4a249dc1379088805b004416b82d12fb61d54c71802d2c32475a060ca19008d00b600882d105960b5cc718d7508365f6c3aa802d29ca041408880470fee0c341cb8a19032e33cc02391a704c2471a016cfc1080e206c01680c100aa08ec11c868b0d1a005c3ba827d0692095a060c81b29a20d1412b872f27e100b67e0881b303e00b4b66823b04721a3c34680170032265a008c0110a2900a63be9081209a4e94c6782808023004401482d528320b3c085810f01821e8c3ce871b0e22507c0a181071c8609542348d7506da10d42348dd1085e036408e40c1802200a416a941902165f5a008c02905aa5064167877d0216043c08180c10732507c3ce879904063bd49d295c1085e44b49188011242d10be3a18dd0818300a4087810b05aa0b3ca0c838f01810ef621783bd09b910be2448495092e42b2060c0c101461e74b30820281831e643d196fd02860954060442d820a0444023436da1464adc24092b086634b04851826725050c4e8ac91490352415a157d0c32182120c85a425380ae11420ebd0c7260e099c94a4029805214520a6ce5f06f63ae2071c083032901e634e94890f9900a603c879d05aa58643d380e3059e00a438d8711283e050c721810704aa11a46ba814d020a635c023414d886a4d5408e8dd1050a43f412f9048823b420c240924c80f30b3c16a80790a761e7c088941f0286053203cc2cf05aa094c071802903ae041416a877d0f521da4a998d751cbe01e472183790fee2b0c6db4079885a44fc6e88227008e04743f3807926f612bc40b4281823a47420ebc0e300521ea408982c30625038e07181d70f3a507a0ebc0e303ae1e7ca0f41d7859e0b540eb82538472539410bc017002a5d3a0ebc0e305aa507c3fb81d7020a638c02341d782260b0c10140e3859e0b54014839903ae1e743b4879f01c6029c04d81d126f6085c08340e38226038c11c824b802e5c9a071d6610eb6397c1258dc919c23ac41e78d6b1c223a2c0f080e2849737446ba82270e865b32101ca551ae9075e01482cf05aa050c051853b0f4e04440a6c107029a03041d8823b06a21a2c234414da74a0954129824b06a1041e66c81e103ad028e3d4880910061c4438b883310620ed41db86130c2a1ed4198409d814602740184029829a041c3aa96fd0f320b3c0148203033e507c1cc402980525344419420380a61d543d187a5059e1e64b7e8107071e050c10180a70136072c0e8828103f207dc304940c850311bc612821703ad080e3aa879900a6050c083838f0f460b3cb4780c194aa342c6a88d6b1926347453e8d41018263020ebcdbf1c9e3a0c704836d1d4d041e083814d85aa1452083c7552dfa1e6416787a32d1e041c029941f0286604c12a819719e6468c8d690dd233646a41308d0b1aa2324c68e8d4105020abc0a6411da49e004492641078eaa5a3c3d182cf2dfa041c08e81010be609540eb8165085e35446978c931a3a080c6a0411d820e1d5416787992dfa507c12a84ff075607dc324811c89ff1d5416796fd0f32507c12a8107106e182408ec7552d1e1e8c0fc842f0a89041e3aa87992eca1e8c16796fd103613fc0a483e9020217cc40b88190f5a04742bc808f0ad6041c3958625105e0f1227fd68f2dfa152441984ff0d921ff421044ffa83e20647218255039a13fc84097d51aa1153608997ff21011526b4796fd07d610340148e4309fe2064364842089ff049c2df81cd2102342c6978d6b1a3a35f428e87bd07b218dc27f45459a1634bc6b58c372d3635f22a0d6ab2f86044a29fc1032a8514deaed80508a5b0fdcc2044eba48e13aa092c08103b5025603e860b0c12084c10883b501ea0a4404a81248a0b1944282417d871e05f2295c3b131d1149ea7286d881d303ac07482b4893f23f424f4045acde143c02288348a430ddc742451d9a5e0b746a04185871e061228cc3d72d510ff670d82451ae902162058084874b47643cd91d48447171474240d9844e395a067c0d90522088c0bd80ce868719541fe81710fb220b41a189b1074a590a07cc38f01f2076a0c2c1850bd6076a27ec3cd09f91456bdc8eb88a1317ccb62814901f2075a280c09b006112a6171988888bf029c2fd991287cf2a4c18bc5f3072a029c9914313a10235d209dc13b029600c20f2c3db0f7a5ec44d4986a80a7014c16b81e48563196cb18422f87ce5552072c3ef01c904863de855e80a7079416a805281cb0dcc20b4053981a07940298bed107e2924608405383ca30340298bed107e3042029c53d026e014c52e95432cb618f40788c01277e1d9caa197bf28be5e2c2d684130cb2413c0f3881b13ca01cca0988050ffa1ecc59d92970242113c07283c500a263d41f44053980204dc4f28053177a117c5d08b9117961d0c44680c3262e414caaa87b7179e0c3c2f296c70fce051c3b383b5101e0c4c18b405397da04dc5e1874300a62e72060c1e106da1d0c13983cf07de)) (q (ReplayFast.packedGroup 6 0x413c09d80ef05b1009613e884912ae2fb44ab86610826206c3318a5f00d2061c0128eb700e6190c10193bf2f1662f448040738cc6080cbfd82be804b061c2098661209e517c331807330364efc29a868f0d161a3438b874b130a2cecaa380d10a7e00b4287804501321b4c01285fd248a30b43b98d4c85d35e7c75a42bf8c9a211415f42db864a612a15fce7b0766100476142ad8b823ad2150c4052d590a062e085c71d4909f64248963078105ee4c380d100ae05ec39041f587d2075a067c1f52c360ba409c860d019d05461f3809503ce206c20986612a86517c82780f102ea04ec01880ef277e192434e80b7306501a60a8806884d714bc07a829101560baa077c073072a03ba132c3cb30c90256995969f01a6032404a425d879630fa116d7e3269108261f887708407606c0b141d783ce206c20993bf2f16550c0eb945e82fb18ec116414d80da011207dc53b311903b60ee96cb1031036629d990e80c30b741fa8990809702840e582be8053502c144401180520b5c06c98a50052012c168801111aa0b2c16b80d900c262c43bb84051bbe423c7158d8919020f4413981df10fa3a7c1c69641075a05f41568c1b24a604b4b09916e81b300a402582d705960b44008802d0472550c9df82030586096429580d91cd203ec69740d98022012c11c802905a20b2c16b93bf04b214fcbc5974109b214443138405040610741e3852b2a860b0c073802d11aa03640a680fb01da342a07dc4350f1e4d52076d3bf0eb61cf49aa8c3703be606c10483f51a8103669df875b1bbe38ac6c48c8104e6077c43e981b1d3d012e01482d70596004446a82d10096039c06c98a5316230947898e2d19f631dc6f0863b0411036672f804b0206042407380110052235461282d705960b4406c814d18ee37441e9863b1aea09cc11380ed0f12082443e83fb1982507cb4682592cdd03b68e8968f13b1036620380e7184a377c8478cf91c56362464083d104e618ec1fd80d90e6659bc9dc88350eb621f43f48e9e809700a416b804b1e26018641d8f148097397c008802911aa309416b82cb05a2018428b852f1e26386c63b83d31aea37446748edf04e6089c31d873d07f61c0c45e804b05ba260c748980b0f25018601482d10022235407d814d18ee0f4c612863b1aea3744674873d04e6089c1fd8a19117a3c3403082dd14da3a4460680ed01150966a39868b2691082639e8273280e012c464414d80520b2c70d4107873e38da07dc02905ae3c4a06cc27307a2012c45e88c905ba501cc058e9e818305c4b31820881470b74122955502e2598a014c0291d710186293811280970f544d082f2804717c421f93bd09b2143cc3e802280535ee475c97fd0052397a022c50f273a112412c40299aea634c008853505aa012c399852b005236dc11388210146104ca2f853f005a5e2cc5093bf06ba1bcc3b3804500c253a2051c2cf1c020b546db827307a2089c0088ccd03c20fec47782dd014639e2014c0110a6a0b5402587330a562084014841328be14fc016978b31424efc1ae86f30ece0114058c0c12116018693c8267249500a6025882110460b540088733059e00a403087330a6a365c657822707e20bfc1168df5189e5a3406d966e8053012c410873305aa00a4030cdd107de0b541e78011059e089c13980610147103440d8535283e5a3430c966f01b602c41f48c25078a0b6c477406184e6089c1f782d5079e004429a852b059e0184660824505ba23bc7e98fd12cc2028a030c27307de0f3c0f088ef05ba3a42014c2d5002214d4399852b059e365c5e8822705fe37d43fb941f2d1a0e3c293879d2cde040c014404b859e004429a82d500c20dac721814d06f2507c5f98db70f3a1e64113852b0095018675c80fb0022041c167806101b232ba083c2cf0a6a0b54a2f802d2f1605ecc50825d29a214ac02a40fb81f60b546e840fb844e004429a82d5020d018616a80110f321d2c3a380fb04ca327c6d5814300c2376a132c3d5044e09cc14488bf093d041e29591d681b30b3c3cc941f1bea0b3c3cc814300c2389a008c0111ae9012e08380d9082a10b2008c04b0022058c16882cb0eaa5f6c3bb98b104ca49ec8478e6b044e3782132d61929ca583c98890d304ce4a7a12bd0bd219e11e4858404b85ae0044c3f4017803200540ce401180960044016801728be095c16898010eaa5f6caa18d7504ba5864a3f935484bb047406c97e90d1608ea12bc011005a005c28a404b802200b400b804b05a21452025c0110406012a11cc1092a85080ea2f841303ce206c20d95432f164efc0ebc0b531b5012e008802d002e012a016c1052a85005e00898a102f65e2c4b282cf05ae0b5429f945f005a0d7412b820306b20d74330841303ce206c0669081047608e4b09868d002e09f41e283e9291611c426581d70dfe25fc2d68e43264217f212bc11d1a16354468e83d904e60fbc52f981b1c8614740a08ff3220a4adc95892c1214622f401e86db054105ee3cc93be805b0044a2f978b06b20d744b282cf05ae0b5429f841303ce206c1aa88050732297c9df88030fca1ffc0bd936d0eb61d9c3cc9543099e5efc1e283c707d25b1401681d70dfe0ec452a82039a161d0c6b541d79b7e1d0c76b40c181820984136909681834a7412f90d0805b35d402a81d707620ef46df8e091c9e) (q (ReplayFast.packedGroup 6 0x1c6c05385fb015613444d693692bb605341ca83a7014a11520a6c58902a249142e0835918c6053471f4151985a348c6a4814d8b120bbc0f7888d262e55541b1969b1ce90306140862d0c9a119c1f4866a812b02543b5817e811f023c663409580c205fc047c02505aa0bbc0fa4061811e018446a80d080c30254047806103d20c1a030c08f012a08341f0844900e6101c14a82d1083a0dac422814d02a2030432283d503c24684093818f178a2f4c5dc964104e6089c0308bea829b18b4039884502a205340c78c04829b0f5401a8bc517a62ee41b08c1481832e9c01a8ce2812b023c04a83b911aa0f84b5797a52c120b441cb8309076a18b417584373112211441e8e931cda378c16e836f07a20fe204ac62910921194047c2d701ee212404a853501b6023ca0f968d0f3259ba047c0950a6a036c0609783075a0eac1d7836d301e023c9d7814c818311240608073012a05ec16b8bed1ce638f475a84b5198d030604a817b0a6a036c16b844901c25314bc18987075a0eac1d78139083e039c07d884901810db63f298548183331c6fd8e731c7a03046a540fb871e507c3f49810819f34d41138e30812b025416b8849095a2fb204ac84905ae112431680fb004a054c067809503ae0f1c6fd8eab1d6a36c46a583618f7a09cc3a1836081f7149416b84490b120db4053839f01561c6c07d8577267210be52a8d4a86db0b5c316864d0b12119c6fd8eab088e3a8c1fd866b113225740b889311ce610bc1b68eb51c7a150c3de98c888bf3b3c4c5444990921122225c1771295112616582cf08c9108e0618c7a8843108421187cc888b111475e42ad855a3ada0c6d863014e03ec43d818c863b0c7470183f51cf9111e75185c71d6d110e2228dfa86cb1f9c2f583650285030612282dd06de030213ec71704f903061fb80c081df052c0774441abba13aa21fc3f1082d01761eb84fa804f005402e401f803e009a0c9c3f5032510e631a9846858f001416344358c6613e2206c3f108190db6bca836c831f067c0c7407385de01ca04bc2ef012d07a60cf84b0806b137c01a4187833e061a0b3c3d50895037e0f480de80bb00640b34027804e01721fcc7bd0e86089c1fc4361844e00a2045c7e9283e022c1b0818128710f0605380fb8e3603ea06cc0a70e3603642fd83c0885f0e3c28443c18782491220fd5210a02044a20ac2031951073e0e7889a881b0ffc1fd8e028803016cbd88dfc87d325740e7c88f039d0f16b1a97f30a310f0616793a483df07bc6d997b11b3907bebd481ef1d5a04d471d43bd98425ec466443b388c639c20e7c1cf1d5502ce2f980a7016502960a580a503b90e7e1ca845e87030ed4c8a98932ad50de62238dca86db0e1c254436389e236d20c6c53b03190d6675785c11d590d26a4d835928d10c662b88348838f071ca2f430b86320c2a192c32505de01cc16580d086b31bec2dc40b5816a1fd2106c18f04190d26a97857306450cc6c8384db0fa61ee43d0432585de0b3c039430d89024bba17fd8ff170107be1eb862f03dd01a6041806885e71a3c34587f885d30f5c25b407380e60b5c4ab82f680e721245f680d1012e016c0128849198e0ba416a85c907f605ac264862d1132145cbc8889b111e19342c4883d0f960bccc8c9787024e02ec7768ebd08921f2c3318073032e0e048cb85631042464c3a380712fc201b43b48833076a0eaca978a9885e7585463042e9998e0bcc1fd97911136223c17f82e918c50bfebc8889b111e5e7c63042f3998e0fecbc8889d1116198c26494bf024e1394179846d00e639d41bb8d4c85e718b4bc8889d1116226c4988a5b0f9e162433184e52daa0dac3db881110261c6c2fe420d909221145fa4097812e0b5c10642bf908a3062106c097057e0bccb56840704190bce012805b012e0afc4228ce7183220f47908393080e36141d0981f032e271c74e42bf812e0b5c15f42eb908a445215fca1905ed09f6388879d0f46569c021426b81421402101c20319d9086e388806c84071d8c67541d9a6d210e204bc09703fd063638d85fb014e643c40b847103b1025e0c680d100b621241e082d5012d064e1399688812f1fdc04b81430eb636c45f68d4b1ce628ccb4584bc831b00940bfc849198d048e3f087e7028e050c3b3844100861c5c40740d1908a212475d40b799d6147c66940ab8e36036204bc395028e025c0a180998ece110204bc5eb2f09016e6f2805b05ae255c25d40738fee0d8a02dc8491bf500964248663004a016c06889892a86517c078807d014201cc71e945f02ea1984209904f2a86206c0f3821b0c020e5c9dc8097016e1924c19407380b6198420980d1209e517c0ba80ab0132550c078807d0142009403983971c8a4ee41688259047209ac295828b0a9a34a2068c05b004a01cc09180d082a32f8401a8e5881a3086c068412380b601cc33088d50132517c0b28413209e00940f3968d14321ecc9dc97bd05a2075c09183c72dbe190c62c884517c238e47338d311cca172429040d1830e2f7202dc02500b6026616b8073804a01ae4248e3c80b739844208e62804b09f40128e5100b501a60a095472f75016e331806928be550c078807d014208cc0ba84130cc2413c035805b027605fc40d81e7072a0544c06818d2ff25eac22187c30326141a034d45f2a8603c403e84130cc2) (ReplayFast.packedGroup 6 0x63e0098c92831b004c6a0418b802635420c4c0131af9061e0098c3682ff004c6b5417b802638420bcc0131c0105ce0098c0c82cf004c777415fa2ea45f423c917882a308d4754414d890a42ba0a0c83b199d04f63ec8377235d04d61e694cd309904864f28e9280ef01dc080c4112bed01de03b96be81ff1904bcc40fd81ee016a07dc0131e250046009801081ef004c070801081d7004c6ba40e1908e038406c81fb0c7a2794b5b8e931e120d3c73040e1ad6e211c63c40df9c1658cc66f40d9908e5adc27140bf8f7a02fa068c63f0bd9033e00997fc8183004c76f40b78162208402a40af866242046a340a39bae1cf439d8dc4812f004c6e8408f80263a42045c01319d101ce423883f19f901ae39e873b1b5d01860098e1a80bb004c78a405b80263ae2011c52f004500d61b7821c804b5064b0981f88027023c17b808f0116009450c8013064a025c02d8073006a0b2c030405b85a2009201ac013004a2864047805d0026009450c808f006a235402d808b057e557c44688c70c5a101c1be8a6b044e01ac71b838d283e1fa43ad8abe811700942038a1900260b5c1cb96ad0596107403083ad0116607c02e806b2fee025e4228e6680d7211474e405d908a361201ac0251432004c02e808f00d600d415f408f85ae009202ec025080e286400982d70c525ab416882cb00b60184035807304e60ba402e86a680e721146ee405d84e60172035c8451dfd0176174805d044e062a030c8451c51016e4228c7e804b212423280f7004a5b2402d40258026025c035802500b6297c3fb81432d8e0b543b383eb072221240308bed1ce612d475a40618c5a2e8c6538c99199232ec13985cf02cd016e00981fe804b004c04b806b1092016c1ea802500263adc3fb81432d8e1d9c1f5839105aa01840f08073188a37b46fe84011b1e0b7409a87bd111a224444b88ed11a626ac181828304f501ce0f08c611ce636c475a82dd04e62254bd8406187aa329c64c8cbb1842277c1de405b90920094009806101b614d416a898701c25e0c09c83ad07560ebcb63841f00b603ec73b40618026025c40d80730bd619743f3814702865b1c030833b0ece0eacc1d85b72c36037c0fe93a50a966394057804301361c5c217407380263ada030d6c7075619740bc8183015e07f40fb860b038206341b2405b999637fc6da8d4f03c20f5406840258026297c0ff401380260b2c0604013811e0bdc01280c10026023c030981b316e0e34a0f968d0fd2182430a80a300b601cc32680cf01b203ac116862f0b92061c0b583fb040a226444d85171b42223c532851081472114030808f0182004c01284ef0c5e606cc5b87e9283e0e34116968d0c2a303c0c380a314da3872051d55f112224cc32685c9121a145c05b84352f8233c2012c01300e6028c71a80a30b12004c012819700e6030404780d902da016c203981f13e2211469840eb908a32da06cc84517c1033e4228c5a8147004c0478061019e028c06c8bcb194a310c2e4816b0c5e12fc68940d9908a0362051c0cf0182101c009808f00c2607c051884500e6193466180ff17d60fec0b584a2814721142c4819700e603fc31780eb048a028c8c3816d174d03ae5dc8a6d1929033e06084071036004c039808f00c2162416886612f164efc4c281d728be5ef43e783c702ca1cb448080cf108a37dc06ccbd318a2172427a40cf8c4e211474983f501b2077c0b980ce81b330e462082451f4a0342067cbc501a22ee2045c38b080e022a009c845011e0bdc0608407072e10741d6808b01820b441cb808f01fa101cb568061303e03fc0098df700b6033c6cc8d1f06de17cc01d93448027077c2038397083a0f1c16896ad033e023c06c83fb020238e45628da51a6205c4aaa824504e6226c44e91df111e214c42f82a705be0cbcbb880eb002504060808dad01463432080c1df1d260fec16e9555318a226a07fcc5118b630e474980a3184d03f620396ad2fe20b444c295432f7a0e5c082868d0476357c6bb40d9880e5ab465b8c95072e0b4420e8ca1075a03440458cc281a3089c13983f505ba0dbc45e882111dd02de5d380b71219033e6588df700b663c471140a386de028a060c08f01a102fe2df89ba81470fec051408f85ae023a05ec4c1012a062203fd37f2c1601fc107408f811e03da04ac12d0266318a047c08f00c2025442483250c5a0b3c6308bed0b9202fc71e816b308202f453683bb07d637b41b5836d283e1fa43b380fe817f05ac32680bf00b638fc1fd8246817f57ac53688911bfa24cc21a40bd82da1382059c543024102960a0978a811f212405282d500c2162404780bd0e36029c2fd80b30156057c4d684572a5e02fc15680d8817f34d46a6817108be555205ec2cf017a0e3c080941f2d1a1fa459582810ece184c09e87b718c23ad42a1855f074238f205ec1e10c5a0b5416784df0c9a31846fd8af11b623a8c73983db07f609cc0b895551136227c44e888f10a6232c42f81f105ba0b7c05f80bd1c7a03f475a854313162a3c22c82bd09ae1c9425e8d4a811f0184167808e814b0b3c16a884900c202540528101018203f42f9814d0a761c6c05384d10762054433491d1039e1624aaa80cf06c5054606c8d4a829b18b4326858908ce111c33540c192b6257498b888f2aaa0eca052c2d51092025403080c10a76))))) (q (q (q (ReplayFast.packedGroup 6 0x211c6c24317986a0c5c60f434b85360a7429b432f86fe0ddc65d8c5d1bda39d42f283fb048e39da18dd1892c7260ba18bc3cf04110c4e1f88c84834b204c145881881fb0c4c07e81a1035e463a07ed075034a418a013c32f04621b9c07e82d505a2009c75d4275a10235da013c0fd0696596401380f6829f295408c4027859209d401380fd0696083c19786792cb20b54168839503ba045c18d83171ac2053c08c4317872a0e741b28151062e05843b243658cb227940058d5e86970b5407d40fd908e03f4168805a8467195c0fdc5b30c1658aa0b0d3892b62008400a81db03aa0e540b0414f8cb20d2c0fd94890cf208cc0a7860b0f360cc41b281c687175224af2434b8cb21a8c1878233051658fc0a7833084f33be43b18e0a81fb211c07e41e5891e124486740fd85a2352c1648275004e0cbc07e827906960b443818eab059209d4013832f01fa09e41a5965905a23ad463084310e76079471e839d0eca481cad2920886970b4418042798a66037453182790226092cb35432f8bf208c218bd82f283a4e94ae58350841f14cc06e840f0226092c1544179864205e42468475217105e685684812595053e220844d07560d2a070c32f02f20fec10740278be6009a06cc443088a380a013c027029e004431e82d505a207ec0708825004e053c008863d03f60362070c63d03f6036475d4027804e0c5c087867901c10c5e013827505920c5c1c5853903ba0754a138113071e52ba18bc02701c30c5c008402787660e441d880e10a66009a070c2d505a20ecc1c88019002a0ec413a81dd03aa03841c796290339038607e80e11d750ece31e83b087230e441d8c01104ea63ea1c8c6750c2616042bf86cf2d4a11421a0cd550fb234d2196c60d24c90aa631f894f2cde1854b3642a18c1a54d213cc63f31364972004c0092d2109d6563823185aa0b4411880fa84af1f2c25342338cb20edc13a8279068257da0e3c4692c7e1bd435141c3ad76013c02941639cc204cc63e405d908e016c196883b00b903f60e182a101fa058a0e1c391002105d612b8175090e11ec9714175a5ee124c96740fd8722004407e945f038619842099805038e60043be89570be64efc34e85a52a8603c412098010cc2206c0f3853f05b264941f18233084e0aa4283990081fb0e441d980fd08260ec207ed45f02ea550c078826b01fa07741dcc395002103f6aa180f10482052c0a280fc87670e440b1840507635ab400841638efa058c1c8c8470721054e3b18e9481c3054c54980e087230e441ccc5f9047219e21c8c02f104909661bc805283af196c084821080d30304180802f805e5e9c08484c6805f5e9c07a8dc32c66196c3be839109ee29ec16897bd081e0964379825b0d1a2c044b1963100f208ec38e844d005e17e41cb8818805f258c0eb981b00d2004c3be805302ba2cec05480130472106c840807d005e1a9c5898d5b1a0630bcb4d8d568723004c06f89630562103c168883b1e1631ec77c8dd5078a398a06fc2b12c66385c41d814d05a2103c009963301be258c1c8839914be31346ca969b1bd10e666298d9b2d3637aa1c8ce1514be383a06fd633081e053416881f701be014cb6b8e1f12ae37921c5c65b13950de62999464829b211cb198dfa81bf037cb19883b1c3d037e06f96331602381206fc14d0402103c06f414d829a58cc32d96311c2d053626f84730efa517c0ba954301e209ac4c480692c661544218873b0bf24efcbde868d0e4e1134966814d25b50d8e4218dd286b3593c6dc4125b03a0494a34428d87ae2184146411dac1e5a3cb0c94e502390cb64ab8010850f1a2cb9e41fd83ee36643a18e1283ef1cf439d8d90835b0de439e87431e09066639e8c3c81a71cec39e8c9a818b130c671409198821d0c638408587a209cc11388c1050d004e00980c500de004203ed1fb20f200760d6915c802702140098091233d004e00e80c901a60b4446a80c500fa0244c2f95430c12468408d819901020b2c16b877700260d643aa929f0716023a048c103003b10141f081f703fa1824c2f821301e200740a28b3a810b03141f0823d010a07dc0fe860930be03c40488010810b034c064810301090bee16e812d31690b9e8f6826720f509860cb8361232209848c34231908e016a0e2c0f70731012e0e2804a808b1f7c3e197d905ce20441d582fe8067097c8f68391245a00cc1d884b9246e482c3c7836280673f141d88807246e48f4019907b15c62bf44cc810b23b2457c90590f30ab20bec142823080670ec491b86f1101a47f413491d9065a4eacaa4880121e61df4912803306c6482c9c795cb2672151c0224363891a0d8a1d8d749098a41ec25c920b08e62034403880123fa48f400082690f56476442c975922bd0e460d981a923fa51ac8ca42478ca605ac1234013802662c21c5c01307f9014e009805286c7004c2944361802633ca1acc0132fb50d3e0099812865f004cbea43258026148a184c0131d350c1e0098d968607004c2ec42f780263c62175c0131d150afe0098cee857b004c60942ad80263a5a153c0131d810a560098e208507004c6ed428180263c3211ac0131df908b60098ce0843b004c660420f80263332106c0131d6108160098be883ff004c6d541f98026327a0fac0131b6d07c60098bb683df004c6c141e9802634720efc0131a15) (ReplayFast.packedGroup 6 0xfc6a388471ac1016616482d52912145c0859533013a478476995732e3e0c94900400d893211fc83794e32401001e00486591036001416a82c9000e3eb490592032912044429c879b20de481c01f8d5909360d4490294ff0b4219bcb6f800c807f3eb4136826f04ce47348f880d123c1001e002805900be504416482d52912001caf29220800f001c249847920e6538c908400785920b54a44827f00ca43ac161803f23ca0274bb18909121e21d443780c7000e02b4893810520e6099c049409d89be5374028406584fe042c14d810320e64744893826d051d017e02c85330a72002440d82c905aa522434e81110f36009cb2c80dd021e042402f806505a20272068c29305320d14b30409d8a720c04770406589260d4c2478f2d29fe1bd483a90670e5a010a02fc79b20ee43bc895805f09220d4c032922880bf1e6c83b805f04fe3b4c2769231053a5d341d28a552e650196a7f94e1222e177419981a080b3002432c82d5244a044408781090a6614e483d90f3225e01642499233051620c202cc05f04fe3b4c2769237053a4764b99825f04da47b4ba492328013001406e82d505920b443bb80090c2a019404e80d1022a3bdc0a892250a7219b40a780d500b23a8c4218eda82a30014004861501a20b5408a8ef700ca0274164877701ba41ec13f815123b20a743c7923682a3123401c9767006700cc1369232822b019416482d50eee045491284e709d248dc15190f2822b037400486570cb6027403286190c2e0b2416a8777004e043c33690f3029e03542768197068e48dc1a6829681a314cc068409d80ca002430a82c905aa1ddc13f810b020a09dc0ab8473013a0454033c1050216044491290f3225e054401f84e9015a4654063806710e221d40f582ba82af001400486150222034408580650cae0b2416a87772a564894879921909d211d4769406585920b543bb80052415016602c880d2b62046404690c908ee42f202cc1e502ea11ac86484932611002616482d50eee001406e827f24163f1402c800923fa01949128111021214e406a907b225e445c02f921908f6055c8f6969101020d5c1ad9383058e50740ac4065a3fa3f14164827f02a241ec246815723da4e94b48808106ae0d6c9c19219058e50740328159ae6647620abc03904fe018c13180932e66219c8ec936305360a7487983bf246d0546085810500ea43cc897803f09d202b4063887110ea4f3c484816f246652749c181a88013016400282c905aa1ddc90580dd2cb2009c168827f001248940a8810b020a28fc879912f23da00fc27480ad018e21c443a93cf121205bc919949d02b1054616482d50eee0b44013965901ba001402c80092416489483d848d139e055c33c85f502a1055e0ab915f035e48b42fa85e5035500261b5877724160444084853920f600240d3846b06ca055c2f785e522be06aebad811e834f48b40d7915f02af055cb18815c82af5d6c1c483150a160e8a004d07b0a723f1c7e294b3042a0edc0048157245a12440a8c06902a1055e406923305ce046202cc00505920b543bb920b01ba09fc8ca81a723fa01640eb8156834f06ac0d181a7245a457c83d81110216041491290f3225e00fc27480ad018e21c443a93cf121205bc9198afd293a06a68f68159ab0a48620abc2c905aa1ddc8ca800524160374b2c802700b2044429c814f20f619bc40683b12466124cb18962b02ba0e24a83405985920b543bb800524160b449128679101a17d4919848b0f220542002c059000a19e20a7d22d20f606a48ca40d5a45a47f40d9907a8197182cab240058bea17bc002404d83620c6c8fc91f308fe541a002c059000a042c02682a9089d001602c8005059217bc107844f2bba085a02cc0590cda14e4299938f021e044416a82c905a217bc0ab844d089e4eb41d9868b2912005441b80d480b314cc29c938f0222037416a82c905a2016407e887b00ae4ecc22886c50c7a19d432c8819101e53440a740598a6614e49c7810f0222001406e9659004e0164a85844f08a218f436786752c52184c0cb85810afa0cac1f1831e80b3015c015942f03360d54b14844d275a5b0a002c0270cb6001408781090a6614e4a598211042a4e3c1db83b308161104a8596291675001602c80cb0cb6273c207800505aa0b24168867928220f1c406844d089e1a2c00a80d5a74e053a065c9e70cf1016620780050cb603744e780d50d96016406580f1076652ca06ac43d08aa113402b85f50335016600282d505920b4434586c500b208f40ac89e5274e0134840811880b31b2c002865b01ba009c02c80d500ae01341d9819b0426179459d40598cb6273c2079411089d001632d81e7000a0a6c14982990da6016499c867b27f60f1c08980f101ea0a443fa820b05ca2b4a06ec02700a614cc31f80dd07760cb428643bb804e0f141dd43c7820a535c10843c5881e014a1ddc02700a60b241dd853301ba0ef433c42c3858654cc08943bd8bde17d49ea821708a50eee01380530a6618fc06e874d24e90ece1d59806864300aca1a417982f20c843898428834346440d0915a876346540d0915e873b46fc8de8475236d0e4682c905d0916417a1b2c351101a25d218bc391062e30b46458d4d06ca353a18bc375062d0e466158d3d1a7e32241b2c9e1048d0c5e18b83cd06ca211c64a43658412)) (q (ReplayFast.packedGroup 6 0x302034c01d0182010408f8c69174a08dc996979f196a049c12b8cd4803b05440608069112224cc44693170082047c63480ed017e04b465a83db080a370c1588165022a057472580f1044610e41b58821083a00741ef8d252d1e09a48a8412d8182223498b80ed017e0e4c4b185890082323417e8cbd01dd03b603480ed1c9a258c09640ed818217940a783dd072603b473f87ed05c6205c1c2835f31fe1bc40c8814d2705053e50c80c10bca01a41218e5281db28644b180ed11190536166871c825b010472683dd072659046ae950701dd01a64469317018204b403481511dba02feaaa82ed02b101a6060812d0082047c634806900a62fec5d2863f0cb60ac433a80bf17f101a6060812d05ae2244499814f0562053403484351dd1053e16b8cdb029e03044488933025a335c21a963b19a9056673f89e51dc504b60ac8e7f0182195c16b811f18d20f4c177889111a6222c02085e51432056c029812d06e20bec1e182250f6e057c0b184051b865e9c158962b02ca05741d481b522a60c9c04497d103f6072419f8a5482c7336c41d8cdc82bf2244469811f18d20f4c17d8371025a0b74445888d11b24c5c0b483f7302e0cf40da825f1ac503b698b80ec82b70b04060415981820b5c17785e5071a1fb440b88130d8658a42104157884a205a0a8c04117ed03b666998171dc501060a885f92cf20e5c020881310321e9c19f4041800603b40ab8151008259e41cb95e70d861c7437881111abe3562076c2cb072e05442fc88172cf2044400181db01da356412d8a5482af5adc0a8404182a217e4b3c83972d5a0bf420180410f4e356440b96b302ad01060a885f92cf20e5c08b82fd1cfe5ab420196b512c6010477181550a6208bc41d8cda82ab20ec775404187ba5ab41da8a5105fa39fc20181510bf259e41cb85890cae58ac305863f03b2640402081fb0b6e205c0c1938a80830bbc0cf87fb02ae01048fb91f923e2477c18186b1129a57ca020c0b502aa0e0c47588e9129a25c418191e7008248120abc111305d055691491e906060cd44a39191279e16c40aa921482a30b5c00880fb1076255c0b3414d80d23baa08fc151023e030416b84f32cf22ff400981e30c8258ac0a6411f823e03020a8c0b51d45047e08f814f90763b8a0a6c2cb2d0e1ddc29881972a0e465208fc0b503c63a8a05ac83f1dc60304b1d811f016a053406089e51bde39fc29e96b7026e31a41e7814f17ee05341ba8135082e381c77288fb0412231c46c84ab19a9053e32c85e501961f9c1b485b6829b030408f8a490169047e41f8ee2822b049cb08811e81e31714097985b309503be17e8e7f032e621a06ec16d06ea088a033c39100ce45d424c917680cf124c246917c80cb05740cb836700ce0192063c7952299019e03380c70346056a063c0c702bd0366699837b1aa9034630a8674818f031c8bd847522ed031e23f80c680cf019c8df91b308f246ea063c48b22e502f6b1594fe816b211c77040ad83da047c996409584561eec3a0802880df0f9416a806f03ce025440d945f2a86104c03d93bf16765f1405a409d879e0f640fa4095819e016a03dd45f00f6550a025d54301e203bc120400f934222fc1ec882730120a22005c3d904561d0414440098136012a002c0050016002400790b68127114422786cf094d019e1ce848b08fe46c2032c197023e541c8a440639cc232541138ca080bf017c39e873b1a09017e77b87431a19016605e809518a90136730812d02c500fe00182d880730fbc18940278966303a007c00b08fe4312005c0050012125423e90b88013126424b830c800f1f2c2894005855e430424d848525d5000e11880030eb600149df80050cb6003c00180dd2cb20b5416482d101b20dfc00396310016002463c400b81be1d8c785813518f5001e1f783f3029a38ba002c2c905aa0374001800f0016105416880d9094a0dfc01380050cf214cc00340278b7e17d42f285310ade02340b598352f21001e00386790222043c29c8531011a411c837907509da123c83c954d20ed002e00780030eb60374b2c802705aa0b2416886590c1e0c3cb1886a31602002c0cb81c7007200fc33c8111051603f4c1794c714a900fe337832f100220140264039a956599c0888801100a60ba007c00305aa003c3ad93bf1aee037c3b18d78801f0b54168800f0c7a17bcb338118801f0b4416a811900061d6c06e965905aa0b2416886590c1e0c3c18b400d893a00261e6841711fa223c22e400784f23bda001c009000a0b5416480070a2e000c0068039001e48cca08833f0d45003e28b82d505925224007946529ba48c4273878f1ded00e6905920700675224007cb012bc90036239800d24160e2c903400d88e6123423a800d2912003caf29076801f259ca719214801b48cc83d949d2431000e00480070a2e196440d800501ba0b2413f8701001a122c358803f000641ec0198d591396132c9d291ed00c6283cb9984df06964762001c48b0216019c8798003001e4d9a019cfc50a2e0b2483d82e7007200cc13791d923fa0a6c1498299068a150201fc48b007e356428b848b007e016416482d529125194a6e8ed3099a139c14d907904da475a02cc2c905aa5224002810b013a5194769403f8a2e5042006c009000e145c002920b2822206c00282d505920b44006805920de) (q (ReplayFast.packedGroup 6 0x18cc1ee8393083a0ed4580815d0596000c41389a5126610e4b6a855b024e010407f8a9900b6311a052c00705ae0b2c00184f31a3e3664b2784c72cf217bc7148bd31c46029c73089570149029e1ec822706fa04cc3de8305086902967178bd31c52347c1ee82fd0726258c0cb8df7083a037c1da87fd013b0bcc5c0408f85960b5c00383dd00062c041c9841d2e7e0ed417f80c10f6e201c33c8433021e0444010961700e3049c7058d9308563122013c007000601c43b1802707ba0e4cb27841d100e0e02045c3932c9e201c5da402780060b5c03887631ba635dc00382cb00665864730822709e613dcb279679101a2004013837d24ad01c600382cb006613dc16b80031af23c5c6ea802f00e209cc20a96191cc607841fd83d1044e022c0a98b012d0e0e34b9f8c7b00de494431d88bd05e200a2045c329048a58948e44071800e0b2c01984f70ec635e417e8e952c4a09140018dd5000e0b2c3be8b0107265cfc03792830f120ddc94881c3021e14cc63d9103018609e2037c73d1ba901b62f785f52cd5016ea97953d2e8e2522025c0ab011a2222022c19305be0b840744043a74a5894be180ac80230f6c1ec8c3e800f004400180c505ae0b3c04e818b019e018400389ed0096038402182a7057e0a54156818900de0bda021c0c503160b5c02180eb00b60dcc04740438006004400389ed072a022c02180a73201010e06280032a5e00440678007072a01144f6818b059e14d4052806d301e010c34587c9074e095419181cd019a03aa021c395008a010c038836d102e0ed41d585fb018101b61db97e706da1f2403680430ece1ea2052c3950e361c5c13e82d308a5022e00180cf018a00440038395008a029429a808b0f3a086c13e843b01d9022e06780c50a6a001c1e0806101161ea428794ff021602b2045c0c50a6a000c00882d7059e02740c580cf00c2001c025808b0c660e5402287330f3201b43f288311022182430a87b70a1a02ec085974730da047c840827303d1029600380c50782000c00882d7059e02740c580cf00c2012c1ca80a5008247c2052c0e102fe0834175817b045a01bc11a408b81c2077c0fa830703fe0a0c0fc806f8ca60392003c06f019e01840c580c50022000c003802d04726284bc580a5032a00140568189100a0c62003c18b018a0b5c1a780cf00c2000c04e80fd000e022c15e40078316033c030819706c2031416782d70022000cb0a87cb232e463441091930f46464406a87470e9601c400380fb029a418ca95918a81ab065c1b09191069e5bf40b7825501aa461cba2826720c503f60c580cf00c2065c1b080c505ae0d3c001809d002214d43d2805301161f2c8a0919681170a9c15f820905ed01be0678061031603142a8806f0a76259408885350f4e17f41b0819700a603f405593b3238246d40b2906480df031416b8003013a062c067834f00c205d4037818d040a0c240ca8209043901be0ba818b018a0b5c1a780cf00c2000c04e8011011607bc0f880dd031e01bc0c3408b82ea031416b8003013a062c0678061032a0d3c0b982810412022a0cac061059e00b4c50978b130a029400280ad100a03320c7c1ef0412063a067c0cf02e903960b885e101c90646097828c8317031416b805b018a004416783a1019d05e61bf813482eb031416b805a82df077c0c3818b02fe28040f4416d83a20ee408886788287050c90a9229027a481a0a1c14302a2058c9004143a426050c90240d18c1a0342086c0f3025500260e58641262a0eb4a4381d1021a03240658008803b124400e41678e0600720b2c4930039058e247801c82bf123400e415d8b9600720adc5c300390566243801c82ab121400e4151890600720a7c4810039053623f801c828f11ec00e414388f2007209ec477003904b622c801c8247126c00e40fb8932007206fc16d027900ce3ce803280bb64b418e402f805e0172069c0df00b900a61ec802880931904a438049133902663628252812f396c1248e34801b33d40308c7f1d3a0034764406181a6004432e8a1901a602641b5838901f65af452f81430eb60b5404e805b01c2105c47d88c7011e018407584bd012d03eeb648a19007d026606980990bd2048c0624099ad8e0eac1da814301a61f843f380fb102203140a3809881f71bacc7f80430ece1c72069c5e5061e1f9cb15823316024ccc19d400d81f6196400682ab2c62034a006c375040203ecb1d800c81a70dd41fb80d3026a388a069c3cd06ea0fdcb648209026a3c6a055c5d10039029e00180a700220e7c062871b078202ac16793a5019a077c0f4817f0376061a062c05d01f5004e0098a6f2d0e065a054c0d3018901d603a9823296a0652010c1dd0336014a00cc019004202a2077c0ef18cd047e37e86f10159045628d801c81df04bc762406782ba013400e806726522c4a076c3b7106d0356130918480b3067c02c40c1aa5e64a2046c08d003900162678005003902feb19805d059e03ea05ac3372fa602b62658179003901a6198801c808310c400ec0b51d460304034801d0082047c6348963056202b2034c0691c92054400e811f046e31a2034c06912ae3b8a034c04117ee0b5c03482fd1cfe605c44e885f02d220a405f8041072603540aa80ef0a0a356a06ac0c10596179426381110aea14c406a40bf823e31a400e86e504ae) (ReplayFast.packedGroup 6 0x1d0c036845b03da01ac03780ef1c0609cc146406b9bfe01ac75f406f9d6a04bc282988f03e501b6739883f03a637e2035c273032100be87490eb029e411a016c40f000d009e0168027005e31e2013c007004e087a016c0070a7a087c016800f18c220fc63d406586fe0dd46154035817e0192016c007047250440168399000d00b600380bf047200b4a2f803500cf001c114945f005a08e403d968114ba628431e87b3317202b201ac229277e01844f2867915b200d2032c00f007d00d6a448b3b006900be01780d280c7003c630405b812230fc39f819880ab003c001806b1b721cf43a18ef680a30f3412e404d8c12182c0ab40478c7e19dc19686792cde252402b806c808b304412c8172808314ccb69403d86ba0d2201dc83f1add00d600280ad0bde114a019c143089a0bccb61402f8efa003c155803e804f001c320865b021e04244fe40139d56003e16b80070596000c580800f09e6593c263832d0bde004c207805b006a042c06b803d2a7a2584229868b0d8a009c1c6962c804f095405b8d768027000c00782d7000e13cc2638dd32c9e17bcb3c8b0100760b2c029802707c25834b0896871d26032411f80130176040c0858127008600bc73082dd06e202146bb402fad0e19040f1961107c20e4c04f8927010e0ed4c12809d2bc209d2013c007001e13ccb3c805305ae3bdc00184c71ba6593c2f78b01004e042c082801900ea1cdcbd39869005e0f741c9983f311500bea728e61009a011c0638063044e2aa2013c007001e13ccb3c80532c9e17bc2638b0105ae000c01395dd32424dfc05a80ad0116019a013c007001e13ccb3c805305ae000c3aa964f0bde131c58082cb0226009ca97844d089e4eb4add868b0d9e005412593a71b86258c59d8e61009a0e344e0908100bd009e00382cb05ae2c0400784f32c9e131c0018755022600bc3d7967900a617bc01d80ad004e258c07a8066804f1d540548026805f3bdc2f782010496113c0284027806613dc1019236801f00bc0038b0105ae0b2c001800f0a660de44a784c70cf20cb43bb85ef006a042c06b803d0876114c3628041244a20ec3c0802680831e243c8878f262100f6143973f2cd601c201ac63f0a66252428886cb0779003e007883b0069003e00384f70596279432c84071072255cb1d81e300c229ec007802f16020b5c0018033291201e411d844d007a0444b3c867900a62014032403d8eaa00f402f8821016100f602a8d3a806b0b5c0018755000e2c0416581ad004e1ddc01a9305021e585c88d8dd508463be201ac1151df100a66c08c3b048e361a013c03b001e001c58082cb00063a540138dd51af20bf41c681671cc604741139276801f001c580803b05ae0b2c0018329001e195c2f280612c52131cc0a894f02221d543bb883b035a00a401382791af23c2c02a8041048a54bc9434029a53e09146bc400f801e00bc0018c9d001e00bc6478007005e003c39e8329160200ec1228029022a20ec66f837919d900a60038b0102ce00a40038b0105ae0b2c0018755050e5cfc2998255251d00a60b3802f05ae0b2c0038029022200d441d8cec806b196453d840710720a2c94d4029a6065894948400f801e0ca40038b0100760b5c16580031b9e0be46b9873d048a20ec78883790cb213dc20388390eaa00cc94d400f8076001c001865302e2003c0148245018200f439e8007000600f4194803b006a59e433c85ef1e1630240f189570a06025c6394035800e000c01e803b021e14cc01a403d9b9a58ec6ea4035ac2e09cc01a8ef305d231ca01ac2732c2e58ec77c82e918f500a66b8963b0051003e0b88653000e2c0401d82d70596000c0ad800f1456253c3ad85430eee29ec4ab87cf0b3624f44a089451342232c471803d097a00d46d0403d80be09ec694400f800e13dc0078029907635e2007c1e10ca605c400384f7011e00ec12280c1018a00ec3b0875f0652029413981e107ea000c0378e6316be009c31983d9012a0f741c9841d076a027400787b71192209cc368029133e00f402288ec818b00ec00384f703c2194c0b8808f0182029413983f500060acc464806f1cc618cc1ee8393307e003a060c763068502960018dd4811f150c0038b0102b600ec1fa800305ba02940b3824506de0cf446f88e11176250c138859b044e023a052c03b0006029441d8d0e814b23dc6bc408f8fb23752038c469015900ee052883b0076018416580070cae253c05284c7000629bc08782d70eaa07f42ba807104f258a45808d211c4a366c62981672d36030c6f5808f223101c688d883b1b36314c0618e1480770b2c70c800716020b5c1658003007659e41cb85f9022214ccb17811703ba1edc038403b85962f34052802f000e2c04165815d018203140668d19000e2c04046803a819b0de44f281e32c7638346f98c4b1bce32ac31b852c8077001c06682cb0006033c7128deb0bde089c33c803b02224212067c83b0149033616580031b25031605282cb0006001c0628de52dae20ec05381f706f2366a062ccff31c23442060c0a50596000c1ee82fd0726255c047841d076a02743db87cb018a030441d8d20818b20ec71240c192ae02941658003018220ec6cd40c1800e2c0404680a502ce023c16b80030e7a030408885330eaa433204ec09d10210306003832d0cf2029439e83d90a86)))) (q (q (ReplayFast.packedGroup 6 0x14401e401780220004010800f18c23ad412383ff1d7900460038659129e16240098001033e001c4f28197004205ac0018755002201548c94011800600143aa80170b12004c000819f000e27940cb8015004205ac0089192802f001c3209499021e52aa008d91b1136223c02d984d014500160008021000e000c007801d0b1200443208025002e17bc00a80270046001408c822706b220ec6dd4005885a00148eb4023800e1ccc02a80db14cd001600385ef00061d54143853301b6008c002401d879e08241bd801c802f005c013c00f1c79005e008802d0002001cb6b801700a90046001800f000200840088035007e009c61f8c55185a029c6314027801e000402c816b0ca6001cc8c932d07fe0fdc4488027126610d476289e51ce900fec8d820911360dfc1bd888f18525e7c69540358006003c00080210022005401a803d84120dfc08c4035802a000c0078001004205ac3298035000205ac32983ff00c6128c41d8e60806b009c6aa8dbb18ce0df4113863b020e128a019c041000d00c60b582ed113a222c03581b6805f38fc1be8d4c805b003c75a40278002003c001800718aa367472383d713ca00547188e3f27764f8cc2540218042004c6118009107e000c0098027005a02a40048001108e398467e96d7002a3392016c017000d009e0108013001e001c0138c210c82526408794ab02823342013c0210026001c01386412932043ca558072804f211c61340218002004c0048021025e009c672401f8026007c1c48c88804300041ed802107da0dd449b84168043004c0108006804f004c00a80728043211c0908072803f00040098003024e04bc67287cb2fd900764238e60800b5c742348004802b58ec0034001800e00042fc8015107e011200bc533130e036c0234015801e2fb2000c0072d4a0002004c013001e331a000c00f000e014c00080170012007400f805d0a72044429e8109007e061407b801500aa009c9b88020804f01a4a858026804358fca7f960b2681005600a937f00d2015c1c78020803f001c33c8007001e14e4088853d02120a2c01f840913ca0e3cb1398a7058a094438e86c303490076003800f0c820074b069487005a0eb40a296b7071e00fc12780f30062034400f401d81f2001c082810b0222028404d960d005a0a8401883af0171005e000800700a6005c2fc809b0222042c08280070006032c150801d04d604ec225401d870e0b8c05c812b076e0ebcc4581bf30ad005e0298001070e00240ed8021030205dc0a5813b00ba003c003810f0a7a00fc068810c801300f40294001800e014c2fc8001000e014c00b805d0a72043c29e8109000e521c0a2960d2b260ebc1d580030eaa5b149d981c100121904009800f007e2a2400e828b2c9a6094019803500aa02a40d682f510861f642ca81711ba60a1486f401d800e19040349371017a0b1200bc007002e00bc00b8001000e014cb5b816d2c52007414581610465007600396292d6e01841ca816d00061d540098067003a015402d805f0d4e0e6c27e80a280cf05b400187552a5e4ecc227844d03aa005434593a326f6009c52a805e804f019c013815102b2431a013d0bb02464bc200bc00100a60134003805d004e0934001853d0eaa0444009800f072a071402a806d002e00cc43d8070802f075400b809280e358ec40784a705e6094a036c8090132129c9d640278006001c02e853d0eaa003c01f8111072a071402a801d05166094080923b004e0bd485d858f218d019e866930702aa4bd202ec679000d01363738006807b17e4003403ba0f248240a39216806f015441f81ac803b007486390af02c6433200ec01d25b6048c970401d82ca00749834033a76600ca01ace930e763a1a019c0272176431c09e90ae804f009c96d81552599009e00e814725e1000600380530002009c017c539146d009e0039679000e195c00796b7007e17e408881db0042060c01381250572526c01e82b7006e1a5c345896f0de2205430e861f06161f32013c0070bf20444b5b962b034a01343fd81110006001cb5b87550bf260bc02f90792462048c915400180a6001c000810f2cf100060298027000100b609c9486804f2b1c0034001800e014c00985f903b6005c00796b7007e008408d80f3022614e40ce8081034a00040e181492c1a298421083ab075e4d0c16240018006001c2fc80212d6e0694b6581db0026046c0ce80810106003c01f802707ce1f2403b82f5005e00b400087fb006500be3aa81ad26aa35e2016c7d91abe34ea013c003000e17e401096cb10f6076c009811b033a020404196b70eaa003cc4e80f72c7602bc02a828b26aa48ec1a08d4e802700b401380070cb6003c00180350a7a5adca0989cf07b6019c0298013005e00ec0618db08077001c01a9413005a5adc029865b001e000c013853d139e0f6c03380131d5600be017837f009637340618ef2805f3594061883f1a1d004e00380350a7a196c33b8627005a5adc029941300ce009c1ed80bf005e004c2309909111e23f420b837f0075004e017802d002500be00380350a7a196c33b862715ee504c01696b700a6019c4e78027017e003c001805d081652cc03f8105020600ba035c08d1a9501761ed805d00d601b46d38d011b5201be1bf804a80db0f6c0368dbb00de36d2036c83f06ea04d46ec406b80ba) (q (ReplayFast.packedGroup 5 0xa944f28023907e361a00fc0190026004400282cf053e000c0288001082e23f4447984d1e0d002600c80072cb6002200bc2cf001a004c0088005002e0002006c011000a3c1a004c01300020014008800f0012001c00e89e5108e003200ec011000a003c17a4019800a003c0088eb68013001c580800500223c1c00080ab001241d40468d72802f0a7c09a8c7480230044003965b002e01840078c0a802f003c75d806109c500462f28006801741b48fa815f23e10026000819f000e042c00c8048800b0004004801706fe00440028007107e00740058064803b04dc6bc4017800200241e782090022004c611800100120f3c104883f000e001409b801319d90046008800100120f3400b8209000a0b3c009801d19ca171406e8135009602cc1f784a5194a0ce4651401d800200241e680170412001c00282cf0a7a004c31e89cf0bde005430984a5082e05f447e888f265a20fc0939797197100460008009079a005c1048005059e004c01c813519ca0054008401780120004002837b06ea0dfc0038013002e613400e816b0ca60b3c01c81ed0b12646441f8127003e34f44f28028803f001c29e8001001e18f44e785ef002a184cbcb80d8803b004c0038ce5190e17bc00f932c802f0dfc1ba888d262e646c64489e5002320fc64b400b93ca30ea004c005000e596c0088009000a0b3c000800f0006001c0058017003a36c40118eb518c205ac32983d705b610643e7888d2bee4c5c1f59790804705ac2068ec518ce1284bd7401d80220014000800f0006001c09b804f1b76355476280a71c8d005e0058011000200240b58005059e003c0018007002e00746228d8f1bfa34541eb80f1004317d4046401d839e63b200bc005001e001c09b8ebc801716fc00282cf001e005c00e800b1bf50076000800902d6624444d893107fe0044329800f130e013c0938e3d14e610d4017400b80020024008800f0006001c6d8816b3122227442f889b117e0ffc2df865303c209cc5788eb51a963aac2a18a5b0c6223c42cc87d70fa2134c26a85f5006204b4005813102520ad200bc00f18c2000400483ff0022003c1238eb48023001ca0280058006004400b80370046001c00e85f50bde000c00280170eaa0004010816b0b12004c012819f232600acbad93c100f90096000819f0026001c07f8a77027e464c071803a8047001c00e85f50006001400b8755000200840b58589033e004c085949900460c848c9401d809a0072011c01700220084000800300aa06b402d991b06c6226c44797a910863bda00ec0010022005c0ae80030eaa00dc9154017806600140278011004200040078003002e) (ReplayFast.packedGroup 3 0x4c5c47d841707920f2c6d14019802200140018dcf0022001472e80010022001411083cb087e23fc4458007002e04dc00680090b7e04cc0de80190042361a00cc0090b7e0004008800504420f2c21f88ff1116003409981bd011223f445f82cf000e14f4001820701ce044c05d80190042346a00cc21904c9005e00f8003003201440048011000a00040098007002e339464885f500dd005e00f801700320044002800107e200946c281791e3500964238018803f00440028c74802f006400080050022007c61a837f002d007e00480070bea00640098011000a0b3c14f800300a200040128d7b06fe007a012c13500de))) (q (ReplayFast.packedGroup 2 0x5e642fa8a770cee192c005837f0045002e09385bf001629d41c48311101a05a469f804314a9003600380170006526408786410022001400794ab05e9000e00880051cba000c00683f1000200242df813306f60f2447f888b037205a40088005000e211c74e89e50035000e1f880010022001400182210032) (q (ReplayFast.packedGroup 1 0x5c008800500260004001883f19ed000e0088013000a001c09b884719e9000600380170012004400280010006013ca4c810f0216003416781370c82) (ReplayFast.packedGroup 0 0x1c0018001002a0072001d40500030014008800f1d6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35647 : (runProg 6 (evenMask 217) (s35647,get4 s35647 0) p35647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h62 h64 h72 h80 h84 h88 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3086 124),Z6544,(R u1 Z3 1)⟩,⟨Z724,Z4138,(R (R Z7444 u16 16) u80 80),Z724⟩,⟨(R u93 Z1580 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),Z5537,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3415,Z6793,(R u65 Z128 65)⟩,⟨Z1101,(R Z4298 u84 84),Z7582,Z1101⟩,⟨Z1825,Z5183,Z1825,Z1825⟩,⟨(R u49 Z2496 49),Z5666,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3618,Z6962,(R u72 Z380 72)⟩,⟨Z1330,Z4532,Z7800,Z1330⟩,⟨Z1961,(R Z5315 u84 84),Z1961,Z1961⟩,⟨Z2628,Z5807,Z2628,Z2628⟩⟩,⟨⟨Z546,Z3823,Z7281,Z546⟩,⟨(R Z1437 u60 60),Z4696,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2185,(R Z5402 u84 84),Z2185,Z2185⟩,⟨(R u64 Z2842 64),Z6204,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 (R u62 Z3169 62) 64),Z6616,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4167,(R (R Z7462 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2325 109),Z5567,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3465,Z6833,(R u72 Z178 72)⟩,⟨(R u88 Z1136 88),Z4356,Z7624,(R u88 Z1136 88)⟩,⟨Z1846,Z5218,Z1846,Z1846⟩,⟨(R u113 Z2517 113),Z5704,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3671,(R (R Z7068 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1356,Z4562,Z1356,Z1356⟩,⟨(R Z2051 u39 39),(R Z5339 u84 84),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u49 Z2687 49),Z5859,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z567,Z3874,Z7318,Z567⟩,⟨(R u29 Z1474 29),Z4923,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2217,(R (R Z5435 u39 39) u103 103),Z2217,Z2217⟩,⟨Z2878,Z6288,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3272 64),Z6692,(R u1 Z43 1)⟩,⟨Z934,Z4219,(R (R Z7486 u16 16) u80 80),Z934⟩,⟨Z1750,Z5098,Z1750,Z1750⟩,⟨(R u109 Z2359 109),Z5602,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z266,Z3530,Z6856,Z266⟩,⟨Z1190,Z4451,Z7718,Z1190⟩,⟨Z1862,Z5253,Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z5733,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z492,Z3721,Z7122,Z492⟩,⟨Z1383,Z4608,Z1383,Z1383⟩,⟨Z2083,(R Z5358 u84 84),Z2083,Z2083⟩,⟨(R u62 Z2752 62),Z6016,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z594,(R Z4058 u84 84),Z7377,Z594⟩,⟨(R u93 Z1497 93),Z4954,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2243,Z5469,Z2243,Z2243⟩,⟨(R u124 Z2975 124),(R (R Z6330 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,Z6761,(R u1 Z90 1)⟩,⟨Z993,(R Z4268 u84 84),Z7528,Z993⟩,⟨Z1789,(R (R Z5140 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u109 Z2424 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z291,Z3578,(R (R Z6932 u16 16) u80 80),Z291⟩,⟨(R u29 Z1267 29),Z4495,Z7754,(R u29 Z1267 29)⟩,⟨Z1925,Z5280,Z1925,Z1925⟩,⟨(R u49 Z2587 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z510,Z3765,(R (R Z7199 u16 16) u80 80),Z510⟩,⟨Z1408,(R (R Z4646 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2161,(R Z5378 u84 84),Z2161,Z2161⟩,⟨Z2794,Z6088,Z2794,Z2794⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4090 u39 39) u103 103),(R (R Z7413 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z4987,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2272,Z5502,Z2272,Z2272⟩,⟨(R u124 Z3028 124),Z6432,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3093 124),Z6560,(R u1 Z9 1)⟩,⟨Z750,Z4147,(R (R Z7448 u16 16) u80 80),Z750⟩,⟨(R u93 Z1590 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2313 109),Z5546,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z141,Z3433,Z6801,Z141⟩,⟨(R Z1117 u24 24),Z4324,Z7594,(R Z1117 u24 24)⟩,⟨Z1829,(R Z5196 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2505 49),Z5674,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3635,Z6994,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1341,Z4538,Z7819,Z1341⟩,⟨Z1969,(R Z5321 u84 84),Z1969,Z1969⟩,⟨Z2651,(R (R Z5819 u39 39) u103 103),Z2651,Z2651⟩⟩,⟨⟨Z551,Z3843,(R (R Z7296 u16 16) u80 80),Z551⟩,⟨(R u124 Z1443 124),Z4718,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2189,(R Z5408 u84 84),Z2189,Z2189⟩,⟨(R u64 Z2848 64),Z6220,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3211,Z6636,(R u65 Z29 65)⟩,⟨Z895,Z4187,(R (R Z7468 u16 16) u80 80),Z895⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2330 45),Z5573,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3491,Z6840,(R Z191 u84 84)⟩,⟨Z1146,(R (R Z4392 u39 39) u103 103),Z7692,Z1146⟩,⟨Z1850,(R (R Z5227 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z5713,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z463,Z3689,(R (R Z7075 u16 16) u80 80),Z463⟩,⟨Z1360,Z4572,Z1360,Z1360⟩,⟨(R Z2056 u8 8),(R (R (R Z5344 u39 39) u84 84) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2713 113),Z5964,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z574,Z3878,Z7347,Z574⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4937 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2223,Z5447,Z2223,Z2223⟩,⟨(R Z2887 u128 128),(R (R Z6308 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u62 Z3280 62) 64),Z6720,(R u65 Z63 65)⟩,⟨Z959,Z4226,Z7496,Z959⟩,⟨Z1755,(R (R Z5107 u39 39) u103 103),Z1755,Z1755⟩,⟨(R Z2381 u126 126),(R (R Z5609 u39 39) u103 103),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u72 Z275 72),Z3538,Z6865,(R u72 Z275 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4455,Z7734,(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1866,Z5261,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z5739,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z498,Z3726,(R (R Z7173 u16 16) u80 80),Z498⟩,⟨Z1390,(R (R Z4623 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2116 109),(R Z5364 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,Z6036,Z2770,Z2770⟩⟩,⟨⟨Z601,Z4071,(R (R Z7398 u16 16) u80 80),Z601⟩,⟨(R u29 Z1501 29),Z4966,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2249,Z5476,Z2249,Z2249⟩,⟨(R u124 Z2987 124),(R (R Z6340 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R (R Z6779 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1003,(R Z4275 u84 84),Z7536,Z1003⟩,⟨(R Z1812 u103 103),(R (R Z5149 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u64 Z2452 64),Z5643,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z314,Z3585,(R (R Z6937 u16 16) u80 80),Z314⟩,⟨(R u93 Z1292 93),Z4515,Z7769,(R u93 Z1292 93)⟩,⟨Z1937,(R (R Z5287 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z5770,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,Z3774,Z7213,Z518⟩,⟨Z1412,Z4655,Z1412,Z1412⟩,⟨Z2171,(R Z5384 u84 84),Z2171,Z2171⟩,⟨Z2818,Z6132,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4095,(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),Z4997,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u124 Z2276 124),Z5515,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3032 124),Z6496,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u124 Z3100 124) u128 128),Z6580,(R u1 Z14 1)⟩,⟨(R Z772 u80 80),Z4155,(R (R Z7453 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2317 109),Z5554,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3454,Z6811,(R Z163 u8 8)⟩,⟨(R Z1121 u24 24),Z4332,Z7607,(R Z1121 u24 24)⟩,⟨Z1833,(R Z5202 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R (R Z5682 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3642,Z7004,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1347,Z4551,Z7833,Z1347⟩,⟨Z1974,(R Z5327 u84 84),Z1974,Z1974⟩,⟨(R u124 Z2659 124),(R (R Z5827 u39 39) u103 103),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z558,Z3850,(R (R Z7301 u16 16) u80 80),Z558⟩,⟨Z1451,Z4907,Z1451,Z1451⟩,⟨Z2198,Z5422,Z2198,Z2198⟩,⟨(R u64 Z2857 64),Z6244,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3258 u128 128),Z6648,(R u65 Z34 65)⟩,⟨Z908,Z4203,(R (R Z7474 u16 16) u80 80),Z908⟩,⟨Z1723,(R Z5079 u84 84),Z1723,Z1723⟩,⟨(R u45 Z2334 45),Z5587,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,Z6844,(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),Z4427,Z7700,(R Z1169 u24 24)⟩,⟨Z1854,Z5231,Z1854,Z1854⟩,⟨(R u49 Z2525 49),Z5720,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z474,Z3708,(R (R Z7080 u16 16) u80 80),Z474⟩,⟨Z1365,(R (R Z4590 u39 39) u103 103),Z1365,Z1365⟩,⟨Z2070,(R Z5348 u84 84),Z2070,Z2070⟩,⟨Z2731,Z5980,Z2731,Z2731⟩⟩,⟨⟨Z581,Z3884,Z7353,Z581⟩,⟨(R u93 Z1487 93),(R Z4943 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,(R (R Z5456 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z6741,(R u65 Z67 65)⟩,⟨Z980,Z4238,Z7517,Z980⟩,⟨Z1761,Z5111,Z1761,Z1761⟩,⟨(R u45 Z2394 45),Z5613,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z282,Z3564,Z6871,Z282⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4470,Z7738,(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1870,Z5267,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z5749,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z502,Z3735,(R (R Z7188 u16 16) u80 80),Z502⟩,⟨Z1394,(R (R Z4628 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2136,(R Z5368 u84 84),Z2136,Z2136⟩,⟨(R Z2782 u126 126),Z6060,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z611,Z4079,(R (R Z7403 u16 16) u80 80),Z611⟩,⟨(R u29 Z1505 29),Z4974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2257,(R (R Z5483 u39 39) u103 103),Z2257,Z2257⟩,⟨Z3011,Z6349,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R (R Z6784 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1011 u24 24),(R (R (R Z4282 u39 39) u84 84) u103 103),Z7548,(R Z1011 u24 24)⟩,⟨(R Z1817 u103 103),Z5161,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2482 u128 128),Z5654,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u72 Z328 72),Z3593,(R (R Z6941 u16 16) u80 80),(R u72 Z328 72)⟩,⟨Z1311,(R (R Z4521 u39 39) u103 103),Z7777,Z1311⟩,⟨Z1946,Z5294,Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z5785,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z531,Z3797,Z7245,Z531⟩,⟨Z1416,Z4671,Z1416,Z1416⟩,⟨Z2176,(R (R (R Z5390 u39 39) u84 84) u103 103),Z2176,Z2176⟩,⟨(R Z2834 u103 103),Z6148,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4108,(R (R Z7434 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5006,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2282 124),(R (R Z5524 u39 39) u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3038,Z6512,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3104 124) u128 128),Z6596,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4162,(R (R Z7457 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1637 88),Z5043,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2321 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3460,Z6829,(R Z167 u8 8)⟩,⟨(R u88 Z1132 88),Z4342,Z7615,(R u88 Z1132 88)⟩,⟨Z1837,Z5211,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z5689,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z429,Z3649,Z7022,Z429⟩,⟨Z1352,(R (R Z4557 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2041,(R (R (R Z5332 u39 39) u84 84) u103 103),Z2041,Z2041⟩,⟨(R u124 Z2668 124),Z5838,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z562,Z3861,(R (R Z7305 u16 16) u80 80),Z562⟩,⟨(R Z1460 u84 84),Z4911,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2211,Z5427,Z2211,Z2211⟩,⟨(R u88 Z2870 88),Z6268,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,Z6668,(R u1 Z39 1)⟩,⟨(R Z930 u84 84),Z4211,(R (R Z7480 u16 16) u80 80),(R Z930 u84 84)⟩,⟨Z1735,(R Z5084 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2338 45),Z5594,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3506,Z6850,Z244⟩,⟨(R u88 Z1179 88),(R (R Z4438 u39 39) u103 103),Z7709,(R u88 Z1179 88)⟩,⟨Z1858,Z5246,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z486,Z3715,Z7089,Z486⟩,⟨Z1374,Z4595,Z1374,Z1374⟩,⟨(R u72 Z2074 72),(R Z5354 u84 84),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u62 Z2743 62),Z6000,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z588 u16 16),Z3958,Z7357,(R Z588 u16 16)⟩,⟨(R u93 Z1491 93),(R Z4948 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2239,Z5460,Z2239,Z2239⟩,⟨(R u62 Z2952 62),(R (R Z6321 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,Z6754,(R u65 Z71 65)⟩,⟨(R Z986 u84 84),(R Z4253 u84 84),Z7522,(R Z986 u84 84)⟩,⟨Z1774,(R (R Z5119 u39 39) u103 103),Z1774,Z1774⟩,⟨(R u109 Z2411 109),Z5621,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3572,Z6887,(R u72 Z287 72)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z4484 u39 39) u103 103),Z7748,(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u109 Z1905 109),Z5272,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z5757,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z506,Z3756,(R (R Z7195 u16 16) u80 80),Z506⟩,⟨Z1402,(R (R Z4634 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2156,(R (R (R Z5374 u39 39) u84 84) u103 103),Z2156,Z2156⟩,⟨(R Z2786 u126 126),Z6074,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z615,Z4084,(R (R Z7407 u16 16) u80 80),Z615⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4981,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2267 u60 60),Z5493,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,(R (R Z6788 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z4288 u84 84),Z7554,(R u93 Z1077 93)⟩,⟨Z1821,(R (R Z5168 u39 39) u103 103),Z1821,Z1821⟩,⟨(R (R Z2486 u80 80) u128 128),Z5658,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),Z3613,Z6953,(R u72 Z334 72)⟩,⟨Z1323,Z4527,Z7788,Z1323⟩,⟨Z1951,Z5303,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z542,Z3813,Z7257,Z542⟩,⟨Z1424,Z4679,Z1424,Z1424⟩,⟨Z2181,(R (R (R Z5396 u39 39) u84 84) u103 103),Z2181,Z2181⟩,⟨(R Z2838 u103 103),(R (R Z6176 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z719 u80 80),Z4122,(R (R Z7438 u16 16) u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),Z5014,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2287 124),Z5531,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3051,Z6524,Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3087 124),Z6548,(R u1 Z5 1)⟩,⟨(R Z745 u16 16),Z4139,(R (R Z7445 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z5022,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2301 45),Z5541,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3417,Z6795,(R u65 Z129 65)⟩,⟨Z1102,(R Z4310 u84 84),Z7583,Z1102⟩,⟨Z1826,Z5189,Z1826,Z1826⟩,⟨(R u49 Z2499 49),Z5667,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3620,Z6966,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1332,Z4534,Z7803,Z1332⟩,⟨Z1962,(R Z5317 u84 84),Z1962,Z1962⟩,⟨Z2647,Z5810,Z2647,Z2647⟩⟩,⟨⟨Z547,Z3827,Z7284,Z547⟩,⟨(R Z1439 u60 60),Z4706,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2186,(R Z5403 u84 84),Z2186,Z2186⟩,⟨Z2843,Z6208,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u62 Z3172 62) 64),Z6620,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4174,(R (R Z7463 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5065 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2326 109),Z5568,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3467,Z6834,(R u72 Z180 72)⟩,⟨(R u88 Z1137 88),Z4366,Z7688,(R u88 Z1137 88)⟩,⟨Z1847,Z5222,Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3674,(R (R Z7069 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1357,Z4563,Z1357,Z1357⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5341 u84 84),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u49 Z2688 49),Z5865,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z568,Z3875,Z7321,Z568⟩,⟨(R u29 Z1475 29),Z4926,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2218,Z5437,Z2218,Z2218⟩,⟨(R u88 Z2879 88),(R (R Z6293 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3273 64),Z6696,(R u1 Z44 1)⟩,⟨Z936,(R (R Z4222 u39 39) u103 103),Z7490,Z936⟩,⟨Z1751,Z5103,Z1751,Z1751⟩,⟨(R u109 Z2360 109),Z5603,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z267,Z3531,Z6857,Z267⟩,⟨Z1193,Z4452,Z7723,Z1193⟩,⟨Z1863,Z5254,Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z5734,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z495,Z3722,Z7123,Z495⟩,⟨Z1386,Z4618,Z1386,Z1386⟩,⟨(R u45 Z2084 45),(R Z5359 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2754 62),Z6020,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z595,(R Z4060 u84 84),Z7378,Z595⟩,⟨(R u93 Z1498 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2244,(R (R Z5473 u39 39) u103 103),Z2244,Z2244⟩,⟨(R u124 Z2976 124),(R (R Z6332 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R (R Z6764 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z997,(R Z4270 u84 84),Z7532,Z997⟩,⟨Z1799,Z5141,Z1799,Z1799⟩,⟨Z2435,(R (R Z5631 u39 39) u103 103),Z2435,Z2435⟩⟩,⟨⟨Z293,Z3579,(R (R Z6933 u16 16) u80 80),Z293⟩,⟨(R u93 Z1281 93),Z4498,Z7755,(R u93 Z1281 93)⟩,⟨Z1930,Z5281,Z1930,Z1930⟩,⟨(R u49 Z2588 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z511,Z3767,(R (R Z7200 u16 16) u80 80),Z511⟩,⟨Z1409,(R (R Z4647 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2164,(R Z5381 u84 84),Z2164,Z2164⟩,⟨Z2796,Z6092,Z2796,Z2796⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4091 u39 39) u103 103),(R (R Z7414 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),Z4992,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2273,Z5505,Z2273,Z2273⟩,⟨(R u124 Z3029 124),Z6436,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3094 124),Z6564,(R u1 Z10 1)⟩,⟨Z767,Z4148,(R (R Z7449 u16 16) u80 80),Z767⟩,⟨(R u93 Z1591 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2314 109),(R (R Z5551 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z149,Z3434,Z6803,Z149⟩,⟨(R Z1118 u24 24),Z4326,Z7600,(R Z1118 u24 24)⟩,⟨Z1830,(R Z5197 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2506 113),Z5675,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3637,Z6995,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1343,Z4539,Z7823,Z1343⟩,⟨Z1971,(R Z5322 u84 84),Z1971,Z1971⟩,⟨(R Z2652 u60 60),(R (R Z5822 u39 39) u103 103),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z555,Z3845,(R (R Z7298 u16 16) u80 80),Z555⟩,⟨Z1445,Z4719,Z1445,Z1445⟩,⟨Z2191,(R Z5411 u84 84),Z2191,Z2191⟩,⟨(R u64 Z2851 64),Z6224,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3216 64),Z6640,(R u65 Z30 65)⟩,⟨Z896,Z4188,(R (R Z7469 u16 16) u80 80),Z896⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2331 45),Z5577,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3493,Z6841,Z194⟩,⟨Z1148,Z4403,Z7694,Z1148⟩,⟨Z1851,Z5228,Z1851,Z1851⟩,⟨Z2522,(R (R Z5717 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨Z466,Z3690,(R (R Z7076 u16 16) u80 80),Z466⟩,⟨Z1362,Z4576,Z1362,Z1362⟩,⟨Z2067,(R Z5345 u84 84),Z2067,Z2067⟩,⟨(R u113 Z2714 113),Z5968,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z575,Z3879,Z7348,Z575⟩,⟨(R u93 Z1484 93),(R Z4938 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z5449,Z2224,Z2224⟩,⟨(R u49 Z2895 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,Z6726,(R u65 Z64 65)⟩,⟨Z960,Z4227,Z7498,Z960⟩,⟨Z1756,Z5108,Z1756,Z1756⟩,⟨Z2382,Z5610,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z276 72),Z3540,Z6866,(R u72 Z276 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4456,Z7735,(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1867,Z5262,Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z5742,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z499,Z3729,Z7178,Z499⟩,⟨Z1391,(R (R Z4624 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u109 Z2121 109),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2772,Z6040,Z2772,Z2772⟩⟩,⟨⟨Z605,Z4074,(R (R Z7400 u16 16) u80 80),Z605⟩,⟨(R u29 Z1502 29),Z4967,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2251,Z5480,Z2251,Z2251⟩,⟨(R u124 Z2988 124),(R (R Z6341 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3355,(R (R Z6780 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1004,(R Z4276 u84 84),Z7537,Z1004⟩,⟨(R Z1813 u103 103),Z5150,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2457 u16 16),Z5646,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z317,Z3586,(R (R Z6938 u16 16) u80 80),Z317⟩,⟨(R u93 Z1293 93),Z4516,Z7770,(R u93 Z1293 93)⟩,⟨Z1940,(R (R Z5288 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z5775,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,Z3793,Z7225,Z519⟩,⟨Z1413,Z4658,Z1413,Z1413⟩,⟨Z2172,(R Z5385 u84 84),Z2172,Z2172⟩,⟨Z2822,Z6136,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4099,(R (R Z7418 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z4998,Z1553,Z1553⟩,⟨(R u124 Z2278 124),Z5520,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3033 124),Z6500,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 Z3101 124) u128 128),Z6584,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4158 u39 39) u103 103),(R (R Z7454 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),Z5037,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2318 109),Z5555,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3455,Z6812,(R Z164 u8 8)⟩,⟨(R u88 Z1122 88),Z4336,Z7612,(R u88 Z1122 88)⟩,⟨Z1834,(R Z5203 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2510 113),(R (R Z5683 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3644,Z7009,(R (R u72 Z401 72) u80 80)⟩,⟨Z1348,Z4552,Z1348,Z1348⟩,⟨Z1975,(R Z5328 u84 84),Z1975,Z1975⟩,⟨Z2660,(R (R Z5828 u39 39) u103 103),Z2660,Z2660⟩⟩,⟨⟨Z559,Z3852,(R (R Z7302 u16 16) u80 80),Z559⟩,⟨(R u124 Z1452 124),Z4908,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2199,(R (R Z5423 u39 39) u103 103),Z2199,Z2199⟩,⟨(R Z2863 u24 24),Z6252,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3259 u128 128),Z6656,(R u1 Z36 1)⟩,⟨Z926,Z4206,(R (R Z7475 u16 16) u80 80),Z926⟩,⟨Z1727,(R Z5081 u84 84),Z1727,Z1727⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5589,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,Z6845,(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),Z4430,Z7702,(R Z1170 u24 24)⟩,⟨Z1855,Z5234,Z1855,Z1855⟩,⟨(R u49 Z2526 49),Z5721,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3710,Z7084,Z475⟩,⟨Z1366,(R (R Z4591 u39 39) u103 103),Z1366,Z1366⟩,⟨(R u72 Z2071 72),(R Z5351 u84 84),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2734,Z5988,Z2734,Z2734⟩⟩,⟨⟨Z585,Z3885,Z7354,Z585⟩,⟨(R u93 Z1488 93),(R Z4945 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2236,Z5457,Z2236,Z2236⟩,⟨(R u113 Z2934 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,Z6742,(R u65 Z68 65)⟩,⟨(R Z983 u84 84),Z4239,Z7518,(R Z983 u84 84)⟩,⟨Z1762,Z5114,Z1762,Z1762⟩,⟨(R u45 Z2395 45),Z5616,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3566,Z6874,(R u72 Z284 72)⟩,⟨(R u88 Z1242 88),Z4472,Z7741,(R u88 Z1242 88)⟩,⟨(R u45 Z1879 45),(R (R Z5269 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2558 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z503,Z3737,(R (R Z7191 u16 16) u80 80),Z503⟩,⟨Z1395,(R (R Z4630 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2150,(R Z5369 u84 84),Z2150,Z2150⟩,⟨Z2783,Z6064,Z2783,Z2783⟩⟩,⟨⟨(R Z612 u80 80),Z4080,(R (R Z7404 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z4975,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2260,(R (R Z5484 u39 39) u103 103),Z2260,Z2260⟩,⟨Z3012,Z6357,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R (R Z6785 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4283 u39 39) u84 84) u103 103),Z7549,(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z5165 u39 39) u103 103),Z1818,Z1818⟩,⟨(R Z2483 u80 80),(R (R Z5655 u39 39) u103 103),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z329 72),Z3594,(R (R Z6942 u16 16) u80 80),(R u72 Z329 72)⟩,⟨Z1316,(R (R Z4522 u39 39) u103 103),Z7779,Z1316⟩,⟨Z1947,Z5298,Z1947,Z1947⟩,⟨(R u113 Z2612 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,Z3799,Z7248,Z536⟩,⟨Z1418,Z4672,Z1418,Z1418⟩,⟨Z2177,(R (R (R Z5391 u39 39) u84 84) u103 103),Z2177,Z2177⟩,⟨Z2835,Z6152,Z2835,Z2835⟩⟩,⟨⟨Z696,Z4118,(R (R Z7435 u16 16) u80 80),Z696⟩,⟨(R u29 Z1557 29),Z5007,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2284 124),Z5525,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3042,Z6513,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3147 93) 109),Z6604,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4163,(R (R Z7458 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1643 88),Z5047,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2322 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3462,Z6830,(R u72 Z172 72)⟩,⟨(R u88 Z1133 88),Z4350,Z7618,(R u88 Z1133 88)⟩,⟨Z1838,Z5213,Z1838,Z1838⟩,⟨(R u113 Z2514 113),Z5693,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,Z7027,(R u65 Z434 65)⟩,⟨Z1353,(R (R Z4558 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2042,(R Z5334 u84 84),Z2042,Z2042⟩,⟨(R u124 Z2671 124),Z5839,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z563,Z3866,Z7309,Z563⟩,⟨(R u29 Z1470 29),Z4912,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,Z5430,Z2212,Z2212⟩,⟨Z2872,Z6276,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u62 Z3266 62) 64),Z6676,(R u1 Z40 1)⟩,⟨(R Z931 u84 84),Z4212,(R (R Z7481 u16 16) u80 80),(R Z931 u84 84)⟩,⟨Z1736,(R Z5087 u84 84),Z1736,Z1736⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5599,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z247,Z3512,Z6851,Z247⟩,⟨(R u88 Z1180 88),(R (R Z4439 u39 39) u103 103),Z7713,(R u88 Z1180 88)⟩,⟨Z1859,Z5247,Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z488,Z3716,Z7090,Z488⟩,⟨Z1380,Z4596,Z1380,Z1380⟩,⟨(R u72 Z2075 72),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u62 Z2748 62),Z6004,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4050,Z7362,(R Z590 u16 16)⟩,⟨(R u93 Z1492 93),(R Z4951 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2240,Z5463,Z2240,Z2240⟩,⟨(R u62 Z2963 62),(R (R Z6324 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨Z87,Z3327,Z6755,Z87⟩,⟨Z988,(R Z4256 u84 84),Z7524,Z988⟩,⟨(R Z1786 u39 39),Z5123,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 Z2412 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3574,Z6901,(R u72 Z288 72)⟩,⟨Z1254,Z4486,Z7749,Z1254⟩,⟨(R u109 Z1906 109),Z5273,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z5760,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z507,Z3758,(R (R Z7196 u16 16) u80 80),Z507⟩,⟨Z1403,(R (R Z4635 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2157,(R Z5375 u84 84),Z2157,Z2157⟩,⟨Z2787,Z6076,Z2787,Z2787⟩⟩,⟨⟨(R Z616 u80 80),Z4086,(R (R Z7408 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4982,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2268 u60 60),Z5494,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3019,Z6420,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R (R Z6789 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z4292 u84 84),Z7557,(R u93 Z1082 93)⟩,⟨Z1822,(R (R Z5171 u39 39) u103 103),Z1822,Z1822⟩,⟨(R (R Z2487 u80 80) u128 128),Z5659,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z340,Z3614,Z6954,Z340⟩,⟨Z1327,Z4528,Z7791,Z1327⟩,⟨Z1954,Z5306,Z1954,Z1954⟩,⟨(R u113 Z2616 113),Z5798,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,Z3814,Z7259,Z543⟩,⟨Z1425,Z4680,Z1425,Z1425⟩,⟨Z2182,(R Z5397 u84 84),Z2182,Z2182⟩,⟨(R Z2839 u103 103),Z6184,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z720 u80 80),Z4123,(R (R Z7439 u16 16) u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z5015,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2288 124),(R (R Z5534 u39 39) u103 103),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z3080 124),Z6528,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3088 124),Z6552,(R u1 Z6 1)⟩,⟨(R Z747 u16 16),Z4143,(R (R Z7446 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5025,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2308 45),(R (R Z5543 u39 39) u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3422,Z6799,(R u65 Z130 65)⟩,⟨Z1114,(R Z4311 u84 84),Z7590,Z1114⟩,⟨Z1827,(R Z5194 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2500 49),Z5668,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3632,Z6987,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1333,Z4535,Z7808,Z1333⟩,⟨Z1963,(R Z5318 u84 84),Z1963,Z1963⟩,⟨(R Z2649 u60 60),Z5813,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z548,Z3830,(R (R Z7293 u16 16) u80 80),Z548⟩,⟨Z1440,Z4707,Z1440,Z1440⟩,⟨Z2187,(R Z5404 u84 84),Z2187,Z2187⟩,⟨(R u64 Z2845 64),Z6212,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 (R u62 Z3173 62) 64),Z6624,(R u65 Z27 65)⟩,⟨Z883,Z4175,(R (R Z7464 u16 16) u80 80),Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2328 109),Z5571,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3488,Z6836,Z182⟩,⟨Z1138,Z4367,Z7690,Z1138⟩,⟨Z1848,Z5223,Z1848,Z1848⟩,⟨(R u113 Z2519 113),Z5710,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3675,(R (R Z7073 u16 16) u80 80),Z455⟩,⟨Z1358,Z4564,Z1358,Z1358⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5342 u84 84),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u49 Z2693 49),Z5956,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z569,Z3876,Z7326,Z569⟩,⟨(R u29 Z1477 29),Z4927,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2219,Z5439,Z2219,Z2219⟩,⟨(R u88 Z2882 88),(R (R Z6297 u16 16) u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u62 Z3278 62) 64),Z6704,(R u1 Z45 1)⟩,⟨Z941,(R (R Z4223 u39 39) u103 103),Z7494,Z941⟩,⟨Z1752,Z5104,Z1752,Z1752⟩,⟨(R u109 Z2362 109),Z5604,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3533,Z6863,(R Z269 u8 8)⟩,⟨Z1200,Z4453,Z7724,Z1200⟩,⟨Z1864,Z5257,Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z5737,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z3724,Z7153,Z496⟩,⟨Z1388,Z4619,Z1388,Z1388⟩,⟨(R u109 Z2110 109),(R Z5362 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2757,Z6024,Z2757,Z2757⟩⟩,⟨⟨Z599,Z4062,Z7379,Z599⟩,⟨(R u93 Z1499 93),Z4962,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2246,Z5474,Z2246,Z2246⟩,⟨Z2982,(R (R Z6334 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z6772,(R u1 Z92 1)⟩,⟨Z998,(R Z4273 u84 84),Z7533,Z998⟩,⟨Z1800,Z5144,Z1800,Z1800⟩,⟨(R u64 Z2441 64),Z5634,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z298,Z3581,(R (R Z6935 u16 16) u80 80),Z298⟩,⟨(R u93 Z1286 93),Z4510,Z7760,(R u93 Z1286 93)⟩,⟨Z1935,(R (R Z5285 u39 39) u103 103),Z1935,Z1935⟩,⟨(R u49 Z2589 49),Z5768,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3769,Z7210,Z512⟩,⟨Z1410,(R (R Z4648 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2166,(R (R (R Z5382 u39 39) u84 84) u103 103),Z2166,Z2166⟩,⟨Z2809,(R (R Z6112 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4092 u39 39) u103 103),(R (R Z7415 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z4993,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u124 Z2274 124),(R (R Z5513 u39 39) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3030 124),Z6440,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3098 124),Z6572,(R u1 Z11 1)⟩,⟨Z768,Z4151,(R (R Z7450 u16 16) u80 80),Z768⟩,⟨(R u93 Z1592 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2315 109),Z5552,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z161,Z3451,Z6807,Z161⟩,⟨(R Z1119 u24 24),Z4327,Z7602,(R Z1119 u24 24)⟩,⟨Z1831,(R Z5198 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2507 113),Z5676,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3639,Z6996,(R u72 Z392 72)⟩,⟨Z1344,Z4540,Z7824,Z1344⟩,⟨Z1972,(R Z5323 u84 84),Z1972,Z1972⟩,⟨(R Z2653 u60 60),(R (R Z5823 u39 39) u103 103),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z556,Z3847,(R (R Z7299 u16 16) u80 80),Z556⟩,⟨(R u124 Z1446 124),Z4720,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2196,(R Z5414 u84 84),Z2196,Z2196⟩,⟨Z2852,Z6228,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3237 u61 61),Z6641,(R u65 Z31 65)⟩,⟨Z906,(R Z4192 u84 84),(R (R Z7470 u16 16) u80 80),Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5077 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5580,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,Z6842,(R u1 Z195 1)⟩,⟨Z1160,Z4423,Z7698,Z1160⟩,⟨Z1852,Z5229,Z1852,Z1852⟩,⟨(R u49 Z2523 49),Z5718,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3691,(R (R Z7077 u16 16) u80 80),Z471⟩,⟨Z1363,Z4587,Z1363,Z1363⟩,⟨Z2068,(R Z5346 u84 84),Z2068,Z2068⟩,⟨(R u113 Z2719 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z579,Z3881,Z7349,Z579⟩,⟨(R u93 Z1485 93),(R Z4939 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z5450,Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,Z6734,(R u65 Z65 65)⟩,⟨Z962,Z4231,Z7513,Z962⟩,⟨Z1759,Z5109,Z1759,Z1759⟩,⟨(R u45 Z2383 45),Z5611,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3542,Z6869,(R u72 Z277 72)⟩,⟨(R u88 Z1236 88),Z4466,Z7736,(R u88 Z1236 88)⟩,⟨Z1868,Z5263,Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z5743,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z500,Z3730,Z7180,Z500⟩,⟨Z1392,(R (R Z4626 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2122 109),(R Z5366 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2779,(R (R Z6044 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z606,Z4075,(R (R Z7401 u16 16) u80 80),Z606⟩,⟨(R u29 Z1503 29),(R (R Z4971 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2253,(R (R Z5481 u39 39) u103 103),Z2253,Z2253⟩,⟨(R Z2997 u126 126),(R (R Z6342 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R (R Z6782 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1005,(R Z4277 u84 84),Z7546,Z1005⟩,⟨(R Z1814 u103 103),Z5153,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2466,Z5649,Z2466,Z2466⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3589,(R (R Z6939 u16 16) u80 80),(R (R Z322 u8 8) u39 39)⟩,⟨Z1304,Z4519,Z7771,Z1304⟩,⟨Z1943,(R (R Z5291 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5779,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,Z3794,Z7243,Z522⟩,⟨Z1414,Z4660,Z1414,Z1414⟩,⟨Z2173,(R Z5386 u84 84),Z2173,Z2173⟩,⟨Z2828,Z6140,Z2828,Z2828⟩⟩,⟨⟨Z671,Z4106,(R (R Z7419 u16 16) u80 80),Z671⟩,⟨(R u29 Z1554 29),(R (R Z5004 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2279,Z5521,Z2279,Z2279⟩,⟨(R u124 Z3035 124),Z6504,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3102 124),Z6588,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4159 u39 39) u103 103),(R (R Z7455 u16 16) u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z5038,Z1606,Z1606⟩,⟨(R u109 Z2319 109),Z5558,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z165,Z3456,Z6813,Z165⟩,⟨(R u88 Z1124 88),(R (R Z4338 u39 39) u103 103),Z7613,(R u88 Z1124 88)⟩,⟨Z1835,(R Z5204 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2511 113),(R (R Z5686 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3645,Z7017,Z406⟩,⟨Z1349,Z4555,Z1349,Z1349⟩,⟨Z1976,(R Z5329 u84 84),Z1976,Z1976⟩,⟨(R u124 Z2662 124),(R (R Z5831 u39 39) u103 103),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z560,Z3854,(R (R Z7303 u16 16) u80 80),Z560⟩,⟨(R u124 Z1455 124),Z4909,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,Z5425,Z2209,Z2209⟩,⟨Z2867,Z6256,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3260 u128 128),Z6660,(R u1 Z37 1)⟩,⟨Z927,Z4207,(R (R Z7477 u16 16) u80 80),Z927⟩,⟨Z1733,(R Z5082 u84 84),Z1733,Z1733⟩,⟨(R u45 Z2336 45),(R (R Z5590 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,Z6848,(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),Z4431,Z7706,(R Z1172 u24 24)⟩,⟨Z1856,Z5237,Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3712,Z7085,Z478⟩,⟨Z1368,(R (R Z4592 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u72 Z2072 72),(R Z5352 u84 84),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u62 Z2736 62),Z5992,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z586 u16 16),Z3886,Z7355,(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),(R Z4946 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2237,Z5458,Z2237,Z2237⟩,⟨Z2942,(R (R Z6316 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,Z6743,(R u65 Z69 65)⟩,⟨(R Z984 u84 84),Z4240,Z7519,(R Z984 u84 84)⟩,⟨Z1763,Z5116,Z1763,Z1763⟩,⟨(R u45 Z2398 45),Z5619,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3569,Z6875,(R u72 Z285 72)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4475,Z7742,(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u45 Z1880 45),Z5270,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2575,Z5754,Z2575,Z2575⟩⟩,⟨⟨Z504,Z3738,(R (R Z7192 u16 16) u80 80),Z504⟩,⟨Z1396,(R (R Z4631 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2151,(R Z5372 u84 84),Z2151,Z2151⟩,⟨(R Z2784 u126 126),Z6068,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4082,(R (R Z7405 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4978,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2263 u60 60),(R (R Z5487 u39 39) u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3015,Z6408,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R (R Z6786 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4284 u39 39) u84 84) u103 103),Z7550,(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z5166 u39 39) u103 103),Z1819,Z1819⟩,⟨(R (R Z2484 u80 80) u128 128),Z5656,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),Z3595,(R (R Z6944 u16 16) u80 80),(R u72 Z331 72)⟩,⟨Z1321,(R (R Z4523 u39 39) u103 103),Z7782,Z1321⟩,⟨Z1949,Z5299,Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,Z3800,Z7249,Z539⟩,⟨Z1419,Z4674,Z1419,Z1419⟩,⟨Z2179,(R (R (R Z5392 u39 39) u84 84) u103 103),Z2179,Z2179⟩,⟨(R Z2836 u103 103),Z6160,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z714,Z4119,(R (R Z7436 u16 16) u80 80),Z714⟩,⟨(R u29 Z1564 29),Z5008,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2285 124),Z5527,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3043,Z6516,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3150 93) 109),Z6608,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4164,(R (R Z7459 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5053,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2323 109),(R (R Z5562 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3463,Z6831,(R u72 Z174 72)⟩,⟨(R u88 Z1134 88),Z4351,Z7620,(R u88 Z1134 88)⟩,⟨Z1840,(R (R Z5214 u39 39) u103 103),Z1840,Z1840⟩,⟨(R u113 Z2515 113),Z5694,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3652,Z7039,(R u65 Z440 65)⟩,⟨Z1354,(R (R Z4559 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2044,(R Z5335 u84 84),Z2044,Z2044⟩,⟨(R Z2677 u84 84),Z5843,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z564,Z3868,Z7311,Z564⟩,⟨(R u29 Z1471 29),(R (R Z4913 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2213,Z5432,Z2213,Z2213⟩,⟨(R u88 Z2873 88),Z6280,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u62 Z3267 62) 64),Z6677,(R u1 Z41 1)⟩,⟨(R Z932 u84 84),Z4215,(R (R Z7483 u16 16) u80 80),(R Z932 u84 84)⟩,⟨Z1737,Z5093,Z1737,Z1737⟩,⟨(R u109 Z2356 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3527,Z6852,Z255⟩,⟨(R u88 Z1181 88),(R (R Z4440 u39 39) u103 103),Z7714,(R u88 Z1181 88)⟩,⟨Z1860,Z5248,Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z489,Z3718,Z7092,Z489⟩,⟨Z1381,Z4599,Z1381,Z1381⟩,⟨(R u72 Z2076 72),(R Z5356 u84 84),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u62 Z2749 62),Z6008,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4051,Z7364,(R Z591 u16 16)⟩,⟨(R u93 Z1493 93),Z4952,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z5467,Z2241,Z2241⟩,⟨(R u62 Z2965 62),(R (R Z6328 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z6756,Z88⟩,⟨Z991,(R Z4262 u84 84),Z7525,Z991⟩,⟨(R Z1787 u39 39),Z5127,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2420 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3575,Z6921,(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),Z4487,Z7750,(R u29 Z1255 29)⟩,⟨(R Z1920 u103 103),Z5276,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z508,Z3759,(R (R Z7197 u16 16) u80 80),Z508⟩,⟨Z1406,(R (R Z4636 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2158,(R Z5376 u84 84),Z2158,Z2158⟩,⟨Z2789,Z6080,Z2789,Z2789⟩⟩,⟨⟨(R Z617 u80 80),Z4087,(R (R Z7409 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z4983 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2269,Z5495,Z2269,Z2269⟩,⟨(R Z3023 u60 60),Z6424,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3408,(R (R Z6790 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1091,(R Z4293 u84 84),Z7558,Z1091⟩,⟨Z1823,Z5174,Z1823,Z1823⟩,⟨(R u49 Z2490 49),Z5662,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3615,Z6960,Z343⟩,⟨Z1328,Z4530,Z7797,Z1328⟩,⟨Z1956,Z5309,Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z5802,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z544,Z3816,Z7266,Z544⟩,⟨Z1427,Z4691,Z1427,Z1427⟩,⟨Z2183,(R Z5398 u84 84),Z2183,Z2183⟩,⟨Z2840,Z6192,Z2840,Z2840⟩⟩,⟨⟨(R Z721 u80 80),(R Z4128 u84 84),(R (R Z7440 u16 16) u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),Z5017,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2290,Z5535,Z2290,Z2290⟩,⟨(R u124 Z3081 124),Z6536,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3092 124),Z6556,(R u1 Z8 1)⟩,⟨(R Z748 u16 16),Z4146,(R (R Z7447 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5028,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5544,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z139,Z3432,Z6800,Z139⟩,⟨(R Z1116 u24 24),(R Z4312 u84 84),Z7592,(R Z1116 u24 24)⟩,⟨Z1828,(R Z5195 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2502 49),(R (R Z5672 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3633,Z6989,(R u72 Z386 72)⟩,⟨Z1335,Z4536,Z7818,Z1335⟩,⟨Z1967,(R Z5320 u84 84),Z1967,Z1967⟩,⟨(R Z2650 u60 60),(R (R Z5817 u39 39) u103 103),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z550,Z3842,(R (R Z7294 u16 16) u80 80),Z550⟩,⟨Z1442,Z4708,Z1442,Z1442⟩,⟨Z2188,(R Z5407 u84 84),Z2188,Z2188⟩,⟨Z2846,Z6216,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 (R Z3183 u61 61) 62),Z6632,(R u65 Z28 65)⟩,⟨Z894,Z4186,(R (R Z7466 u16 16) u80 80),Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5069,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2329,Z5572,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z185 72),Z3489,Z6839,(R u72 Z185 72)⟩,⟨Z1140,(R (R Z4390 u39 39) u103 103),Z7691,Z1140⟩,⟨Z1849,Z5224,Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z5712,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z459,Z3677,(R (R Z7074 u16 16) u80 80),Z459⟩,⟨Z1359,Z4568,Z1359,Z1359⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5343 u84 84),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2708 113),Z5960,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z573,Z3877,Z7327,Z573⟩,⟨(R u29 Z1478 29),Z4933,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2220,Z5443,Z2220,Z2220⟩,⟨(R u88 Z2885 88),(R (R Z6300 u16 16) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u62 Z3279 62) 64),(R (R Z6716 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z957,(R (R Z4224 u39 39) u103 103),Z7495,Z957⟩,⟨Z1753,Z5106,Z1753,Z1753⟩,⟨(R u109 Z2364 109),Z5607,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3536,Z6864,(R Z270 u8 8)⟩,⟨(R u88 Z1229 88),Z4454,Z7733,(R u88 Z1229 88)⟩,⟨Z1865,(R (R Z5260 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z5738,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,Z3725,Z7158,Z497⟩,⟨Z1389,Z4620,Z1389,Z1389⟩,⟨(R u109 Z2115 109),(R Z5363 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2763,Z6032,Z2763,Z2763⟩⟩,⟨⟨Z600,Z4070,Z7383,Z600⟩,⟨Z1500,Z4965,Z1500,Z1500⟩,⟨Z2247,Z5475,Z2247,Z2247⟩,⟨(R u124 Z2986 124),(R (R Z6336 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,Z6774,(R u1 Z99 1)⟩,⟨Z999,(R Z4274 u84 84),Z7534,Z999⟩,⟨Z1811,Z5147,Z1811,Z1811⟩,⟨(R u64 Z2443 64),Z5639,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z300,Z3582,(R (R Z6936 u16 16) u80 80),Z300⟩,⟨(R u93 Z1287 93),Z4511,Z7763,(R u93 Z1287 93)⟩,⟨Z1936,(R (R Z5286 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z5769,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z515,Z3773,Z7212,Z515⟩,⟨Z1411,Z4651,Z1411,Z1411⟩,⟨Z2170,(R Z5383 u84 84),Z2170,Z2170⟩,⟨Z2815,Z6120,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4094,(R (R Z7416 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z4996,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2275,Z5514,Z2275,Z2275⟩,⟨(R u124 Z3031 124),Z6444,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 Z3099 124) u128 128),Z6576,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4152,(R (R Z7451 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5032 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2316 109),Z5553,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3452,Z6810,(R Z162 u8 8)⟩,⟨Z1120,Z4328,Z7606,Z1120⟩,⟨Z1832,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2508 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3641,Z7003,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1345,Z4550,Z7827,Z1345⟩,⟨Z1973,(R Z5326 u84 84),Z1973,Z1973⟩,⟨(R Z2654 u60 60),(R (R Z5824 u39 39) u103 103),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z557,Z3848,(R (R Z7300 u16 16) u80 80),Z557⟩,⟨(R u124 Z1449 124),(R Z4905 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2197,Z5420,Z2197,Z2197⟩,⟨(R u64 Z2854 64),(R (R Z6236 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3256,Z6644,(R u65 Z32 65)⟩,⟨Z907,Z4195,(R (R Z7472 u16 16) u80 80),Z907⟩,⟨Z1712,(R Z5078 u84 84),Z1712,Z1712⟩,⟨(R u45 Z2333 45),Z5583,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,Z6843,(R u65 Z221 65)⟩,⟨Z1167,Z4424,Z7699,Z1167⟩,⟨Z1853,Z5230,Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z5719,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3707,(R (R Z7078 u16 16) u80 80),Z472⟩,⟨Z1364,Z4588,Z1364,Z1364⟩,⟨(R u72 Z2069 72),(R Z5347 u84 84),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2720 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z580,Z3883,Z7351,Z580⟩,⟨(R u93 Z1486 93),(R Z4942 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,Z5455,Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,Z6737,(R u65 Z66 65)⟩,⟨Z979,Z4235,Z7516,Z979⟩,⟨Z1760,Z5110,Z1760,Z1760⟩,⟨(R u45 Z2386 45),Z5612,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z281,Z3563,Z6870,Z281⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4467,Z7737,(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1869,Z5264,Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z5746,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z501,Z3733,Z7185,Z501⟩,⟨Z1393,(R (R Z4627 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2133,(R Z5367 u84 84),Z2133,Z2133⟩,⟨(R Z2781 u126 126),Z6052,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z607,Z4078,(R (R Z7402 u16 16) u80 80),Z607⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4973,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2255,(R (R Z5482 u39 39) u103 103),Z2255,Z2255⟩,⟨Z2999,(R (R Z6344 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,(R (R Z6783 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1009,(R Z4280 u84 84),Z7547,Z1009⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨Z2472,Z5653,Z2472,Z2472⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3591,(R (R Z6940 u16 16) u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,Z4520,Z7776,Z1307⟩,⟨Z1945,Z5293,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z5782,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,Z3795,Z7244,Z525⟩,⟨Z1415,Z4670,Z1415,Z1415⟩,⟨Z2175,(R Z5389 u84 84),Z2175,Z2175⟩,⟨Z2831,Z6144,Z2831,Z2831⟩⟩,⟨⟨(R Z694 u16 16),Z4107,(R (R Z7421 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5005,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2280 124),Z5522,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3037,Z6508,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 Z3103 124) u128 128),Z6592,(R u65 Z20 65)⟩,⟨Z776,(R (R Z4160 u39 39) u103 103),(R (R Z7456 u16 16) u80 80),Z776⟩,⟨(R (R Z1627 u16 16) u24 24),Z5041,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2320 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3458,Z6815,(R Z166 u8 8)⟩,⟨(R u88 Z1125 88),(R (R Z4340 u39 39) u103 103),Z7614,(R u88 Z1125 88)⟩,⟨Z1836,(R Z5207 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2512 113),Z5688,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,Z7019,(R u1 Z408 1)⟩,⟨Z1350,Z4556,Z1350,Z1350⟩,⟨Z2030,(R Z5330 u84 84),Z2030,Z2030⟩,⟨(R u124 Z2665 124),(R (R Z5834 u39 39) u103 103),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z561,Z3855,(R (R Z7304 u16 16) u80 80),Z561⟩,⟨(R u124 Z1458 124),Z4910,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2210,Z5426,Z2210,Z2210⟩,⟨Z2869,Z6264,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3261 u128 128),Z6664,(R u1 Z38 1)⟩,⟨Z929,Z4210,(R (R Z7479 u16 16) u80 80),Z929⟩,⟨Z1734,(R Z5083 u84 84),Z1734,Z1734⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5593,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3505,Z6849,(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),Z4434,Z7707,(R u88 Z1175 88)⟩,⟨Z1857,Z5243,Z1857,Z1857⟩,⟨(R u49 Z2528 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z483,Z3713,Z7086,Z483⟩,⟨Z1369,Z4594,Z1369,Z1369⟩,⟨Z2073,(R Z5353 u84 84),Z2073,Z2073⟩,⟨(R u62 Z2742 62),Z5996,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z3942 u39 39) u103 103),Z7356,(R Z587 u16 16)⟩,⟨(R u93 Z1490 93),(R Z4947 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2238,Z5459,Z2238,Z2238⟩,⟨Z2946,(R (R Z6320 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R (R Z6749 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z985 u84 84),Z4251,Z7520,(R Z985 u84 84)⟩,⟨Z1765,Z5117,Z1765,Z1765⟩,⟨(R u109 Z2409 109),Z5620,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3570,Z6878,(R u72 Z286 72)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z4483 u39 39) u103 103),Z7743,(R u88 (R u72 Z1247 72) 88)⟩,⟨(R Z1894 u39 39),Z5271,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2576 49),Z5756,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z505,Z3741,(R (R Z7193 u16 16) u80 80),Z505⟩,⟨Z1400,(R (R Z4632 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2152,(R Z5373 u84 84),Z2152,Z2152⟩,⟨(R Z2785 u126 126),Z6072,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4083,(R (R Z7406 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z4980,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2266 u60 60),Z5490,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3016,Z6412,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,(R (R Z6787 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R Z4286 u84 84),Z7552,(R u93 Z1076 93)⟩,⟨Z1820,(R (R Z5167 u39 39) u103 103),Z1820,Z1820⟩,⟨(R (R Z2485 u80 80) u128 128),Z5657,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),Z3596,Z6949,(R u72 Z332 72)⟩,⟨Z1322,(R (R Z4524 u39 39) u103 103),Z7783,Z1322⟩,⟨Z1950,Z5302,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,Z3811,Z7251,Z541⟩,⟨Z1421,Z4678,Z1421,Z1421⟩,⟨Z2180,(R (R (R Z5393 u39 39) u84 84) u103 103),Z2180,Z2180⟩,⟨(R Z2837 u103 103),Z6172,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z718 u80 80),Z4120,(R (R Z7437 u16 16) u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5013 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2286,Z5528,Z2286,Z2286⟩,⟨Z3044,Z6520,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3151 93) 109),Z6612,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4166,(R (R Z7461 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5057 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),(R (R Z5565 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3464,Z6832,Z176⟩,⟨(R u88 Z1135 88),Z4354,Z7623,(R u88 Z1135 88)⟩,⟨Z1845,Z5217,Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z5698,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3670,Z7054,(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4560 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2047,(R Z5336 u84 84),Z2047,Z2047⟩,⟨(R u49 Z2682 49),Z5849,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z565,Z3873,Z7313,Z565⟩,⟨(R u29 Z1473 29),Z4920,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z5434,Z2215,Z2215⟩,⟨(R u88 Z2876 88),Z6284,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u62 Z3268 62) 64),Z6680,(R u1 Z42 1)⟩,⟨(R Z933 u84 84),Z4216,(R (R Z7484 u16 16) u80 80),(R Z933 u84 84)⟩,⟨Z1749,(R (R Z5094 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u109 Z2357 109),Z5601,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z264,Z3528,Z6853,Z264⟩,⟨(R u88 Z1184 88),Z4442,Z7715,(R u88 Z1184 88)⟩,⟨Z1861,Z5249,Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z5732,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z491,Z3719,Z7096,Z491⟩,⟨Z1382,Z4603,Z1382,Z1382⟩,⟨(R Z2077 u103 103),(R Z5357 u84 84),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2750,Z6012,Z2750,Z2750⟩⟩,⟨⟨Z593,Z4055,Z7371,Z593⟩,⟨(R u93 Z1495 93),Z4953,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2242,Z5468,Z2242,Z2242⟩,⟨(R Z2970 u60 60),(R (R Z6329 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,Z6758,(R u1 Z89 1)⟩,⟨Z992,(R Z4264 u84 84),Z7526,Z992⟩,⟨(R Z1788 u39 39),Z5129,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2421 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3577,Z6930,Z290⟩,⟨(R u29 Z1266 29),Z4491,Z7751,(R u29 Z1266 29)⟩,⟨Z1924,(R (R Z5277 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u49 Z2586 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z509,Z3763,(R (R Z7198 u16 16) u80 80),Z509⟩,⟨Z1407,(R (R Z4645 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2159,(R Z5377 u84 84),Z2159,Z2159⟩,⟨Z2791,Z6084,Z2791,Z2791⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4088,(R (R Z7412 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z4986,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2271 124),Z5499,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3026 124),Z6428,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R (R Z6791 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1095,(R Z4294 u84 84),Z7580,Z1095⟩,⟨Z1824,Z5179,Z1824,Z1824⟩,⟨(R u49 Z2494 49),(R (R Z5664 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3616,Z6961,(R Z352 u103 103)⟩,⟨Z1329,Z4531,Z7798,Z1329⟩,⟨Z1957,(R Z5313 u84 84),Z1957,Z1957⟩,⟨Z2626,Z5803,Z2626,Z2626⟩⟩,⟨⟨Z545,Z3818,Z7275,Z545⟩,⟨Z1430,Z4694,Z1430,Z1430⟩,⟨Z2184,(R Z5399 u84 84),Z2184,Z2184⟩,⟨Z2841,Z6196,Z2841,Z2841⟩⟩,⟨⟨Z722,Z4131,(R (R Z7442 u16 16) u80 80),Z722⟩,⟨(R u29 Z1569 29),Z5020,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2297 45),Z5536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3082 124),Z6540,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35647 ok35647)
