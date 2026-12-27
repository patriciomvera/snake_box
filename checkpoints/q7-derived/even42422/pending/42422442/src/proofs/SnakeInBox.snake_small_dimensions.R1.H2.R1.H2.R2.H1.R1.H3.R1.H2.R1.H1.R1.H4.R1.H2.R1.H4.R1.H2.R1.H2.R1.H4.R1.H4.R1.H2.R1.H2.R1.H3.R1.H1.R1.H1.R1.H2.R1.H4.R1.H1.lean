import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s46455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 9371954913417183887446) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 6124949611188743929864) (lf 942183) (lf 942183))) (node (node (lf 1188989886728839172) (lf 3162419) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 61026049777679) (lf 94568469331996) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 698140415144149006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 82472901722126) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155209) (lf 3244399) (lf 1155209) (lf 1155209)) (node (lf 9002857884217955877012) (lf 7379508369780556333096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 1130537656955863062) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211025) (lf 8560172045895129923620) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606868) (lf 94569274638376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 7896026214343152943150) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 1071964473856475204) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 114362497499206) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200129735) (lf 891797947497889800) (lf 126458200129735) (lf 126458200129735)) (node (lf 6778560549) (lf 9002758780282980319240) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 7583686697) (lf 131951865233436) (lf 7583686697) (lf 7583686697)) (node (lf 121510062301381) (lf 1130531059349127182) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 108861181181966) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190509587) (lf 3506553) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 7896107275837910876200) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 11007123492) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 9003056033251550101540) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953313437) (lf 98967589650476) (lf 12953313437) (lf 12953313437)) (node (lf 4094009373) (lf 131953073193006) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1098987171132375110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393817) (lf 135253889826896) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 11074183301) (lf 3326223) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 2064508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 9127813128) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 8560226073697495678984) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988677) (lf 3211601) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 9371702681051725103134) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 1130511268542185492) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980517069) (lf 118757188632596) (lf 16980517069) (lf 16980517069))) (node (node (lf 954862087519248516) (lf 92369446043676) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953542185) (lf 9150548923247225389096) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 1098969578946330662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134706483601589) (lf 118758396592166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517145063557) (lf 109962840309806) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 9150548930943806783542) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 13959913552) (lf 16980353229) (lf 16980353229)) (lf 136905775456473))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 3020251149) (lf 138554572243056) (lf 3020251149) (lf 3020251149)) (node (lf 114912455614601) (lf 1130512367516958732) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 7969732107153134878732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1215997190170861578) (lf 3375457) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 101716973740197) (lf 7527046293573482151976) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 135249997512726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 819742003734659206) (lf 92369580261406) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184553) (lf 109962706092076) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311441764553) (lf 1071957876786708536) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912193109417990) (lf 117659824472116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1581121) (lf 9150548940839411433544) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1108013062084804712) (lf 53332690018385) (lf 53332690018385)) (lf 2072827)))) (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 116561118134336) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965060) (lf 1130481580922486792) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1925349) (lf 8559928836122088685576) (lf 1925349) (lf 1925349))) (node (node (lf 13490004101) (lf 3408183) (lf 13490004101) (lf 13490004101)) (node (lf 131404458746023) (lf 7084369465202851627036) (lf 131404458746023) (lf 131404458746023)) (node (lf 7181279307) (lf 1130494775464869902) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 7305649321597894688782) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114358739894408) (lf 3178869) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772698647) (lf 7379517376979811090472) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 16845553686) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194321) (lf 107763145932836) (lf 16175194321) (lf 16175194321))) (node (node (lf 8117414155484147122316) (lf 105564391079976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 9371765740242601426990) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1107993270875504708) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 134153707094086) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 116561923440716) (lf 57728185999369) (lf 57728185999369)) (node (lf 126458200121478) (lf 972862740790706184) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932933) (lf 3178821) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583834157) (lf 9298113862040845713436) (lf 7583834157) (lf 7583834157)) (node (lf 14832738501) (lf 1107970730014720014) (lf 14832738501) (lf 14832738501)) (node (lf 1958123) (lf 130851414065166) (lf 1958123) (lf 1958123))) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 9371846801737359360040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 882796796832153638) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306159701) (lf 135250937036836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1843357) (lf 112161729380396) (lf 1843357) (lf 1843357)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 13288824902) (lf 6510321693) (lf 6510321693)) (node (lf 66528440164409) (lf 134154915053656) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 1044936279962452104) (lf 136353669906516) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 1130484879725854732) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 9003056017858387312648) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758734477) (lf 3539285) (lf 13758734477) (lf 13758734477)) (node (lf 16308920467) (lf 9150404802561591132190) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 1130522263658627092) (lf 15101206733) (lf 15101206733)) (node (lf 16980418733) (lf 7305649325995941199894) (lf 16980418733) (lf 16980418733))) (node (node (lf 47832446984211) (lf 100066027552796) (lf 47832446984211) (lf 47832446984211)) (node (lf 94300641436780481776877608) (lf 9372026945722454507560) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 66526426882133) (lf 11141341222) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641205941) (lf 107764488110136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125906229436549) (lf 117659421818926) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 109964048269376) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1071975468972752984) (lf 6510338135) (lf 6510338135)) (lf 136905641238713))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 1130522263121756172) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731139051561) (lf 90169349013516) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10671480967) (lf 3490145) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447589) (lf 6641611585233067819048) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1130511268676403222) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 7969741127546529169444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419851398) (lf 100066161770526) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1116998273120780456) (lf 116559775957036) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136903762043081) (lf 1107986673805738040) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975031351) (lf 8560226106682844512324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100616656707719) (lf 138550545711156) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1099009161364930670) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072701)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 136352327729216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 1130485978969063432) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 7305586267904576503816) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3277113) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 7822284264148849655836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128656552321162) (lf 1130511268139532302) (lf 128656552321162) (lf 128656552321162)) (node (lf 128108474212521) (lf 9002749776382260445198) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 3342709) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 8855256902879259574312) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 1130511269615927332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 9076689887159191650340) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 116559507521576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 936857584546742342) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 9002983999846767853648) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 136353133035596) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1071941932593037320) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 7969876220142187741192) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155863667130412) (lf 6346436652957855711262) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1712209) (lf 698140415546802196) (lf 1712209) (lf 1712209)) (node (lf 16175161549) (lf 7305649324896429572116) (lf 16175161549) (lf 16175161549))) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 9371864816135868874792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 936839992360697894) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 107763280150566) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 8855337974269622157364) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1044949473161969744) (lf 6241755165) (lf 6241755165)) (lf 66527500640313))) (node (node (node (lf 4764803079) (lf 3440925) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 131955757547606) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 738667312957390860) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 6051198665889813790732) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 3178841) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412501) (lf 7822338308443889827870) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 1130534358286712852) (lf 16174948553) (lf 16174948553)) (node (lf 1135039063198040236) (lf 7305658333195195957270) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 10256777044238822162438) (lf 1277980) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974313) (lf 7379481350381815316524) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332425) (lf 891813891691561016) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664330421) (lf 9076734934150581715000) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026919682631049348) (lf 138550143057966) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575599) (lf 131954281152576) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1108004265991782488) (lf 6376054815) (lf 6376054815)) (lf 1121531563521933496))) (node (node (node (lf 13356032135) (lf 3260711) (lf 13356032135) (lf 13356032135)) (node (lf 3154468903) (lf 9297870667660967264284) (lf 3154468903) (lf 3154468903)) (node (lf 119310502109321) (lf 1130534357749841932) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 108861046964236) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96217938911367) (lf 3178857) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7527055300772736909352) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 1130517865746268182) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372026984762366017710) (lf 7231952429390097743908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 136350985551916) (lf 1564861) (lf 1564861)) (node (lf 136904298930377) (lf 891820488761327684) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672243) (lf 9002983993249698086980) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755716) (lf 138552693194836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101321433) (lf 15973179502) (lf 15101321433) (lf 15101321433)) (lf 1139548161054572732)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 1638472) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504451858438) (lf 828747552714588168) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3522875) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 109961632350236) (lf 3154485289) (lf 3154485289)) (node (lf 14027432139) (lf 1130517865209397262) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 8560036925811680657422) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3342711) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9371810772940340330536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 1044925283906158628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 8781623046772594769956) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579351) (lf 136350717116456) (lf 14966579351) (lf 14966579351)) (node (lf 8389140541) (lf 9298077843139431333934) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1044943975603830854) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 9076843033735778336848) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 1753174) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 1107970729612066824) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 7969885227341442498568) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472331) (lf 3260743) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 7527028273677414498334) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1130494775867523092) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772262573) (lf 91269397528596) (lf 15772262573) (lf 15772262573))) (node (node (lf 954848892909928580) (lf 3441023) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 136350717116456) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571270) (lf 1044926383417786406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641320661) (lf 8560226090190170095654) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348927599102173188) (lf 139649520484396) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1098992668690514000) (lf 16980386013) (lf 16980386013)) (lf 13872496542763149099064))) (node (node (node (lf 2617434119) (lf 3408159) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 131956428636256) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 1130504670935449612) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 3359067) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 9371909846634584522782) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1130538756333289492) (lf 14430150867) (lf 14430150867)) (node (lf 1135039062795190444) (lf 108861718052886) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 100615985488007) (lf 131951865233436) (lf 100615985488007) (lf 100615985488007)) (node (lf 136901614297257) (lf 9371765739143089799212) (lf 136901614297257) (lf 136901614297257)) (node (lf 12691900407449987498068) (lf 972878684984377400) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9298276040563618382004) (lf 127555697705016) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10846928735012546469894) (lf 109963242962996) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325175) (lf 112163608428616) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1071984265065775208) (lf 17114587351) (lf 17114587351)) (lf 1121530463204868280))) (node (node (node (lf 1188989884648439812) (lf 3178801) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154436111) (lf 92369446043676) (lf 3154436111) (lf 3154436111)) (node (lf 128107132035209) (lf 1130538755796418572) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 118756651761676) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026924173) (lf 3309929) (lf 14026924173) (lf 14026924173)) (node (lf 6936804533563976614036) (lf 8855220874082240544808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 1130531059885998102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 8781478931584518651940) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 9372080991117006307372) (lf 2056381) (lf 2056381)) (node (lf 1117015867454570696) (lf 972885282054144068) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672215) (lf 130855037943876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1035927981531660455) (lf 123157516910646) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907840344261) (lf 139652339056726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764496) (lf 16375832692) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14093884496544902398014))))) (node (node (node (node (node (lf 90117) (lf 1148555360443678910) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 109964048269376) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289221) (lf 108862054031430) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 8559919828922833928200) (lf 942187) (lf 942187))) (node (node (lf 11342520455) (lf 3195187) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 9150359765465805717532) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 1130485979371716622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 6125057700878335901710) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026907785) (lf 3285391) (lf 14026907785) (lf 14026907785)) (node (lf 9002857885867424645268) (lf 7822230227550390878248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 1107970730551590934) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584161873) (lf 8781532974780047196196) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164998020038606860) (lf 95668786282536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1130534361507938372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 8560262136579375169606) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 3825541129) (lf 138551887888456) (lf 3825541129) (lf 3825541129)) (node (lf 117661167575174) (lf 1130512367248523272) (lf 117661167575174) (lf 117661167575174)) (node (lf 1908965) (lf 91268592222216) (lf 1908965) (lf 1908965))) (node (node (lf 24740957888523) (lf 3506497) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583834159) (lf 136349911810076) (lf 7583834159) (lf 7583834159)) (node (lf 14027432133) (lf 1071941932995690510) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579047833768) (lf 114358739402766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 8855337967672552390696) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 16845668388) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 9076843009546522525732) (lf 16309182643) (lf 16309182643))) (node (node (lf 1581215) (lf 100067101294636) (lf 1581215) (lf 1581215)) (node (lf 8389107757) (lf 136351119769646) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130537660177088582) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 9003056061838852423768) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 2080894) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 16845438984) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 114358336749576) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472325) (lf 3244369) (lf 13758472325) (lf 13758472325)) (node (lf 16308936883) (lf 7379481342685233922078) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579145) (lf 891797948303196180) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980517037) (lf 127553281785876) (lf 16980517037) (lf 16980517037))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 9298122875837170237480) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 1130537658029604902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 9003056034351061729318) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125906229469349) (lf 112161863598126) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 9298122883533751631926) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 16846028880) (lf 14832738461) (lf 14832738461)) (lf 136905775456441))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 139654083887216) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906183) (lf 936833944040112140) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841))) (node (node (lf 1215997190170861574) (lf 3408225) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 101716973740181) (lf 94569274638376) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 828747553654112278) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 6789149506826970382372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963857191810515078) (lf 94568603549726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864792845495992488) (lf 7822320301741961707564) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 136903762043093) (lf 1130534360702631992) (lf 136903762043093) (lf 136903762043093)) (node (lf 69827109511255) (lf 8560181070686570725444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575929) (lf 9298122893429356281928) (lf 4362575929) (lf 4362575929)) (node (lf 53332555800657) (lf 1130538761970434152) (lf 53332555800657) (lf 53332555800657)) (lf 2089211)))) (node (node (node (node (lf 155659) (lf 3162371) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 117660629778496) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 698139315229851656) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990885) (lf 78074452492296) (lf 1990885) (lf 1990885))) (node (node (lf 13490266249) (lf 3424567) (lf 13490266249) (lf 13490266249)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 828747553117241358) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388489) (lf 7969732108252646506510) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3195253) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 7527091329569755938856) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 747687708499165220) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 7969885242734605287460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 7527172397661583638574) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 135253218738246) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 117661435084876) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 1130522262853320712) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 101164197019656) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834153) (lf 9150548916650155622428) (lf 7583834153) (lf 7583834153)) (node (lf 121509793800333) (lf 1130538755930636302) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925291) (lf 6125057704176870785044) (lf 1925291) (lf 1925291))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 7822338313941447966760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1130511269750145062) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415221) (lf 7231952430489609371686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15101075613) (lf 1409068) (lf 15101075613) (lf 15101075613)) (node (lf 16980123837) (lf 9150404814656219037748) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 16845946950) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077785) (lf 135254426697816) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1006706695) (lf 3326231) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 698140415009931276) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 9371765731446508404766) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1044920335634071572) (lf 16174948557) (lf 16174948557)) (node (lf 15369609389) (lf 7969732112650693017622) (lf 15369609389) (lf 15369609389))) (node (node (lf 47830836371463) (lf 105563585773596) (lf 47830836371463) (lf 47830836371463)) (node (lf 11511308765289750364200) (lf 9372062974519473537064) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348809) (lf 16845684774) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641074869) (lf 108863999754296) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1026919682631073957) (lf 123156980039726) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8523341871) (lf 9150485886046581620800) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1130534362850115672) (lf 8523620447) (lf 8523620447)) (lf 136905641107641))) (node (node (node (lf 13355835527) (lf 3162407) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 6346391615862070296604) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 1044920335097200652) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 8560036924712169029644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 6715398561528040243240) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 891797948437413910) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203773485231) (lf 8560036937906308562980) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026205551422750854) (lf 105563719991326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1116998273120764072) (lf 117659287601196) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 123709622493385) (lf 1130538758749208632) (lf 123709622493385) (lf 123709622493385)) (node (lf 113039213253971786519461942) (lf 9002947964452679057476) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 127005875314855) (lf 139650057355316) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1130537662861443182) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1711436586065756252)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 138551351017536) (lf 57728185999399) (lf 57728185999399)) (node (lf 1468229559387750471) (lf 738675560167014408) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 133056612319460) (lf 82472499068936) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 2885787659) (lf 3359035) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 7896071240443822080028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 891797947900542990) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 9076536752677232869390) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3162487) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9150404808059149271080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 891802896575283236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 108862657576996) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 117659019165736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 9371846805035894243374) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 1130517868967493702) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 9076770976141740277840) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 138552156323916) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1130534357481406472) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121271134789636) (lf 3162439) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1369155863667130408) (lf 6420223629252828135454) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 53331750395977) (lf 1130485979774369812) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175161517) (lf 8560027921910960783380) (lf 16175161517) (lf 16175161517))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 116559507521576) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1130517866820010022) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 8560181054193896308774) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 131952938975276) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 9150485879449511854132) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1130531063778312272) (lf 8389369885) (lf 8389369885)) (lf 13872496543863466164280))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 136353804124246) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 6051207673089068548108) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3211609) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 9371864810638310735902) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079633) (lf 1098963531162615828) (lf 16175079633) (lf 16175079633)) (node (lf 1080992568731861164) (lf 91269531746326) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 100615985488019) (lf 116558702215196) (lf 100615985488019) (lf 100615985488019)) (node (lf 136901614297269) (lf 95669054717996) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 1130512370469748792) (lf 66526963769429) (lf 66526963769429)) (node (lf 134705544077493) (lf 114361557975096) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 139649654702126) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 136352327729216) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 1130538760896692312) (lf 8523603999) (lf 8523603999)) (lf 1121531563521802424))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154468879) (lf 6420223628153316507676) (lf 3154468879) (lf 3154468879)) (node (lf 128106595131529) (lf 1098963530625744908) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 7969930265536739541004) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 783713206178758790) (lf 3211625) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 95668786282536) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 972862741730230294) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 7305739405685070168100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286299) (lf 116558836432926) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 138550008840236) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638600) (lf 1130512371275055172) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905775538391) (lf 118760409858116) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005338427527) (lf 1490998) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940565910847266820) (lf 139652204838996) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101321425) (lf 16846274670) (lf 15101321425) (lf 15101321425)) (lf 2089087)))) (node (node (node (node (lf 80273610948740) (lf 3326211) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046766629) (lf 116561655005256) (lf 7046766629) (lf 7046766629)) (node (lf 1468229559387742214) (lf 1130504670667014152) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7047258149) (lf 7231871349203642138632) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 4362461229) (lf 7822338307344378200092) (lf 4362461229) (lf 4362461229)) (node (lf 13758980293) (lf 972862741193359374) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579048063176) (lf 91268994875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7527172394363048755240) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1071946881670430756) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 9076770951952484466724) (lf 16443662547) (lf 16443662547))) (node (node (lf 122606218043535) (lf 138549740404776) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074925) (lf 116559910174766) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1130531063107223622) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 127557308317776) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 1835104) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 1130538755527983112) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 8560181037701221892104) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3293511) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691405331) (lf 92369580261406) (lf 3691405331) (lf 3691405331)) (node (lf 1513271052884082760) (lf 828747553519894548) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16980517093) (lf 101165002326036) (lf 16980517093) (lf 16980517093))) (node (node (lf 954862087519248530) (lf 3506559) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558569) (lf 138549740404776) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641320629) (lf 114360350015526) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517413531813) (lf 98967723868206) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 9150485880549023481910) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1130537660848177232) (lf 14832804045) (lf 14832804045)) (lf 136905775554793))) (node (node (node (lf 4764917767) (lf 3440927) (lf 4764917767) (lf 4764917767)) (node (lf 1053937981860438154) (lf 138553498501216) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 110514274869385) (lf 882790748511567884) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 3391835) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 6420241649148895789096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 16845537300) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 114359276273686) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 136349911810076) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 105564659515436) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691900403601495457864) (lf 1130522266074546232) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9150688575524852891828) (lf 130854232637496) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10847144912193109426215) (lf 112162266251316) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12819226783) (lf 117661166649416) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1130534363923857512) (lf 14967038111) (lf 14967038111)) (lf 1024123))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468967) (lf 9371702679952213475356) (lf 7449468967) (lf 7449468967)) (node (lf 128107668906121) (lf 10403020812) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 134149814779916) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171593) (lf 3342697) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424759972) (lf 9371729708147047514152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 1071941933532561430) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 101166076067876) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 136350046027806) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 7527082325669036064814) (lf 1564851) (lf 1564851)) (node (lf 1117015867454554312) (lf 1130522266879852612) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204444672183) (lf 134153572876356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1035923583082487942) (lf 131953610063926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342661) (lf 138554572243056) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 16846323828) (lf 843877) (lf 843877)) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 155653) (lf 1148555360443547838) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 112163071557696) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840311429) (lf 698134917183275016) (lf 125907840311429) (lf 125907840311429)) (node (lf 1594336947366314084) (lf 76974940848136) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 13490004103) (lf 3391797) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 9297933718055750565916) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 738675560569667598) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 6789140487533087719438) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1712269) (lf 3342703) (lf 1712269) (lf 1712269)) (node (lf 1499191) (lf 9150395800859894513704) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1130538756467507222) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662138960) (lf 9002893903664964468772) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10537312397) (lf 98967321215016) (lf 10537312397) (lf 10537312397)) (node (lf 1466523) (lf 8855256906177794457646) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1098986071620747332) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 118760544075846) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 7046897705) (lf 139651399532616) (lf 7046897705) (lf 7046897705)) (node (lf 126457260597382) (lf 936833943771676680) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443580645) (lf 7231952413996934955016) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3522881) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362444841) (lf 138548935098396) (lf 4362444841) (lf 4362444841)) (node (lf 114912724033677) (lf 1130534357884059662) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 8781623034677966864398) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 9150485872852442087464) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 828753601303609382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 127554355527716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843359) (lf 105564659515436) (lf 1843359) (lf 1843359)) (node (lf 8389107741) (lf 8855392014166615818286) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1107994370387132486) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295513) (lf 127557845188696) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 698136016963354636) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 8560262102494514708488) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611119757) (lf 3391829) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 1130512368053829652) (lf 14027432137) (lf 14027432137)) (node (lf 16174915757) (lf 134150351650836) (lf 16174915757) (lf 16174915757))) (node (node (lf 30238650327059) (lf 95667980976156) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279119913) (lf 9371909852132142661672) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1107976778201088038) (lf 1777753) (lf 1777753)) (node (lf 139104933028021) (lf 127554489745446) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413499013) (lf 1425454) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 9371909859828724056118) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 1044953871208480856) (lf 16980353181) (lf 16980353181)) (lf 136905775325369))) (node (node (node (lf 13355786375) (lf 3260709) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 138555109113976) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 1130517865075179532) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227529) (lf 8781388846397831544844) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480971) (lf 3440993) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025331) (lf 9297933724652820332584) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089988771796639890) (lf 1130504671606538262) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140203907735783) (lf 7231871364596804927524) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386419851410) (lf 95668115193886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1116998273120780468) (lf 9150485875051465343020) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709622509769) (lf 1098979474550980664) (lf 123709622509769) (lf 123709622509769)) (node (lf 69827109511223) (lf 108864805060676) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96218610196615) (lf 131953475846196) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047702584) (lf 9150666034429723279432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 15570526312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2056435)))) (node (node (node (node (lf 1161938600137375748) (lf 3187075) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2751782921) (lf 123158187999296) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276696404100) (lf 1130484879457419272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351))) (node (node (lf 900812293645844612) (lf 3178809) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780147877691534) (lf 9297978754052024352796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 1130504671069667342) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 8560027918612425900046) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3277173) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 100066832859176) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175145169) (lf 8560181053094384680996) (lf 16175145169) (lf 16175145169))) (node (node (lf 10551816850382935736334) (lf 112161460944936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 109962840309806) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 13154607172) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 8560262142076933308496) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3227913) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 123158993305676) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 1044920334828765192) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876165) (lf 7305793433487435923464) (lf 1876165) (lf 1876165))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474180087848) (lf 9298122869240100470812) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 13758931085) (lf 10403037198) (lf 13758931085) (lf 13758931085)) (node (lf 16040943787) (lf 6789140490831622602772) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 7896125290236420390952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 891803996086911014) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867093) (lf 8560118003799113007142) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843393) (lf 116559775957036) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 7527172400960118521908) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 972891879123910736) (lf 6241820701) (lf 6241820701)) (lf 66528306077753))) (node (node (node (lf 1543577607) (lf 3375389) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 139652204838996) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 738667307118845964) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 130851011411976) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3424599) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 9150449838557864919070) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 1130531059751780372) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980222125) (lf 8560027923010472411158) (lf 16980222125) (lf 16980222125))) (node (node (lf 47832447049751) (lf 109961632350236) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511308769138242388008) (lf 9372080988917983051816) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526963769431) (lf 882806692436803640) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664461525) (lf 7969930289725995352120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1026915284316102788) (lf 131953073193006) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8523341855) (lf 9371846814931498893376) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 1098997066737025112) (lf 6510338079) (lf 6510338079)) (lf 136904835801273))) (node (node (node (lf 11208417415) (lf 3211559) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 7084261378811794538524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 1130531059214909452) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 91268860657676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745353871) (lf 3539297) (lf 11745353871) (lf 11745353871)) (node (lf 134702859493557) (lf 7084333443002902364200) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 1130512368188047382) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 9002758795676143108132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 109961766567966) (lf 1269787) (lf 1269787)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 136904298930389) (lf 12349300792) (lf 136904298930389) (lf 136904298930389)) (node (lf 113038991888536552793096246) (lf 114362363281476) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127004935774343) (lf 105565330604086) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940565911115726917) (lf 117661971955796) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1585320401457315920) (lf 1108016360619688046) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675216444)))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 139650862661696) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762355195910) (lf 747682759421771784) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1876069) (lf 9002749773083725561864) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3391803) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 1130512367651176462) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 90169483231246) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 9297978760649094119464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 1130512369127571492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 114360215797796) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 123156577386536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 7822338317239982850094) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 972886381565771846) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 118761215164496) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 139651667968076) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 1098963530357309448) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 107761266884616) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246859) (lf 3211591) (lf 10537246859) (lf 10537246859)) (node (lf 1369155863667114024) (lf 6715371534432717832222) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 62127843418185) (lf 738675560972320788) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980467917) (lf 9076536755975767752724) (lf 16980467917) (lf 16980467917))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 117659019165736) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 972868789379727398) (lf 135804653068439) (lf 135804653068439)) (node (lf 112434528969722038816768052) (lf 108862791794726) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10773132750418941878276) (lf 136350985551916) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1071971070926241872) (lf 15101305045) (lf 15101305045)) (lf 13872496543863466033208))) (node (node (node (lf 2617368583) (lf 3522845) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 138552827412566) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 1130494775330652172) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 82472767504396) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3277145) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653896) (lf 1130537656821645332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1135039063197843628) (lf 101165136543766) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719529) (lf 7896017206044386557996) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526426865737) (lf 936849887965347896) (lf 66526426865737) (lf 66526426865737)) (node (lf 9298276040563618513108) (lf 8560262128882793775160) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30239724216359) (lf 100067638165556) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 14496784472) (lf 15101321431) (lf 15101321431)) (lf 9187586568371679461560))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 7379454319987958022172) (lf 7449468971) (lf 7449468971)) (node (lf 128107668971721) (lf 1130537656284774412) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 114358605185036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722761) (lf 3228009) (lf 9597722761) (lf 9597722761)) (node (lf 103915996881045) (lf 7822203205952626606120) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 1130522263792844822) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374702) (lf 7969822192339821985828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1302683) (lf 117658348077086) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 9371900847131911159852) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570708) (lf 936856485035114564) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775538359) (lf 9003056050843736145988) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005875298439) (lf 116560447045686) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940565911115702276) (lf 131955757547606) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101305049) (lf 1108019659154571380) (lf 15101305049) (lf 15101305049)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 117661166649416) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 882790748243132424) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 7305658325498614562824) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 9298077833243826683932) (lf 7583686701) (lf 7583686701)) (node (lf 112713566560397) (lf 1130522263255973902) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 101164599672846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 109962437656616) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1098968479434702884) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 139649252048936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 117659421818926) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1071965573368102982) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 130855843250256) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 1966192) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 9127026696) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 108860778528776) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920813158069854226) (lf 9150341752166807830558) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1513271053890756684) (lf 1130504671472320532) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16175112397) (lf 108861583835156) (lf 16175112397) (lf 16175112397))) (node (node (lf 954862087049461892) (lf 3539327) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 139649252048936) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571222) (lf 1071947981182058534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 8560262118987189125158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95119098552453) (lf 100067235512366) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 123157516910646) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1107999867945271376) (lf 16980353237) (lf 16980353237)) (lf 136905775554777))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (node (lf 119311039013063) (lf 1130511268005314572) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215988393071165446) (lf 3490139) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93091568025198314593337380) (lf 6641602578033813061672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 738675561106538518) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 118757322850326) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 138548935098396) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184565) (lf 9298023798844391161900) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449987481672) (lf 1044936279022436408) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9298262528114529304756) (lf 134152767569976) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144907794660253702) (lf 1474612) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17114325167) (lf 131954818023496) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 1099005862830047336) (lf 17114587295) (lf 17114587295)) (lf 1040507))) (node (node (node (lf 9740205152082650513412) (lf 3244337) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 7084324429206577840156) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443769540) (lf 16845471756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 6051198666989325418510) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026924169) (lf 3391851) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759956) (lf 6715425583125804515368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130534358420930582) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856913489) (lf 7305793448880598712356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537050976269) (lf 138549069316126) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564843) (lf 7379517380278345973806) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 136905775440087) (lf 7969930297422576746566) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1035927981128999046) (lf 136351656640566) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377215173) (lf 139654083887216) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 16510050422) (lf 876645) (lf 876645)) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 1572928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276964864197) (lf 1130480481410842632) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892581) (lf 6124958618387998687240) (lf 1892581) (lf 1892581))) (node (node (lf 11342520453) (lf 3424565) (lf 11342520453) (lf 11342520453)) (node (lf 105015105872015) (lf 9371720694350722990108) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 747682759824424974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 7231862345302922264590) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1712265) (lf 3457393) (lf 1712265) (lf 1712265)) (node (lf 31339772796951) (lf 9297969753449839362088) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771093) (lf 10403102742) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 9076680879959936892964) (lf 16175194345) (lf 16175194345))) (node (node (lf 12684861589) (lf 100066832859176) (lf 12684861589) (lf 12684861589)) (node (lf 2056371) (lf 9150404811357684154414) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1130537660042870852) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 127556637229126) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 1671244) (lf 7046766601) (lf 7046766601)) (node (lf 1035945575462789254) (lf 1130517864806744072) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241477) (lf 7969822176946659196936) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888517) (lf 3547567) (lf 24740957888517) (lf 24740957888517)) (node (lf 7583670313) (lf 139648446742556) (lf 7583670313) (lf 7583670313)) (node (lf 14027432077) (lf 1098963530759962638) (lf 14027432077) (lf 14027432077)) (node (lf 13355992209000575352874) (lf 118756785979406) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 9298059825442386935848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1130504672680280102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 9076870031144286797860) (lf 2007157) (lf 2007157))) (node (node (lf 1581213) (lf 109962706092076) (lf 1581213) (lf 1581213)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1130538759688732742) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 130856380121176) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962468488) (lf 131955623329876) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 698139315498287116) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 118756383326216) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758603405) (lf 3424597) (lf 13758603405) (lf 13758603405)) (node (lf 16308953267) (lf 7084369466302363254814) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 936833944576983060) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980418765) (lf 7231862349700968775702) (lf 16980418765) (lf 16980418765))) (node (node (lf 47830836371475) (lf 98966515908636) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023593) (lf 9150666016837537234984) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348821) (lf 1130538757541249062) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205973) (lf 130853024677926) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125906229502117) (lf 116559910174766) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 9150666024534118629430) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1130531064315183192) (lf 1826911) (lf 1826911)) (lf 136905641238745))) (node (node (node (lf 10134610055) (lf 3309861) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 972862741059141644) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738633) (lf 9076536751577721241612) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 9371720700947792756776) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 882790749182656534) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 7305658340891777351716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870385950048390) (lf 98966650126366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116994424628740264) (lf 112161729380396) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930391) (lf 1130537659237564472) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440148023) (lf 7969930296323065118788) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005338443943) (lf 136351522422836) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 131955086458956) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 16846225512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2056427)))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 131954281152576) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276964839556) (lf 698140414741495816) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990887) (lf 6124994647185017716744) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3211577) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 9371765730346996776988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 882790748645785614) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 8781388847497343172622) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422740499) (lf 3309941) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258007) (lf 7896026211044618059816) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 882795697320525860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124957392) (lf 9002902910864219226148) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10551960965571011592206) (lf 1376296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 7896107279136445759534) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 16845930564) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 8781623070961850581072) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 131955086458956) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 1130531058946473992) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876133) (lf 7674728314962298044424) (lf 1876133) (lf 1876133))) (node (node (lf 9887797112474035109892) (lf 3293509) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155862459154472) (lf 9298275991627431346204) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8117504253868195217548) (lf 16845488142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517099) (lf 7231862348601457147924) (lf 16980517099) (lf 16980517099))) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 9298077839840896450600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 101166210285606) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 123158188507292) (lf 117659287601196) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 7896107282434980642868) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130522267685158992) (lf 8389369933) (lf 8389369933)) (lf 66528305946681))) (node (node (node (lf 2617319431) (lf 3391773) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783114616842) (lf 123159664394326) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933703852041) (lf 738675560435449868) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3490135) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 1071941933398343700) (lf 15101206729) (lf 15101206729)) (node (lf 1135039063198040268) (lf 90170020102166) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 10256632915856606773254) (lf 112160655638556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 6641611587432091074604) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 1130511270958104632) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664461493) (lf 8560226100085774745656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682362613892) (lf 136351119769646) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1130537661385048152) (lf 8523604055) (lf 8523604055)) (lf 1121531563521933528))) (node (node (node (lf 13355901063) (lf 3227943) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 1071941932861472780) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 7379481348182792060968) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 936833944711200790) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374758) (lf 91270471270436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 237595) (lf 112160789856286) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 131952938975276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762026697) (lf 16845832248) (lf 136903762026697) (lf 136903762026697)) (node (lf 113039213253971785714155574) (lf 8560262135479863541828) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 100617059360903) (lf 109963377180726) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918762827780) (lf 131955623329876) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1585320401323098192) (lf 1130538762373087342) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1711436586065559612)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 112163608428616) (lf 3825541157) (lf 3825541157)) (node (lf 1468229558448218118) (lf 1130494775062216712) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7852597349) (lf 90169080578056) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3506491) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 7527172387765978988572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 936833944174329870) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 7969741115451901263886) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013723795) (lf 3277175) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7379562412976084877352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 972867689868099620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896979) (lf 8560262117887677497380) (lf 7986896979) (lf 7986896979))) (node (node (lf 10671546511) (lf 131952670539816) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 8855355985369596788782) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1130522267014070342) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 9003056057440805912656) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 1736788) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1130537656016338952) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 3227975) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 7084306415907579953182) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 747682760227078164) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980467885) (lf 90169885884436) (lf 16980467885) (lf 16980467885))) (node (node (lf 810733704834072708) (lf 3408255) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813353) (lf 131952670539816) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1130522264866586662) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 7969930279830390702118) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10773348923201055662084) (lf 138550008840236) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16980091037) (lf 109963377180726) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (lf 13872496543862660726840))) (node (node (node (lf 4764852231) (lf 3359007) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 139652339056726) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 828747552983023628) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 6125057699778824273932) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 3342681) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 136350046027806) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1107970730417373204) (lf 5839167571) (lf 5839167571)) (node (lf 1135035764260307116) (lf 107762206408726) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 9297969755648862617644) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 1130517868027969592) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040563618513076) (lf 118759604551736) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30239724199943) (lf 105565196386356) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 9372081002112122585152) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 16846094424) (lf 17114603743) (lf 17114603743)) (lf 1121531562716496056))) (node (node (node (lf 1188972292462395396) (lf 3162411) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228243495) (lf 7527028272577902870556) (lf 4228243495) (lf 4228243495)) (node (lf 119311039013001) (lf 1107970729880502284) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751456828358694338600) (lf 8560262104693537964044) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171597) (lf 3260777) (lf 1171597) (lf 1171597)) (node (lf 134702322458773) (lf 7895990182247599030312) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1044920335768289302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341934) (lf 8560118002699601379364) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 9372062976718496792620) (lf 1548443) (lf 1548443)) (node (lf 1117012018962530504) (lf 1130517868833275972) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204444672231) (lf 127556503011396) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 819750800968704134) (lf 117659958689846) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747322053) (lf 136353804124246) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 1130538762775740532) (lf 15101272273) (lf 15101272273)) (lf 14093884496544902529086)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 131954818023496) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 1130511267736879112) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461225) (lf 116558702215196) (lf 4362461225) (lf 4362461225)) (node (lf 13758980237) (lf 1044920335231418382) (lf 13758980237) (lf 13758980237)) (node (lf 8855486620552901755048) (lf 107761669537806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 7822320299542938452008) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1107975678689460260) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 8781695104366632828964) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302685) (lf 95669054717996) (lf 1302685) (lf 1302685)) (node (lf 8389107765) (lf 123156980039726) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1130534361642156102) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 134154378182736) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 13221601413) (lf 13221601413)) (node (lf 828755251310133384) (lf 2031736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 10402988040) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 7969930263337716285448) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 3178833) (lf 10537246853) (lf 10537246853)) (node (lf 12282405043) (lf 9297915704756752678942) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756680) (lf 882790749048438804) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175112365) (lf 114359142055956) (lf 16175112365) (lf 16175112365))) (node (node (lf 7822230220957683957892) (lf 86871887822876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136297) (lf 8855401018067335692328) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076770979996205891734) (lf 1130534359494672422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576181) (lf 8781623047872106397734) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905692598437) (lf 105564793733166) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 131953610063926) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1130538760359821392) (lf 14832803997) (lf 14832803997)) (lf 136905775554745))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9597689991) (lf 9597689991)) (node (lf 3020251173) (lf 136355548954736) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035271) (lf 891797947766325260) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997189164187654) (lf 3318163) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593337364) (lf 7379472340983537303592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995246) (lf 127553416003606) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145159) (lf 139648446742556) (lf 118209782145159) (lf 118209782145159)) (node (lf 136901614280873) (lf 7527172396562072010796) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509781) (lf 1130531062167699512) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298276040562678857908) (lf 7674737355146901635140) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10847144912192706764806) (lf 116560312827956) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 17114325151) (lf 7896161336625625464904) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297)) (lf 1007723))) (node (node (node (lf 1188989886728839174) (lf 3309873) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 61026049810447) (lf 7379472334386467536924) (lf 61026049810447) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 698139315632504846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 6051207674188580175886) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1712271) (lf 3162479) (lf 1712271) (lf 1712271)) (node (lf 9002839869819446395028) (lf 7084360464600666636328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1098963531296833558) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211049) (lf 7969876235535350530084) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164980977407000588) (lf 139648580960286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 1130531062973005892) (lf 761939) (lf 761939)) (node (lf 136905775440055) (lf 8560226107782356140102) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111478853765) (lf 139654889193596) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 16846340214) (lf 942181) (lf 942181)) (lf 140204310388959))))))
set_option maxRecDepth 524288 in
private def p46455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c8aac5050271454e80188b4a2a3237c439514f8caa1e6c8a6c6110df1452e8a38676a293105c8a3d09311e1451613d81dca28718443aa51418c3a13b41f9513f8f261bac309454188b6426229fc53f0b1e150289ec071203944ee26c853ca2731c643188612a26f13bc1f951358c62140c84d51338622442a898c89b11f619ca72fc023003e397a897c51f143944b63238523083144ae87a912980a2449e47c807d1063237c418512580c20232197c65b00ca109a196c32d06f60cba891c6250f8e1a82890c6250f921a8288fc0530122003288ec26f0de9446e185821303be42c433c5119900a1be288bc0db222b21bc889c915107d44462958426a21f004c0078160a21b003c0b1510b8c7e01640ef51098e321efc3cb5107821a0c240ef910582a2440e438884992062122880c06b08490c0e0e0813505ff0c0c1b982fea1ff05c43ee85cb079a1fe47d88190a00301c480050fd8a52108287dc46b0c4e1a6a5abc39907260e545ab41698b1616141ec880482cb05a400b8164a1f31dec828475f86821d7a87bc337068227b23afc9e7068e275a3acc111026d1b663af860b0eb11b5636c86090da943d631e8676a1e718d40e850f189fe1682877c7190ead43b63188756a1d725ac4b3833512d143a61ea8326a1cf04440b150e5913623ea871c1110279438609982fc8f331c643ad47958f2a183c3cc50df8cba07fa86ec3d12025436e49e889986de229c44c50d9862e24e4445c91f1115435e3b38763140143563c98791064a14ea869c4db0e49242e492890aa1a3094c00d50ab80a242aa867c30b03bd433613786f2a197192c20b50c980ba1062863c865121b240c48650c5857e0e3a861c377071209b2860c6590c253cce02780511e6542fe37b8828a12b10e484a50bd8462196403181faa17701ec430c8612173249441550b791ea21f648a887ca16b19d4859c1dd21631bdc47850af924621e284ad095214a01ea856d093117d42ae20b90a980f6429e45990a5924620a2851c451086e308a850c2510519427e3968b02a13b13dc49688c7923e231a84dc471213300e420650978c261f9438f85a0a12b21ac45981df0ece1062494c64d0d39207e494881f11c617a23f5c5b30fd524761cb83e49043208448e5093924622ca848c58d0b3e12ba847c30b1611423614686f2a117150c2bb471b8fca1c6a844c61908860fc238dc71b0b41421e169861b005a06e2842c619088e19da841c34b10d6248c44650818ea21fc283fc111027141f62ee83df100d41ee2dd83f7095d41e63f185d90f1a201283bc7e30ee2201283ac74d0e7a184a839c7dd0ec61fd2838c3a30fdd41be47488eb114541b63f183d3100d149629288cd10b541ae0b785e909e20602834c7e10fe21c643158612827704ec0098140a0cf00dc31982f1046e073a408c00d1022203a82fc06f20bd41963f18771100a163c39250638bd61fec830c93311c1417e29b865b085141761ee8808a0b7189c20350598c5208bc34f5057863e08cc0fe50558dfe18e433c50538c3606da828c3d910051426294842689fb13f428485a0a09f0b1c1c7504d8e961f527ccc45f1f2719442134f51857e0ca27a7c04302793d367c98f4d1e9e1e947a84f939f263e343d48f989f271ec43d38f92a09740dc4475049924623c2823c11102cd20263f188089123240c4485045808a006a821c4d90b41410622c902a921f094413648ff924623fa40cc819121d40fe6528ca30b4140f681b88f2a07718d4022840aa073237c4575037924a218281ac7190f2d40ce1658364a0630cd44c2502f8a561174211502d88be40ae3288424a05314ac22e84269ff713bc50d486982260e3a40ec81d10d1027e0bc809e91ab240c46a48579ff6215a813c65f051d405e80b8856a04b1b6c14950238c5e1b4a3f5c7db0fd5408635486eea03f1f8c0ff86590cba202280ec65f0849406e32e81fca03304440b05017926a238280ac1310256006a809c251052540462dd8510a01f3ff42f5500d8cbe10a2805c65f03fd40262db84c1095d401e26c85169073245441c48439206210a802c5b7095d400e49288aaa003197c0fe48cb926a232a7ffc80d11c53ff67db88e29ff724d449348cf91d6233a466c82111993fe61d583e69fef22bc46f88669feb221c48f88509fe709447e848038fc6200a7f8c8ab124a23ca7f7c72f073e1fb27f6cfdf1fd71aa43684fe9910e247c4964fe78caa1bba7f2c251051d3f8e327869a8d4b181c3c946a38d46181c3524fe18c1e18443774fdf8c0e18243774fdd904a24ba483c6550f25208e41189069f8f0e847e34fdb9266249a7e9c39d1fa53f6639789d89faf0cc47eac383052d3f4e3ed85b30e5e1fb27dec3bb1f7921de7df83e4909f227c406c92b109d093e4068877049d3f460dd83ad04d9221649588849f9f152426b84f89f9b135c2924fcb85c23f0a7e4c11d0e4e144a7e3c5b30fdd3f1615f8fc384a20eb41c74fc182de16cc0c04fbf9f6e227a7dec2b9062d3eee318840c914b217c37bc92310d51bd637a860d0ded209e41388a49f7313642894fb7925624a27dac89d1f6724d442b4fb192762176475885c926724d44994faf86e60ca256bc933126a2272429c5cd15ad209641288529f5b05bc2d48397030117be0b885cd077e06422f6c5ef0afa17b25f4c4b717d1) (q (ReplayFast.packedGroup 6 0x37c41e911310de07641828167021620428f8c2412236447a05ac0b5003547b6843864b04f2457a8f4cfe10f21477e182879aa397037c88a81dca23f447c78584371e2d46f6112820b1dd546ce32c81faa347468c785842d1dfd468e22084351df9465e8cd81e0a2c30c140b2513f9d6610dc758512b9086003288fc44d086a3c3288dc65f084d42563249094a0d716a483550d58caa44fa85ac65d21a942ce31f911aa10310fc895507384224582838c63f21693fbe31f90b29f8f18fc8fb4fbd8c861b7a49ac46f239124ae02791ca924b01b48f64923887647a248fc04b23bd245e185911e922b013c8de490380b2468a47ec05d232d23be02e91b28ebf0f843af48eb8fb641c2474c7e12101237e2e79072830305bc0c0418d82e206320c9c1710325060e0b7818282ff05bc0bf48db866a3ef20cac171032906460b88190831f05c40c747f78fba1fda3fec7dd0ff91fe63ee87f88feb1f743fa48d98fb63f1a461c7db1fdd1fb63ed87ec8fdf1f6c3f747fb8fba1fea453c44723e121564538854913723ac474484191362102419c89b1065205e46f88169177237c45d4887923e221a353c92b0d4d220e4958882910324ac4404583926a160a44bc903122d225648a88c2857b249415e4837924a20da40ac9231029202e491880a8d4f23f4353460591de18122c1c8d90b05220e46d858286df225c1b74881912a0dba15ec8830579205644082bc801b2054006481390260032405c80b0019205e40b800ca36f1844368518d80ae46da8b4c05d22d1434e21e918ca1971f94869508780ba432a10fc21f210d40be037902ea05301bc81450598ca6416208dc17702351c963f2872490031f8c40048058fc62012403c7e3100d06260b981888fe31f843f8419d82ea067280dc06d2035476632d91d8a0af01b482b507987b241e283ec7e320f9402e038900aa423015c02e8e82894b1294205514b87060df419444138c7a452c209520f8df61bba906d1c71151482e072801aa413062c071515b888e456a8fec23123c147d631f91f503bd23762c1836f23fa2372881c0592332440c88552078cb61092902c0650849480e04880dea3e300bc8f850b5841e42d2900c06523ff195c212515388ca14a41975049a2a6105a435c63d10d6412487a51938c5a464a7e2c3d51f8947f64758896851308c403190bd0cb20a1414491fca3db04448ff517580c608c48524875913621d2459c21323d921ae43588b303be45d420c51ff864a059a8fec1fd06370c6c1c750b3841e415413d90b290971c4c2918311109542d613d86ff216947ee01c8471224947e62ec905ca2b700bc8428ff123e122be109915a909705443b688af109547de10987a7219e47d68588676a0370c9480d51f3a28e19d281ac7bd20690bae19081878cba07e20a0c2eb030e050287ec65b21f92316471892b118945f63df917ca3e3186489b51ef804a01f2878c65d06424422272c71b0b420464272450b8a1643c28e0c7cb238147b631f91a0a3d701b419290dea3d3185c3d590f4a3cf008403e51e58a3e10628f1c5050aed478618f9000a3bf18fc8de51838c3218e437f8674a2fb1c643189182a14b19748be483ba14a20ea8eec071201943968728832a3b742fc03b511180de444227dc4fb0b41475632891d4a3b301bc29b8426a20f016488351d78b76144a8eac42b0849447e108804f0c921e8c88f50638b96418a8e9c5511491474601c91cf846a02328e6c61d09ea1cd28e5c2110616420c86751c9807202328e3c9231075240648a8900a20b01440869104a15f42bc15751c5803203ca882c3110a4644148b451c3806a02328e0c5030aed459e3139166922321d439a889b122146fe0cb8162a2cf14148b34893926a224c1b7480f821a009c40751bd841a45928ddc7190f2146e631186a90e0e1b4a8dbc643082d46d627a8b02a3670c248b451b188ce10928cdd11501bd447e86787130eda22bc43a45198f020cb228ac5150b0e146241fc05d2335206e45b8915107e036a407c64b00ba024413c911f1036205c407889b11be249445e8873107a10640f0814d01b546be20b91ad81be46ae88988b6a353193c34e51a78b2e164429c50afa15e21aa8c3c473230d469601784ef021a0fcc0a888a9108b248c42251a38bf6468618481dea32700fc8c9519f86460da28cec2eb05c60e3a8cdd15d22a2433a8ccc10d02a1444632884632221465e188912d22d245468a888ba915722ac492882b00f94656311803f08b2464e256840a895712ac24e85a08a13193c2318508a3231bbc8c7c7710c254636028915c8e3b1c741c749198e0e45e2457c89b1231206640c88ae9227248c489518b905601e28c4c65108b2461e31386a0a30b1dbc03c51838a1a0bcc3ad5181800a05428bfc04f219f192486740818d521b4a03fc07f000202028bec32103f945ee01283f2a2f31aa437951778e0e193437951758a360c140b351738e0e40828a1d1430d9d45c64068858a17309641c7476fa17222aa3b5c76f0c021daa8b7c025228145b6328916b88c610928b3c04322cd45a632581dea0af194c82b516788de10328b0c30903be4584435516584f207728b1c26f01e54586491882900fd457e45d915103b94576323851d083144c68988874a2b70c243d682d72106442a8acc00f0c62140c2065157801e) (ReplayFast.packedGroup 6 0xbcc2874e918a8e264a747d2371e1119ee91c87030dee19ea746c30d0a4227da745c6a922713a2630c87b123e93a1e06f920d07dd3a167648ec71ca6015c04884951d07495c06f4e7f825a046a73ec6170f5a19da72ec02b2439204e3e686a28293052450c44bd8c3a0fca20dc50508190cbe30c907082933c540a4832f1d06018c88d8e8723a248c2197ceb3029239fc7458f1500b20cbc92a8e891d0e192c3138f110926397440987cd23e215e43518e930bbe1bec291841b215a12f2409c1491e2a3a2c7598e7f065e495474391671cfa44d44098e909cbb3acc0a48e7f1e2a3a2c19792551d0e459c73e91351d2208f4409ce8505fe4862197d2311d1a48bc032832f246a18fc01c91351d263a3c0468e9106221e7c37e82010c2e44c488541499d163acc78a814900c6446c40982350ca602348e19123003a00e4019926d1cba1f3431186a09cbb3bc49298e5c9d5722440064e5d80a639747588f0f1dfa024408682d709ea3ab2409c14900c6446c78a8f13086e3c920a4ce8b1d663c5492d81491dea040476780531e2610b440987cd0af206b41b58369060a3aac72d80911dca192c13c91969d570afc89a862722ce47c418083710661204e78a8e8b24b6052475981011d9e3c4c216805310263b8c7728e57226a189c8b380911dda426c75584e7021a009c16b8eada256049a409cf151d16496c0a48eb302023b3c75688131de13ab68b3805304f2204c72c8ead012204340138fd7a4d6037a409c20b10253c4601c8f0d8c4e102a77aceef029208f477d925b0402204e7598ecf00a60c2478981012449052692d8e8b1d663c5490d8fd700a63c4478691a32466466c0808ef52492024413c820f01be444c45b886f0836078429181491e46204c3e2802723c644fa8cdcf0d1e2a3acc8cd8fd6a3473c448de8fd71e1a466e02981011dea447e0488eca9e1b18fc3258f0c9e233b9c21b8eea9deb398c21b8e5c9d9709e48e54e8b9e2a3bd476592271d16495421a8e889deb468c01c80632236023411a911e9d973c548d18eb31dea496c88f8ecb0c4e08f4029810124a202448f88f11086a3ba478d864b04f2148c06f91ab08353c4631391f100a63b9c13c919b1e220c448cb51f18c9e1f0c350519b8c6e192435087c31e213bd678a8eb323e23b2c77a80532496040492880911e2610d47748279233623ba8f8d1a3007201947c991f101193bce5be814d171d3bc6779842d1de149c65ce814d16fd46ee32787bb23753bde8de8ef7041e3b8a937c5fb07e149b6764842d1d8d49ae8898812a4d31444933c597095d41267298ecd1d923b1c31e80570056412490e51f7912a22b28d1d1a300ca3e4c8fb8eff08863c5a33dc8f10cf319ec2fd8678a4cb394c28f8e60a4c71c0c5915261821a009c92fc091102149762868fbaa4b7019421150b38f4e42ca92ac0651f25494672e84351cc1492e77a9251086a082c77452458bba067277acef3086a3bd2765cecb086a3b2291dc48f013d34566898d150b413f5e76684371d913c2e1ea8fd6902f205c4394eb39e2a01847598013003a00e4019923b24aa058c0c592451e163a5406ec0572496037480d865303f609bc071883d2226400c45b84170bf6191c7838e6724b312541f840dd80ae395c77292430122037492bc83d2226400c45b924787e248862fd84169e174914759801300c2058c0c5816724aa48ec7c98035006600e400e8f151d12397477e8eb1012212540d292210ca607ec1378f0b07de22a48e380e09e17139c27785731e1548867448e5d01220c149108ee724a2015413c832301b63c448898649248d48867448e5d24423b9a92ac06124763e4c75980391e2a3c4c929c42d1e114946773820b1de5493e3e38516a443024402a827924413a1e744842d1d0d49361079168a4773acc78a803924762862925c057210e22dc889827901c54926786820f1dcd48ee030923aa48f21bc0f05245810e3aca921ce57092a3b92920cff1246d48fe77884951cb148ee211921ba4363c342218efca3ef11342208f009d670184759842323ee02341008235047a3b8c7428ef30c96015413c923aa3ef018404691f7143148f691b8619005e23cc80183f2a3ef080403084231d663c549198231020247da91dc1dd10de444c06f809102023962911c54d143947de91891f7086e484477592231cc548e602a82790c7e077291bc6190ce948d632b8426a4673bdc21b8ef2a4633a3421b8e88a45f3a342218e86a45b18f43818417215a12fa913ce8b089a3a3288ac05504f2077488a80e29d673c549138eb2a45706b42bc5229a2a245a2913d12500c2108c11a8f1324223a5408082350402489a912c279244a45a27d7cfaf07cd489e777864b04f20774912c86f2226037c0488e68a44709e4048864b2395488606d911503b147de7448e5d01223b9c13c805523ee037c088911302ce21bc18281d89d6701840468eb31431487624a90889d670184211833304824874759521f834a278a90ed11f21ce24940d285730af2141c3e8521b886e10b47804eb386660184211911f243610dc2168eb31e0244d417f92191e41486e0308423223e0ccc7868eb108863bf489a82ff1e1e486616b89dca3db015c8f6515fa2be421a90bc62d0815485634787c10f8e484e3928612a3ef3a247738eb11cba09e402a80270122))) (q (ReplayFast.packedGroup 6 0x495a93cc25b071d1ab6356825a9d07186c31c86ff1d063c6a93bc01f009601ea93ac11105de04f2939c52b08ae446a936c045081949ae24983f0a4cb1154252525d91f220c403f525985de04da92bd1270ce93c8e31c86fd1e45494e3109136a4a317dc2b9524b8c4e11ac252524980864972252c03f094946ae31391aaa28b19148a25243905201da920c2390c5248fe17781cea46701c482052318c8a245290ec2d5243948be4188076a44f01bc81552258926488631083f0a3cb19448f252038c8a007c901521d8c3e06e290dc62124b14866321920d803e42aa904c2bf0655412e825834aa4070a048fbc07b217e07728f9c7cd08ea1a8a8f2c45f220146ce32887cd08c61a828d6c7cd0d3946ae22c840aa343197c0fd519b8c86014400f915fa16e105a85ec04b231a42de8538078a0931c0c21b8674906b202c41a80b0a06b0c244c34f278a3617dc2bc4f23a3e6105a78fc49309a93c6e0148263036d3c6601782d303710d36448834c9e1f01648d04f058a56496a781c031086206e481e90f49dff0afc1ea832a9dfb0abc85b86789d8f161429e4eb5806e023274ac06301193a3e107827915dd398611d803700c63982742c62903993a0e81b88f30ce9399e02e864b2289399628f84350831398e31081b71fee0fca730c6530c52396e0fe81fb039e3f140e64e598c6a073a72bc6350399394e032902a9ca30ccc1968309161d344631f821503b93146027821523cd3136325805d04f6457a469c02f1df9220e145876b8cb207fa38bc28b236515769208e5c8a030f5c19544fb89c61c8408d42898a0213ea0a4c05b23c9037632e80dc82831cdc30940dd864a40d204bce951cae050411a80630202194c0fd826f029211cc233847b08563c5438b8057012e03741448e61012212540158e828513018c11a865303f609bc08080dd00ae07f4182828924ca394c20a88b71172444c42480df00160542144c057012200ac06f8e852226147c45b841481bb015c144919b2356105204bc71700ae3c5472b8141046a018c080865303fa0c140fd826f029211cc23d842b20ae406c04b8e611e36024432391ae812f015c441809721ce062c07080dd222600ac45b915d1ccd025e02b88d3189a314472c8e511cce1dac04b855c91a7015c048802b01be3a1c88984ef116e457475a488380ae396c7838091235a457238bc1410292119c78942899dfe147c76341419cae05242158f0f00ae3a3c8ba810102823c8c73186470122105c45b911301be09bc85e827d1e3d050678a8f0f00ae0524215863d082e424c47888b71202225488988b520063a3c72b80630462040420888831e3211c48248703097e177c0a086710f3a15d42738289217a09bc8cd80df00060fca144c0570c7a105c45a90030512396c73283f3000647a2144c0570c7a105c45a9003012239748f48f02828318f408085fd0c2e186438b8f051a22343c4698f03051200d428381409e333c5402b842b0c7a105c45b8895222604048ba841108fa1c0c25d849323ee3c9c04891e901be3c6413790bc9e4f39843d28e669e333c9c3d28f18a3ef00e402b863d082e424c47888b9112e22dc480911322ea08c403186710bfa17fc30a8717081e139c8fb8659217a07f4137830501be024473392650ed947de02b8417117223547938f190a3a156a743c091092a3a1a77cc3cf07cd3b360158495117f12ec46088bf2006424c9234e8f9e2a05242158f0f1d9a11c479280570c7a105c45b9093112a23c43818e8f09760894080923e9d9b3c3c02b8e5700c605242158ef91e2e022c0808e63012247a478f865903f607f413780df222622dc20a915d0a3e3c8c1928ecca3d3015c8c6827d23593be6787814900ae3c5472b8063085618f420b88b72126444c4788f1d1df21964045810103f609bc06f80911cb21c0c3d882250cf13be678a8057029210ac31e8417116e225438184bf1df247462a68a389df3015c31e8417212623c445b89010cf219c42fe82250e2e3be2787cf0f1e2546f616390caa34724dc3fd519b9d8e396c02992029f7b096430948ff91fe12ea071c62b0fb10386071800701c1220e18f81f702ca09bc904476b8f523ca238bc27d0dbd1786286840e812f17842f180570c8e457428e88b5116e22e480191131202225c07180df0eda1dac00180970c0617fc38b83cd07e2220c25b89371f7a1fea787ce5700c6403247fc639117e225447f88f50dbe17f43384f018d5a026e04d825a9caf395c74a4eeb94be15345284ee78caa47a2772c74b0a1d395e7778e5700ae05242159087117a21d4325827903c222dc8898ee501c63b3c0a68a389dcb3c3c0714e57829210ac78a8f011dce119c22d8eeb02023b9438192431cae465e25d9161a3ee3972780cf1502923c4c215846708b6040402a8f010c7e083c38192391d961bdc04888f1246e396a780c27900aa3c0473180910056125406f883d238e400c41b88bf07e202c425d85fb054e3b2a89fc18b2257177c0d7510b8a1e04f2856cfdf12513c3e0c5916103c13bc632686230e0e1a72757c6230d3919ee107867a91a7400c02b8eaf1cb604340488ef11021157601784ef0aba234c4689003212648841f94efd89de0fba77ac3d9071d3bc672e80271d5d3b8e7f0879a9d9318b43674eb380c2439a758c657085122ce02c88b29d27) (q (ReplayFast.packedGroup 6 0x5242148c20827f04fc31d863f18723054852822b18264a0c4339039282104fe015861902ee05cc33b915b11e6302c801903707e6450495b84e7186a304c1798041027d504e30c817702e60894a09867722b623cc47c9003206e20c403f8c05181600ac95b83f32282304c2738c3500820bdc09f5413844a504c415807f187d504e80194118c7e18ec31c8c3f281f45bc6fc8dfd281b18ac38c8df11a923a4e35490c0826f05dc0b9858d0b3604e47498136a81718b4a0054098c761e9433b540782ee05d42958162a80b071413654038c5a11a4a00c4a308154ffe02893fd843a01f29fdd3df0fe14fe63a187f0a7ef183436b53f589de2caa9f9c6230e1a11d434d53f18e0e1aa434d92150d3d4fbe23783770b1a1c3425193df0fe21b529f6c51d214d4fae3a18512a7d311bc3e686a0a7cf13bc51453e588ba47fa9f1c04d00ed4f8604880b0a7bf18943e3869aa7bb22c49edc83300fd4f66028817902ea03cc1458c53041a192c9d353d78856114494a8d98a7ab02c40038076a7a74f4c6c8844f1b294f4e21c843d1b594f4645583f0a79f05e40ba828b01e54f361c2859b214a4e6439253cb81f60a4a9e4d03710f54f1e6738d4d278b0c7c88753c38b9a4daa9e0cd0f0866344a9dfc17902ea03cc65653bd82e605d426981aea77709f415753b98402167c2ca858d0b3605e40ba92af276f03cc81f53b58ca607ea9d9c52906554ec607f8292a75f4ebc13e82791a794ebe2cf85950b1a166c643827b207d4eb60bc817501e54eae6948279191d4ea60bb817900354e9e0bc817501e609bc8fb53a5a17e01ea9d1c3bf07c94e869ce8473273f4e7c101821918294e7e685820d18254e769ce821b041e342a9cecd19040634e29cdc6f301fe0a32474c5bd076223a29ccc2f103954e5e0f281e708514e560558182a7271ac435e8612a72318b4315850ea71f169c43b87eea71b17149ae873726f54e2e349877d083a1b9c0f38660a7130eec18983e5270f222c450538582aa056c00d53838a7e150c26c857aa70313642b08510a6ff0bdc9ad537d84ae0a4a9bdc6bb0d5e184a9bcc73f0e9e184a9bbc5cb25a241842f453758c1e181c3ad5373890e11fc3288428a5a30f1c96853719ffe17a29b7c67f083a11f2066c0cd03114db62cb85910a794dae0c99369a02e17a29b3cf691c8210cc7bf40818e1202029b2c4450886392a9b1cf6d1c6a11447bb53618b7e1d0c9ae535f83c60a429aec3b70fe14bee1ba837103ca4bea9adc63303a14d661ee82958ef217644024291852a0df414852e98b4a4ba4475535783c60cb25ddc6e9269d2e9e5dd8bb3067a2e9a5ddc343066a2eea9aac1e326a7452c14753518bae4d3e1ee8806a69b169c461534b89c2046a0cac5d3079a1da40ca534980d207da9a3c6dd268b0f342e987faa68718bc0e652eb823a4baa9a0c5af0fdd436e3ee87650572436c3fc42db84be0b6a0cac14d0ffa3ec40ca502581aa409299fc62f03954cf63bd8804a6771b743fb52d18b964b4299cc5af11d54cde3998fe8a66b1ba487c53338d2a0922998c5490e5a1ed2997c7450fe14cb63158080a65707bc87453298f0a1e2c993c6bf264b1acc30952f98b9e4be2991c3c10ff14c861cf87330fd94c7e2f289219136248298ec5b9076a175c1ec8805100e1adc97f52cd8ba20f343b192cd25b94c560609314a63709441ee8292a63306ec17c53178dba1fea98ac0b700354c4e0dd823ea6230afc17e530f895e4c36316840ca6171d840a1832ca613174c969530783a60c527f4c39f1fd21fb242dc88b10b54c16318840aa60719640fc53018dd20f7414792d980d20a4a3d9c7650ff24b643d952ff8caa41a297ec9330ff54bee075828c9193215446452f98ec61fe297bc26d25eb18bc0e752f3874a16cc3f752f183760bea977c4d90a754bb62a987310f694bae39382fca5d324bc44d85e49dc7195477152e78a9a17b2972c3cd0ff23ec40c952e38cb610827f4cfe905bd4b8649b8fb711854b7e2d5872d0fd94b7639687eaa5b73f6c3f652d9904224e296bc3d105254b563b487f8a5a70f1c968c7650ff14b3e15c8892a59b3f6c3fc52cb81da0a4a964cfdf0c9a1a7a963c65303f14b16410892c919f233c49d52c38cb64812960c4910b414afe0219216a57b141c36c52bb82861d8419552b983c60a32768c35506ae1a8a70ec62903952dbe5b78be701562a82708c06f0845383e7688e1100ba016c7074e119da2387402c8e109da3013402780511da1429e027843d0c9601f48538418a56f188478d52b58c524ace01b81cca563085c78d525588ce4952825d21d05aa412a957c04b00ed4ab678c92ab90c201fa954c11120894a9e32581dca54b42ec78d52a3a4ba19e2356c6ad071d4716034888282d70c14137819700ce47140b551bf80ce46fa950c115026d4a7e01190bb25054a7631f861b25371c0c33a529987be177440252978bae201294ac06b23fd4a4e385869e897b13d425e471780d21c5a948c09103b2036c0a28810a51f20a437b891ea51b00842249136a51700f40e6526d8c6a49b2917c2190c3e0b64917524180824902944c22f039d396e31a80451cb54a1e036831f03f948be0dc922f10cd4a16020863305ee073a20dc45708354a0e30d8f1aa50318d4022840ea4ff21f4157527d8c7a10fc011927b8c36) (ReplayFast.packedGroup 6 0x186c941862d0946101c37f863910c6219c81b850310fa20c44798da1055e4f8c339879f04de09ec6758da523d634b2894c13f187e05e40bb904508963632813c38906fe05e40ba80f3204e440247dc82b00ed04fe0bb8179027e30fc11393bf27ba411491a801f225223eca0f863d00a201ec41588291062400c84988f9181e508c28d80ff280e360430c83f30cee139c2fb879d0ae9501e8c1918d191d23ee8948c3f027e4efc9ee923502f205dc8228227282a508c47d883301fe501a0ffcca3199e33ec48f810d1a7a054418281fea84737248c18d78a843012c0268c9b20523202a03c01f24ee01ec64d804d280e3202a0fc17902ee41141138d9d1ae2506e92e9182a25304fc9df93dd283644a4354862f0b2a0dfca0f8d950cae184c21486ef0f062012a0fd3e51b5150766bc93e51ae1506e61f813f277e4f74a12923582f205dc8228c6718b6506c91a8c6ea8371bfca0e5235804a48d29eed3bf187e04fc9ee86ff2836319c6278c6f004648d69f2923518bd35963168d64a8374f7437f93bf187e089c09f941b2866014494f8d20a837089c2cf85950b1a166ca1093e51a364a7c02580ff207d4f769df9129187e089c09f866327ba007ca0d9433283e5086a158d16a83f1174591901da03a090aa0dc63d00a249f403d8d17106223e433a92370c2a185c6878d1d08d2128ca06c503080d4f761138c67189e186c0119419044e4f9463786390cea4394a0f53bf987e089c09f93dd18ce318c381941b283a313c30d8023283e20c447c86750c6e18eca0693bea7bb30fca109423287a4f72a11c59f0b1a05e40bb9421208a12bc3178c3f2252089c09f801b284e1aa4369825d037a50dca11882d10fa50eca1ec7031b8150ee1578109287309bc9d654378cc636b42439262a84f04fc61f9421284e1c0c0bc81770036167c2c69045095e44a41138173132e28bc4ac81bd015626caa13c17902ee41146d68db51aea1bfca135421987e089c09f9425286650dc9418e832856219ca1088310e06508c6da5437987e5094a199129044e04fc68b8f150e0650dc68d86390aba343c22b8a1ea86f3c5409f8d17187e5094a198227284620ac8018e5d1a1e115ca1ad2950211509600f9235844e50b2894cc3f044e04fc37d9129246a007ca1293dd285a50ce11386630b3e16542c6859b1a2a4a7c741804f009601346ce8d2d192633ac38b8883063e0922a18cd7124fa343a9eec01f044e05dc0bc904527ba50be6b8942d8c7a42aa9eec01f27ba364431e8051282d509661f813f225248d4113817702f250946d6942b1a2e41146bc93dda7ba3972a15c227253e3a0c027804b1b9234d49e78c9aa84b04fc61f9129246a198ca12870ea853184436b5427803e089ca1388f311f2400c4188e5d27c6501c6775427a30648dc31b863b281a37b2a12c6fb2842007c113817702f21aa432b9423105620c480188f91a4218bc82294250c26363472e9237097a18ec6dc87191b7950960bb8179208a006c0208cc71cba32faa11c01f24ee01ec027804d280e337c9e78c80a843089c1319283253e218c025804d10fa0abc1379407275a320291ac6fb044e319ca0d941d189e186c011941f105620c4801903711f206e4a10867518b618e431d845718de4efc2949234a8431bec11386790f3a0b2c62780230c360ddc2c683f3230648dc273873118de18dc31d8c730d524efc83486d8a83f01ec026941ea83b089ca0d817702f218bc822801b18b600740208c47283a4f8ca0fd407189550764158831200623e425e9183246e31cc637863b0c7e1aa463b8c530e324302a0dc17702f2317ca0c863d00a2411462d8025282f449c91b5129987e505c38486fb044e167c2ca858d0b3644a4a0c941b1a2a3a0c6ce541b8df6089c93e8d20a833313c62f927d80a249f2894c709044e05dc0bc90452832316c6378c5f004a44a48c1541982f205dc82286fb044e506c6c08d9d0c7a5062a0dc17902ee411437d82270c7250646b8941101fe323aa0cc01f246e23e4418927700f6014407f8c92a82f1c2437d8c3f044e04fc0bb8179282e319c6e486391d06345c8228d79246e23e4418927701fe326aa0bc709282b11740ba838906fe05e4212865f051e03cc9d78b8ca82701748385411812247a2a07c8050ddd50362948428a557086c9414ca78a5243c261cc3fb003504fe09f8c3f18723634113838902ee0ddc0bc904504da329c92e817902ee4114627861b0cf2415487a870318de317c631845523fd329e653817902ee4114316822700fe20c447c867920aa1c0c68d8f151acb128c0404ca7844e4aac9414c39844e05dc0bc87b10f561e946c69045277e30e46398d651a3a4a7c741804f009637a46a08ca70642220a9dfc22718ee347c94f8e83009e012c6f68d45279e32a261cc17902ee41141138c7b1a424a7c741804f281904fe61f8227027d30d661a86590caa351261acded0cba34f209fc13f00fe1e944158831200623e48c18c350c7e503a61ac83111f2460c41486f71056400ca07891f009e077413793be981f014420c413f827e089c607882b1062400c47c94112109303e09f822700fd04fea098619180a3064015813f0402086c1078c13182a303c453914118164a1461a4c0fa14a30e431d85450b2a166c4549003212623cc33886ff186219649438c0f0a7a)))) (q (q (ReplayFast.packedGroup 6 0x7c24a844500f620ac41490030dee0fc42fd891503ba50e464f4aed809e083400f817702f21c0413d914510de21cc43e8831055e01ec13184451a3241146be413f815a04fc6f24ae984463572539d3c519ed11a6234940c827f30fc1bb838915f209b43868623027e0dfc07f829315da29cc23a938320b21a7c9d7865115de08349f54a7395da03fc1c4813f06fe0a4c53986530ca24ebc9f59383041a2bca539caed01fe0e2409f837f052605e40bb837715f209b48228e0f0e1a188c0b9858d0b364ec49c181fb275e006c0e280410a224fac106804f14e62ba403d8af51052049437b8ccf246231fa9f5cc531a7a34b4a088c86a7bf43ec13653b182ee05e422f93b095db05e40bb837707122be413690450e1a188c2158aed27ba19449d8c01b037a1a7a576c13f01fe0ddc1c48af904da1c342159059275e0dfc149817902ee4114311838527d64e0c34f86510c9e4ea419481c507ce4ec41118aed15d20cd457553b19aa210cc6a6538386ee0e2457c826d02ee05e487dc1bd00353b4614793ac9c3b188c1bb858d0d3e1a8c30687c70fe21b3a707c01f004a316a57cc13f07120dfc9d893df15f24eb409f8c3f098a1c347688e1d275e383a70ec201041a088c9cf86a31c3a0d746924ed186ee0dfc32981fb04660f9a707d0fb187e2be409f84c5099240b49d693ef0e1a383c9c18ed1008e4ea29c1c37706fe0f9a768c70d0b2a05d43e68ed127e615e480c864f2705383e311817702f24f74577801b047e0d847f18e0ea7df4fbc9ee89c0a7df1c341bb837f07ce4fae11c91f2a7bf2be40b98175099206ba57cc70d06ee163436a87f101fe2be29c0c64321552be638686230da6183461f813f07120dfc1498af90402083411181fb0d3a1f246924af9871204fc1bf82930e1a188c369860d06ee4e040fd869d275e1f2456d8af907ce0aa45765381a7be117c23a813f06fe1654386880702f205dc31186d30036183430890fb0b1a166c34c93eb0f2646ec85a853b064608fc02081c127021d6a9f5c13f06fe4f7c22f8475085605e40bb801b21f630fc1bb817302ea133c707920387ce06ba707c59b0b2a14e400e817702e605d41198239275e06bc0b183e11c1e01ec415882d206e21f415693eb2406319c8548c5ea407098c68d8c852406342a9f5cc771b123ccc68f53df8e1a1b540bc81770c461b4c00d801d0c1a43ec0b9869f0d364f7c10087bb0e8a1d0c9f593fb0276011a9f5d0fb187e04fc07f93ef1bda34f4651864927d54fbe6a48645195a4fae025891510e620c481693dd00f543ee38686230b1a166c251846b257e101c36986d50c1a4fbc9f590faa7f70ddc1c28653045e1a7470e93a903fa1d14020912986a60bf280ec7c90fe104fe3548709203a44a409f53dda7ba10f42198d78a7bb35c42248d94a79b0ddc2c693faa773008c00f8c4ea5074cf437751298c460204368864d06ee16541bf858d0dde131434d87f10f762012799c219256d04fe80e8d65015a31ac6168d7d003e4a0c09f8d19256e188443388311e664a9493b804f193e4f3c69c4f33885610cc8ff8d98827f30b4941813f225218dc32b86591e6634e403d8829274e4efa894c6a90e1218bc368808125064ee49e6912900964f3c64f51298c5e020424986a90e124a0c6b28d7d0b2a0dfc03d882b1052400c84983f10bf618746ee93d11996234c6e293e51b32303c28d86ef0de620140f1871922521e5a9e8c04126fd4f3669c84c5009e47fc03d8d99105203fc32593bf8dee245464f53b986ee16340e5939ba6f21fc2941c6a90402083410c82231a7234646ae86590c5e4f34309501d815a40746f250a980a242a4869512986ee16343de87c51bba1fc46ae861d0d9e088c24993d0a03b407489452738c9a1bba894c5950c9a1c24354837f281d4076326870906ee0e24136862f203a1a7411787090d5219341c4837f27354076354870906ee0e24136862f0c9a464256ec7710ddd04fe0bc8177208a10ac8ff8c3f1b1a10cc6d440ad871205dc1bb8179027e02b456e8e5f208a09b46b24e5f885647fc72f8453089610fca0e4e5f984210c460e4add815a04fc2158add184a10dca1a8c2095bb05e40bb813f16f64114056842b044e114421f8c631cbe3c546c89283252a219c64b8831255d02b609f817702f202b456e904516f72dec22584511ae92dee612844318392b76056813f187e114c113844b08a210fc6ba8dad18c6397c6da8f151b221bfc131928310c6219c43e8831055e09ec698927311f74f8c67740ad827e10ac1c48377225209b461f8453089610fc0568c67189e316c62f80230c5a128c95f8407204e311c2818c4518e6012c91740ad844e0e241bb837f070a007c91a9027052602b468d8dc91b02098c941862d09464afc2038867199e140c4188de906024ee416c8adc815b409c11386ff16f602b468b88fb19352dee37f8d0f11f6323a056c6ff204e089c1bb83850c5a500c2518043080e140c18080ad196a31fc47dc26325064f249dd40ad87120dfc8138293003e089c3318173015a098c6428091009609f45a780ab16f64f7447d4b4fa03a29ca056c6ff003e089c9df8837206e4aac6428091009609f40568b4f27bb047c40853bf803e20ac43d93e327760abc6409273275d48d600f82270b3e16542c6859b1a2a35c46ce8d9504c6) (q (ReplayFast.packedGroup 6 0x24e056813f11a6053c2cf838906ee163400f8093036208645cb826d02da12bc6b891b9243236020b6c13f02fa024c10c8377071206c4136816d135205dc0bc81c500350fbe30f8da0838b0ddc1c481b104da086400f813f11a605cc02183fb080629fc5b18109038a330c092807f10c206d20e2c219003e05e40ba805124324a9403d85fb105640dc0da80f3274e049465b8ccf03c6220a0b6c17702f22b8456f8c392121024e00f813f015a234c0a7859f07120ddc2ca858d0b36024c1368d1500a205b411190b70edd05b6028801f0c46486403d8d1b10521aa438391b9212629da049c17d003e04fc05688d3029e188c2cf81770b1a05e482284af038a024c100822f1a5a013c03d882b105220dc37b93e1228a13ca049c98d02f205dc8228d711806007c0b6820d044634b46a8865303f607f482b9241102209bc1828ceb19861bec04941c5803e014485b80510b3e04fc2c6817902ee4114257817d003e02b4469814f038a088c03d9219105620dc9f083ef09e708bc0bb8179180a43ec8dc43ef8b3e04fc2c684f2838b01440bc8177208a007c0e283ef152e2eb4843841724de34a2602c59f071216541bf858d0b3605e40ba828f276d2eb6028817902ee411431188110df61c1c766919b1b012a5e02891849023194c82c869d0f9a11fa1f7c05102f205dc822801f1a9a462c8019246838b08bc11c90871a4905f600f813f015a234c0a786230b3e05dc2c6817904ba098c1f7882b105220b48019093112a07143b79045095e46e40be8201047220446a8417d82f205dc822817d11bb1c0425d417d9b0205f46b084bd273237a23b7c59f0b2a16342cd8d151a1a014446e823320ae429466e912d1a3d07161f7882921261bdc415826304ba007c09f80ad11a6053c31182230ede071490c88111a361aa438391b914ef1b44848881511bb421c68548158c9a05dc1bb858d02f2430400d83fb22d61a6a408d2192006097400f859f02ee16340bc9045095e46e46c08095812a0fc20e2d00304c609742cf817702e616340bc8d13208a12bc6b891b907e2367430e91451b4234b49e8822f198629dc05181c48edf088c09f80ad11a6053c2cf81770b1a05e4028804f1a5a344c822822f09e712bc4c643ef827e02b4469814f07de0144027804d1a5a33ac82b8d51044601fa1f7c01f00f105f668d8d612482333a0a7c59f02ee05cc2c6817918d630b46d88d99003e10e4028814f02fa098c68c9045095e12046be8a970146006c0208ccb23160716801881102420fba0becc6b185a36c46cc814f00a210e400f859f02ee05cc2c6817902fa346482284af090235f454b8b5f003601040e28ccb175a049403c84e98ede0fba0bec14f00a210e400f817902ea086490c807b254a376441585fb106e4f8464f93a701e60a2c69c414f80a210e400f817702f212546be90451a320864059d2a5012b17ec8554093809a043403c882b105220b48018837108a21f41f883ef016202cc0a8814f056217fc27984e9024a0254049817d0ba20efc40a88dc972f11149f78f3291a702b44698de4972b1cdc3924b5184664f9a469c62311a604fc2ca859b20822d4411991e12366429429e93731f252e2e5c58d79088a36b25c5c449089e35d25a8c13f2056118c1bb837f07ce2be62c6859515eb17e4576c17302ea06ba469caed23aa2e5409f88d3184a301457686510c46167c0bb858d0b3605e45a886a90e0e2bd4822801b095e30740208af90da612546058463037a30a428893f495eb2bb45a887070d5204fc311859f07120ddc2c6826d15ea12bc3694b51972a234c60a813f184a3014576838902ee0ddc1bf8179051e30c413d87011716411422c826d1826098c5a84b8b984a30142cf858d095e307424a8af117161a5c5cb4b9591a6305409f8c25180a2bb432886230b3e0e240bb837f0b1a166c0bc820104164e7c60c9045248246cc2578c1d18161444614849509de4f9c1478c3104f62e529f3c623070a166c3548ef10c261f243e1872491a72bb4311813f0b3e05dc2c6859b02f2234c100820d04464e7c6298d311a4a411492091b3095e34a42888cb71a6a12549f348d3827e2bb432886230b3e0e240bb83770b1a05e44698c53009e501c9fd84af1c1e316c03d882b1052400c37b914518de1aa43838af90da61b3c231826d18ce450400d861318e606f439b8ef0a7f7501c4698c53009e2bb40bb8179208a11649fd93b918de503603d90bf2289501e4698c53027e318c0bb81790856111462d904527f64ee49d88c6e91a72bb48ea88d2a7f704fca1a53df9a62111469453b1809e476c8a24af98c460e240bb837702f21aa438386d327be1a7a469c13f15da1944311859f071205dc1bb858d02f22be425788d30d521c1c36986cf04da006c30981bd1de245ae39b87f091a7007c0bb81792762006c020916b009e01ec415882920061bdc8a28db51b02333c24a88d322da37228b5d3b102f205dc00d80410ca234c46948cb7092a01fc415900311a645ac69a53b1803e4ec46988d291a164adc9f7cff724354ec600f804f00f620ac41490370dee451468d92b71b014e0e6988d291a1612541318b5e95f341045764af588b250d2576c411027e02b40bb817918d630b46d88d39003e08340278aed1bb22bd46be90451a3204249eb92a50bf64e9a57ac04f041a) (ReplayFast.packedGroup 6 0x1b141b481cd06622d9c1804b2d8c5a0ddc1c2856b0a06102c18086c5039922fe0bb817322a90d8e1bf838506c60dac3e28330832b024c033806b0d5205cc2ca859b02ea03ac0d781950a86159c32a836920f21be20cac0930e0e01ac034805f187e2c2c384848102ea05cc0d780eb1c1e019c35486db06fe0e1445f81950ada0da419886550df21e14309862f165a29d45978b16965b2dec9e08d7d172e36c20cac05f00d61204033806901aa16541bf83850aee1f14198880503292c2e10682271a712ae65c9829f179906562cf858d095e05d40ca8c39117f22fc4c5419596162ae45968195166130e66e084951b192cbe1cb87070d521bec1bb837f070a0dac1b483310caa1be43c28613272618bc31586bf18260c0408e8b2f0b66060442a89310fdd2cbe57280ab165d3066033806906ee0dfc2c683850fe21f2c1b5836926f219541984c13a83231aa605c5f7035d301610682231a49300e21c9218975b19349f34b6f84f642bc8a24b698c460e142cd864d27e12d9e32a913896c7082c1848aea96bf188c34f4b538a3e429a570c17702e600849dc9259188d1dbe01886210ede4ada53bc53d24b522fe62d8c6b0862317a279c8bf09e610c42238d94917f35c46be843b1af113ce2798d9891070154765446d8c5a00e4236940089e710bc6e240938166041c04940b39b82024c0bb817909e602ca3b7cff707e102ce049846f110629dc059814f886e110c6b8413f80ae02448d740b382f205dc00d88830e0602cc049846f029e19640fe876f027e0e241bb803704da22fc24a9196952f225425d4a778166024c0a7865902ee05e454b801a917f00dc0be88bf01122b7a441c0b30b3e1634049846f095e053c32c81fd0ede04fc1c4817706ee05e46be8495003600dc1368d1904c626a23b7c6590d5216541bf8882827f02cc0a786590d5216541bf876f03fa04fc63588838e0e4a0c778413f8166053c3b7865903f609bc049817702f204fc2378c5b08861c0c0bb81790036313c10d846f18b600c430c8035188e220c8528c770c7648dc91e88f311ea13d4277903710fa31cc63381b905661f2c16583e106d5220e01a8c47189e0ddc1c28c5705f20b4c0448b008edf1dbc049414f8126053c3b7c0872751053e4418093016605dc0bc876f029e318c6da8db10dfe29dc8d0801b04de00dc78a821b10c74aac93f886294ef220c0a78db11b6a024c2378d7518c63644218941101f6325a0a7c093029e024c441876f08de0e241bb826d14ed2a5e044842494ef167c2c684af16ce2b8c45f8495189e086c63548bf9afa086c687476f829e1dbc237817d117e110c469cc6b04c6346245fc46f02fa05dc0bc88bf189e31ac10d8b1d0112006a45fc263092a346468d916111b9220e04980b307120dfc11a8653279607ea3b7cc63038b098c78a417d838a316a003c495000d02ce059817c87ff167c2ca858d0b36317c1318d1482fb0e240be8dc101260dfc146876f07fe4ebc40a887b10fe4aac433903908de39749d5487f993e09e469c487b9a1609e464248158d5245da408cd0b273a48e468c43ff9b821dbc1bf8389051a0ffc1bb817d04da024c0bb817908de2054215801b10224e7443d82631a1e110c68c487b810e2b6a408c59f0b2a16342cd8811205621ea40ac76f06fe0e2414683ff06ee05f413680930b3e05dc2ca858d0b3605e4257801b102a4e7443f846710f721ec696487fa73a167c2ca858d0b3640ac9c1887b8406345240ac089010e2bba3b7c37f07120a340be809318a63114627820304f205dc0bc876e9023021c57943ff82fa024c1c4817706fe05e4059828d07fe314c6228c4f040609e43b7caf309e7021c00d43ff86fe0e24059828d0b3e0ddc0be826d1b82024c2c684f308de12bc1ff849527521dbc131808916bd1dbe6859211190a192c0488279235d11be0bb817908dd13ce0bb8179085a0ffc237c03900350ffe6878c8f1a52098c13c8b5287df0e241bf8ed0838b098c687417d8126053e0bb8179027f00dc00d40b381f6024e09f80931b8102b6106864b2155024e61f809302ee05e49dc90451c1d024e61f88d30126317c21c813f015a190c63793d9021102b6028915e8127024c24a8d8d187e007c09f8093092602b4469814f071205dc1bb817302f2411413691b902fa2dbc38084b51a36367410c8051016505f624991b902f205dc82286230b3e16542c6859b07fe34546ce821904c605f457181c510f61a5c9e99037080e3c6c28183ee87ff05e40bb9045087207141318d20838b05e40bb90450b2a16345b0801b0d2e11bc34983ff15c617e45b88b6904322db42a98d16800f10b401584bb1d9a230400388370161024e0498c3e82db0ddc2c6869b0d3e407411f4093815a04fc469814f0c46167c1c4817706ee16542c6859b02f2024c2158439088a4f4c62f8d71208a09b468a821904c605b40be8d9d0d521c1c32693cd0da105f60bc81750e024eec1579163192505b600f887b10fe20dc41893d4812704fc05688d3029e188c0bb81790126317c028816d0402083410c822318a6313c62b90451022383c62d86fb117d05b6028817702f205b462790451c1e316c04ac07b1056400c04a416d80a2188c1c483770362008c136807b105620a44169003212622549108c5b11ba31bc354870723721b4440a908718a5))) (q (q (ReplayFast.packedGroup 6 0x10ac82c86a10e1a1f049e948798c8604dc1008b9b08ce30fc0ca8879003e024c024915e90f3088c62b4195971e193c43c82010c462e6c2338093001e073c0248137187e16541bf859b175a2cbc3e191f116d21bec38681950856201c1a78795083e14ec9f4820d18a634c46968ecd1a512e3e5c78879826e08045cd8467187e024c0368c05175a024c033837f00da21e25c7c137187e2e743298b8e973b2e6c10084670126003c7428623039e04dc61f83850b362e7462d8bad05e21c9430986b30d3a0d4c5c78c8b87120dfc034829303f1316e10086231736119c049800f039e04dc61f838906fe0e142cd832b18b6301403481f905261aa4309873b0e49316e1bf85950402188c1bb81730b1a05d434e870d0bf2480a5cecb9b0402119c049800f1d0a188c0e78137187e0dfc1c28b9d06562e3c311838906fe0e142cd806903f20a4c3548ef121821f1c3924b9d8c460e142cd82f10f9a1c94992869c88cf00f42334b9b826e30fc10c8d2096d30e241bf82eb25b24292598c62d1a2e114c2cf81770b2a16342cd817900863b2c00d8d1500da18f466e851f029222e446a8b31261a103c25184849663139c286855b0f56347240cc8192399119e317826b039904de09b8061016504de5cd8467166200d409b82011962041c23d88bf2386017c0328b6902022e746aa8c8b1a4a35446a6842d18b532c601a81370402203c046805f00ca041c6588d591aaa322c6928d51086a316a407c0850165119e5cd8623026e08041bb8595070a166c2378467020e11ec046805f00c601945b48101101e44d484d82fd039e32ec2b1854319c7193c8c34cbb820e025c10b82031a49203e5ce8cbb1aaa322c6928d5118ae3534216880f19c52e7667f820b1a6234a421693ea88cf04dc5ce90b708e6119c59890bf0416429a85bc137173a32c62ca837f070a166c08381010126018c03283270a7633fc85b8cb1217f082c66f50b7841634d267fc20b1a5932c628f89f7143a0c2421a8d30973b2cc46718d59071216541bf859b1a4a040407d828d0126322c13c80650a76354428f89c897372e6c09b8d5d1662082c69c4b9b826e2cc4112820f1a492cc603180b2958b03d404944f3850249c4562413784020e241bf858d0b3604dc059800f00be018c030828d19be3204107820304f233dc66e92b52482419c2798cb119fe145c67384f517352cbe3e191a8826f04dc237c00f0066024a158c3770b1a1b54369862b0fe104de1588107028608042ca837f070a166c23780b300be018c032939d0c4604dc23d87cd23e20cc42a1922b06d104de0a185950b3614ec09b90a70406025a059c107020202ca237c2b1020e11bc316814304020e242ca837f0b36017c0318065051a4e849ce8bad23e2150c04b8203275e34b46a28af58a462e72158c10704020e242ca837f0c5e419c0e781cd05de09ac049805f00c60a341588af50d522cbc36286f510262012597c58d0b3640ec94084710a252bd6049805f00c60dfc43cc389051a4ebc4e248138caa1bca279c58d0b3611cc788930d0d8a204c28942b184d6024c17790670c5e08042c6859b0a2e13cc04282b089e7024c042809300ca018c02f837f07120a340498049166213cc2ef8b2e89e70dfc1c4828d15da0d742bd90a709e609e44e042b18b3e1634257859b0a2e024c032806300be012412e81430b2a0e145d691f10a861c9457a86fb032a1acc1f081ad0c2615cc31b90a7275e0ac443c86f7212607841888dbd1b4a39946e84af58b2a163470e86a306ba2bd2857c70d23e5429e2cd858d0a2216540a1853b1a6a34b46948cb70a3e13bc5225041806a04e280ec2791017202c9214ff7901620a27dac53b225d3bce106827906124abc85f81d888d318c42344ed18866105a765c17702f201c400d4e8f8c4200c485d81b698b70e241bf80d504f201cc14680851719313e114807e98730a0432291ca9017471c37b81d901b605144054c1981d6024a5e6c5d303252be603593ac957310e49eb44bf80d203ca1b1cb7b282e35d20cacaf901fe065457c809300be30fc033806900d60dfc1c284bf08560d8c9e944bf95f20654049806900d6017c61f80670df62ae45c78b970e1e188c33f8693097d2f266da91451a612d4e6ce8cfb1a7a2d4c6e444bf81260124007817706ee05cc2ca837f0b1a0e140ba81af06d20dac2ef85f90ad60cc49f48565027246ec707830100f63a14416825d112a12fc6da8b6f1a612e5e2ca837f100d2e3e1068d48958705345e64ab98b2a0e241bf828f070a166c0ba8b970c4647c440383310a862c7455c8bc915862df45c78ef3179b1da46814bc9853e2f225cbcb0b16392e4e7da83e495f34ef457c4b678896114c6bc4b2d80e2468257cc09315f2018c0844af9821216542c68af5012601840ca837f070a02141b1c70f0c461f348f8833106d106561c4837f0e121c1c049800f0092065457c810915da01840318065010a177c1b1828d165e2cb45b3887f15e52d9e5b38c97192610dc4c54b6796ce053c4c54b679a6236446ba84311d1d2cb645f8b2d26192cbe5978d2d041e3662598cc9f041e321a597cb31041e2cbc6984b3190fe2712597c43724592be63848af8832b1c242ca858d15ea024c3548c19012601a4033800f0d520ddc1bf8385032a18b41b188bf15da2cb4986840f0ae2) (ReplayFast.packedGroup 6 0x204603a813702e605e458d8bad01a609ac78a8d0f196a18b420794030a1a345c5988d1d102242c44914b0b98962c2c60c8c4e98a7124c5ce8b1a989f04dc0b981791b22129c07c80d319260974135804b1a2601ec430905298972c2c09b8c4b105601ec028804b01ee324a625c1370b3e05cc2ca858d0b3605e48019037189e312c844849301a60974135905318323452627c4b100ea04dc2cf81730b2a16342cd81790c5a12b48c9840f01a61214281825d04d6414c68a8d1d00a218f430b807b21ca4122625c137285d2c2e35480c1018600f401d803f026e05d4585882b00f60144027804d1ae2330c6898d2d19d6186495693c51aa12c2e09b9037161632fca188d0f0df6186c0dc86d305b218ac6c24b0ba06e400c09b861907e6139c60c8cc31a264ab425e88a7037235446d08d9505961f2c315807f0eb61b4c41887190df623e46d2863b246d0cbe0be8137065e2c2c60c8d9d0c721bfca0d813702ee05e46b8803f00362ae4024927a983304dca164c1384ba034a5d6cb1b02e605e457080d301f22d4e1358f149637129c2568d74961705dc0bc801d000600940118b0b157247a4570806900352ae62cf81730b2a16342cd81791a2a2ae46b84b0b82e605e46c08ab91a352b860b98179191e321455cc4ad120309ac06945fd809e003c00e93a6865f0cbc2fe817c917f4a3c03d45fd8bfa367409b859f0b2a16342cd91ed01ee40fa405c4ad090117f631f804f026e09ec37f914520e221bc2fe89010dbd0cbe0be8075026e05cc0bc8d2d1a7a014437f927d1a1618bc233826b007a091c0e880d305e2129c6a08d310c2e3c8a0bec137012605f45858069117e0cbc4058c531a5a486469e480b826e024c5858069117e05f4197880b00ce012431f8ab91c1e007c0108c5f1896313c6378c47282641cc30b8c5722fa31ca55cc093009204dc03d88290dee344413d8093009204dc31f807b10521bdc0ef830521260dfc03480670b2a367467d8b5311fa10648398ded0a3635843e288070f29202e049804918d634e46ec801f28190cbe049800f10162ae41978d98957310fc5d648bf961603fc57086a901262c2c033806902fa04dc55c8c19117e366469c8cf711fa204c6f048bf82fa2c2c55c809300ce01240078137163621cc41888bb00f6383c00f802118be312c62388bf0c7a05246334b1b826e05f45858ae115723064354809300ce01a48bc8813163634b467591331b492c6e0498b0b00ce01a4024800f026e31dc3818d3119de23f46de4ab9957236c421f8d9095c31aa40498b0b00ce01a40be8049001e1c2465d8b1b01d62b8258dc6fb01262c2c034817d00ea04dc0b993930c2618b431786bf0902202c1218c1314ea2b7c0558b1a99771c2437d81370caa31dc6cc8c5f1a5a33ac6c88da5003e11449d2913298ef04dc627801f18ee0cbc69c8cf711fa378263bc637087e49f403d88291062424c47c86790cea48dc3ce861718ee337c67790951a0531de31b912d0292347c6a28dd11b1237d483985031ad20bc49ba4c4f98d6312c6298c77087e23f2570c0931616019c034817d0092003c6d48c4f003e31ac6258c53087e18f48398ae118ad313e049817d161601a46d4800f189e0cbc0568d38989f183c37d86a90126012409b859506fe10fc31e807b106223e437c8675100a185c38c8df8961705f45858da8988b41a42ca837f10092eb62288d910856112c5748d709617024c024800f026e379421f863d241a18f421f8137188a2c2c4149093082d2c2e5858c4f18ad2e7630c83f095b7079437948d39d163772405d0c30126003c405843f065f0cbc21c8db0901710ac6cc8c5f08a2112c2298d911ae2359491a432f887e10f42198dc5280635f20cacc85231a346a0bec09300ea01ac0848075012601c40ca824306fe01ac1c4828d0092003c09b8c0508aa05f469c8d0b18a60cbc694445588aa502a0bec093009205f46ec8d1b18de3604197c44b253d05f69dc90c3012601248a28873106201ec5d6828115b605f422588d2832b0dfc049806b071201c4146806f0092003c03a8195048e2e746028c5b026e202c65d8ca3193e321c1978c8e99772c2c41488310dee23e4658891f24623762658cd391a7a460c6944c5b88aa2ba2602c6a90cae1c24379480b826e10ac5748e0f175a202c2258d2919ce247c439883127c5202e5d68e0f18d633dc69c887f10152eb664f844b191d2e7603a8093173701ac0844b8f81224072405c09110152cbe64b8cef18c634c4585801f012209e47fb4b0b80f649dc5704af5a01e1fba574c4a320750656049837f00d60e24038828d00ea04dc0ca93af0d52195c3798709021121e66988279192d06561bf809300d60e24038828d15e504de1008195026e2c2c5978467012601c41008195026e2cbc233809310f22c2c034806d071216541bf859b044e366467b8c9f15d22da41498dd90a86378413e8af4965f089c10c8d18826f04dc61f4ae98d52065410083850b362c2c32c8879250e089c10c8d99193e33dc68c80510c5e119c0498c6b001e007c04890c1039e0bbc1788ccb0e4a0434175826f1fad21e61138ae8832b08043118b8f0c9e0654354870723223bc20cac137187e065443c82231ac121e609b82011736119c61f8195012630140388b9d171e2cbc43c4b9d84463542597c64f0c46)) (q (ReplayFast.packedGroup 6 0x4dc1c4817306fe05f4040842b2326025421f845108962dec5b38b1b1ae207fc007801d007600f472f8cbf1a1e360481382930c36323c025827d169e01dc9d8882b105234a481b88450cbe446c80581b92052146c182811f02a2339a0ffc13702e605e476580d31a5203e412e826b0c7e323c6878915004622948294095810205f421591931afa11140828db0810305f409b808103fe35f401280951a720acc6cc82b10c96013c03d85fd277e20a2158c081012a34e4027817d03fe35f40128075026e0ac403d8d19105618bc233826b03a2400c12382ef05e2332c25e8ddc8567020404a8d39009e05f40ff8d7d004a04dc0b981790566003c03582b1193e01ec68c882b105209ac80186f701a6459433dc49324dd0ace040817d02ee05e41598d19065f00f400d42b382fa02540408d39026e013c0ff8d7d004a01ec4159037200601d40b981b10c420ac412183f3037200ec665812512810256040817d03fe35f409b8175012a3b2c01d803d1996346431092ad056635740268a72856702040be81ff1afa0254765803d1a32188401d8ccb004a04dc03d882b200640dc58583f2812b07fc6be8025026e05cc0bc8d9900a20acc68c826b007a034c2498094856701440ff8d7d056200ec665862100a2009409b817500f64ab441588291aba400c81b909307e612f489b81b909ce37746e282cb0c561f2c3ad87191bc244b453942b183fe35f43108025026e05cc0bc807b1d1e20ac12e900324d6034a0ffc13702ee05cc0bc862d007e12b48c9840f01a609741358d19004607fc69c8ecb00363664024806900da01ec64f8cf7105620a481b9093036e4634896861f1bb2378461a88d283ff008c03a804f00f620ac41490370dee06dc2fd861f122a07746ee8c9f04de140c07c8af9090902060be807502e605e419782b301020074012802300423b2c58d881101a621ec5a9408185660cbc0be81ff0cf60ac448f867b163604dc76593cf007e00ec01e8c8f1aea32fc687804b00f620ac917903701023612158c17d065e07fc09b82b11d9600fc01d803d1b021bfc5d642b182fa0cbc15981ff0cf604dc0bb81790562411443d8f151b6a34c430d8362856334a4158804f0f3201ea43dc62d24c91e669d787988cf704dc007804900e201ac45f845500f634a49478c8e83ff0acc197817d026e0e240b9837f02f20fa40ff867b001e0124035828d117e129c60280d304ba09ac03d8e8f10f61e6245fc8bf1a6119ee0ff82b3065e05f433d891f957234c4027891e95730e241bf8c0501f20a3248fc1370c7e247c9d388bf917e325a48fc13707120dfc60293a7051919ee0ff861907d20acc0be813705624ebc33d804b00f61e6641488310dee23e46888cb08cf7321c33d8363809e41c2158c07501aa19ec07c86390dfe34c4027836283ff05f41978ecb007a00ec03882b3026e49740ff8cb5198e460c2538ccf0d524f3c3848c7f00963a3c12e82b083ff04dc1978ecb02fa00f492e8071056601fc4158829200640dc37b884518a612f445381ff0d521e6478a8db920a618ac12e86d30df62cc23ccc13727ca345c6e68081a0a618ac12e808083ff3b2c01e803b00ea0e241bf891f05262cb48058249063e197c3cc807107d2460ca118db503fe117428d911a923f03548c1867a8f33012ca108c968cf7167c2ca858d0b3640fc07c8db485670cbc0be81370cf6247c007803f007600f455c87030f324f3c5d6861924ba460c91b86791a36333c31d879d255a37b46b0832121be09bc60c88ad116221f440e82b303720f848194c19a30612f44538de9194e508a5d6c1751a1e32fc30d8d810c7219d447988f9206e20c410f93e3278d1e66381803f007a00ec09b87991a1e32fc647861b009601ec4158831206e23e40dc867505b218ec31c8d851b122eb46c047998e0600f401d81370f3205d44589003106623cc03d92370096013431d8c8119520c9488747998e0604dc3cc882b00fd1e6609b925d206e18641f984e7026e48dc33c863b0f3a2cc465a8cd703720b2c3988cd30c561e62598c137246e18ec8c1861907e612f45988d1b1a3e34745d6c6a90e3218ac8604b31a06e186409b8b0b837204940b98950957304dc03f817d123e00f401d803f0cf60cbc09b883111f22ae4585883111f220ac80181371a5232c465b87030d52195c25e92371a8218ec3158d450e32184a585c137106223e494e4ab99a1e342c30c87030c7e19d248fc67b065e05f409b817702f23b2c55c8493095a2c2c598807b105620a480186f7211234a448f801b00d62b82598c17702f2012400d4b0b82fa19ec55c832f1d9604dc58584ad092604dc4158831200623e4844929d1a512ae61978ecb0cf605f409b817302f2034c12e8ab920a6219c4188b0b80f6013c02580f7190d2ae60bc817301a609ac76581371a161c0c027863f00f620a441886f711f2247c6889237157119ee197817d00ea04dc0b98179003a009401180211d961c0c408862d095a464c20780d308ae09741358d17196a342c2868d1d0f5619ec77e8ab995c209bc57c48119a1e32fc317846704d607441778246865f05f403a8137065e2c2c000801d004a008c0108ab90c7a20442588703166212b4a188cbf0c5e09ac0e8937f05de36146a691491cf92cc60b9817901a609ac6878cb50c5a464c20785050909) (ReplayFast.packedGroup 6 0x5b40408ecb08be024c037806b06fe0e241468811032a11ac311865108561c3434d8475009216542cd85fb0bfa1f0c29e84208bfb17f422493b11b0117f66798ef31ab117ee1bb837f0f9a0f9c2cfc17302ea302a23acc872762328a22fc0f701023b2c03b838906fe0a34408816d085601dc91380811d964ebc1bf8389051a05b42159193070a04149ef8b8b21fa0cc46e0844519ce36241f7c31116fd05b60408077026e0e240bb837f02f211d4235816d1d9647941468c05003601240378105275e01ec41588290dee471c1f791451a910fbe2cf85950b1a166c6378d3d207e4a4467d416d80ee020423a846b032a1c341f78623026e35c40b68093009201ec415882920061bdc22f80691a5a45146ce86a90c9a1bbc37985fd04de1b3c33d81dc88bf16541f7858d0b3e166c03b808108ea06546b8816d18be11ac09b8093009201ec41590371e663454417889110521bdc386862308be36748a28d2d0ca608bc9448c8b0d3a0b2c18283530f3a0d2c6a8416d826e05cc0bc84a701f2034c649826b009605b4689447587de11d46d4416d804601ec415900302e605e4747816d244111d6040817902ee006c23a8077232a02047658137071205cc1bf8179009201bc035828d10224ebc3cc846704d608e4069849310f6009403d882b1052400c37b83f10bf607746a4487b99ce34a46c08d4d0c8a41ca408c65112311e6640887991aea2f2401293a4902305cc0bc8d1b1b02008c747807b04ba20ac069900324491e660b981790e021e6412e80d3092620448a28a9710dd20466858d29004622ac910479996de342c7478d2888eb01d40498b9b026e02041f78093102211d402480770c4601d462f801f00f620a437b810900d234b48a28d9d0d521c1c3268798902301246c88c631d9601bc035801f1a6233bc5978c971de6355223ac493012601d44088b9b012601241f78077026e317c0ff801f00f620b444a8474902342441f7807708b236a223ac8dd1b390fbe23a83ef003e31ea23ac07701020fbc01180250006188c09b84751a1e12b407b8ae123da47a46858d1b0ca61aa438387998dde17f4367447580ee02041f78025026e05cc0bc826b08ea034c2568d2923da03dc647446b804600940b98179032a383c68784a712010fbe23583ee88eb08bc233446b88d601dc31186a90e0e11d436780c90da111d603b864d0e0e11d22fec6a906ee1634622446b812601dc04083ef08be01a432686a90e0e014409b807b10521bdc379826f254e352222fc64d0d521c1c1c4837f211a188c32686a90c261c1c1c2859b08be3bc423587250e761cdc94490c30da111ae311864d0d52184c3838adc88bf193438386a915b6024a1f7c1372156190c6f841ff8c461aa4383864d0c261a6c0ff86ee8567079414641ff8b2a0dfc83b41b78e1a17dc26a419588d6502a0b6c493182502060078093007a00ec01f801d00ee04dc1c4837f010205b432981b703fe0fbc14981fb0466117c02885fd0f32204403e82b31052424c0ca48119b0242f46474799801e024c01d801d2702333a2fed3811ac10ace85d82b288bf35c46618d1308be35421f7c00f056303dc04941ff8ca6003c049803f08564f740b0870d094e4f3406086d4836f01dc0b68653001e024c31186a90e0e17f20b6c16d0102003c04980770c4604dc408800f012600fc6948d2d086600749c08d3c82db02040078093007e01dc09b81d3009e07fc9ee816d036e0fbc9d782b110521bdc8a281dd0c963672158c01d00f906de386800f0126188c354879882db003c049803f010207fc9ee81d3007a01dc3118075026e0ac423f86a90e0e19340b681b683ff074c040800f012601dc311813703fe0ac4408c6a90e0e1e6632685fd836e11d635483770b1a311437742b1803a013c03d88290dee424c8a290871b3905f60078093007a188c38684a708ea05f20ffc00f012600f401f862300ea10ac0b0870d094e05f670e823f0f9a4fcc30680c10da505860b08433088a36420b0cd71087235d2040c00f012601dc03a808103a605848b6804f0ca200f401d803f003a003c3118137171605f40ff8cb500f63a3c415882904ba400c37b9221228a124c8dc8cce83ff00fc5c5804f007a007409b91e7105620a480186f7228a07fc94683f11a2e37242498e8f04ba46e20ffc03d026e17ec31081dd1a3609bc31183770b1a1aa438386f1188a06de36780cf0da105f65c5804f026e32fc68791e7276248bc4148d811b0a1bdc35486130e3236243248915274e323a040c077001e40b403b800f012600f4040817d03fe00fc00e8137036e0ac42fe807f1056400c81b87991a9a494c6864799801e024c01f803d1a4204dc1598d8c8bfb35e468b8d5908bf188495642b38c423c62158c59b001e19442ca82b2836f01dc040817d056219440db42b38466415c5a88b690a7a40320dbc00f012600f401d8cb5007e32fc3108cc7003a01dc09b807f1056400c81b9221036e124c12e91b9001e024c01d8ccf0e020e241bf80f7052631fc0fd827d0d2e2e82158c00f205507fe007916c82fb020403b800f012600f401d803f003a04dc6948cb71a16188403f882b200644dc8b68d3482c319440078093007a188c0bb85950b3605d4386845f1f322d7c34d823f0f860d643e681610a79025611991b28103003c8ea807780ea))))) (q (q (q (ReplayFast.packedGroup 6 0x33fe161838e99f7182c303879699ef00fc2074cf38032059a677c48708fa01942144ceb80c607da673c251075a01d47e5826c813b027412d4813a532204c83e4cdf85c20e3a66ec5dd07be202266bc1330311334e3768612999f1e143094cb58ade32d2665c3bb10ed331e41383e4998717440c94cbf877e064a65dc14d0ba2064265bc3ad026603440c44cb587ee1452658c613195207c41944ca98eea1dfc3094501857e1402653c1bb0491328e37186e70c25327e10c92a48f670f1c3d94c9b805a48ba64bc7dd20c5203e218880e824f00b4093446f8c9611ba235c22d08d507fe21b81fe992711247fd4c8f841a4ec261cc0551871322e0278ef2990f0e649c74c85887a4ffa640c43d215131fe21b8f2298ef18847814c738c7a41222aec4430ab9129e22384a6969f1d2c5a74c6f87964c5a56dc5bf15b524062e4890086ff185c1bf43778c3e0dda635c0511da131a601093e298cf189c9f44c638ba64b9262fc3ad25e131462298c5098af086c7414c538872466a627c05b1cc9312e014921a988f00c47314c45805e44da61ac55724451f7e02a91648d4f1f7c3534b6787422d9a58dc5d316352bee1e38afa917f0e9445f4c3180ba4a9a610c5ab26413076224916e897b00bc25e40dd8a5a037220dc043083530663149288982b083c91c4c1380b644b243cc62f10f1178631885e09817011472b4c058b8a4d725e4c23b25692eb62398f10973701c488d4b8b808a43ca5bdc3cd1f6624cc2e98b1b03221d840a1853c96d3169425b85ea96cf16c49ca4b5f8b620f94427939496a740ec8c9826c96a304c40c44b4f857e04cc8944b318ba6249c7d9893303262cbe13e934496370f343fc4b0b874a16cc4068fb703024bac3f54b0383c643a257dc5cf25a92be63ba877f27252bde2eb83d910092bb62db84c70bf12b862e98fb31266064418687f895bb172c2f44adb82661d2c2894ac5875a05cc0628fc50b160622561c5c90b5217a255cc6e920f92ace6348c670b4114962928190952f02440138eac94e717343ee85eb20c6238436d8fb321ba03540c9491f8bd2246683087f89203151c7e648fb87aa4ae2469c39925bd22fe2d9818291570f743748802914b1ddc8c7487f87be177483e88050dca463a43dc3df248921e601e826b03a120be24d84a90b4120463158e92901f009430c863d00fa420441588292006424c1f98549181d1e66011861b2101049e27882d9024d19ee0278d108bc3010c2f045fd88e6394a2fdc063046a24d22cfc4cb0d3d166e32787c10d41129e1098e8888eb0184823446f82924544787446b80c6197472d432f865e089c1068e98865f381c1078e0882f305dc0bc832e88bf1aa41ffc6570ddd0e16315914286ff18ec3cf867686ef0b640dc41ff80ba3c8a0dbc00f084905f627a82d9160505861fb8486829f1eac33b4137861247d2059c4a30d9d01de30c844720e101d603a8c3f00ee017c562407786fe0e2403b80b300c60a340418137029e326c69a827915e5053e0a780b300c6020c0308065020e16542cd80770a760dfc1c4828d085604dc0b0919302fa364443c8cef0a3e2bda0bec049085604dc21a844d1926317c6968d99012207fc61c8d9c82c305846ca8d91088235c20b0c1611af210d46ba4161885e10b46d6414f826e02cc04281b680ef058403b8065016501de0b080b3020e11bc03b817d026e0ddc1c2806300be117c6968d91192648e413c870310de06dc43e814f055e18b489a909b232609741ff8505039a074411b82fc88bf017c656813702fa01dc083806300c201240db8137086210dc6ba8d3119de18b484d919324721414631886d24c2331a0dbc083163901de03b8075185a04dc1c4837f0166018c02f828d10fe020c579417d80ea203c61f40818c96017437b90cd03b901de03a808100ed05b632982332359020623d8c3e80ef188c03a80770102194c34f8235187d02060ff8077026e0e242ca837f070a166c147808102c2017c03093af01062d7c351864f0f9a2024194854302d9058603a8c3e810304dc03a809323264ea4019817d010101de03a8137071216541bf83850b361c1c40380770ca6193c340828f02c2024c61f805f00c2150c19893af02db05d45598afb15ee2b0c575416180ee194c383870d00ea04dc8c9816080ef1c1c3868075026e01dc049919302da0584049416d987e024c1c4837f01ea08d414981fa82c30404040cc21184a30c460e8c15085a313203bc70706fe1654403862300ea04dc61f805f00c64ebc1bf80630712017c146806101061a8457d87c10f9a05d41bf8389051a2acc1bb8385064e0f9c5768aeb0ace2b0c57b407582ee05e403a8077010205b4215845f08d606dc38681612326006c0348108836f02040b6845f00ee11d423586530856188c03a837706fe1a7c11983e7275201a40db859f021106de215919302c2129c0db446b80ee05b421581ff010205b422f807708d611d69ee819527a511ae040816d08be11ac215807700ea04dc23a81612326459c04980490212019c2fe8873106217ec00f8021188d17f68a28bc9087234b22fdc8fb08724f8c675447582da117c03b8081032a11ac09b8d8d086634b4027864501fe0414649911f18bd11ae6ce8433087210f46c08db52806372222fc07508be024c035810901023b2c6a4813700ee) (q (ReplayFast.packedGroup 6 0x4a9e31f81dea54b0f0493ec34307c9436e44e893325f1222e3b2888a9e17090493e82469273050c3b086db1e15222e1e38339057205c42e98b1b18c6436c49c80d50496222c983828ca53f0f4494ec36107cd381e1ec8e06828317043f886b50d8e0502948c3cf06aa0f9a947c6510c254a361b9832aa1770f5c85d52898d32091a941c3d503c60d54941885d12762c6c9a287610db64d4a941c355079a174c5e6819101aa050c91ad23511f549fe39390de9f5f0f3c3bd8faea46b0e0c5814851874a48d216dc84d10a2224c44382daa4fb00dc9ad527b8ade1f6286cc3c70ed2436457d5277858a0e3a938c2c724df1ce4865526b9f6624cc6da83831b4149861289241126e21646d047478e8e1ce466952598e8e1f62929c39d0b5a04940c052478b66049499b5245913e490e1dd83e4a4830e942d98d7c9b430f346d04cbb878a32ea91ec5b325c24c2291cc80d030139660228e58a46b20347db8fc110b70b5c3f54317829a174418b885b032148c60d98efaa45f18943ab4ff59fea0b7a916c7470c253f2e2d983a51f9622fa01dc03d00760be2870d0e11139334e3758cd2a4571aa432c86eea44b186c0dc5223801e04e2910c3b121e5486e83f9196a4330ec49bc921185fa010417d520d806a08fa897c185225d480e80f884c95c30f1c570884ca3f3174c1e68190a3e70f345704bcd879a2f328f4c403026a40428f0d197006e0be2707ce0f141947562c7819c8177095c05d923aa39b1b6c14851cb8db6035414846118c2218343cb51c58ac213648dcc3f7202146ce0ac932aa35f18ac368412f825e46b60e482fea3534d3c40185d90cba1e5a853c67d214d37466e887faa3431764404519b875e335c099912e8627216c189519785f2447c0e651918c5e1b428c7c1e70521462e36d87f4a30f1da43fe5185857e1d2439d8cb0a1731f9c85c50bd87a242f28bec4d90ac245de2dd83f70a1d45be311869d0c1a1b4280fc933203e1f741e281711f6624cc5e6830f01aa224c1258292a2db05640a9801aa2cb458c036828c861f0f1c2e98b1b061e064267fc7e519fd458e149828d0cb207f28b0c3b1265d410e2dd9042a2bf171483186a920f945562e086b520c503362e183af01991a9638c86a50ea9454627085a0a2871d446a84e6387ae398a89bcfdb1e3144be88f928b05f144b649387ee9b6b174c1e68fb3126636d2894c3d92679447e17c863305f9446e39387d889cb066427250fd80de059a87dcd7d10b143ce17d862f1a6143a61d192dea1c324cc58d50df8ac63ee286ec5db0339433634987d8a1873efc3f550bf874e40a272fc2bf1cbd42f61d383e6a177176c0ae819ca16f196c3c950b1904a24ea7e5c8551f9542ae3728802a15316642c58510a14f19743e85091909e0f92846c76720ef135c292c5d10a4941ce02f80630519418e94c92ff20f941261d682f704d606226f8c3c31be13ec61d682e11f6141162079281007e09b2819c3d107cd40a61e983e6a04f194c34e4dbd8ec2050c6de50258446089c1068f2c9c37082c70d501f8db64d1280ec3a51f81403e3298248a01b137c3b9873b1a6936e61e685d31b724d127fdce4b0436385a7fbc4311c6d3a661e68e989f9b388c1078e4a9a2f0e9468b4f0381423c0a6cec3a50b6636727e5c9310fd93ec6133838e9f33249c4998afa9ca7394c7114cb78b7e32da114cd6f1bce08a462149298d3a24a432788029e67193c3c94f238ba20f3457d814d1b713c661e592f885cf0b9c1c74f119e5e388c10e8eee9e07209445f4ef3857e1dec1944ef180c2059a74cc251051a3f9406a86db1d322f32768d303030e200a766c293051a1964765c06303f93ab6124824100c6437a3b5c0630ed53a667d893449d171dec94c4e8989da3d22741c5cf18dd39961ed8fc29cc71e0472fc15d0655335e2df8cd69caf061c80581f700da14fa729ce170412392a6f6c2bf1b2a3f143f28dec9c3b0f540dd835103c63f9438382409a2f3f043f5811d1a2d383e4fc833b132935162ee83df1a8938261cc87ec9c0f1e344044df98e8a30126fac761163537c63b2933a9bdb0afc7e283d50fce32c26f4d0010521379632a879a9bc31bb482e4ddd8e92070c17f487fa0fa1b8443f4dd98cd61ee26a6c0a1030535166a68d4519b93746663893c9b9b400429f4dc9883e14fa6decb1b1b733ec40c84db596364aec0c84da583e23f926c8c3c11b2136869a29025179936763f78fdd117d36663f38255071d36561d681c70e920bea6c8c927126236365708cc69a37034468d4d89838e1d2417f4d858e4e317a6c0c695037609026becfb70fdd35e60bb82c11f8535a62d983a51ad206026bac68d0e921f5269cc0f11a7135c679d8edb06123d4a066c12f019935a67ee87ea9ac3144c39387ec90331c4c3cf88189abb01b40fd4d59825204bc00d4d5587b20afc3498d2921f21dec68e86e121820ca26a8c3af21c135368f5901f00d221ea6a2d1c5203e01b40ce4d4187f233ba69ec38306ea0bea69cc0ef003534d616187249033206425e4d3185f60bf4696c041039934a6161873b20c934963bc91f89a3f0b0400d4d1d8e921f4268dc5c30311346623383009a2f1c9c1804ccf8f16333a68ac1e501e20a42689c28f1a1a0a4a688cfbd071d343e01e8e849a1b01a40fe4d0b8376090a681c6930e1d) (ReplayFast.packedGroup 6 0x146c92a8f4b0a3e3b5480d90871e5d5226100823b1e363bea23cc6230c9e11e4a44948b8e1a1a7aa44d4730f761f0c3e08f571d123d24100823b1df6311c13181031cdd51ce3e18f490f823d5c327842b28e5521e7b6842f1f0152167a48f7b1e123b5c798830905aa0d2aa41c7350c023c3a863d0c703715206032902ca4630d04918547fa48224daa3ec547158551ee7c291d920023b741848f40a8f30a944d954778676265a744ce891eb951d6032808ca8e710bc2248e2b240a3d2a2c4c5970b12143aa38c5b50a1e163c2fc543d874e50f41f3546f948e29642a88a1e9233172c48c546d8b76143aa35cf151f3e0b547a9546997361e048005467842e3d5a911c01724455196789842f1e113ee62da855f1f71518e336833f0f7151861cc8add123e238c4768fb7104e517e70487a307c951761ee8802a8b719442105459879a4be293ec39324f9515e2e4854d0bd151561ce8180a76b01a49da4ef38796247a6c0c3531de535561a98d54990b0d7c6c0480f80a2203a3ccc2210f312d760118c84969f0e5c5ae44e3875e2d3a1bbc02d06ed0b2616484e290d701744354a73879a29ca728c1431ca14856342921490970174425509580ba425257ac5a715e9514e5018551141138961cb8e249e73086c1018f38a5c305dc9704b31877a2cc297ec5cb25fa17a2a22c52b28895146512854b14ad474e4c8855113153cfe71884431c893a962ab91d29d2f3cfc74b827b1d49513e1d187eca89b0e840c14a7b8bd223844718933101a1fd40bf8a7a9583172c2e68ac0a123364499c4b5d87422d726bec3991af93cae00a800f01a5389684881829c37386c795820d1c49386e1118e1a95b3172c2e685c915b1512e318840ea8933f7499c491d877e2472a23c27d179951160378426a02f405c2f554438cbe184aa20ca670aae289255ec4ad15792cae2d285a31655509ea128e31284e3912a0cd4190a2d246648c85eaa5fb4bf4470543f8b964c8aa1ec37b06e20bea09cc04f2165045608a8138a87715bc242543989020fe430954378782325aa1ac383057e344a5aec3a516b950ce8058246a863004c160812d232d335e1d78cd69cff137473f53ff85864ffaa17c44b1ecd2d7e1d08b5ea8572d2c2ab8b28a8530e5c0c15425a84a3dbc2198f82a84f10c471c5425887e112c7b054238c5e1b5a9e6c1430a7d3d561d78d591a3e4f32713ce27044608947224e279c4e089c7aa4e29844a38a2a10c6250c520beaa0fc62708192a0e1cb839515055076504854714154096525854714a92a6e2d485a50b462a6a48fc5cb123d38668128e29041e089470c4e29a04a387c1058e28a837182ca144e8f84323a3aa0ac2ef2829506681d82fe807700ec06954178186006aa0ad03b281539fe1608e7ea81f18bc95953f78c0e4fdaa06c38306ea4782a05c2f10a2d501e1778516a8031d4c17d4a9d8b4e16a42d28a9ca7ff1d0486553fb9816144417b850ea7f31d0469853f5875a0bf2554c5a70b52168c554480986e22022557c39707322ab42a68aaea7e320345b34cf79efa3e3421f8e3e959318b42034abd8c5a33da55bc03506012ad655b8ac9157a0cf455a53ef87b21e149814a85872e0e541cc8a84a02f405c0c853698b9a4da40c853eb8612412a9f2d3e50a9a154c5224cdf85d2337a77ac7e3057e3bd29f4c98713320cf44c453e79316155c4cc53e594a6151c52453e38c7219d29efc38306ea0c029eecd1f071d3cfe13e82791e7d4f6630786070ea94f5e4bd855312e54f56469839910ed4f4e2a98990a7a317341df93cf8bd6405c0c94acd841e30c2564c34706762b22563cb9303252ade55b8acd067e2b1a9e6c1890036161c08d53cb9412154c50853c7936a15344d753c5854a0a6c4c1536b8b9a0efc9b553c1986a294c2a58a20a45b226c2f64cf3802a33ca6d0c9331f6609441ea8da0a2e3494c8b88cba8e731ce491642db82de049416d9252a65b4cb460253bf8c561b4a9dec5bd20ea1fc29dcc7311fe94ede6378fdb26814ec67ed87ee85bf1c9c16f53af8c463faa9d6c6330ead4eae1ac81e3229623ea9d4c62f03a11ab600c82c50d5937761af8ddca2bf0edc8af53a78bb2201a9d2c5d9269d4e8615c8317878a0c5a86cc62b0eb9346e0a690d896a30ecc68d40cb8b7e0ecc0658b50a73f0ea495a539d83124a1413653998db6461e1e39186a72b176c89d526b87aa49aa9c7c3ab25694e2615c8ff4a7070eac956537f808209b29b9c2c516054d761cc87eea67b1dcc99e53538ee61df4993533d8efa4e4a99dc52d0f35425e32d909689ef0fac27b514d8c1e4532581c35916050b7e08e82dea56b0f3c95a5337846a1f5a49cc0d5127136f61ea81e3079a174c5818dbd06510c5615c83bb24864e1c18a40cf837a033a8b5c3b522d54c961da838ea6430d6419453178c5e1b3a7fac39d1fea494a831c6b720c54c262dd85a1093a145a967c3c3259d033e067826ca60f0f4c94e526187a24982981c2c706514bfe0f183d51d314bc615c82dc9ba30f046e844e389c61c92972c2b925c94bae49e87faa5cb0cd49c452e18fca0b241c752d99f6624cc6d041618d3215bc0b0527f87264a928c3c5cf230d3f067e087eb023a49fa96ac80d24a54aee9298fdd184124f61d28937127a4ae64288cc6a56b0d5c1f352ad8b7a4fe27fac1251fe9))) (q (q (ReplayFast.packedGroup 6 0x39a2127c24f0c461eec327840d0816128424b850b193d093e29992e28013041c3e087bb0f3a000c014869500121f0c2158ae9047d049e41c886e8017420c8b44009a4960804215823520b2234422c800900860652004c415024e00247068e05004e0ddc825886500160d32004c02300124872093ce471f0a3b040288c9a80170eec432890d1086217c30f81d30ec2002461e8c411c1a38141f184f1024e098c39a800b021a0aec3018e13063247ac444826f049e2202004c867106221944218b5d1d7a049c0048c9a88b33ea4727843d1f1100a621586230c9e1f0434f802908b200e446e94690e1a235a46ec7c1000600a422c804300721eec3e18045001e188c327842b0d3e167c38682ff0856235c20884270f0226144c3946b28f6113c72782d51c2d235e46b88dd1f0a10e47ca48dd887a113c7c048d79c8e390c21a8e3c91a3385c78e843d1e25167e7888211040a385a22cc029001e193c21587c108b210940fdc1fb1f023d942208f8488b3188c327842b2915105616982d51d8900a6311864f08561a7c3e08029082a11ac385800308b21f0c2cf881d23ca1c44a3491d9052222547bc8f311dae386c13e830915d61e049714895889200947a08c8b1db920767b284491f091c4675384491d3d167e311864f0d3e1c2c0018e3d23ca3934705827d23b2384c971913d0f02388c1488b6288d711ac71a8e470882390a235c46b089e11247b6446b9ee611147ca44158f82193c311802908b210ac34f840b08d6391c7c292331e8212b43838e79082a3e9a235c42b0c46102c3e0864f0052116434f846b089e128c25687071f0239d47ce9233003e323c79d446b9c7a48cc71191d91c260164311840b0c9e1a7c37d80030416465438386c51c0a39349a18b6f04c6385a22cc42b0d3e01a42058459086a10f40ca8e4288b3391c21c84cb1f2901a60348e4708663dca034c42f087a38d2014c7c1005201a408381fb83f63dcc2168f9483f7104421a948682d7519478e40698052188c327842b0d3e1f040348f651f0a1104386948680d3193c21592048053188c327842b0d3e102c03481010d8a51d43dd8f890c46193c34f840b081a000c5e4816b042e0b5430f8e710052139c3ce921d10ca243439a8711272505ae2fe8f1280d304043e0864f0c46000c215869f081601a473c86fb02d607ec7a0805d0e0e1b147d38bc916de098c78e41fb95f23b2a0b5cdd51bae082c10b8f411cc23c72034c42b086a44943e1864f00d23b6c28f816b060a3b2c6b8416b8f761f0c311816b1db63e7c6e08dc300061e740fd82171e2a11ac1058f3a83f7016c6e08dc30696223c44690370dee211447781511e760014730921d1e2905ae16581cf28d501a6311840b0c9e167a001c6230f86193c3e08f5703f6000c21580690d3e05ac20584591c5617f47a5843509963d4a22cc64f08561a7c227843d1ea63d2c932870b246639bc7ad8f2f082b007c647416b9eae003c01c8e2b089e10f47a9902d1e9501a600181fb0f861f047ab8623040210ac0348e2b089e10f47a98f4b24ca47948ec92331cde3a7476a8f2f003e012c5c740698bfa3d2c21a846d1ea5000e0fd87c30f763d743e08623000638ac01c8bad08e617f42068f4b00d23b54030816b040208ec11a8efb1e5e187c20a811108b239bc78d885f0dee424c8b490c9060a146c77844598bfa3d2c07a91ed1d3910562dd8f5d1d76475c86f837709ba059c42f8187860a1bdc8b4416b80c211cc8e440698f8607ec0018e2b0bfa3d2c31187c11eae1eec7ae8473175a124c01c864f0a3e01a434f86fb011a018c79790c9116e225426584bb1ea501a628f8201047608d477d8f2f0c3e192c86488b5117a40dc43a8f1b0fbe39bc07a8e9c80071f0c0b58ed5009a000c737801f00f21f043e18f5702d63b5422c8f4b0a3e013441490930829000e3e087c31eae05ac76a84591e96147c02680691d3a105445b88b9117a444c424883300f201fc00180050402037c0a8891504de0c140c38f2e80d31f0c0fd924b1ea61f047ab816b1daa11647a5851f0f763d74311879d00d2237440e88d111ae424c41990c9189e01fc797864304021c5c7ad40698f8607ec9258f530f823d5c0b58ed508b23d2c28f8d6d1ade193c3498699122a3cbc03481fd0e2e396c3c08f5b1df608643808b3e922b432445e8833041a01fa22cc1fb0c4611643dd87c3122a103432791ab1d0e13fc6b68d6f105e14cc2104e87922a10342dd8c9fa1be108248acf5d0086011417f8ebb1df60b644ec48dd89ce13c420680431d7505ae0fd87c302d63d2c22c91d882d71f0c02888dd02d63cba46ec1fb0f861eec7ae901b0d3208bc77d861f0046327c8c98e6e82d71f0c46e88290dee424c864851b0c961f0c10687df22d230c40b58e9c91bb237445e908687db007c1f648dd8c9621d446e89151d3923760338875032e083402891e722d23aec1829018903b147c2ad41fb8f863d243e08f570f763d740fd8e2b183a22c4419802528e611e4797807900a201347a58ed523b21a6480d4479809e0fb6106807a83f751cc3e187bb1eba3d2430e87c11eae3a2432784791ea60404737849507da22a445688b12126225440e9489291a07ec7a58065236107ee015849511ba3d6c8648f2f2036018c0fd87171daa09bc74e805b1d0d432632590c8a91b) (ReplayFast.packedGroup 6 0x1e747738dfe8de321843f186f11a9e211491b48618c7a18fc69746f18fce1f8c43086550de21bec91b8d8e90c337fc3f187a70cf2211637d86f4908734bc6958d470f4e11ba3ddc0370fce1f9431a86130c6e19543dd8d271a8e1e9c33c846d0e0634ca3ddc7bb103a1ec433c8703108620fc2368d92908711b46df481d9ad61e9433c87030c391eee3dd805d103a356c6b5913506fe359a40ece7d103a180c6e98703216520762389135081637dc25190b30e0636ea3ddcd531b2e39f489a8da28e231c446a98d2f1b3e191482a91831cfa1ec46b98da3226a365a388cdf30c7a415437f91830cea185c6c78601989a180230ec46d1aad180e2368dae8c03349c6a187b1226a34da2fed0930dee305469f918d1a5d15666cd8d7f086630ba29ac6190c2e361a299c3ab0fe113fe1ae9032892f12dc57a446f8c3210c487a446b8c9a1964121445989da187439a44158c7e19da1fac5bb24ce145a1f1c3c10b4e51821a6c6dd192d0d261d18af48633188c327869e840b0ec42dc932e8337227c451816b901a3edc44d906b0fd503f619e924280530814237400b875a3f0c6cc86f2801301848e1400580061f0c3dd87c10f3a00a4004800b000a03f411a81071e7503f63e0800901fa01a6034881d1c7903f601487bb000610ac34a8009000a1f04034846b01fa08048f2816b227a388a0b5c42b004a11243888fa91e824abc82c882b1e3a40dc90e40fd84023dec7988e351eca41648f28f091d3e008c9578861243900163ce87c10f761f0c0018029001203f40058f6d040210ac0b58e9f00aa09e408380691c6a3d948ec8ed70612322c0ec800510e221240a8851b25c505ae8f28f65020e01a207ec79d0f821eec001802900121f0c005819b040210ac224842f063247640fd8e3d1f1208ec30e84ed02d600c416a921d10be219437b890d0e6a18043ef80fd1d410c663ce87c10f76000c014869500121f0c005819b085e1124100842b069218742768319047611ac7098e3d23ca0c2402c8e0b04f2076443688712006212446a92e30a3605442ac80050bbe3c7c1fa43498f3a1f043dd8003005200243e1800b033610bc2248f891f3e520472743198f3a1f043dd8003005200243e1800b033610bc10084ed063205ac76c82d5092d0c663ce87c10f76000c01480090f86002c0cd84ed0c3a1124100831900620b5490e849710be219476d86f7121a479439a8e810c021f7a18cc42b0c9e481470b419b83a610ac7b98fa91f2a066c0348e471f0a47648f288950e21066e100823b1e3a00c490e885f0dee066c8ec8f850c961f7c07e8ea683374fac76e400b840210ac258846b03f608ec11a925523b2146c005819b1ee63ea478e8edd00620c2402c921d10be1bdc8a281d91f4e09e494a8ea6833711047bd8f09290a3b5c446830900b221148c0904a80173cc42208f40801300a43e0800900160c640cd8f4086330c6421a834911ae08d479a43498bfa113c9198e2286333cec0cdc2352466235a005c2bb001200a4100842b0006188c3e187bb0f821e7418c88d7007208ec5d6840d09ce16ec1a6819b1f3e3c54a358f810c3e002c27f84971db60d2429a882e869311d4182916910da40dc95881011ce9002e7cf84e70f3a144c86f84dd092e002c2998eda83371f040048319069a235c5d68623085600e420685bb005208ec15d820100061eec0cd8fa91f0a3c7430f83e310be1bdc8b488ef060a3b741a4851321be13747784349869211d21f1d2b1232639e21a4c7c10f763ea411d8f1d0c3e000c16a84e704021e741f185350bb6175476e88ef061210544368349206e0f8495881af030a39e21f1c4ff105e2eb20cdc7c100120c6446b8bad0c4610ac01c840d0b76139c014823b0576080400187bb0f3a10d47c48f1305aa187c22c885f10ca1bdc48687350c023c3c76c819b0a6a0f8c86f419b886a10ac7898f8905aa187c22c885f0dee235c01c840d09ce219448687350c023c3c76c88910b76066c28984dd069614ce1828ef0833710ac78982d50c3e116446b8039081a139c0cd83e288b34ac48c98e708337217c43286f7121a1cd43008f0f0fbe3b64750819b1d650f8e21588d70072103427f882f069b37046d484351ba90c6600480290f761f0422c8319069a37046ea8d21089e08ec61f434d8f821eec00482bb08b20c6421591d907c600a410080030c46193c3ce85331e3a49b481d84e7092e0b5c1a68ec08a671f043dd80090576116418c842b23b20f8c01482010006188c327879d0a66113c78a926d2076139c24b82d7069a3afa299c2bb0bfa1f043dd800908b20c6421591d907c600a410080030c46193c3ce8e1724da40ec273849705ae38341a6c4210ee614cc1a6861289431c045b7449786120d2c44684150dee240a22ccfa91f3e113c2fe8e4e8633000c3e08009085647641f1830900520804311879d05aa187c18c840d09ce0d2c20ac88f111a242c37b948287c73b6c76e844f0bfa384a1a6c48d0a150c6600e904a8577188c327824e8013188c3278009049f1f943f3861280130aec00491e5085647649258003049e341c65692331a920c6461f806501250c6600f8c8a849f10ac004824f001210ac32781b68577002492582bb246639b215dd24b000610ac00491d91caa31ec3dd8e7b18fa00a4100879d0612093c00e80452096)) (q (ReplayFast.packedGroup 6 0x22cc43888970e56148c447cda3115e3312395c30b0fc2441c5e18ba90eda1cac66a48178b2616642a18861070e0e04193842b0f76180c6cb926d1aa634bc6768da712060c2429091071782331428687d482172224047842b0b26166453b888903b2023c11b822d0402041c03280370fce0e2c2ce83810fc60e1c2cc810101f60a3404f801b0216046c48a8817111e2cfa40bc44319e234cc6ab8c6519320164459802b0122205a59fcd2b18ba32446c180911871245631a841a922735bc46ac7a71bfd2226047842b11122354486c52b1c212356047842b1112476403081d9046e08b410088d5122a2cfc37d89131a6e356c6e9863f0f4e47fc4864b3f88562d8c22391ff167d2d8e1c38381065210ac69b8d5b1ba60c2c3d38bc70dfe48046e5491591aa023c215888923b2076411b822d047608043f387e50f3a1f5431986130c6e195c48a8b3f088e372c37f890c967f0e2c1c0828f070e0ca46c58d2b1a9e360c18586ff04f62e1248ac79d04021bec4868913888e11340838d76921b34dc6ad8dd31b9635ec185827b0c3244c40ed48d5870e0e041168237011e10ac44491d90652076411d838b103a195c14788d51a6e356c6e98dcb06161e9c13d87d7170d23561168889103a195c047842b006e18d42058541046e47640ec823b089a041c46a49038f4a1ec46b548d587160e041478387065236fc6998d571b6e3d3418586ff04f62e145c386c5209a0742444c1d90de2023a422c845086e110c6b948459b2610c46bb4603887610dc30147bb8f7610c421d8d7a8f77365c2238d728de336ac322c4370bfb041c6e1455b8c2e14d42368dba884f1bfc6f941d98476379a0ebc7e70fc6223a047c23b011e07640eb8d9a83b3023c11d8201108a1bdc1168d3b21261f8c02e864b186245a486491450fbe09bc18285fd0a36453c6ed41d7811e08ec10088450dee08dc6af822d1a76075c67c87e50fc6109c650827900aa1f7c0ec90cf0c6e0c145b18de2884f08ec1168237011e080442286f71abe34ec3f3859d071a164c2c588891bb6191413d81db0c5e0c2c84b8de283af1f9c3f180591e1e0c248a2863703b21eec6ed408f908a424c37b8237045a08043f383810fc60e1c047832703ae18fc60a855b084e1f942c987e30b323394641805f0de234144818ced0a7601743cd91450caa33f2378ccf50b2616643b0830b107e14f40ed8ced04f63ac467e455b982a18fc2ad8ce519061bc4682830b22d2076c676827b08ca4a5467e46f18fc6454c676805d186243248a2826f0a36453c67e455b8c7e1f9c3f1842780b23c3c89981dd228a358c6b5826f1085075e116808f108a424c67081d710c234bc02d841683af023c1168ce1046e349c1c38381064e080442286f111ee2354489838b0b2616640eb865b0cae351c1478d3f061a109c69b853d1d19109e2328b7d04fa24320ebc55b00ca1f9c3f2881d0c2634ac3198d430f5a075c6a3830d0e261db428d8521084e119469b41d78fca1f8c3cd91530a36075a2adc7e70fca1f8c31b863b103a184c6a38d2b0c661e6c3c991531a86146c3ce81d79a6e13b42ad408f840208b411b86f111e6400c04786370c7e2454430408f8402211437b87e50fc6075c0478c1503be0c142fe8b3f0cb62d8e29b879a967f424c10086f7228a077c1828c150b3a1f942c9858b0fc6166459f879b0caa03ec81f4b3f8a36106407d8c948bfb08dc2fe886f81f632322fec201108a1bdc86780e581f632aa047c1d7045a08dc422909307020e1c0478d2f0832146c2fe886506520392432c7e707160e043f1865510ca1be22fec5fd121903961168475197234bc11b8d270402211437888f31216400c8498d4722ba34dc0b2808b01ca34ac30c802f07e6139c0d2857281cb1e9c936913509ce350c30b871305ae1cd2047c22d046e349c0eb8201108a1bc447b88d511e6400c8e3803707020e1c48183291a8e1e9c48a8607011e32e40728d2b08b615042738e110a3614ac2ad8d3681cb456c4378d36811f195c69f806108ea40649c2818b011e0394644827d01b524561c38381045a08dc4818329006e1f9c3f2858b0b3220743098d2b0c66070c6a184bd197211d4088852b2215240e3f3859d071a164c2c5862f212d075e0eb890301164762481c8450dee245407d8902922b08b46978057121b03ec64441d7845a211437b81d701f6240c69780571911240e60a805d192923766a9805d1a4d2346699805d1b25075e07d81d69113022c94a41d7911208b41c58381051a075c04589c083af075c3f387e3191209f44478d3e912b195c3178612911f195c37c488d8f4e1e946ad4889811608b411b838707020ca45db486f88ca3c12432c0fb0519211611d8201045a08dc47886f11bcd210e32a86f8903b1f9c3f286350c251eee13786f88de300dc3f3859d0fca0e342c9858b0de21c4431a90970c2618dc32b87bb1cfa11543d887a71ba644d46fb44558cf2415438184551b6d1eee6b5881d06fe356c89a8d668e231f9c3f187111a4e353c31f9183246e358c37d83fe8e231f9c2ce87e5071a164c2c5862f212e184c31b86570e22360c6c587a720a91c4630c91830cee1e9c6f746f18fce1f8c38887bb10c21bc41378d6f108a34ac42192370caa483a422cdab159a21cc45d90c90a36363c02e87e30c3248dc2378fc70df6) (ReplayFast.packedGroup 6 0x36bc3dd845120a932466288cda9917207431a87e70b3a0e342c9858b176a185c3538da31b9e114438190970cf21e946fb414f829e31765eb8535009e31743958c7b9b0e1eac6bd4c5d8c7e1054339845308961bfc3dd4bd78fca1f8417886330eba139c6c783ff8c32112c8bd414f89621f943f0814f0d4e0bc49d6879d07fe19e42158ae8829f18fc3f287e1029e0bc49d6879d07fe19ca0a7c63f18b62ba46d18d970856053a138c0990dee23c44398831175218fc0ca82010c0a09c431a881d17ae109c5da4c3f9b461e7c6d34bd7809e185c3538da308a20fb422b919318e92ed65da845125352ed63f3859d071a164c2c58d931b76425c32b8dbf1b6e1e7c447c6ff0ce509c60ca860501321bdc478887310622ea4100853504e2223c228844b1aed223e31f8675111e1c0c6bb488f809e47ba138c1950c0a026437b88f110e620c44369003009e2ea431f87e70fc209c4215845d1ae60fb40128b9d18c2124c317826b0dad09c629a82011b1e112c8bd867709ce1e742fb857a8133013c5d48201013210ac2288453089610fc44782708e5330548a28728911f30548a28729084e35cc5e18d828e5336dc6c992951931109e022940287ff1bec21383ff1b551a9e30b8dbb18b6368a302c7e50fc20bc43e593ac84e345143dd409997520654100809904e2363c01280f884e308040ca8ba9013209c4447804f04022ea404c88f9106223c48499145182a18fc0ef83050cf609bc6c18c910c0a44cc674806703ae35cc864851b208e01ec0108cc08c0b360c3f387e31086362a138c5350402013c8a2863f03be0c1433d826f0cea19dc37d879d0d4e0dfc39480250cf60a8c1388201009e451431f81df08f220ac4189003173a18148bd47298fca1f8c6c589071b051a9e3f186f51bd518163f087e30e621cb4394860509121a9c49b8df117ae0d6c5da40f98c321f943f082f10c661d749d684e70f3a0fcc7f884148133013c5d4863f032a08048a280f9013236dc3818c3f05e20bbc6f58cd10c2e0084627c67521ca11e261fc04f228a18d431f81df060a1f9c2ce838d0b26162c3f18c3f1bde425c6cf807f188320a4418909311f2432433c851b0f3a1e5261fc04f228a1f943f0887918e20fb441888f906fe19e46f5879d275930f631a87e70fc20bc40dd8c75095a1b5a04ccba90402065431f804f03be03e440e8655013219ec137807f187318fc3f287e10fc620a4418909311f2432437a86fb0cf219d43ce87670c2e2f1c6fb4099903a195432b8c150fca1f8464a8da71b2644cc3818ced013220c447c837f0cf2368c3ce8bc785e24eb204cc067009e0fb403d8c61004202649548cc481f308045d48c15009e451461c88f910620fb407c867b04de1f8c5e340f9994a03e46384c398402013c8a2881d0c6a01145d481950472023c3f3859d0fca0e342c9858b0fc230e432a90971b3e500c2518dcb0dae248c6858deb0f7e4eb261cc81d187a195c61c4c3d903a316c3304c39903a19ec13787e30cc22f1e38486f497871f9c1c583810fc6195c94a828d0df12ea60ca82391bcd2e3e40e86571bb609740278b6f18b61c046d94195811e06541234b3f8fca1f8c3c887930a360c145d44195971e35bc047837907020e1c5db86850c9e1a1c3268329032a0f9c2ad49178ec637fa2adca2113de0cf45014195870e0e041948629170e164c2cc82d724da06546978da70ab6146c29c8917167d065621c8045032a370a5dbc629049d2ea691490c8971f023c6214b898a5a1e425c3c7e70fca4a3a5c2c7e70b3a0e342c9858b1b16425c6b94b83803e00846244b638fc61e743d887950a5a365a59fc5031b4529de3288246915f1f843ce879f111a359c28193d8911f013c444c8f910621caa40bcd331a56316c69743ff8fce1f8c1ff47bb9b2e35ec6e5865710391cae22591ee8c3b14a43cd46039b8e10fc615455b87160e0414787e31a5e367c185827b170e2e043b18b8885af36ac0eccd8f0866310a085c10b1856365c2198d7a8217042c60f843d1ae5042e21784491845023e100822d046e023c21581d91112042c96182d7070e0e04193842b006e0e2c3f285930fc6166429d87bb0f3618d42058655051e156c3018d2f19da367c6cb83090dfe09ec2268b851702364c263854b1705156e6ad843b1aa50b5e2159153115e207493691350a0a0b5c6a98d2f111e33b216bd153115e141489a8861070e0e0419387e3086e156c16b879d0f2a146c30e87ad1a8633548838d0085af195440b886105ae1bdc478872a85af0de41c382fd16c629dc65c8d4305ae279a40bc3870caa21841c083270efa205c47886f7167e2d8e6938d6311ba451259fcd4b14ef0174477914519f922be6d584311b1d212e2838754902f1f943f187950f361e7432a872b884e19ca085c88903b2023c2158237045a08ec10085930b32042c4308543102e1cac422884b115e36aa488c4e70ae522be215843119d234ac6a788b30612148c3d385f710e2441c2b9889719821db428387131b0d212e6d384311b151cae2c985990a8649b489a84e70a0a1cac6b58d471a0a33644578df68e570de41c382fd10c20e04193872b1a4e33946a98cbd1ace04343cf884a8e5721843958ce11a5e32e46a1830d0a460b5c5d4472b8f4e0c2c3958d01196633b430b82d70e2624448b4472b8f4e)))) (q (q (ReplayFast.packedGroup 6 0x6541f784f3089610fc229809889e7428c613843f1b250fbe03f803725ea1eec02f8195020e0184031842b00fe0e2c1c08387051a2344332884509e632546978ced1b3609e4314859b06620fbc6d344f38f76065408388d1108a1994030806300be10ac03f87e70fca164c2c58599102e2f24314825d0c26223c45786fb0cd2505427946698c0e166c33e908a89e7181c422866507020e2c1468593033a10ac1c38599064e19a42168d7f19d2166c326854309e5234608387bb085601fc605903b115f017c03186c5111f0e041c5828d0fc61bd44478d33191234fc380827d1741223e3f186f5111e3264652870104f62e82447c279138913ce2798c89191a223c65544f389e6349c6a38d3f0a460c3413e8b8089e713cc6b18def111f082c2918e50902f35fc2168db28f7710ac64f46699b66355c69988d10c9a082c5b78db68ccb19943348d97085a36ba334c441085e364a332cd731aee10d46bd419588560654332866780fe32420cacb7f18ba06546bf827198ba18d41158d3b00fe302c1068b8e832b2dfc215845108a6199c0ca82270cd106563ce8195103a205c3d3879f115e09c43dd48178b26162c3f3859d071a18d484b8dd3084e36fa0cac79d0fca1f8c6bd8729032a362a394c79d0f4e1e7c6a782711b0d1a9e3f3859d071a164c2c58d830c6a49b484b85031bde1e7c6f54669882201fc3f3859d071a164c2c58d8f0c6a396440e926d0456425c165865709ce205c3348db71b9637bc2818deb0e261cd448486f7226640bc67e4669903a18dc447804f11e21bdc2088c5b0e51199e5bf841108561f9c2ce838d0b26162c30a86690cce08ac84b88171b1e01fc1c083871cb249b435382f10e96140c1948d5b1ba62f0e1858b128ccb2dfc62e842b00fe30bc60f8c0b1cb240ec9368bc30cd2185c3328667186e1b143a58b4697872dfc60f86350456305c40e86571866164c2c587e70b3a0e3484b8c3b18ba30bc5e18c5b184d2f0e215926d09ce207431b807f1cb20b2c22686fd1856140c61b879f0e261cd448588f3041e19ca5bfc7e7071616743f2838d0b260e042c583871786112c317822b212e184c32b8ca100de01ac0328c1106620a5c6048c17187630cc188828116fd32865e1844b0c5e08ac21584470886327c60b87e50fce184c32b85930b1616741c690971876309c615807f07020e1c8178c1106620c4464dcc33182e0e2c1c0828f041e326a64fc07f1d692f0e03f8c5d178630bc2158c9180ca3ad262ec629170d2f0e2248445085601fc1c583811b66371c62e8bc71bc640bc67c8c91200234ec1888bc31bb60a3c1068c9b84f62baa648cbc707020e1c89e833098bb10ac8178d5f00fe0e041c38cf918ba34ec1938211206918763f287e30cb6187262ed00127662e6a04ccd97084e35ca03fc07f013236aa5cec04d0e55026604c88d58c5e08aa444cd9f1aa6366c6d386ff0f4e4a8a115c7e70fca510a047c7e70fc24644367826b0926301c0158b9c80ff023c621807f013208bc6f3407f813208043f387e5087e01fc31a881d21821974115888911aa02ce3f387e10cf21bec3819055016636da444c201087e4972115c09900fe207432e87e70fca18d4860843f0c7a014411582011ac635ac37f88af229219e203fc099045635bc444807f1bf61864012805104021f943f086330e564204415879d20061d5427383fe80ff10fc31e820118ba01fc6074c5da7b622f203fc51b1112361c3198099087e080462e8ce918ca362c3d3843f0fca01fc41888f920aa3a4c6c14c658fca1f8c32e83250f35317628d87e50fc6147c6098d7b1b161ef462e4889887e18f404c822b040222246a7925d1cf922261008099045610fc028888918c931ce3f287e318b9319631e8e7d1add317632e8790813302646a54c3d808249d25e3c7e50fc61f140ca49158b2618d42c587e70b3a0e3484b8d4708a230f469b860508ae24546a18cb906fe008447c883118d201ec6708049178d30f6228881d0cae34fc2c986350b161f9c2ce838d212e351c3d2925d20a92f5e5eb84271a652f5e3028d430c2e10fc028881d008a31fc6398d3f11e223e432a90931062351c609807b19c2008465c82ef0a0a438a5e3c52b08452ea63f287e3216d0fb621884bc84e31f943f08bc684731f9c3f086fb0e0602cc6134099811e026462141958cb614a43c8414f8f56421204ccba9032a0264436900304722f5c5d480990dee23c40a7843f040208e44398831009e0fb431f87e70fc214d433a86fb04e20dfc61e8c7484e32ea404c86f711e208040a7843f0c7e19d437d90f50f3a013c0ca907110e620c41f688bb2192146c3f1827118ba1e5432a835110f231c262ec7e70fc231e461ec26b232109c63f387e30dde2cfc6f74239832a2ea404c887310621bdc478814f087e09c445d90c90a36013c10083ed0472248c63a8c3d10f108e65d482010b3a164c2c5859918ba08e46328879156508e63ce881d08222ea40ca823904021f8c1a881bb187a1e5430b879f0cc231cc6b28dbe98cb109c6328c730c2e21e463a4c6590f2319262ecba9040243d433c86170e061eee6e784271b7509c631a87e50fc20bc43ae86050a1a32446eb414f81321bdc4788873106221b48018ba90c7e065410087e50fc209c40a78c5d07d218d464582f10eba4eb4286879d1922) (q (ReplayFast.packedGroup 6 0x1fc23b44f58c2619fc36744ed80fe119c63a42d785ae12f606e8dc285af01fc16b849508ef119c63e42d780fe0374085898c832b01fc24a88b081bb01fc06e854505ae19a431e8195250a109c3ce847722b6336a23bc1950c66037403f928501320b5c6608107183e01448f38829212623448698d8a832b19a431e82d701ba15140ca8411013201fc3f2858b0fc21f8c2cc850f0a6a13b463d8d870cee23c447b9093112212f42788cc1020e120c60f847721a6303c16582ef1b16146c6a788d10696181c8ef44bd8a8a16642c5850f097913b633482d701ba203c27a84ed020e30da27ac0dd0a8a16642c5850f05ae065420884bd813201fc58f810709050b5e0ca82d71bcd109e319855887db0bc4854875c85af041c1138c428427083c1128d2681bb065404c82d7097a037433482131af6356c1128d5b0f5a374c30b863d0e4e10443f285930fc6166473e88f311e2400c37b909307da23746648c2b084e34dc3ec90b4884f017445991f5219233d4182851b08e9084e33484bd032a35bc2138213045213d46a544278cd2037425e8d6f0f5a363c30b863d013219dc478909311ba109a06ec66901ba18646c740dd897a01fc06e88f311e2400c37b90931bae1cac6b38d87044a237461b86651a0223bc3dd8d4291bb18f4635472b85ae0264319872b1b16234684987e70fca184c32e90871a551cae03f92850c6602643f287e10e561d5427383f3005e00ac458c46718911cae3de8dfe81bb375c31e84bd013201fc3f287e11bf618cc94280dd0cee1e743aa84e71b1e35bc66d802f07e622a445886f710661cac62186651a1223bc3dd8d4a8e57014439540dd80fe4a14319863d097a0b5c04c87e50fc208946b58d4f197a1ef4017875509ce0fcc454909311a203746398ce50a36016c20c48d18c7a104404c807f07021f8c1c388dd1a4e106410a851b18361e54332832689eb01fc3dd44bd9bae18146fd82d71bfe375c0ca809900fe1f1427a84bd1222333225ecd7f102e34ec25e88a9111f424c84344f58f8a205c27a8d4a902f1f943f1865d06421e4a27ac6050f8a02643f184f5102e432428d8795060a223c9264817902e22d2447c86d102f400c44744f580fe244223bcb27163e1ccc58042d7832a104416b86fb11a213d423b8dc71212120a23bc4f511a20b5c37d8647032a026403f860508ee363c40b8c2f186e18643cf867111e6400c1f68c0d122318bc422481785ae363c0ca8de700a2191c30c8b7f11f220c4113872a89eb234416b8acd1b1e181437d8647032a026403f88170cca19a430c891109ce30f427a8c3716fe23c48498b0896ff1bec04c82270ce92c263238b0889eb139c30c86fb0c8e1e7c27a867111e2424c6068b09981e146c928491180fe181404c858b0b3218bc42285171435205e6f3859301321d842cc84110a86191c30c88170ce223cc47890032126304c58485f712220ffa584c10718212b3646882d70df61d840ca8411013201fc2c985991b8e14e44848c2b159a33d4291822716412b366bd82d70df606546e388d1121230ac04c807f044e164c20887610b3214e432387e3246e2ca459088f10ed21bdc8b48b09063e34da468c2d7032a026403f88d11b8e356c26882251b8e22343b087d7164923463348d8f05ae065446886190df6191c04c8d6f0f4e2b3433888f12126304c5bf822891a335bc04c86470df648dc47890931826186456688f9106223448c680ff195d2dfe03f866516fd234604c807f1be634246a586650e2e310c46891ee96ff1eec6704acd80ba3f1a484c0371af6186432380990b161664833850f1b9e1e7c33888f311e2400c84983ed1826332493a8cf491a301fc028805b00ae32746048c830ccb00dc23b912485af0b5c0ca8de71be619946c748178ec2180c30289128ccb186404c807f0fce1f843f184670c5e1b3c8c88c7d0926097401583f1115222b437b883927c232bc38b86f51a9609bc56642d78cd21bfc0ca82d70c0e19a46eb809900fe205c46886050cca2f945a38477045123463238195013201fc301853517ca2d1c338847711e623441144817832a0b5c30386690c8e1d8404c807f0f3a205c29a87d10ce223cc468d003108a223e6fd8d8f07da336a422c041247d205e3ce82d70c0e19a4323809900fe1f9c3f092851b1e336c30c802f0ce223cc80183f109261b3a3ddc03708ee3a52334c1951bcd19963b089128c07379c3cf8dfa85af18bc12741958c52065426282d6842308448bf455980fe1f943f0928521521d52279cdeb250a33420cac4270ab201fc314819501321f9c1c587e50702180c3098653051e13cc6a54603976e194c1068d4a8ab301fc31481951be513ce13d8aee884f041c62143ef8d06184a04cc42b07de026481d84f285af1f9c3f0870d0d9d0656326929281330fbc0ca842b013249b416b410b80fe16742c58467095d02661f7819505ae042c04c83ef032a10ac8b38ae90ab2308c6c9844f1b2d042e04c842b00fe042c3518467084d15662ac8c27086a30aa2acc439087a36ba279c19505ad109e03f859d0b161b14605870d095d042e04c83ef032a01fc2c58599084e3964927810a884f0de42c583870b321d2c28987cd05f9026604c83ef032a15646178d9b087a10e430184271b6502660ca83ef09e60264611843b086230ac2138c1e8133) (ReplayFast.packedGroup 6 0x166404786532182310c056848524da02cc11482f100ed02ce03f8001181640ec362809924c608e2056cc4300a2000440e808f0cba1f9c3f286352182194c04c807f030e08a411c80ad1bde358c23387a718e202cc00f9126815b08e4000809900fe02b49c092850a062af45c1423980fe376c2338c0318d9061e62187e700021f9431a808f21822074329807f1cb20bc46f382271be602b60288c0318fe185c276408f8002207431a8187011e08e43808c2f0c9a30ca047c1870df6026403f87030e020ad469f808f08ce109c00f80ac856b000440e8637013201fc3f1864d1a76119c636801f223a053a0c3c099000220740c382b500a21044258863700fe302c3f183630c9a195469d8de308ce0834085807b029e4254414826f0dee424c37a916921921b143b4903b250250ec5a5436380fe0d8c69f846718a631521b1c001103a18d403f8c0b01321f9c3f2820d189a376c233864f084e37bc00f909507de40ec3628b22856b0e2c1c08c17185e19341478c3304f62e3433f8ba0830f026415a8187182e30cc1078c4c830f198c2088001103a198403f80990fc601441138363030e01ec00f8467084d061e41481871881109e6268c7086c701fc69f84671806315215ac6630002207403f80990caa0d8c0288227056a351c233810b00f632044188d3711f22f5c33c87a71a4d0ad60008227103a19541f68099056a11e21f6c66300fe119c08542b58002207432a807f1816097404c8829105a20c437b909310fa23e48b48c3121920ad433c826f067a1d9c61c8d6a8217000431a809900fe007c5c1884502150d8e000881d0caa01fc72c8099182e30ec107805d2166306c1788c3706fe223c478413989e22fba085cc6d18aa31e409c8c58811f083469f4077908a144a003c2150c7e1c0c627400187da118462e8001011e12c4085809900fe1f94233862f005e11dc993822b0cae001c24a8c6d18e2315430c8362800f1184317822b18ba000400380991afe01dc5c28d2b0e52013c7f743ed88c2023c258810b00fe0e2c1c0842700ee18bc36d822b07da0a3c695827b15e1109e2308c5d0002023c258810b01321f9401284270c5e00bc23b9327045618dc32b8d3b1bb612f613d814e884f00040128461011e12c408580990c32422480188f307da00bc27a86fb27c50fb62308c5d0002023c258810b0fca089c1068d3b005e12f423b4001800e000462e8daa8003001c0008c23000e366c0038d730c32023c258810b013201fc233802f08ee318437d825d0056125472e88ad200620e447993e1192a109c38b8d9f0c72460c33882251aa60fb48ba8c3e884f34bc43084268003023c258810b00fe19940008c1f08ce18bc01784f5180e08ac37d8639084e305a000c00100ee13d604784b1021601fc3f387e508ce18bc017822b0c261bec31b865718e234fc213c20f0ab901de3f387e5112a360a000c08f0962042c00380990dfa0004317847704562e1412e8d2b0e52083c13d8efc800318e404786fd013201fc30c8559084e19c447990031cba01dc453800109da4a14458407780fe16742c9858b0b3214d2000c0990c72023c37e86190ab2109c33888f32006397403f91410002119c317822b00ee3152213c08f0962042c3f2879d084e19a43d587a51bee00bc27a84768cd31f9c2ce838d0b26162c6e7862f0f3e425c6e9455980ca00dc03f85588ccb023c258810b00fe1f9c1c587e5070235fc233862f18da08ac30984951a76195c6ed828f04f6270a302c2251ab51566232808c83af09bc0eb44f38f3e1eac3d68c3b18562f1c60d43ed80fe1f943f08633250a0fb2047c08f1b8512ee137827b165a305a230c0071b55023e0038dab013201fc3f387e518ba023c6bf84670c5e31b41158613005634ec31b86571bb609ec0a78107185d053e106804f23ed023e3f387e5112a023a07cd1411fe2053a047c08f11aa083c1138107182d023e07c808f0fce1f848c884cb08ed03e6003809900fe0e2c1c08d830c5e08ac5c28d2b051e1ca413d8fef15de013c2308c1e811f026403f87e70b3a0e342c9858b011e460c233862f18e208ac84b802b1a7e1c446f780f906fe37aa047c8f10dee23cc801809900fe1f9c2ce838d0b26162c04784670c5e31c41159097005634fc6f7913319fa40bc6e588a7228213ca047c8f32006186404c807f0dfe12ec59184610c5e00bc0478493004a0fc227ac65b264d12ee47886f709761f9425ec65f264d12ee1c58381051e026403f8d4b04f619ec577846118850fb630283ec88ef1f9c3f09422800f001c25e42d78fce1f8438386ce832b1f9c1c583810fc61bbc37a86590519037632c86f8800f03740858007005f1f9c3f09316800f03740858d8f08ee1f9c3f287e10df618bc36b93271b1e01fc23380dd02161f9c3f0862f0dae097400382d7013200bc24a8225044e083c62c8c0718aa211483380370cba065463a81cf18f20b2c40c402f9b1e01fc23380dd02161f9c3f0862f0dae0974003861905ae02645ec802f07e2400c25d4007800e31b2017c62f00fe119c017802b189213d4422822518b112ee04c88c1097511de31487e70fc21b3c31480990fce1f9437d8559092a11da2accbe70ab22f6216bc2d71b1d0fbe2ac83ef168d156633f86128a6b119c55944f580fe1f9c3f287e108ce18bc27a8c6c88ef))) (q (q (ReplayFast.packedGroup 6 0x41da43bc5c9092d21be21f8e2e90c306cc04b475d87ba1d72427c5eb108335f4471483fa0de0f9241cd3f111c520b61ef8294903b0e9c1ae902890330f641ab877b251a4ad2407c34f217d1eee3988fce8f63198c3dc47aba4a6232427c467b811619ea3d3c3430e5e0e644618fe912620db4663479f818e335a3bfcfdb26891d7637482928eaf3efc9d1472b8b86031c0c44729818a3f42334c3c10cd11c5e2e281050e230edc0c446fd869e3be2353c1cd05fd19ee26884808cf317048b046718e8a0ec417e46698726436c952431785720ce43b383168ccf213c0c0418f81aa063a332c3cb25f919861e0891e8c73363c21685fd03b1187e4718fb71841185e1ec8d808c0b0d741f345e5a0c217920e7c23b039d18062eb85f88abb032425745599fb6234a2a0c21b04063cf2156c263055a4ada29ac3d12141037e482884101bd0ab69e482ac89eb48b449744f38f864a62276d425087a114c2248f62897b17642d044bb885e10ec71944a1888e38ea23bc5cd078a405a233c44b1fed0d8e1b1901c88c30afc1d6931888b351245b3445787524c1a22ac3a709fd109e1f685ea87df0f041f243eda482238a1f4c3a51f6e4d021b1cfdd25e50c76393811d1ad10c6e0508d9c856b1f243ab41c5820e04040e28e72855f0c7418d42718d521aac14942398c0e18343694229861609ec0ed42138c3e00c48638458832b018c8e14139809a04e20c3c61b0ce904e601193fc82170e8c072c5a70fdd02b63d4834a813312543b7408f8a224c14289407f896e2f62022c7ad209500be01883f2804316e429940018042370c02280010946134401740779ade1ec46f3404595d20002010c00100fe302c04c8021008a01dc238903b0d8a1c0c5ee4077808a000440e8077015a19741098077008a198c047807f000239643f180e5015a042c3ca874b0fb1042e03f80ad01ca2cd4000881d0efe01fc59c807f0fc6000440e8655167a1f8459d865d011e39641c5838108ce335c1478a7915e644dc97940e580022074056865d0caa196c03b8045004202642c985990a761e3c072810b1a4e354c6268d6282171ec43d68b630c02372a072c001103a02b43be807f133102b603b808f008a198c000881d00fe396404c85930b32413405680e502162d04592841d0a71042e44689031ba50396056808f00fe000472c80450cc601dc826881d0b26166430289030426197c29c8a5281670e9443b92f2815b01dc0228001103a042c09c80ad021601dc02280010c6a02ca056cdd70a36039405640b3816608ac10941398cb2084a085c04500ee375c481808f00fe000472c8663209a2ce203bc08f0042000431a807f0b161664833807681cb0084000845b24b502b636d808f008a198c0108001103a01fc72c80990cc2119c0568da70f4a148467680fb0db60e2c1c08293192a33ac13e831f209a2e8a056c51d18f25044072408f808a01fc0008c0b25021c0c3628b370b26000431a80210a82426c2cc881d011e197429c807f1816011494087e70fca4304362870317ea02b4059cd9f1bde14746e540ad808a000431a80210a82426c940881d011e19742c985990a721c0c03f8c0b0d8a2fd411287e317fa2fbc2498e59013202b413781f1177e1da46e9854911fd02b66758ba1053e09f45e8834f10dd023e0009281008a01fc60587030d8a2cdc03f80011816011494086c50e0618d4010909b041e084c69b9067108a350c09c8cb8808b0084000881d00fe18d4605858b0b32023c022847308e2371c0569067108a377c2898ccd250213c436280b3021603ec0ca410b9a760e2c1c0828f1bb61c0413d8ba48167371c6cd85930b3219746f185390a3a2fb2056c02100020114239807f08e2371c0478d9b103a396431a8c0b01321f9c3f285930b32357c0568d3b218219746ed8de30a721c043d4851d17ea2fdc362904d25010116010800100fe302c022903b096222bc04640ad841620fc6268de30caa376a047c00108b6199a010c0010c6a01fc04780ad108a02cc08582710002207431b80991b36331432686530042367c25e8d2e821702cc03f80010c6a02b44228e5905e2023c258881d0c6e302c12e80990fce1f940858da3198a185c01082270e06001c5da8d2f11ea23e4860887d1062367c15793bb18d209bc64a8ced063e4d22085c0010c6a08ac05980ad044e2454000881d0cae1c0c03f8e59016618d411582270b26162c3f3859d071a425c05682f1011e12c431b8c0b04ba0fa404c804f07da01ec41888f9191619e422b8b6f0d4d02ce03f80011cb202b4178808f1816097440e86350132308c61b8c5d0456195c6178c170e0630cc279820f09763bf2056c08f0002207431a807f0fce16741c685930702162c1c380ad1846306c62e822b212e195c6178c17065230ec1858c9a815b023c000881d0c6a02643f387e5015a194c32f90c10cba08a444440ad811e01fc0008c0b04ba207405682711b36354c697864d0446013c2508d9e815b023c000881d0c6e026403f86630452119c0568c611aa634bc00f8703029e013c859827b1b4e19546cf40ad8cc6000440e863700fe302c12e8635008a02643f3859d071a164c2c590970cae1c0c08580ad1ac612f469340ad815a351c3d3925d08a902b602790b316de37ba047c4110962000440e807f1cb218d43f387e50b16) (ReplayFast.packedGroup 6 0x35bc3f3859d071a164c2c58d4b00be37fc0718dab00de18745d490971a12375c31187d90c620c246f384a71b1d038e02f8dff1a9635bc0008d230052310c10e87e70fc6192c071887318623c3c1378d0900ce32bc14088431be5038e6a5864b00be37fc6b780011a4600a4621821d00461f943f1883120722d746eb80e31bf6487442f86f718623c3c68480670a5a32bc3cd82810caa37ca071c7e10fc61ef435291590cea139c6c783ff1bcd017e6b780011a4600a4621821d0046352c02491db219d00a66b780011a460e2c2c98381070e166410b802900be018c0328061195e0a346a58dab1a120c9c13c8309120e37fc2a18523170100a60008d231ade085c1bc8381070e00a4071846f070a17ec3e087c706520bec11a89848bf735bc01480e308de0e140008d23042e0de42c587e1070e16644258dfb05f621942fd823523862c1c5828517213d21963f283810fc60e1c19483270c9e2e22425c0010fca0de43f08387109511be0008d230fca1f8416582d51bf61f1c917438581c600a40008d231ade085c1bc838107ce1f943f08387070a11bc425c625109648ba237c6751bfe35bc0008379070e37ec17d846f046a352c3d1830b175519d63f287e31e6511be57e8aff067a2c121c2c0e3005200046918d6f042e0de42c583870b321f1c6fd82fb070a470c49a8cdb1b1e145c8da43858fce0e1c2cc921481c700a40008d231ade085c3f283790fc60e1c6f380e322a636ac16983850cea1e743de846f18ee0bec6e18d8f0e0610dc5fa80391762352c853879b267a485a33acd6f0052038c169838500021f941bc87e10fc60e1c3c988650c0e4f642ffd0ef0a0e0be2169c0011a461f8416582d505a637ec66d87bd25790e166f3802901c6454c6d5863d0002348c30d8d6f042e1f842ff8865226a363c01884310372219c81b903911e600bc1f8867509ce124c37d838490cb379c01480e322a636ac6b7800106f20e1c6fd82fb0f5a11bc5d984371b8517fe6f3802901c6454c6d580011a4635bc10b8379070e1e743de846f18ee0bec6e18d8f0e0610dc01c8bb115f2485a071cde7005235bc48980e30fa217fc89a8d8f0002348c10b87e50fc221c466d850710ca0b2c86c48658002219469148718002348c10b82d310cb31dc89e8daa8bff37fc0008d231ade085c1bc8381070e352c12083290616470c66d82f905a62bf2071cde7122637fc0008d231ade085c1c0838701c6352c12083291785038e6f3891306f20e041f38d6f0fca44f46d5846f1b86038c381843717222f945e5829b0e1e2d9435f8e9288df000469182170bfe40dc479846f15d517fe0008d232556040c63e40e39bce00046918d6f042e0de41c083e70fca0e1c6e18703086e2f945928bcb0e1e078c5d3881105f500a60148d4b227a375c3f387e50b261f8c2cc8dab03ae17fc43285390cba406c85a8613046a038a432cdd71b56075c2ff80011a4635bc10b8c651bfe1ea428e8be1266e2c822ffcdab1bae164c2cc8fb51a11075e3f387e5087610bc6f38d8f0ca602b631386128053375c0008d231ade02b468481d71b562df401441d79a1201646b7830907020e1c0e983270fce1f940eb8ba90cb617fc3b6c6230c2517fe6eb8d6f0fce379c3ec84a72272363a0ebcd0903a6375c0008d231ade085c2c985991bfe14f42908f9304823942056c1d31bae00046918d6f042e0e041c381d710da21c481b8897015a47646ff83290f52192418585ff04821f5c58945ff8002348c7c9851b0eda17fc95881db820231f2056cd6f1bae075c43988bb10e222440008d23042e36ac05688651be62df48c681da96fb10d42178dc315d711b46c7490780021f943f18aeb16fa3ab40028f32815b074c6eb8d6f0002348c2c98381070e16646ff83290a720c2c23a8cdb05a602b2432c1d310c908a632a87e50fc6241c3cd851b083210ec0028de683af0004691821703ae36ac32587df03b703ec65741d78002348c10b91d91bfe1924185822903b6075c6f94bf58002348c30d87e50fc6454c6d5805d03fe37cc32a8b3f0f3a47d409b8305267634225f6c381070e1d84194908e832b08040008d230432080c62181951a952f9e03a8fc497bb0f4c8d047ff8ffe1e425ecc38306ea0be2431c21b04c6218a05fc0b9282d02d605f80b497af26244cc8343130926564c88e9113292f46a0e8a0c89d318bc749417982f2024a012c02509d201ea5dfc013221901fe24984b300fe2f725dbc33324d52ed61cb80fc974b16a456e906f16c52e8e07683db20252e866848b8f8a4637fa5c6c3531b692e161ed92ca97074dac13e92fc96ff175c4004b63872e0fba59ec5a90bd52ba61e78ae89677172c637434d87960d32591c3d31ff12c261e88fe495e703141364af189a2340a577ce5311de089c7924ae9869e4822566c72d289d2ace1b09332922b3bdc10b821b04063cb2488c6930fad24261d5929c920b172c2d38903874623fe40f87ee91ef10dc2288e2c91eb3f6c99c48ef8432080c10d8e1e91bb000413648d584363d62468c0ed2175232609e81889097212c17c46fd874e1bf2460cf25041e3bba3fac5cb0fe922be71a88af1c7922ce9d89344916303b48b148af8862392a456c0c50311229e1e692fc912b4d949b1488f823a02840bf488d87324d02302c3a70c0922261e2887d829a)) (q (ReplayFast.packedGroup 6 0x1346eb402f8002348c30d8007009e375c02c8dff005200bc6848031005a336c026c62d083500c642f90370dee23cc899837f1a9637ec318822a805b0004691802d0fca1f840dc8377059637ec3e590ec805f013c6eb800700b237fc01480011a46511429586072382106c6fd8cdb06fe40f41bb4007809e375c02c8dff0052363c038805f1886001c0268de7005e40bc684402f973a18ec0008d230c4200c43f0882b1062400c81b88f9005e06e41bf867709ce0b2c6fd879d0db1013632887cd27e5001e02f8c4300e200046918d8f0c4200c40278dd7000e379c8888d09009a01ec415900307e2124c0278dd700521f3432887e70fc2188c34d809505ae1b5c37d8d4b1be609745b7400780be310c6e180710002348c6c786210062013c6eb80591bfe18ec0038703246e352c47c8b9b106214ac03d804d1a11017e0388d8f00be379c03b8dc300fb0004691809903b501de0008d232402040c6f98c5718f901c66c780011a4601c46f3844b0886310c6e192011be6040c63e92050cbe352c37f827b10c501c66c7804f1bae00a432887cd00be310c22293f31b85017e3288d8f009e375c01480011a460de42c583870b32019411e91c32246336c1808dfb0a2e05f2027c0591bfe164c1c083870b3215140278d8f00be342429e85211736352c19883111772111c2248de724aa310a02fc04f00b237fc02f92271bcd017e0008d231b1e188401880290fca1f8431d87a5088e03e48ad90851bf6336c47982f3200600bc27390d8809f017c3288de7009e114c22685fd1885013e02c805f0cbe1944038806f0002348c6f3861b1a9637fca04804f11e623c462190370dee01da038cdff1bce1e946a585450b260e041c385991a1214f4198852106222f0488180e30f9d017e2a280591bfe000469185930b32017c6f3861b00e2502447886f700fa342429e91331736352a03ec0591bfe017c6f380011a46186c038940911e21bdc479903700de01dc621804f1a9618b4115404f8002348c6ff8de70c3650244799037004606e416588f9106223c437b863b0a8a00a40278c5103be336c182924900861d6480c87cf03420d9203bc0290002348c8fe8d4b182a4aac65780f518f901c602f8de708a61134621846d1b85017e3f387e501590166014833300be379c001867500e2016401487e50fc2262c1a8922f1bf6288c7ec8a2080b301c48ec8d0900520ccc02f8de70006205c6a580590fc61f9432d87910a3619d41828bc71bae08040ca91890d42336c6c78615234901c6014805f1bce2f1c6eb865b240e1f9c3f280650c26310c31384491b1d017e32d805f240a310a02fd1d91a1200a45e38dd70002348c0118221009a114c03e88290dee017c3ce88171752352c18292a680bf00a45e38dd723b234240008d230046114c110804d00fa20c447c861b082a011689e8d4a805300046918d6f0052310c10e804500e2017c6f3861b00ee04e46d58ba90c3a47646eb8d0908a6013409b8d4b049251a209cc0010f32348a03bc0011a46017c6f3804500e200a46218077227a1e646d5407780be37fc03b87d11bce35bc0008d230052310c10e8d4b048a08445f6886d089640dc6c7821f01c7492466d407780be379c02280710052310c0008d230f3236ac03b8249200101de0388d6f0002348c621821d1a9609145e1405f808a01c46b780011a4600a4621821d06f20e1c02f8dd7057637fc03b8dfb05f61f4c16a8713176624ac109843d1a96363c6d58627045501de15d8dff0052310c6b7805f1bae0004691821d00461f9c3f286250c262e1c3298dab27da352a02fc04500be37fc3e0867480bf011402f8d6f0002348c0148c43043a008c3f383870b3201dc3e38dfb243a217c37b82111a96194c90a81fc80ef35bc237804500e200a400087e70fca0de41c3884b05f62ecc5d5830b061a352c6848653288a184c6d5862703b101c66b7879d00e219d46ff87a30f5237ec4258dd680e31e746b780010fca0de43f087e3070e379c03b87ad1226375c6fd87930d4a181c2ff40458052310c09c8de700e2038c6d5822b0002348c6b78023043a0c14022862b1bf504e603880e31b5608ac32f805f1ade00046918029188608740118381070e18943138dfb1b1e48744339039183a375c28494450655038e03887e70fca038c6f386530ed9038e20880711ade000469180291886087401187e50b260e043f183870b3210fc30d80e31a120cac09c879910561e7481b90b505a606e2071c0011a4600a46218071064a244c3cc4071860a35bc0008d230052310c10e802307021f8c1c38d4b06520c9c8ec8dab22d221b44399037106248745ae8dfb1bae0b4c29681b92376186c6f3405f9ade000469180291886087401183810fc60e1c02f830501c601c46a5832702be01bc6d5916910da21cc81b8831243a2d746fd8dd723760b4c9128de680e3017c6b780011a4600a4621821d00461f9c3f281e900e207d46d5861303da379c21f942c83db35bc0008d230052310c10e8379070e189431394211bf6076416a8b0081c70e041c3832900da0caa02fcd6f0002348c0148c43043a1f9c3f285930b32017c038806d1b5634240718dff0a860c342918b0f177207b40ec843f0c26189c6f340e380e236ac62180011a461f9c3f287e30cba184c3c986230f3a1e646f3405f8092) (ReplayFast.packedGroup 6 0xb46f38023032a336c0178d8f0c4200c46eb842f188a22a484980451a960174864915d0a36014402c8dfe808b00a40038dab005a379c01180311bae065466d80011a4600bc6c78621085e31144549093008a310c27785990b16144482b804f22ea34245c78bde808b0ccc0008d23040e434c6a58dff0006205a018c02d1bce00a43e6802f0046065410080070002348c2c585990406352c329804f2242145c2bb402f804608040168de700520004691803118ce194c0174031800e36ac0168de700460804014862723e237fc323819519b6000469187e70fca375c28e8031009a22e430988490ca6352c103805d188600e48928d0906224662018cdd70046001c6d580011a46075c017c2031a95008e0168de7000e36ac01485930b3200bc01187c30f9a014429c8dd700b610f42178c431b1e08f401c9124804700bc0168de7000e36ac01485930fc61664018805f0046375c21e84351886370c11e8bad19c61a8c5a5942b098e14e42a78c00804700a40038dab005a379c02282331a96192c0114045805a379c01480071b5600bc02f86270b261f8c2cc91f11bfe011468485430a462d1202fcd8f03b210b4217823d1b8642bc6eb4031805a379c0038dab0052164c2cc8031102e19d402c8d4b0646192c29d80230c46166a018c02f005a379c0038dab0052164c2cc8dff0c8e00c402785390a86352c0118639008b47ec6218439215e370a011c0071b560174017802d1bce00a40008d230fc608f462181d9004610e431391671b86129466d8c7d04c6011442f86f703ba45141378df30e161bd2022c0011a461f943f08377036a37ec16582b4806337fc018802f005a379c0038dab00520114684805b1bae017c119823d1a96310c0ec910523c6336a02fc029000e36ac0168de7005e00c46ff804500b6375c1c083870d462d043b28b0f0662194c6338d8f085a370c269857880b734246ff8381070e10f40eb8c431a960cc411e8311161d0116018802f005a379c0038dab0052415c6a580450d462d043b2916910da40dc02d8dd7087a2df4621405b805e001c6d5857900b6363c21684d31b85016e014800100b6348a022c02d1bce001c6d580290002348c1c58379070e08f462181d9087a10e43138dd71b8647048f184a51bf6336c1808c7d04da0b641318b54806300bc0168de7000e36ac01480011a46146c0188d4b00b237fc28e8769008a375c8b4823d10da076481b805ba382478c6fd837719b501663f287e30c9e1e42022c763167100c628d905718e62e82017c02d1bce001c6d580290fc600bc28d80510062352c1198c731652245c5924031805a379c3f387e5008a00c46f940518f861f346ff851d1bad01160038c4d1b5500be0168de7000e36ac014802f008a37cc321804d117a21d40278e671a95013e2c9859920ae150c29d87c5102d013686484191a96016c82b8d08808b00b46f387e70fca00c6326876c805f00b46f380071b5600a40008d23164208cc11e8d4b1886432401188bd106611e2016c0071b560004691861b005a375c21d80311bfe14743d2802f082500c601480011a4600c410482211a9645d46214031806237cc0038dab005a375c0148045102e352c0038dab006237cc0168dd708760004691861b2825011621d863d0002348c30d879d0f7e19dc6fd88f311e240dc84983770292463466d8d09195e0444191806710d6059c6a5851b22ea303c6214031800e36ac0168dd7087618f401480011a461f942c987e30b3200c46a58659008a42d419091750f7e1e6c6218dfb0a3608846079147124501163f287e7000e36ac0168dd70062352c86086590876198c01483330b261f842cc8dff0a7214743d28be317c21f3c3a487270e7218c45d78bdf1b1e13ac2778fe919b60ae40ca8bb906b22c82018c43b0002348c30d820900ba00c46ff9409228e4572018c05d0002348c104843b0c7a186c32a8b3f0f3a10548fa88f1060a424c114402d800e36ac0188c430c8a00a401687c5102e352c01780011a46186c0038dab167e1954a098df2806300a401687c5102e352c01780071b5618f40008d230c36008c21f8b3f0c0e19546f981ff1b8600c47938c0e8063000469187e70fc222d445d903711f2414c0c3825d0df61b42016c0071b5600b4621843f0002348c6ff802f0c7a186c331803121ea061c3ce86030df6000469187e70fca1f8431591af0eaa09742738503188e363a018c43f0002348c0288023224d00b66ff802f00520e2c1c0803100c200b4118831f224a33ac458910e805b001c6d58d4b00ba00a401780011a46186c3f3838b06f201148388df3005a363c03e8dc3020631f4136876f256e1c24249885f04720202016c0610002348c30d8663226a37ec301837f10d623cc0889037005a336a022c0070de100c66ff80071b56164c2cc8d090a86148c0188d4b0c8a23f2018c0071b5600a411880631642023421880391b1d00be000821b1a45001e0008d23000e00bc6f38209008900be3118b86800f1f9c3f28007005e379c32880ac805f001c0278dd700b237fc01480011a46198c30d863b005e00c466d802d206e23cc0268dc308a2310c89a86030e0619ca026c029009e375c00380011a46186c0188cdb005a40dc47980591bfe128c31d80011a46186c33187e70fc211a430186730df63b22018c007009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5a0d0c0590cae0edc02c8141271a1aa40d04bb397662af41bf4bb987ee13142c484ae9767010c9864bab89b216fc5d587510266335c8c98516836b1b940da4bb18bb213641ef938519ba06749ca8baf8a86158494a4bab8b8a13643a881330ac2144a5d4c3df0f1a397a5d3c39901f92e8694c852d0a6e3e12074c0e9241511be2d3846f11852e762de8676919b233447285e8972717743394b91957a0dfc021862d081d1f2e3e587f0870b3edc406901d070a1faa44bc5d5112d14862908b1a971f10842118607001e102a5c4c5b50bf2163c3a19471257e144a5c3c65b22012e061ee818696fb1cc40be4b6f857e398a5b2c3f7160a1c9c2c4831b20f50586045816096bb0e649d14b558116329a5a5c767078a0534292454187320efca2f4185830a4dfc09e43098a820c2259fc6530c252cd669c819c84cb335c09983af2336099417c4b2f8ea23462594c2bf26220c041a8928a96432c847bb84331f0d2c86225843f1ec91d7e3af8bd681e3159c07846219f6624cc3104b1d91561ddc3b8932696270f549aa4b07874a2bd2582c5bb1ad21fac08e892f1e0649a2580c6b50c252bfe34984c3090d2bf619e833913ad2bce4f3833514212bae3868fe2952f111c21784491eb23d2ca408e2a8f530f041cc83e30b4e0f943d487af25b650fa339c3d3075617043394935907e4492188cf4106223b72495c2bf27e9248e19d8a02922f0dec7ea491387ba3f92483c0ed052123f63b4866091f327644a68125143520ce116883291e7053c0e6471d8e3a1fc2478c4d7213922f64f688bb93460a6c4de48b99f0e082479a4895a6c622547cd844b1c85167e2cf8f2f1df6081c71548b58baa159c57648a992663ecc2e988a9032122c696d945891534c2c58d489789b2157c29e489187b618f243ac7390b7e405486f44eb8d521c3a078c5d509d503be07880ef003645b49b948738d2a21c61238037048121b62168c4a90d7014c0488fd690cf0b149a548658eea0b1c195485f8b7a1d0c35d86af0fe21f3c1b9867d2196184a425c62324b120fe009800f02cd20ce01b8e9490630f042e592ea9057094447d898e9053172459a41db87aa094414681ef0fc20ed40ed931502ee49da0edc3b50fc20f541288075209e076a40fc3430c85205e09281ce900f38243d0943e900735f442c407d85761d0c03e47098b4a263432286cd07c21c223f3c3e10c950c561c983148f330d4c3cc414f8002053a114c3c504511efe0ba8e64897710f425d44678886119a1f9c5b507e51ef638393ae85a716f416942118bb60842027c629009d0b6e1d082da8f5b0e947e046ad82ee1ab218ac33506291eae1d9939c8f4b0ebc89747a387ba46a23ccc3d523091e4e1bd94348f230e4c972476f80023ec23b6c3531bd91d5e1998e288eab000466f4711876a418a385c3571f5d1c2632286c10c951bde25c8b1c8de3176482e86df8d6a07fa333c5d90ccd1a962ec867787560f4c3394675858e1c92339c21d20d9199e0ff88048c97265c4c482a9130119162d3899a852b0f4c14a4643907e17a2193c3271d5209e47a3463d8fc24c9231dc3dd071d18e607b826c8c630ecc57944e989d24e8a310cb2f1799187615c8d1a8c3716c471246038406086c7a245ff8ec20ad22fec72704d117ee17983648bcf0e5c2d881808b5b151c9b4459d8a962b0a2cdc933287d0e1639383848aef0f04059453ba482216228ec4d702f9099e1a882668a130bec27cc31d05f113be4138b6289d7134c2fc44e9913a3ecc4998418899b0cd4263c39919961fb2253c5a7094b0e641a18757118511e62d3846908df3ff4a2b446d8a9a4da2234c5a71c11106e86183e4845305341144419979a472c9a244158aa601da209c4b102110ffe7db934c87e717542af85f8870f169c2f44385823a3ee21c0c7c525310dfe2e2871086f317341d1849684eb24cc44982750ff50dde1d184b915e90c9e13e827b1d350c8e449912c861703b414643099dd2083c78b4307a482491216cc4cd1a050b5e44f8b6285ab16d42b685f885a71d0c86f42bd8bae2eea15dc7770ee24dea15ac33527410a066679050836b1e240da4269866a4e22133c1e31ea108f651e84b7144d08d61498e93051908ce25d8e2c8463184c056864d08f908ae3c093aa84531524846421f9726064210ec0f91009084e2e48076842313840aa853c83ff1e243c1861283eb02847e841ed8b96168c40f8c2083bf151c26b85e703bb231427c41d784a2075a0edc25103b3404c0ebc28d09d209b206fc0df0dbd073e1cb866716c506e64068fb71f8106d62ec880083431714602810f277d06564068fb7203a3f243f641878bae16e440280f9100d05f62d681250f55053e1338269071d05263f88585114a201209cc02b07e504de3068353057e183c3038cb0821f45ac081c6c90d6e184a07cc6550d5241a207ac77b15ed038e0358422815b1aa432b86128133043c18382bd108e054204ac57101031a4c3e7407da55a0dcc1b89065100601ee372937a80ef168c2f44071a03a2a5c45f40678d2a1c3a02fcf571f560c2c7a0405d8f2e3bd43c8405b884a183424840598bb21de4400405186a63d42027c037039d01362d385cb11fd011601c84088063209c017c335248500b632982351d9500a61188e948047007c0a740078002348c01480071b56) (q (ReplayFast.packedGroup 6 0xa6c4dc4d6f8b4a35bc4e286c31aff28f41a68a429af70a8c5314d6f940e35bc6bbc9c51ae70a6c4d54d7193860a8c5174d6fa5321e0c3c481029adb0e5407e4d6b8546297a6b3c2a312b102de1ef80c1016e03dc5e14bf58ac62fd26b2c6bb17d9358e4f687651421326e4da92d1134507466ac837e807b0744020803d06fd00ce0198c9a982f2d3c0c140cf84a2033a5d7c5d91c0e1e3460b415d82ba1e345d74d05874a30ca596cf4104063c720fcc1f91e5e083471541f9844634120fbcb2d1cae4d2467581f70af6003c03681f89abf3ce478a4ce18b4a33826adc6dd0cc91e1e3c393029aaf089c1068f44908b089c10c8f2481a32d4406888449aa71b845954d4f9a9e26626a4cd490d392cae1e98666962327cc51f92d1148513865958ea6858f4ddc58841798a7e14e488784d909c1033e0f782c702f20e3a05ec251019e094436581e519a64b8405e4c1785160cb2163c2c7182d12f63f184bc97d716942d18bea9a9f25044cd92dd1321352e9e989989a931074327853e9a8f17647034d4389be20ba69fc6db234534ce2b08d329a7706ec69bcbd91fa1144601c80350a2134ce83a841d0d0e120a697c945117e2742695c4631a5529de89e8a769a571194a19486782ae219a53bca770d37091c34d823e9a4f11f42428d238072512a690ca4714c2279495d89589a3709441d492f69a330f4412883a91a0609c4367486982ee21a2685c1bb1a7a3f4237cc70f09d61be2684ce03041e3802683ce47041a3d02682c20b1c45211613688451a0718bc1364d018fca327a28cc1ef02be146267ec5cb12fd2e662d385a5173133e61cf839d152933d622984471c5d05ae1d2816a99c312dc1a6416b926e05ac49d46718e8a33843384cf180721212676c5d9177533a6387867d264d33961cc8cb299c70bf4670d21120fd337e3c48783264d314e1af8c5299b70d1c3214cd98ea6328266ac4d90a7201bc89d4acb87820eec5654cd18b021052666ca9f0aa62a8a665c11d23891bc666986f089eb4b742a984f4999345f418e91c4998f1764894469b8c521a6a448c2511121331646b803903f5330647188ed104e31ca59cc17722a102f659c80bd003518ee3f182510c7532f689e8f36995f0efc93e41f980e632bc0fc8607081d32e62e693ce95e732e457989ec99732bcc4fe834313a932ce1e088e11b1a23b25b7c35316dd2bf62c38ec695e72bf45794cb1857e0cc264fc6cb0d72184a59ccc9f00352cae7c28f411f4a083c8f64b0d96562ce49bb8b0c995f01cc9638480995b1d5413642e780020b9a437d36708ce21bc7af4cab8b4e169451948c994020cd44f544e18b0e13844644ca59e9e00d4241468d8d061a343094b3587b62cd202dc05b0b4122be59088ae99431004a364c9fa1a248ea64ec5a30b4a28a264dc03506fd006600c84e125813266008813d06fd00be1c9802e992b28fc2a98a3695a3168c2d28ad099231ba4692441f883e11fa646c72f0e662922645c76123160a42644cccf1155320e00b800f0279320696889f6915307ac4544c7f8c9a0a4263ec019022649e2527d3e5149d31ee529834313c130e661c828c85770aec4554c798d922292424c8a528b90546364810f22d6334c3bb945c801b0544424800c98eb1dc46694c13876e37e4956813c968b13746094b41a1c22ed2018c8ed072600c2587cb0f16821d945a24c73873221449d14c719b224d72277c8e311da21442774c6d873a060a635c60b236d0c663e983190fb1017602e838300152b562e68ad498d3169c2f58ffd26710d1633683450f71011e1fd804698cf1a543e84bc587820eec5e247e58fca413a632cccf25313186129916c98bb10a4a1c4c5b8cd61eda62cc571219913062db84c10ae2180257fc3f70ade2bfa62bca1d18ab15445224c538d2a4132628c4c307ee1c3c3738cee80bb33fc02e4c4f96ca4f02626c39f092d312e2b78b64955b16a45564c4994e626ba623c2bf161531164998df498874b14a314c418c9e1c3a61fc77716fd212e2b6884a987b1a5410281e306b2090443986bb03a130ee44f8bb48a130eb40dd82bf0a1130e608b8c30986f0dac1964c33a5be3ff420a4c3180da059a617c65522f130ae96a88e2906b328c14947af901a3edc41a4469913a238449383e5070e1ebc2344835874a16cc80e8183268204340138834861f0f343ee81711f6624cc1878892984f09cc4404c238e8a50f260fc2bf06a236f260ec39925a62b5c07e4c1b84a20f5474c8cff182f07c49934c15924e4bca609c12b237120e641c8b6898230d6c85e4ae18b620f3430d8ae12851211e39780531fa635a4497810d024620940a888bf24be211a606c859126e2c6c8fc876102862ba2604c5bb017e100c9344bfd8cb62ff25d8c1ff1761301e493934098071d2c8be4c0187564ef25fec42920be01ac43d4bf78fa21a2433a861290031ce43e8868924e2184a03dc77b2252163c400807b21f120061638b948e4b45841d887450b0e161435d86af029222941bd872500f620025fac85f0d761abc5f6c77d0ee6184a5f2c25722d92f8e1a790bc97c308e48bc4bdf8b7a1fc41b986c70d6a333c14090cb19a52f5e2d880ab077e38925e5c4df1a692f1e15c833927712ebe66e84d90bba21ec5d7853c8f431e843f648ad876622b25e1c5db270a06725e0c693267a) (ReplayFast.packedGroup 6 0x5cc1d98251018a1f940ec4ac587aa0a449be81ef2029219e56282e70c6111764998b1b0ec24d1436d8fb323f2050c5e680d508320f5427a926b03de078c96c937d06d60dd46ac8867016a06242c3858515fa150c2bd846508ba042227ac3d50b7e3ecc49992d908320dd412b81ef202a13d40c44ded86a63bfa6f3c3dd0bb24d3c40287830dda040a673cd790d9201d46738cff262a03ac11a4ddb86ae36d2603c3a5180d374e1fe85149a7f28f45208951074a4eda5b0c9fd0572279a47ac9ab148223d45884acf810e090a54ec84d24a52a663a2900d06ba080c9bd86950efa1f42352c5c50d4912ce2598a9c8ff30e8c61944b3a7062a6a04cc1a7129d013e51380990966013c37cc25d034e379a259c9c5096608f46ed44b3809e02643fc84b3052a290a259c099009e068c52083cb0132013c3fc81a70b96026414a8ddb096612c40278a990a8a1be46e98a6f159e0fa469f8af08df32d8434993f70df1374e14a84b114321a4c57886f90db64d4c20e93cd1b712a662e584b30b4a17a497e88e30db60fa45788a988ff329040d38de70ff2290c2ec8dd320d91fe60d381a3147e25c44a883cb0b961fcc28d83e9126e21643fc92d123f22f3458887610286211c57489dc9bd70a745304de79356378e4a884591481376e6ed8bb90131377e99c89aa9bb7013c04c81a70b4a17342f588e3148249044a84dd38d7e354a6e7c3cf06ae4ad41b98db49b9744f49e64d6592fa4ce44b14d5f91c224cc5884cf192f6155c4b64bb9834625c247cc753026a46b21b0c0870211026e4a192f3136d01fe4d9933914c1013e04c83ab013601fc6af938319e215145dc84b109664ad41b091d31cae080c0d3804e84070eac3a286c30c0a0d741bd90f2809f23e409d8eb90406083c1068eb71d86013c70643618d2a0d842758d650fad2ee62d28bb9013602646af938319e22d642e585eb11c6203403f86c3034e361a6afc09b1abe35fe2598a189abf026c6788bb92882026403f86c3034e16945c5c5cb171617aa678c09901362ee467884b3138228940d185a50b9617a44708621159d33c604c81a700fe1b0c2f68b8b91c620346c34b59944a15445264b0d8bbe51ba547ca8f16ce2d6233fca2507d6293203fc09b177201fc6bf41f78cfe1c3a04dcbb901322e2c04d856919e208f204dc099034e02645dc8b8b034608f452184b10756026c2de85610d5e300420e867f0e1e1b6c07c853f028636e44b8409b813216945dc8b8b096208f452186c30b960eac64a85e911c620346c183cb1de64bf43b086db0e1e1a5c33f86af26f601d426f8d5f08f6372c0fb83cf0fca027404d810883ef32542ef8b0d03ee0d9c0fc4dcba6f234d26c3c95116ce26aa6afc27d04f63a9c9da8f4097172ee404c8b8b0ad235fc678d3830d26134457886bb229a08c40568cf1081d2e2e5dc80991afe372c2a284d1075632542de88e90d861fc4357873d20ea107433f936f0e1e12145c5881101f6022c6af8d871305372e04c81a703462ee42f688e111c6203452186c31b0618844b84d7f8b4a35fc4e24dc39d4a28842a98a1a977302642ec83d3100a1e0c836865526f617641e98805185e41b2068c3b301a12cbe2dd8bb891e70ec459742f58c5e23ca0efc5c903bd0b9e17a82e698470d7461142138a8e084a3afc3e10ebd09961c1826495d7188c57547ff8caa1ffa67cc39319f12b2e1df8aca9b83094447d426787aa099a09bc3d5026d0c1e1cb830683730e940dc441b872e106a0efc5a303bd08c63548230843f0efc10f419b874a066a6dfc3bb13f536f65da893e9b771b0c4dc421195ae4b4204cca27013212cc50c8211144d201e2d388069b5f18844704da98d5e36a266fc3331ba1201e1cc86428423281c10880991b5e169411e89c512e2290414d89ab100e15a43498cdf148636de598935c99bf1de43e787d720f21c9c19984c713e5201e1cc85cd138a0ef451f846918663ecc4998a370bde050c66f8a431662201c1f14cdf8ac213642ec8cdf0a7936ce14f898e9b53367c9bc85870d764dec0ff8d34842308445134ba98b520e5c32142119b5e02645038ba9033e084243cc399009908462b484b1047a271452089511ae620b434983e9148624dc44f943f16c61d84199829f0422263c0458249194e21e40de80e902112ea60cf8daf140e27145208951147e0ef41cc83e9113e49f46d487a907ca27744f98a4306662ea26d7c099140e08f44e28dab8d8635ca6cfc3b127352e663a2900d0f9e1df49bd488d92be2d9c4dc4715818a335a27ac8670169026650384f51b3e02642e68b990bd6238c7db89c3111a274204ccd9f09ea281c28d87151956026451947159b3e281c27a85a50a36290404cc3bf0b9a17ac4708fb3032223b441388e31f6e4f4406c81710fb60e643f68b5d04e6226438a82cf013136a65208ba7147d367e6cf89c49b4f04344354da38556260a6cfca070536366c36189aa9b37281c6cbc2a3147913d627a89709b270a6c4b1425584a609542484d8f854635da6c6c29b136d362e5028a1318d226926c3cea304f23cea6bbc29b136513d627a8a269adf067c54e484f853626a227aca071ade067c27a85a5148629042e5884e89eb27141de8951148213d44168a3e89eb13d451b815d13e60cf40594d6f944e281c6b78d769b07267c5b389449b03))) (q (q (ReplayFast.packedGroup 6 0x6fc473ca070e2f26ac1548a3c837f013c00c83db01da42ec0d1819f21ba050c0aa815b0e2e20b412880b707b603b486e815b2176458c7e8931b0dd6068c5798365037d20ce00c804f07b603b486e815b02aa067c0d190bb1572050c38bc5a5140e1c5c2d28b8b14851c5e1289013262a458c14686db1fa2074ca1b89eb0f222802382c2a91b7d06fe3338f530c4606fc08382488d4b15a45cc422b838209220e3c08b0211057e154896281370a944b0402b834e24fa00cc971005608ac04d823d009e071c35293590e0a1c5c00c93590b4a17342f588ed104e281c0af8823855226aa0afca5f136635b44fd40198b8a0edc0b983dd0bb21f8c3c68d471dea1bac12b8285003232c40af80b503a11c5e04d85a5047a17342f588ed104e013c9ac8a07077e1c5c15489b524fa268238bca5f24fa2792382c5a50b9a17ac476882711c620344708fb309be033c37c8839134a17bc155891d13022ed49e881430666268c06a92348df3250c154894a8d4b16942e685eb11c63edc6c5807f0a6b0aa46c341c78056013c6f3804f005608ac04d85df274a1bac36781ae81370a54027823d07ba17642e685a5038e17ac04d88e311ce239483c906d0d4a2e74591880d1046208440286db019e0ccc26f87610a6a0d6c382866d128220e44c0453588ba20e44a992ed128d11764a189a313422f1c4d6409b8b4a17ac4718fb70135071e0278de70b9a013c11e81a70752094438b845d217a0d6c9d286eb1656340c0e380f70202041478a85351c86188c316900104322c84240898a88bb16942e685eb11c6203422e89ff12ba27a41e28c6d0df232e238bc5a5047a17ac471804f17c6117452046f981aa028468c445da482256462689468457013c676802a831f26dc4da8ba71345033e4da8b6712b500ae38b80cf0b9a1694027802b142a298c25b8b6927a2238c47680d5101a3edc413935d055229a44dc81db04a2280401789eb031e257c0628fd1055626720c7d429055602847e8899c8057033c11e80cf031e1c5c027802b08ba08ac30cc9ab0552281a2fdc33324d6268a115c8e11f662f3406a89b3141e0e541528cb3132e08ac4fd445d8056033c0c788e112662c6c38b804f0bbe44ac22e8c9b1ac60e542f0c2a9196627ea26fc9b316ce2562015c0cf031e23844998b1b0ec24d1436d8fb3179a03548fc814311da209c38b85a5009e177c1288da120260dec0158dfb09be178406286311066040c26a841d0ad214fa26fc4df17291786503895113e647cc5b1404194c24d74507402b9f662f3406a804f12664d1436d901306e20a446d08251163619048fc80530df244ac2e280c50c6230140c490490bc217ec3d5804115e630647a48201045a39bc7ac802b1c561bfc30c844b24ad1c5e067871691eb0a9c4c74717948608f40c788e112662c6c3b0804f07a24b6412883750706238c7db880d0bbe1c5c47a93831bb624240d3860507ce30046e785690f9a2d9c26a894d12b225043378f9a91eb0f4496c825112663ecc5e691f9034e2c6c2d2826f11ea2d9c4ac895b0eca0a9c4a49283128123d658d87610286326c4a18ae9134231b4a2a8123023e21aa38bc3d125b209442e6809b834e380404d418f8b9a169411e85ea819f063c47a8a43009e177c0678717096206bc9c686e70cfa1c3a38bc0cf17ea013c36183cd0b4a177c64b8cb90db603541488af1035e4e345c8867d03ce07cc32f870f0e2e470c4578a03134e0a944c540cf9482033c4d593390746249c5038e031b2227ca067c04f1bf6290425885a504a2033c89580c50c624d4c4198927175520ce7d9893325b210641438109045a20cc2b48c00819f033c8954e03809e0f349358333140e321c5204dfb8b4a37ea6ffc397196537ee2e685eb11c63edc5208baba6ba281a47aca4311ea013c0c785cd0b4a177c6fd8bab126637fa5d5c89d11c217a451f8a07192a49fc5d589dc9bff117458848f59486013c6ff825d11e937fe4d5818f009e17346fd80cf148228fc5038c1d13e537ee0c7912a9b0f4d744db46f9879a17342f588e31f6e24646b1935d14ca1d944ff418f809e0f440c78455034e1be43618bf5271e242499f813b1b0e257c4f589b9149a26740d981251d6d361e1e881a708aa373c6c3895113e621341d0901e9b9f250c4d089ad13460e7490192528df3290c02781a71bf6378c1e889b712860e94603901f1b9e268a0c7c6f914860eac81986c307a2069c2e685a51b0e21344068fb312664b644718b11070609642f4818f19291be652186f91bfd23d65208de326720e8c493804d11ea13d464a4e018b4a17ac63488e327e225726ffcdfb0a3626dc4da8dff034e250a6ffc3d1074a301c80f8fb3134647e45e6926b108e0d3c4d04dfb834e25449308a409bef1b9c8c74dcd969a0d245734c0192663ecc8fc8419028637321b3c3d52189063e1e88c0106ce1b9c3c783310522050c0c7436791d230040f881e706cd07de37381f68d9f37cc3674df583e60a426f9c3b304a20314681463184a218c26d2c29101fe1c3a098c3d502e60ecc12880c51a061f949938ca31b4904ae098812b01ce03ac00d4df186b2078c04592889bdf171411c8d9e819f0f541d982511d3218c400080ce9653249c99c4afd8fc205cc1db83d5057e0e3c12b90b903e207bc9bc81d11ab21aec59441d987aa) (ReplayFast.packedGroup 6 0xe3451e490f936611640d48958871b16bc1cc9341125e24c441288270546063c1c6884b834a25921c6c1a512d2490c154833b21d6258c4b083ad037606a44878d4d127d063e4988827054624bc412839905520aac5ae8333031e26f44cf8957130600bc4a28d2f1376060405081bb023a34da0c7c931104e249c7d9838d1346063c65d9359135d0e361cc8931104e2d744978825035209441c6879d067a2bcc4a48b95130d0e3612883991262209c5ae892f104a249c7d9838d0302060c08e80a110962bcc7e8899890970f7419985d726b24d4440286eb114a36244bb92bb066a212c4fa497793aa32ec4f0438d9292256c65d935912a90e160b983b30c7509f613e8385035229721c2c27d070a06a452d438584fa0e140d48a0c870b0e1413e838d035228b21c6c19f07820aa41cc9341124e0a8c1558931104e0f94199838d035225dc62389f8871b255c1c6926b035225da4abc1a913950e1613e81a914b109f6521895704fa0e145098a5b055226dc5fb8c67834a25f25fbc2a313a24bfc64c4385870a2834502894b25e6116449389a5136206944b549b1926636849a389be870b0e1451682a9135226c4559c1a512dd26c615189c325fe1be6155898c870b0e641e093410552249c497893105460aac412882707ca0ccc1c68385127e1be44a292ff12810e162d78d9d030202a41c2438d871a0694076882b13610e360d289ca870b3ecc1c2926b12e10e164b291f91b4e2f3213ec957145e296413e81a512f109f6530895908b226cc2d78a0f07320f042e9838514a22fdc4f282bf075a0e344e68b311c121c9c5598a5f0ec64be4631893704fa337c5854bf797ee273463386211139319e1e0893d268a31cc42c944697ef368497f889d132e0d045ae43858ba629844ac84591366283c1c2838d1a7e2732559c2bf06a6317c3c0c29f132d0e366d092ff113a265c1c68b5d068e297a1c2c51b12b2298418289e51a42071c1c28a5f10b21e048fc8143112d255e5598957034a28b24abcab312ae069452e49579566255c0d28a5a92af2fdc5598c67034a255a633cc67034a27e2633cd4725e624c44138c671b3a028422c8b63054606944d88e0f1fe6272a633cc671a8f06945064c67805e487a5fbcab3034a2962559cab317ee319a695ca5519af335c5344d1992be14ec65d4cd79e4627fa633c97912d625fc49f897d078211646ce80b312c60a8c15580a121d625947f9896097ef2fdc63389fb140225244f689ff25e611646ce8b3113460aac05089bd1fe6261a633cc6714c229a4509895d15c20a8c05080ab13a226dc1288fd119330aac4cd4c6798ce290a5fbcbf713e62904633ca07188f16bc1cc8c7097ef28544af8a69159623240594ab39466281451a894f13e21a944b748198d761b0c2e286af076e05cc3f183d90d563224633470b8d120d7c0e18eac813b4a6404e8796865344a42c7877b06ae4e7c87c83d30dca1ba43708819256a1c2c5fb8801177e0dcc6ae935b06522acc045857297f3169c9ae46ab8d5e367c132c6070d5502d666b80f705224d7c0f78265016a0c7c73f46ab8dca0a02005c77b19ba185c32c82bf02ea0f643f1800a829f1d4435582fb029e408a292c3c50ece1492390c2570035096e1a98c46813b41f43708ab925320f7c0ba87e30e421b0c1c7825b013a2fe2633c2810dca1ab49de937b0fca3c0464c825a81031ce42b780809847193c6d24833857e0f643bd90f91aaa0d4c45586e10dca20042b9832890231a541ac870f09d61aec65487d10e6e2044785467b87621d141a982bf0d761abc8798ca918cd14062b7883284074e3c9c184550e8a0d74611820325021a543ec85731a5619ea1ebc3ad02ea0f5c1a982bf2622484417d8d991b2a0b9c65485009a2f217449d918699371d2c93d4c898d5e1aec6444c97a23e333a645c3df187221ea618c3df02ea1f8c1288d7901da3f1443d8c310519318635f887e98331ba45d14bf999e621ea5facd99199d23ce15f813319ae450c1a888f297cb1c9c2de85329757086478e4149875a1d1436486b702912e9e3f183dd1af209441d6875d2602039c03a9315280a4f725cecfb7101a345a5ccc135025a45b4074887a83d303141a881bb1fa22f641298d59010607a498948dd875a094446e87be958b0afc1eb81750c7a094c1d68d9915892e560fa8182911f0d7c447450198c21402077c35903c621cc07788fb17ca48d25c5c74521e52c260f88b089643078c64593aa95a707bc041823e911f06ec685888f05fd2b161a987451b2a4844654916d2411211e04281089067217c35d86af19510ca63eb832b06521a5433e8d5c8f533ecc60347a18b922fe2382c335190d1a961cc85bf9b224bca28cca171be22632234c2a513190e363b6838d17cd0f8e1cc83c10b960f8c3d48469113e24cc7db87a1287d055e1e083bf15a504be3c083d502e60ebc1a98137057e40346f685192172184c0ab8799223e04bc00d82fb04ae0b9a0c4c25706ea16fc0c48ac501d64052108c21101f90ffe38283e48033006451341c79fa6249c7d991f9108e2f320dfc3ff11c5013e29b852b0f9d00660df84b10032013c1ed80ed21ba056c0aa819f034642ec11e8a071afe27cc4a883bb038e26ac6f18b5f054a0cf419a898f147e277434b86a4838f094498a81c722c506fe41980190346)) (q (ReplayFast.packedGroup 6 0x281a415c29f13011ece14d8942858b0c5c0d4871b05961ecc162882b134a252c50a8b670c431884426482b8686205e14d89b48f671ecc4df899f17ae25123d9ca07053636044da856b12851e2e0d98988862f0c5c52086af0b72134c3c28d9f0dca31045bf478593ae1d6e4d0829b13750c5e18b871d942619ae4db829b13a10c5e0d484d30cd60c5c38dc96b0cdf258c14d8964862f19bc18b86f5942211764da829b139d0c5e45e82cb062e2f1c37a83f308ba271c14d8a088deb282c346c9af05362722337c94b12860a6c4a2466b95ee19463c2878b26f518f635f83ad19fe328c5d145f3872a424213fc27f061d15ae2d883bd068619a493f861b039e227405480a51f6624cc1b244fd99761b7468b44cf987218f2011ca3b035a008a25fc6dd1389008e01188e6896b0a944cb4495853a2692235c1a5127d117e4e389bb137a45c44e4440f866a25221f5c5b128510dae155898086cb47e45e68b1b021a03643b2800c862b06944bd42af834a25fa011c023147909ae3b28b408047008c51340418cde010212ecf691f1a11247204255942208ce15189ce830f038c13440238352008a087c8af131501063358998804701040c3810f004508c6a1384ed0465043e2dc83b5255a1fc431581a50462043c2038d23157a103c26780110629043e11885b9021e0ed4956820504ba09542b881eb011606c212ac3b5255a095425a8f6d07d6271c1518a0884bb1bd407f8107099e17dc0d8868504aa01a432d865f0fae0c9c19982ae84ab280c15189c0846316e48b5810f076a4ab410286b70fe218ac128904504d6095431585710d1a07ac1188d2701f6197c148425584a2043c1da92ad0fe21c9c1b280fb0202076c136825520ce12541f5825d1412277c19a89f486cb0ed4956810f0fe21c9c1b2845f0f8e22541b5445f86d607ec328889486d7280c155898a86cb1a140f38895048e0d6412a426b876a16e43f887270bee133c08380ff03b6095403482698cae44f4148425593de280c50d894d04d22762011c041030e008a129ca67068e26720f5c4870ca211fa0dec9bf139e0d1c4c140f993e6281c19e8a3e80470ed42dc87f10fc2069401180f9037a07ac12a825306660d92129c3b50b721fc4129836b26e9094e1da85b90d6e1fc43159069277a41146918abd04a6452c25f810884ab01d431585f3099e2d4c203825509f907ae01180f9037a0694135833303d60d961b2836b87e6255c4df89cf13a626ec33489c886cb0abc151896b1296275c50a89b1153a2822157c9bf128a274c4dd89c70b62205a0f5c0f9037a0dac2dc85f70be6133c08380ff0dea0abc0f5832713890abe1da80750d6e1fc43f081030e36095424882af002a0c9c2128069138109ae0d2826b04ba0b14151896b1296275c50a89b102e20f342d8839d0fba174c637884d126e24ec0c0885d059a309c0c942c5937e20ac4e7426b8bee133c08381b114ee01a450c41bd876a16e435b87f126f206f41a881b0837b06c40dd81eb26260904080864f22963f420d8c9cb13060aac4df40f9876a16e403a87f10c561f8412883d51f8a076c38e863d01ce03ac07f80f702061d6c16283f304da07c400d91bf051e06f407c8c36804706941da85b90fe2008c4ab81b1049609aa18ac10905ef003c079426b937e25944a289cf13a626f41cb8bb5061e22720d8c9bf159606c2011c3b50b721fc4315872704de094417b8af306ca008c5a99045099e15ac7a985f90e06171c5218a3f0f6627ca011c36515e60ed435b8f4904ba17dc2678107004618dc9de813b145909767a4825d08be03dc080826b1565008e1b28af30bee133c08381051eae38ac7378a97004627645128a03144227bc3b2831485ef09441da85b90d6e1fc431588e926f24114235825104ba0bdc24a8a5d01ee04041358ab314b6079c9894ab39ea63a747158efb096a012c7474a5d9fa2117c52dca5b13da284419f898894b70aac4cc833d130d12567b687010e063de43268f7688bf3d2473784951ea50bde12885f7099e041c07f810504da3f4417b8a2d0ab601a422f8de8945b3d247ab8e2b19263aea235c25106d20bc47e881e701ee04042358290830f01040d4818693f3281c4a889f304d228da0c3c3b50b721fc43938b81263a061c10292ad12ae26fc4a289bd137609a44e341878b720ed43f8818707720df45c0931d12ae06c24e5c2a3054226224abc2a3140d06c639389bf128a273c4de8397176a0cf444f861b110a028413681b125e226ec7e88da2808328ec0d6804084fb26e422c895e831f268c0ea898080830104520418d855226da020ca3b140e09f43f18041145e063c07a8a3115660e340d4894f0b6612944ed8be70319243e0868070831f063c559438d855226a20c7c3990352253c2d9818f0fdd063615189c2808309f4503838d00820632415c343137511863978343083506360d2897080830104411890e80830efc07a85af035206342308a5f12b2273425289e5057e20ac44f8fb7008120ae1d6839907ca0a7c199899718be06ec27c4461877e16bc1cc9341125e24c415182ab104a209c4a289cf130606041f284a5023a0ccc23089ba831b16bc3f1818d14be12945f389e4831b0efc1cc87e3268201d4493893105563f147d9882707ca0ccc41580d5031a064c0a185d1175e31ea1c6c27d140e) (ReplayFast.packedGroup 6 0x1acc35f80670d2a1b0c4ae817d13fe0b6c4f483350c3a29542b3935307e61f3c2fe8a4a82fb1a54361835919521f5c3e885450ace15b43938a551496135c0be89e9190a1cec86041bd814a134c35986bf00ce1a540d486c305a20c541cc81bd05b60cc415786b30d7e0b1443f88a5264e25a44b390eb252e0ae41bd924724de25ca198c95f10fe24fa18aca6910fe25f2168c0a509a61acc35f80670d2a06a415a839902ae06f416d82d11192106a16dc69506be32143b58ca685a31acc35f87e30bae0b144529119264e0dec93789dd146e1ccc4fc41bd8b5e03d41ac8ca90fa21f5c39385450ace15b42b887ed14ae293433f88f082af06a44a840a583521b0c0ab82d1014a319c18a81a908d615dc1a381a512c102960528a3f0782254416d81bd01650b6e2e98c1d073216bc59886210fda179c393811d0aee0ccc1a3875f1256261a052c9d114ca25744cd834701490b4616883150d860b4463381a908d6212c1de86bf01660d1c129833d12c2261c94c907d0dc2333a168c2d1139e0a7c4cc42d18d8606a416882db066206f420d43318b5e12941cc833108d2490444f80fd053e261a234c6bf075a01d415f841b04a62bdc1ec8bf488370efc0594331853e261216dc945053e2502168c9d1053e266a0abc15705a20c5436182d118ce0b6c18d86c305a2319c1e082db08c20cc41b2c31d066602ca18ec1bb1fa2342c18e8bd8866306944b342db835211aa168c1a90d860b442d7839905b60be44e742db8b5e06a416d833101420fac426880d10aa24cc44f89310a822c6a198c5d3183a16bc2528331137a26ec1a882bf075a06ec27c8d0a866316bc6db42f996621fba16dc5d3183a12941cc8945128e25245988351057e36143f642d193a229944ae856b13d20eb40dd80a506660cf44ff82bf05f2047431085e6814b16c41e0861b015202945b181cf113a3ecc4998f1906c9055e0ab82af02ae0c540ab82b503520b4405081a51b3a24fa168c157056a0b441de884a85a306a423584610b5e1afc359935d016624bc19988250bce047469d896718ca2bca0abc2b5073216bc0d483bf05a2299c4af84a502ad0b4615a81a905a236744a842d1856a28fc05083bf0b5e12940d4895113ba3f441be80b3252e4ca407c42b58d8629020abc9eb075a06ec920889f176a0f945008333057e13e462f40f19476008c15a82bd09a6069416d8a05135228d44b7833101e228cc0ab85d50ace17e40d485870d41055e15e8a35034a25bc0b887dd072a055c5158f2313e20f540d4894f182a16cc93592d906660d4c125841b039e276c168889281e30b6c4d48331140a06944b784d30b7208140d489db129e03c45158469145215b4280885f0bfe27c2234c20513b626a48b889f1187a11a2198c2bd146a06944b785d3140a055c5188331146630744f88565145617543408a2909b2157c0d486a196f630544a7468191a64f545db89268acb174c60e89f10cd2276c15286a08663281415e8a3514620e540d2896f09a616e40d4894f0d0228ac2ea83f30bf228a42b28331109a227492980fd123a276c4f883470d43307c4c6433194623ecc49991f9179a10649a28b1b0286035436d87650e1e27c435d865306621a82340c7630cd2318c34089da85b70b6c5034187830e108216dc2db13551a0606a887c85b706940d488e705b61a042d7935d08b2249c152893f1f6624cc4a085f30832078c4a44681834a255a16dc1a911ce069426985b905b603c4340893f12ea2d9c152884d12c224cc61e8067273225a2340c3c10d022d9c4268fb312661c6c398c2a5131d14062b6850117111c6e5e680d50ba608142698c3d0d2a019c6fb89770db64dec3fe87370ec21f3c2b68a37147245c44f9468192aa3c8c4a48c3d0f610b6e2dc88e707821f740d284d30d0225ec4ad80cf109a3ecc8fc8bcd0286035443e82db06661c6c3af42db89a616e443e89e7028606944bd82a513320cc44fe8b61029a0b6c52983f314910cc66fb83d503c64d7c47d86e307060dd483483308d030f040d28681127e2d9c5af884d054a0ccc19e8343126625844b4881125f20f540f1826712ea1e1c3c7937a8d0316e426985d30e620ec443e87f101aa1d3c39f8bcd19464dec42c870f0d0220345b387b1854a2502398c3c1072a0694269873116ce2d7c426834310211cc64a3927f0cd20d0c45089551ba220842ea83f30db617e44a9870f0a8a1cc43d84957878225744be8b6701562d7c570884d066649ac4ff48e7857a290a454c2a5133921f61d887f10e9e1cfc651937b0e1e194c148482ba4fe25ea408c33315e649ac4b3471ba46a2bca18bc87d13590b163728c3e856b28ec15a831703520b1222fc39921f632ea162c895133e11644a242b59476069451d8023058a1c7422f81a9062e1c6c2dc80f1040a134c15a89bf133e360c4e4884d1f6632ec4de8811054a260a15ac205056a275c14d89a0856b281c2dc80f1040a134c3c28811053622f44dc89af0ed20ad23c2c29b1055117e10285b901ea06a403e80f10e361e1422f89448f0b27743c2894b141227b48b88a0a8f0b0a6c45e8943135a45c44d742c59476008c1628317940a26a414d89c2858b0c5c162871d0b7206a438d878507621fc439f937b112a26fc4cf89d31b0625141df884d01562b845af88bd278a0ccc45448959ae6)))) (q (q (ReplayFast.packedGroup 6 0x29520a4c6c51ae503c602e801920fa1b9494c8783272501763ce805d01e223a40a4801927ca067c6bd8a9b1de60a8c3b18a508293017407886cd1b1d03c607886c300b903c6157814910220abc0a480190f46153407885a5109d03c63ce8ef3033e03c20a4c0190f3a1e040a48d808f0300643ce83d785364f1a0a4c5a902910abe360805c82930a6c0a4405d80ba067c6b3805d1af616a41f183d680bb0ef402e819f0d8a35bc00c82af12ba257c4aa92f9126e1c2e7db8bf8855f006412a8a5714d20fb4a2b42558f3a0f8c52a80a50a9a3bca02ec19f00b905260de8ef280bb1ecc2d4829b13720f8c4db400b855e002c1f0805d0e16052412a8a5e8e17002c02e83b120fa45545f0405d8e4a0272005c70b10e601746b580190016067c6a283d707321e044a7895510ee25623c0c78106be4c4c080888e80bb21cc1d6870b07be1f8c0ba87fd20fa4a6432a805d253241f432a8783193d1ff61eb87fd0192223c3c0c2a30f01223e1af831c90e71c2c6c7487194be0aa44da481792b20aa44a14785898a2d92385c70b18c228fa385c8171d1621fc94c870b0f09217e2e48a3890af054c73f484b826a3022424c6bd10fd0abe1578dab1af636ac6b9819f1ace0a8c52f82a30b521b345628745003227ec5288afb053e24dc4cb880d111d1ff60cf8d66855f0abc3fe8811833e257a3fec2af1ae60e5c3fe8019146a299c5348a570b92125c531829f133a0d7c34a831d0202329a3fec2af1ae61b146bd40e981d20424778819c855f0abc3fbc19f12a10abe6b98a410fee0abc3d147f79ae60a8c3f2c6c514791eb62dd87ac87af0a8c53042af80320eb45138a3f180e24cca1f82af07ae096c3a588e328fa28da3d1c01914711e3ea3b89fa8f0f2cec51e477f8b4e0f8a3b9c763123d1dae2ef88e90aea4f947ca47699956256c1f1895c8eb31da457d88cf12011d3e3b4891882930f7c0a441df8e4e077a3a6c395136d1b7639286c31b02274a08bc1e307aa0d643bd93ef27564d5c589932119a6039c07581170d1e21c400d426182e20f143ed8cbb10b220344408261117d18463bd90f90fa21b84372873886271ba44558ced0e1e33ec30884cb0dad0836684820d044e39aa110c2b903aa32ec0a68312842b15bc83d848d235e2cba103c2071c2a3c8410a8eec84131ccc36e4207840e08241108e20840f3d0c1038e488e671ccc67a825c8e671104226844f1c651c6e7208cf7087638da36ecf3f1c7d1ade021840a85ef004417b43b58112021400d41bb9da63b7c76e820f1329040e1da81bb06b60f9ca1e837d0e7e3f440818101201e4c4a2cac1af018a17146028fd10f55163632a8612843b16342ca821d172d1ace41f8758836b4a6435b8c78813b157c1d8907d036a1b9404e46af8aca197414846ab91561e8c61146a181ce4df2340c6e90aca22ac327865d1b49140635782650a0119fe0f183590d2a21cc9d482408ca30d6456945ff86ba0f3c15f85fe8c37022c26281088bff0eac4848b8a8bfb3f845c2428197be1ad4363873d19a60a022f3c75122f9173e07681e311f64eac48382591fcd16e62a78c5a8b0f161c94c45b18d6a1b1c37881ff0e7e2f2a090c74d19410036090800c8b5f0f7436385af02820dcc580873720c916be30686ed1091161e35a86c7199d16062c2819c807b18bc01e456b87060b0c11a45658d5e22ac5dd858520d1140635790750d7614049bd41b5836a36a22afc6ab0ca205a22accc45180105461ee81510b0a4d3c40286eb18f107c612883dd076a076c07b80eb0562340c3f2810319a607c4489454986862b1a2a0c8571975140666791bc89f3135c2a48b7c89ef1cbc1cf88b0892b24fc0a6894888d71da44fe4469874a0e8c4a1441b873e0e944a3436592a202ac4d5433b8782156497c431b8eca27da18ac6dd11650c361868d77141d0c36151849485b70afc6c28e0885a349844a442af93e61da451c4023804606b451d41bd936a1d8c4d740f192b61d8c4aa40a594ca1d8c52a40239476008c07880a5140e0af41578a350d8628cc0d281a912de253c2e985b3037a28c418a8c1d063627c215ac9410682251a157c2af034a0ad42d788e712e206f60d484d30ba606f416882db060e490449b8859264647e418689f286630cc419d90308663261c1a089d4860f252419d894085b7174c1cc85772746087c6e88949113a053436d895519d2159c3b98c0085a33684493935c858b345c65d42af857a1b0c0d281a9055e0b141e082d112f624fc230896705b625841a3857685a31b0c15e81a503520abc16285d3062a0c6c1688331133227f419d8306866330742bb8347130d0c6e6d0889d16ba01d43af83ad18350c562e983c125fe0b4416d8af308350b6e18d8364858b299c4bf895f077e11844f582c52482387444f825316b90abe5348a6512fa257415783c1072e4bfc6d0899b113a0d1c1f242d192b630744a442c594ce257c500924118750abe5348a6512ba09ac4ff40a5944e02945034195874a06520dec0670db60aba0bec33b13f9029651d802301e202946d989c4814b02940d484d30d2a019c36d81bd078205f416285af07324d74493892d126224cc46388270ff61fdc1f285810b9e1d8419987d70fa215142b3856d0ae21c9c52284f714390b163618c6682fb019c36d817d0b5e0abe3bf935c82fb) (q (ReplayFast.packedGroup 6 0x1b0c33d8aa70dba36bc10942db8b92177c39288331482169c1cc82db0a8a151c2a589f5143632ec0a6869310b2087c7db83332236382216dc5a7077a2dcc9b4425581b227145038a970292002c12a897f05b625cc474897d10f2152c4b686930536258c14f896106be2d5216dc5a30426238c7db829b12c61b0c15bd35d12f9095600580d9140e2a5c0a485c9138a1c944be80ab12e62a2c2a5896d0d26326c1af829f12c103665038a970292146c4e2800b0bbe0b6c1eb847901b223a415b8a6481b327140a48a97140e002c16d83d708f2146c06c8b7514d22ddc12a4b7591d211e61de85c90a364f9423c85a707322e0c5338c33149911e628d93e5077a11e45248a670b462e0a23cc51b08f2292c53485a304a911e623c85a50b461b045144479877a1dcc14d8dba87af002c4e28149152e281c16d851b0bbe2dd45bc80d9056f0adc0d7871507ad0ade2d384e7077a2b1414d895b0e2a26d206cc3990b4e1f6c2738171077a17242a6847928ae201c9b593690e4e238c1998347053609cc06c8147101a220403882b71aa2250c62f894096f32dd44748a4096ef16a4655879f12b92dd616d85c90a364f945ba8a8b14812106420838696eb146c9f285df0aea157c0b28edd16e705344f942db8b9225ec2a682db12fa23a45b942db877a169c1c3880711c60ccc19e834705363edc4b4896105b6258a5b9c97b12e6084c4718fb711a60a6c4be86c312c52dae38a81ae845308a4361867b0e4a2d8e4f68f23142908a6508822911d22822114c5a304521dcc4f6855f14292d861d7872a96bf25ac65d89ec96b7291c5a9c2a913592c462ef8a0f134a284c1a484b70b4e042c502892f0f3e226c5e885e889fb257c4ac84fd12912b864f88f2314692b2e2d18547150d2a9e4fa8f2314992a960a689a3053a27ea543d369029a27ec4f682a91345293e4d7845914a905260a48a3893b3069c4aa49b196d60a7452842af8bbe151452793c1098a0aba332cb79150e19945bb46f3a6e22d9a332cd0516e9179e66689b086ef29a4526895f25ba299a0a4c9c502922bdc00c81a706ee132c57086c10cca1bcc2f38a4112a228fc664855714311bce2dd84d906ba1d2c2b18ee50d8a50f43ec86951815179e2e68a410b4e17a447085e711c5199600c86c10b9a199464a835d201a276459d8b590db64d14520895102d628da332cab3079217349e185e911c2238c5208a4312a22a9433283a504fe27ca2f3c93314822a945884377938a00640d383770bce169c5538545159613642dd86f312a12b2e2e68b53159625425a9ca9f17de2fcc9208937268d1bce3798195126d2b2e0b586f2954f169c2e68b52954b0e9c1e782bf069e36d45858aa68bcf00640d385e70ea31b3452045e7954a29042a280190cf2179c64a8951126e13643a885a9101a475c08e8181074226aa552cb5b17f62ffc5658aa496b723a42e68ab316a717a4481c8e112661bce3c38a428bcf006433c8c950bce1e1ca2043778032069c14a837712062d4c2a286f319292d4e06b89508de71ae426c85d919b207fc3798bdc920700642ec867314810dde4d58b5300320a542ec86731206173451e89bb06ee332450c4b53803217643398b73003217643398dea920729044d58aa90b9a32544814b419c32245469691e096771c3c580c67d272529be5858a6e95ef002c4b84a77803215149eb8a7719e12b8600c8ad38bb241b435e8d5294b7258c4be897314b625fa540c3a715012b36150896086b70d6c18e4acb8b52356a55fc10b157d05260a48a38958b0e942e693c326d217a47ff80268293052400c4a7f8aa241ac53f4149938a2a5c0a48a06957b169c2d4895c956716a42d18a9e955b2f4c5ea8bcf0ff22d6a555c96d0aa225ca538c5a70b5229c2551c4c314ed2a862d38aac94d729ac0858a70953b24fc4b188d912f92a663cf81ae8f5f1e0455540d78b520f242e69369278617a402980d711c63edc46c87ae952f366c4e2434b8b4e168c5f840a9872e16a41df85cd16d212dc47088e311da4f447d9880d104e0aac2f78cbb07d60f940298147069602440548eaa921f096c606470b8e0222ca055c70b0425028e0558ae0804f014c4878180801b0e84a2680a30302009c0064a958d62184a101c6791532080a548cd9117f12a2e1c3870b8e16238a419d079106517962f2945895030d6c8144a7d87da0e1a53bc3f722fa4dbc3a0939294bb1c9c1fa492192421eda52dc3a3119d28b62d3877293f33dcc7d28f1d18ee3e124efc7c124de15ca4ecc5691781272e5fe8eb119b926ee4a1829d12b126c65508a9f15022a945458aa314f21cb4621810a93532a5453e8a911526042c7fe82128d171a2c6a04977838650024abc54522ee4f02495c8e31f6e353a26fc4df145d244e5098a09134a2b3450848f18a9a28423b9c54d0ee5239e6ef8a26919f172c61948c98a8e254a463c9fd25ba27d2458cafb13d9002e00588a18346281a447cb6517b521de2a38a4c90e715142a58b651449213e2a28c4e9023100c2008bb08017002c4ee47fd85462792379c6f30cae14e23d9c54d1391017673f812d0232475a005c9c500ba002a3c0c54d12a903c65b389ae813b0a8c528405d813a017494c8c2f20f902763fb805d01e21e7404e885f0b52474452083ed0bd11b963ce85450a9a30d49f282af96ca) (ReplayFast.packedGroup 6 0x20fc90d84bd870630e200ec1a3003912ce26c81750b7612f4246881088db2c9c53a88d915bd0ab62478bc281f33c547b68e751f36086c1564055928206041d08980803b1e8c16580d7003a132c51c80ed07b6437485d815b02aa02fc0a481091786021c01b803506d22f648b1401d833e03e400e80551542282c5298a5507c6295a1fac0ed07b647744838361851a3f847ef86571f790d6e1fb805e84ab03b41ed818b04de13140c3827104a90c4607683db02ea09441d68ba3019233fc0eb42eb84e246ba0f0c3f7029241ec2468c6b235e1b441fa86070c4604d4096943922da3bc202fc4c50b2212bc08082710902188c36840558596035c07683db031605d413785db0032437485d815b02aa02fc0a48bc307e20bac081835b06c20da41888537200201546e18d4b083a0ed47578e1880ab3a9c73c8fab1e82017c04880550c92445c0f0431186d233141888dc30ab63d5a1adc49301da0f6c0c5826f020e13146e18ea71c8e012c13880b085d70b2c06b8019017e0fc40a485df0a560bac1b0835a87e309441d6940486b70c44003857b208616ec09a8403091a46bc803431187f60ed48b7848085d700642ef84c5000e15ec24c904284b728ac5278954803b0b2c06b801d1471095624984c527823a9c7c28057016304140838e791c8e024400f80db107a20dc058826323223c720e2cd3d05190076076887b2532417c83e86eb07b609bc00c852d0a6207fc0ad81550926185466c80bf02922f0c00e8405039207146e184c5076a11fa0e2d29910f614b40c58ba11d4e39e47b98f1d00ae024406d883d200620dc1f8886d0162071403440f981f228e2101c039095d052e32e890680df01bc4e540f987620b2c06b80ed07b6006486e85c102b6055447480bf0fe21ad49bc8149178603e42a28dc3098a02241fd81ea81f30f6c076801921ba05540ad80bf02922f0c2ef90bb0316052c1b08369040603e47ab4203803205540ad80bf0bbe15ec0448108829713142bd8ea71cf20244753863704de041c26284a304d2391c0348f850096206c607414984ae48ea081c4d923d1036628d93e50afe16945f58b4b13e1035e06c83a70292172400585df02060d7440e80d704061bf40d38605157a0dec0a582130bd208742a2854b0e961f64349835b12d9052e47088e31f66095465d8cd7161625220a3c60b0c0e1e6a06bc00b138a052406c8103103a0d741d385c905d6052c1e782bf034e2af406b84e706220f240a38a41096617242f584b10bd20e9c5b4818f181a096c4a8418f946a21cc4af40d7957a0e9c28d818f08da035c259ca63121e256206bc3a701ae30346ad825b1191035e4af887701ad11b65308a69204a356a0c7c5c912f225f44bf893f12e605ac741414b8b92069c55e814b0622335c0c784fd0a8a152c1d2835b0f0a2b8460384971f66117e65d89fa86b7289479189ee86232af44bc897d12fe24fc670834d1ab625bc25884b90a8a2d944b642eb8cf237e49c184b302964e7c2ff414b843a084c2a388e1031e24cc4bc8e8312fd040e06c86fd0205051e47088e31f6636d440681911986257c534814b028e01c216dcabd05b509ee2a680d684f317a4a2b8eeb16d228c213bc07f145d0956537897c820703640a489c50016040c12a82770792335c2d381a705d6139c1ad8f23029a11b4533427792f625a44be897f078628b212ac51b0f2a05942ef88e90aea4f9410e8edd1f56084c29188e11f0a24cc8058f41062209ec50088df13f90876553897283ab27f47918a66831f0f242e485e926d223840a6893313f63a0c50041038016052428d816501b227141e981031502069c768818f12e20f2417584e706b6053476981d5131d063e54085df11d21b04361857527ca2a6c7a0818f04ee09e414c93c312c1040e06c81490a3627140058103043a32ac01583c904aa139c0d3835b029a4da423b854d17d23baa12ac1a705d500ae2e4897912fa25bc24b83a50055087606c8149138a002c0d3821d07920bac273835b197605347d988e104aa0b6c2bf85a70bc61494532435b93fa27fc4a4854d0b4e2b12175c51b27ca07a4554936911c612540a68fb7118e27fa10ec1a712f225ec538897d127e515c471880d1f6e22fc54e80a106b62b32081c3d30a3605941d385df11d208740d3857527ca3b7424a8ac311c23ecc1758cbb154a2c8c36481030ede3b444948309130d0bae28d88e927ca069c0b285df0aea3b7424a8ac311c23ecc22f897912f625a44b78767053a12dc7d589630ed62c8c081810705d6341c4b0445f8d9a117c65d89f288bf25e41ebc29d12c50b6e12a84b10b92146ca2b85e914ca213c4ad42558b924b9c2f585a714c907a610985c90a364f942f485a7149503665038a970292271400585df01b209540f482db09c606ba16dc149138a281c12a82db01b22a5c0f488e907ae169c22f87150c4236dc50046219e46346222fc9c50292281c12a82db1b023c8c22f43d78e9629a479189ff06a6138c4ae86211f5a047498883ad1b190b6e54b80d9001627140a48a0704aa07a42ef8b6b0292002c4e28a97140e036412a85df106607a447482db07ae117e14d89a287af169c22f42db835e0a6c38a89b683d30b6c1eb8a4103d211e62a38a3683d3169c1de85c926d22e0c14f829b029a26744dc8a7d140207a44af43d785b6))) (q (q (ReplayFast.packedGroup 6 0x2a0c3f7415982b23c743b081fb06420a4459686db0fea26720fdcf57042e263a070c2cb01ae03b4025811900ae002400e85c90a36177c2a280e082b33b7428d8fab1962148c8ee8f84827f215c0768159017e0524425916c81c303842bc4119827e054a070c5bb07ee143426d87410a2e04749ff87610c16215c26586c10d8a068c0cf80ed15720f6c69680e1033a164483d80a1020202fc0f780730522118c36d8aef0c8a29ea070d01b233e071202bc04b00121b0416580d70d8a068c0cf80ed157200742e4851b0bbe15d49f28aa90bd2238447188e51266232c7db8821122603843b08057287e054c5338a6904a64cc452640e1a7ca2aa42f488e31f6e177c2ba82cb01ae099c7d58d4f054a06f433240578ec2068c0768143027e406c8cf89011e823d5c1058b328097002426586c10596035c0cf80ed1572007428d818b02ea09bc2ef879506c24ffc28693c10af2001c0c38fab1d4e09547c281990c8e015c0709113116e012c20b8ef103f6046441743618a3617249f28360846f146c65891dd046d162e5d58e468a1b130c0fb93928a0f033c51844fd929e407451944d58e42458a24cc94f146227c45da8a0487fb1b9c6fa43f5a2c60e0c12b87a51ea90d6e1c189771f790ace58b8b27164a234c58f41d7928226345b3898080f30e842d4818080973a9c723804b1f0a235c323841680130b2c06b80ed033e0b2c06b8009003a172428d83db00f221ec0ce83f502a61e5411b88e91cfe4ffc12a835b03f209441d68ba303ae0acc98a435b8b0a0f6c188835a84ab146c2ef85e2846f146c2ef857527ca14320a9c351246901e616580d70012007428d813f00f223a40a9907d253230c43758cfb0da107061c68a0482a701e447482cb01ae0f6c00e851b0012304409f84bd02a6070411b8dd70f7e1b5211bc5c90a3615344788aaf09c9070600e851b0596035c004813f0f2a4ffc47483db097a17240ba85df0af207e412883ad17463f0c6cc828d218216642c581e50ea60ff4823851682a701e400e851b0596035c00485df182204fc3ca93ff11d20f6c25e8199031605d418885bb04aa054c11b8dd707ea070424690b90b424bec26e8166846f146c4788eeb05524f1a0e0c20104de3a9c7d58f8500ae191c070911522263d0445b81e7082e184c20081fa82a704fc3ca93ff07b615e404583f707ea120413886870d22184a03cc2cb01ae0f6c00e851b0012177c608813f097a20fc0a1857527ca375c03c907f0f7e41f494c806f0a621bb43b08cfb11c2238c3cb88cb101a1c64480815309be2d4c5044153a0fa375c3df815307623faa0a9c4931d4e3e1402b907d0dd6375c3df820107b6062c0ba826f071e0bf41809155050a08dc0588f4111ae47b209fc1e311f605641a8815304ae070400d4079803a146c9f285df0aea375c16580d707b612f43df813f0daa177c2ba93e500f23a9a09fc01d0a364f942ef85750596035c2e4813f06c32aa40a5cd5f0bd100260cf8008807747741b0829080130b2c06b80ed001221ec94c81a3233e0b2c06b907d0dd6007428d855b0dda1f8c3df83db20360a341ba82570076486c90c84d5029500ee01d8b99192d00ee67d93f90f2d002616580d701da00742e482cb01ae0f6c0ba8499001207e412883ad17460a3467f8fdf1d25002616580d707b6002400e851b07ea12640d18311007613f41ba85068bc74f042bc850d9dba3e142918faa89fb146c1ed8311033a16142c783f502ea177c27e82bf21721b449c8840100be15e227ec36909fa0e0c283cfed052513f617590f28077172428d85df0aea4f942988edd1f0a23842918aad126650fc5214009893200742e4800900760eb40fc44e594ca297c24b8a3083f332ac11e85eb03d3238c7db81e191ce290201dc499001232ac0cc81a30596035c01d82bf02b2054c0f0931511b9078600484990da9052e65581a3003a146c16580d70bbe15d49f281e91bae238c3df880d1f6e137c48982ab1a9d00ee00e851b0596035c1ed8369097a052c01d825122c900ee00e851b19e620fc2e482cb01ae0f6c01d9197286203a408e847502ce12c403685eb03f2238c406805482970f6c25e81750bbe15d49f2814b1bae3f0a004c499003a146c16580d707b60c4412a800906ea0a34149806d0cb2458c9438153017e0524084916d281e00d417582fe80130b2c06b801d0a36068c24c84d5062209541ed817507ea139415f815902a642e405f82eb232207840848009060109562ef84c50af20952272c2cb01ae007428d83f50346126426a831107b60da441f8cf3097a50c48cb801b1de2047403681f90522191453c8fdf215a2d3c69881810a0e143442a825503f6120c498846c89ab0c441ed81750bbe15d49f2814b1bae095415f815902a60d9c05f8257021245b4a07803505d60c0224cc01d0a360b2c06b85df11d215d49f28ea7027e01e20a5c36909f901e647493e50bbe15d40c5826f07ea08f47c2876b00ae041408384d51cf2391c2158091003e01e441d80da827f23a41d887e10a360f6c13785c10fe21ad41fa873f26f23e1431b813f0932067476e85231f561ffc0a5449982ea139209fcf851d4e126c24f849903f604fc73c414f8762053c671455b87060afc645453184262b0c54f41c1838248345ec452b87060b0c669828e8a4b079c343824689fb) (ReplayFast.packedGroup 6 0x1f14164850c80ef0b2c06b80090086017c34980ed0d8a0f6c0cb822f1d9a2be43e8405f8086132c16580d701da1b1400485df0212030c0aa805f0ae6061c03b8e8511ae28740ad898a80ef0b2c06b80090086132c11b80ed0212030c0aa805f030e177c3628ab90ae61e741658077261a4d0c4ca89f8850710e47c142558e921cec3e48ca30e1d08de16580d700861b1411b822f170a1c1c16580d7008603b426582370bbe042406181550012017c2b987d8846f0b2c06b8043099600243a4873b19462cea02fc4cb01da042406181550d26065c11b805f095a121a02fc3530d261f1428682c91a6a12b42c7805f090108de07681970d26132c08480c302aa1b141ed822f051a4774405422f8706085e1ba90f2832f1cec286415b82b2162a03bc35309060bc40e681470f9d017e87e8b348087010c94c82cb01ae03b443d83db001234a483e8cd31d1620b441f819f20fe377418881a30c461d245fe855b22ca0dd41808c0b00be24d412a40438596035c0048043057e01dc5818197023101de00485df0596035c0ba8043034604dc1a98b6f0eda192c03b815b042e15cc34f87490631085e076835316de05d43b684c5042e08bc23d9467012d08be07681090b16030c05c87c122da37b20adc5df17a2056c1558a50842f343c5e4810880ef002433c82cb01ae05d4021876d16de177c1ed81a30c9604dc15f8353236610a40768077042e15cc1758318842f131402f8097090501de10b88d480bf1314605940f0901013e3e382fe8087067c021404b89060bb414187548087017c00480430f9a08bc16580d706ba0c441af83330cf2012c027823701da01dc174802d1552177c08480a10b162f440ad8955178a3892174c0ed07b6241c146864d04b21bba03bc5df132a01dc78e826315c508de1ed817505c20ba431490b90da1013e07684c525922e14148838306ea194c82c81fd24460c02025c0ed07b643748b2905704b249cc4834043845e0b2c06b800900be0c441af80430f9e012c0a38ee301da2e14148838306ea42940079223063d012e3e780ed06be0d743ce83db0596403486e8155009e1df48b2901b07060dd47de84110392101402582ed08c627e2021c22f0596035c2ef800900be0d7418880ed06be19e41ed8545008615cc2628237200212ac7668ecb04b213ee30386d08957042424080a1181601dc241c8451ff501de5548076846f0c4407683db120e0a3412c8fdf0da101de53c8b3310522d3c0c18fff00ed010e2a282cb01ae0c44076800906be0d7419983db21ba0554027856922ca0e0c1ba8411046e302c0214237915e08da208c037156d0bb66ab8fcc845f0b2c06b800900be0c4433c83db02ea0bb417290b9235d017e16580d70622067c02f415b8bbe2f442a38b5a80bf0b2c06b805f0012177c0ad86990d0a10442b9859b0fa61e6c241822f1a7a17f2241cfe1120d1046004868f0d0a0b2c06b80ed07b640347de823482b7017c16580d70bbe304407680090cf22aa41ed822b02aa056c3ec87d10a8a15cc3b0808b0c3614941248247014202e43cd800103ca006c38f8411033a13ec2e3811d0bd2238c406817f135219844af4411898a15140ba8143033212ac24084110906172446685268907282c3308a5682b719e4175415581da0f6c86e815b02aa2f0c0a4c0bf029108ae043822a80bf067c02f4297828e34c41c182c31bca0a4a02fc2cb01ae0c4400486790596035c1ed80ed0b36017c3de829706c30e0c1ba853680bf0b2c06b80ed07b600242cd8483033a171c2c290dd0cf22aa42ef87d90fa215142b981470bd2238c1b090010cba017c0fe8c0b24460bfa241c4830bc620fc83f85988bc703b41ed815b02aa02fc0a48bc322c614b61c183752421120e3ec87d10a5a051c41f848286c30b2c06b828d07060dd45a0836114f1166e16580d707b603b4004867905960bac06b43619616266a14bc29706c207f400792230b333a1417f4537a84234c2241d07f0d4d11ae18494271315118ea298b0d0556474a12ac5df0ae6095450189a70552287a20bc4b9166d0fee25c8a3c86cb262c49189ee86c31a0c9648653052d010e02183008407041c0808203261d0c8641f907f063f073418041cf94ae25542d481ce84ab509c2a58c548477131434c808b1016186a11bc94d14062e9451242038186041c101422393462bec4dc41c5916228520acc5470a96286a09fc02d04760712025c3db21ba056c0aa853709aa0fec241401d8a361e5402b80e080130b2c06b80091572007428d819f0346012c09f88e902b2082c111854d278e28c422c8a64844700742e480090596035c025813f11d232ac2f488e31f6e0784105c3db02ea094431e415992be1da44a5413f8596035c076801d00122ae40cf81a3009604fc08c85c90a360f6c0ba85df0aea4f9454d8dd70bd23f14471880d1f6e075c0ac819d046e16143b0820b10fa244c33082a51371082e082820a82b3067c0ac8101041739e40fdc365144d05667238d0704460c7c7ab413f8b92146c3ca805701c223a4655813f1f561534478895b1462299c532859b180d04fe2a2814a81c3177c2ba93e51f55015e86b846b14cd012e0d1819f0596035c0768009157200741ed86c50d82132c02580570b76046455e82db11c2238c4998fb701c204fc0ce858f27f605642a688f114ca)) (q (ReplayFast.packedGroup 6 0x141b241158596035c01485df001200d407683db0e960bac18f806f1cfe13541fe81550ade061c35e9343272615ac17f8d3d13be141476680db915e120c4c5406f8596035c01a800907b61d2c07682eb063e055425e815a80d3136c9c9405f8b5216944a7402980520b2c06b8009034600d40cf81cf0b9203b41ed805f10f608f4034835306be45941ba92ad195617ac471880d09be075c15582a7134901a601481750596035c1ed8009006a1d2c0cf80ed00be21ec00c855b0daa1f841d8814f071d017e01482cb01ae00240d18035039e1724076874b07b607e41d885bd04e208e436990210c5e2e144838d3d06be1f2c94391d52721017691c88e28053002408a802909e60b2c06b8009006a0554076802910f604541a9874b0702017477883db06be459483e82850dd601bc058805f114a0bb420080691315017e01a82cb01ae03b4014887b001205540378115070202c41ed835306be1d2c164805d09aa01247789165052e41f4142819f09ce1e740c5826f27fe334c30a84010a2a0bbc09c80db0212028402f40db8962041406d4139a84e08c427684bb0941036e160832f040e23bc106809101b620f4801890b02721cd43898f06858329e44148b07164d02c61fb84c508f900a6004811506be0d4c16580d7006a055407683db00760b0401482e90f9a194c82b869f033a163c66c40298596035c0048035022a0d4c1ed815501da00ec16082970e960b241af8493031609bc014805d0f9e1354771814700922e1448381cd04b2018c241898b11ae264c2a580b11d4d00a616580d7001200d408a835307b60554076803b05821d2c164829705ce00a47f6829085cf0b2c06b8009006a04541a983db02aa03b401d82c10e960b241af817505ce0b842418321882e262a173c5450bda238c406811500121f1416580d7006a0d4c1ed815501da00ec160821703460a5c3a582c906be067c0ba82e705c2120c3228a79169e060c4c983211d9e3ca42918f128643098c5838ae485c30b8417a42e78596035c1ed803500121d2c1a982c906be05d425e916505ea4f7c241904722ae043a164c5bb080604d441f91d50a2d0b062b783f7098a11f423f802d05d1085e2e587a0822b0b2c06b8009006a0554076874b07b60bac18f811510f6156c10b907d1a52334c4bb8ddd25f6411a10bc2cb01ae056e10b9164822b0f6c3a580ed05d60c7c4748155059204541c182c1097a0a340ce81e50b22006c05f809e822b0f6c3a580ed05d60c7c0aa8115025a32d417f82fd06ea0a34149905902b50456076811525f6052208ac3db02ea42e417e82fb05ce095c00d808302290c7e07682bf10ae46cc0a4c14900350b2618f8b8507060dd4164431f8f7a056a175c5bb080604d447c852d0a2e136c11a41558ac6040c0aa42c99a6214dc0a38d1c855b1d2c1ed81750bb6158c601805d000e34e41569042852f23a401a41159a2a045437741cf803204665288a0b00ef0aa44d7403582ea0b2c06b83db023201dc5c286e7039e00d400c885f0416067c0f381e904ab2a6c00c85e904264094514895308b226b20cbc5eb11c224cc3fa8197137108ae8b18ecd00863cac20941cf876233fc9bd4077806a0b2c06b81190416073c004835f01da37dc03b8d3d038609641ed838306ea1b5c6fc86710b0245820e7c19f006a0b2c06b80090032046410581cf1956217c22a8ab903ce08ac1a982550bd223844718933101a088c0e282a503ad09562ef899517a2151c15289ac845f096436b40438bd623844718933101a088c02181d6845700d408c82cb01ae096400480190416073c115822e847732ac00c885f00120b2c06b83db052e1f542a2823783d217a2115c2cb01ae082c00487490dad079e00c825a839f0dd41c180ed07b637e43a2867b22c21aec11d41198596035c01a811907b609440768ba3003230c40ddd22b0519046616580d701da04645c28035003206ec1ed828d0cb205d43f083b1071e156c13886ee82330b2c06b8259006a006400485df04560d7c08c8d3d03861b4a08cc35f01da04643a4873b1f7a079c34281cf022a241c0458ee30ae61f5a115c2cb01ae00d40768019001208ac11b835304aa067c43d883f20fe0b2212ac009046e00d411582cb01ae067c1a982550c0e3f7c48381fd001e488c164d34327bd095612c86d284771614190819c846f00d4117822b80121d140dd41cf8eee4a620ddc01910be07e20cbca3518d229a20adcee30fa104560f38685048d010e2e485eb11c224cc15281c4806b002416580d70bbe010c07680350d2a0d7c6fb822b02aa00dc2b987d900ef1d2439d8fbd19462e1202fca231b3a253201bc35f0d2a022c1239397047500d60cf804309960b2c06b80ed0d8a00241ed805f00ee00d41a982551d9a0e0c1ba8411011a488ca078300806b00d40469223281a41ca01ac037006a0bfc5ec86bd0e7608d203bc05f0012010c33c819f1552132c16580d701da1b1422a8ab907b605d42ef8693011202140aa807706660d4c12a8ecd09aa0e0c1ba838b02b6065c14891dd281e11f418084a90936047408a85a10b8e06ec5e89025039e321c1e08876837717a44708933147227cc57d8a42832f0b2c06b825502b60dd41c183330d2610ac22a85df0dce3ac4142868b039a025c180811d20fe06ec270899517a222e428f81ce82b7) (ReplayFast.packedGroup 6 0xd40d783af0e56356407580c7008e03841b48085015e1a8c1ee86c70272059a070c0eb0229022616580d7013e177c0018035035e0ebc3958d59018e02241ee93a70b62176437588050cce0b2c06b80eb0006011c057808303ca070c0848aeb048502be6e185df0af60da43518f571f4a2ad411285cd0c8a17a44718fb705660106020899681130b2c06b809f0bbe000c01a81af075e1cac6ac80eb018e02240238dc281130b2c06b809f0bbe000c01a81af075e1cac6ac80eb018e05ec24980890402020c0f2861b052215ec7f08fdf21aa39e47538e471e823eac048801f0c921f7c09380ae81130b2c06b809f0bbe000c01a81af075e1cac6ac80eb018e02161b485df008e15ec3518f571f4a2ad411289910b46052437f88a716320aa45734047898a211a01ac0030596035c2ef83d1034e3044042857527ca022401a86a3030e3e947c280e1026a011c30381c881c3170433b86c70b22039c101898b087e391a01ac0030596035c0cc85df02ca4f942ba8c11034e0f442628035155217a44718fb71a9e011c3038cfb07f251743de8cee808f24a40738fa4806b0f441d383e70b821fc433b86c70e7e0b9417982f10b1e334c08d8035017e011a044c08500060b2c06b83d1074e0f9c60881a701122aa456c93e5029502262ef857527ca17043f886c705e2022405ccb2d01ce409c7d240898f2a038400e8b0e810b0b2c06b8c1107a202e49d385b10bb204b4375880516561e0c04285451b86352c1fc87bd098a11f40aa9001281e00da042c2cb01ae02e409685b11822069c00185df010a15ec351813503923e92042c2cb01ae0f4405c85d9100a1d849d386eb1656069c2d88aa9025a0e9c1f383331822000c26283f9010a40046868ecb02121204050866302b620340a785cd0bd2239441087b71552179ca268b70810b02e416580d707a24e9c2d887bd01720b2c06b83d1274e1bac59583f9098a17644028783034e16c4554812d18220e9c04f800302aa0224042940f1a3e00dc8d7896114f20c042e6811d0bd23ffc0c040b9992a02e20e4c20f044e3d047658e4681cf086c1138f1d2566391a05cc1a7000602e2023c09f076a131408480eb008e006a05ccab3017217340a540b999fa052a04fc25701ce123c05c809e8377131483d419d81d615aa01ac0eb006906662e48ad480db20a453c86450bd223844718fb31f6e01b43f58b4319762c520c0caa9203a06041d089b6827f070c120823f0c4a03ec09f41978a622b542f44115830e045209cd001018e03340b283f500c6389c08484c5176604e44c5416782e60ec41ee852b24420e3c39f825719a607440758290829f3edc406814f14d5056e471891b0bd21edc4294155a87214a4243414f917e25f20a4cb49058e2d1a09acaa912c2173449585e8825b1bb43c48bdc820b0f1450040e9898a0224056848081a745f417991c480df188c494406d957e2ac2021d2d9133900de30188c0806b4b5c14881f31f7900a615f836700020bea002c1370e764e4a001c0030596035c002801901da30c41058ba307b6002612881ba800b0b2c06b831100070024002835f06a600d401488e9000632ac00c82cb01ae115455c874b07b603b40cf81e70b9208ac0218257096200dc73f822f00da034c26a8109010a35fc513406d826a07249ef403784ae067c076835f06a623a43a583db107e066406980e9021204b449a822f0ade374a002c2cb01ae03b401a8009005223a40018cab00320b2c06b8ab90e960f6c0cf81e70b92001415f813710ae46cc01b8ded10ca067421487610b2201b400d82570d42027c36d8ca3020a04040f481970d1250ec2f48d7f0a96285a036c8f90a5a20d201bc005057e0b2c06b91b3001200a401a8857026e1d2c1ed80370036095c350828d0dc60c94400403791f214b41468293064a00da002c003005200d400488e9033e079c00c82cb01ae115455c874b07b601bc1818695000a06742c7858500da314c287814708161344045928923ba1212036c5c919561d2c2a2856f0bd2506447088e3023a24cc4068223038a13f47d68d7f25d22572002c2cb01ae00a40378df700121a5401a874b0606000c474819f03ce1724655801915720f6c67984bd000a034c146829300da1b6c3718167025a0bfc6ee822d0c26042493784b10ec2065a037c003005200d400488e9033e079c2e48cab0596035c22a8ab90e960f6c115837506c208ea01bd3ff1945000e01482cb01ae00d42dd80090e960f6c0ba800306a60d7c076815509960b2417080371cfe067426a858f0b260ff4037851300d23364171919d1f7a49bc3e1870f095a0a1408480970c06263a037c7c527fe4e4a01bc17507b61d2c1af835301da055416484cb05c245941c593df208e11d41fe8109033200dc034849d0a1501a6034946c806f127c144400380520b2c06b8009006a1d2c0018303055a03b401b8007030e01bc73f8149022b020c0f2807280df03b46fb869501de1d2c1ed84bd000a0a34036816709ba04b4265817505fe08b40848199261100163a5837506b60bf49378475124a091a001c0290596035c01a85bb0012115455c874b07b605d4076815505d60c7c037819d0b1e045466c946d27f60fdc69e82931d9a1b6c65182c324de33fc1c88003042e263c71380050a9628e2002c3651406374451240038006))))) (q (q (q (ReplayFast.packedGroup 6 0x217c2f488e31f6e04544708fb30bbe15d41d38a81101e40a419988ab0ec233ec0738a53197627f2073c34b0bd2239441088e11f66049c3db8cbb01ce264a08ac97b12fa258c8748972814b0d2c08a8ad902520f3448f80a5120a06f2048c0250596035c676809081e31734093833d01fa2d743a640918a36034c1a580030596035c08a85cd0bd223844718fb312663edc09491f9179a2c6c0a180d50ec203c4489800d16c202ec6ac8091025a21e4532412d86964ddc093400d869617342f488e11f6647e45e68053079a238c4068a850c8632cc199926b001903c60d380f08253299c53489b90ff22932093c9ff13ea1fe44d1411594b625ea078c2cb01ae009467680d300062af407885cd0bd2238c7db837701a62af400182cb01ae009467680f10b9a17a447089331f6647e458d81430ec22ba46af400d929227d400689a281e325ec4be893f12e625fc1d288ce81b7000c4b58a0b04520f3450a40d38d820092024c4550091033600181ae81230f540f78cb080db0f743748d2909962cea014ccf1098629da012c003004a034c01480db012201440938a2f12f2283c4d9807f08b202ac4938959148e3ecc271845e805303c406980f90b9a036c3cf811516222d6c014806d01562942036c0f90b9a034c07880db022a2c44014879f077e2d6c2d18b610252033401282cb01ae0aa440189af0bde2b2c0a1809f057e0d4c995801a805303c406d879f01f21734069811516222d6c2d18b61025203341d78173004a2954812802900d9045607885df01b62d84094879f01f2173406680d3004a0b2c06b900d025e014402a8127141e27ec1cc809f003604b453183dd0ef234946698115043e201c0a185451b9251ba08ac333022a51da096c3991521049e06d861880a329844db82a9142500a600182cb01ae0f5415f835321721e6401482fb04ae006c0f7932b0c2e01440a18eb30ec232a43118e1921fe070c5a6411583ca04fa082c21d0b5a040e1e6810481f3000c4b840f18006177c06d81ae81c30f5415f8b8c81b70b2c06b84550049034e0128df901a5036600c8ae11455034e16580d70006009489583b109fd02fe5b18a0a8093000c89540258006009400c8049195602442e4808511c63edc06980bf162214d413b40d38006177c0d780bf809200946558003012202144718fb7015e23847d98cbb01720b2c5f180d6817327c44d1933913fd02be6b2896e812300644ba8a2b14a226bc1bc8a54810b172400c82788093000c0128049010a177c0d782cb01ae0afc1ea83b102e642e46f740858006009402488e900324f940e7807301b201b2039c96b00df057c4bc406d950e01561df83c513d9012e03b8a5080931bf400180250032059416580d70bbe23a460893e50aea3b740d3805f032e238c40684df006a00ec0eb814d054e268a021c05f00322b642f488e111c63ecc499880d006a00ec02b8ae119762c6c547403b803228ac0788954806b25bc49f8b6712c5009600182cb01ae177c01a85bb0f3e06bc60880250d4600ec2a293c127ce040c26c93fb09063a5401b403b8596035c2ef8003006a1e7c0d78c11004a1a8c137803b0af23e940218e4701f60404083940f012e39e47ca870310c5010e113898b087e061c7c2403b8596035c2ef8003006a1e7c0d78c11004a1a8c5f183d107c223a4137803b01f60404083940f1d9a0964024803700862cac200832101f1012627d8eca807700d426c82cb01ae177c001879f035e304401286a307a20e9c1f385bb00764e9c2ec86eb100a2cac3a9840119b2145c29482ef01b500ee16580d7004a00d42ef80030f3e06bc60886a317c60f441d383e711d200ec07580ff0562012c021c6a30c8a01240a48f9b0dfe3fb47ce403b8596035c012803509b2177c001879f035e30443518be307a20e9c1f388e90b7601542f6803b0086238c8008e471f4a33649fd8fb71f0a02e421f846c80ab1a8c47485bb0962042406180490906073431a8633280d012632286f70291010e26c86a311d2000c16580d70bda2384471880d1f6e00ec8008055001e010c24181cd0c6a18cc17790068087000c16580d7157601240214055a0021a8c16580d722c607f430380490906302c696940a80931a8c474864508da0154457811d0a06302c9ef403b8bda2384499829105da1b6c5608abb268a3732012c2cb01ae177c00180350f3e06bc5f183d1074e0f9c608809f07ee131406981651cfe0ed4012854503d63abc2434025806a000c16580d70bbe1e7c0d78be307a20e9c1f380d302ca39fc474809f076a021405f804901860fdc2158c1109ce124c01d8dd51c8e3dcc170858b004900ee16580d7006a23a42ef80030f3e06bc1e883a707ce034c04f8be302ca39fc1da8085018603dc05084c507ee304401d806f033212048ee828d05da0e2453c806d05c20224393811d27bd00ee01a80030596035c2ef879f035e2f8c1e883a707ce034c0b28e7f11d2027c1da8085017e03dc26283f7007601cc240862302d902262d4937102fd0216262907b0212123463586d10c4603ac3038c5c806b0b2c06b809f0006177c01a8be3035e0ebc063872b1ab207bc07585df008e15ec6e18e791d4e3d0404880850d463e9431f820f110502160f780eb0522099c1a880830caa1a6a01ac08927ca177c2ba8dd70006059416580d7013e) (q (ReplayFast.packedGroup 6 0x10e1d786e90aca183c355403b806a0ebc0028019004a0b2c06b802910be32749f285e911ca20842ef857501ce40cc5c88565180a22ac199864f0e4e43c417887610cb61ed418489f8806b000c012800500520b2c06b89710032217c64e93e50bd2238c7db880d11c23ecc3748507007632ec01a880f0abe244c5428089077e30cc07c403593e225245b389a2805300140128c9d0032000c16580d70052115401a897f142a295c0948a4d077e02ac9b48a69029a19ec50040358596035c0148455000a00640018c9d0bbe00d45e88071008637e4812806d07aa0afc1a98db5124e2fe2036c01900e2036408a8069935e17cc4fb4043800600940028019193a00a401a80710596035c22a85df17a22b6402183d5057e0d4c33d8db503ce238412a4043803201c406c811512aa26bc05189f6806b0b2c06b8455000a00640018ad90bd2238447189331f6e00d46fc80af079a4da458d81430ec237b405f80b919ca34aa01ac0050032000c56c85e911c6203447089330596035c01d80351e460f349b48b1b02861d846f6894901b22d9c1114029800a00640018ad9004a327416580d727ca029401480db0bd223844768fb3104e010c4bf8a5713720efc9b5936919760e5406a814314024e8c0a982528087009400282cb01ae000c00c93e5014a00a406d800d15b232741e0804300922bf497e891f278624e49b44049803203642d285e9123e238402b89331902294a021c01912f625d456887728053001400c93e5000602940d3800d800a00640018ad9004a017c02185e911c6203401d80350dfa036c1df85070ee6223451a4005804a00a416580d700da00340128029092600143a5879f009204b40348a57031e152c2618a2480d30094014800d000a1d2c00182cb01ae11543cf8049025a1514034813301220afc097877524dd024605f80e10a960242099c9750a9625b2034c74b09860fdc5b2806912aa24fc09b8f23129104b62a28679000625f452a8d2b0a960d4c0968a2280930094014867900060b2c06b8455000a1e7c806812f148625c45208049140d04be09b93928093254435289f2800b003416580d7009204a4002812702b2315a094c87714ad001601282cb01ae00a422a800d0bbe01245e8800300e219e4812839903320d2c2a2812907aa0afc1a98005183e36d44ca884d11c2249c3f682a5135a29fc096c69315f21f52094c071012204562a3821c8123255435289f680e325cc2a389748093003416580d70092049c5ac80710596035c0148455001a01240939453025e024433c834b022a154451b4115873231c44f740498596035c024802881c327bc352894c812301c4014900d001a151401282cb01ae11540018963155625cc4bf896b0746172c093893f033605ac1f7943f06660a943b089611aea4e2c54a4071805219e400682cb01ae115400185df149615440948a22801b00a42ef80030596035c22a8a99004a0b2c06b802900da0b2c06b80030052115400681990cf20d2c038809101c2293450a80ab14ad03862f488e31f6e23847d982cb01ae0f3448f91f90ec2050c6f68bf9017d01c6014867906960b2c06b800308aa00340cc85e911c225f453480e100e1003601280290cf20d2c16580d708aa000c28d8c91001a04bc03880910b9a17a44718fb717f223ac4d2409192c624144bf407192fa26dc5098a6913fe0e546598adc801b0d2c006846900e2173447f407188d201344bf400d92fa284c0068a68805301c42a28025022a23a43cf80292782130c0488a6516ca256a048c6e50f0100a608a80710a8a009416580d709b22a8c66c802928821ba42ec905d0d6207fa014c02500e2151408a8aa311d200a43cf8abd147e155c50183e3144500a608a8071004a0b2c06b80290dd233b483693c10b1e14343a08956805328fc08a88e900e2153401482af13b100a6001802500e2153401485570596035c1e883a7022a23a42dd854509b22a8ca208a23134e0e8c04889ef057e307c1a78c0d27f6466c5ce894c8123169c27382cb01ae024480f894d124e04cc6b04029805225d2094c1af024f027c5b080c71ab203ac0234115992a01c2048c3a50eca407c87f8c63109a009a038c5df0122000c0388a9881f311a42e685e911c620349b493c301aa009c9af894b0f62250a044cabd136e284c9b582a501aa4d7c4cd4071804a0b2c06b80710dd203e42e6809111d216ec1d38ced150241b440790290b1e164419988ab0d7a1d8408a86630e1a193c8f8907b22120fdc0508517023a04cc0448abd12b624842f44115901e23a418940718bbe024400180711531034e55e8a69142a257c1df8ac480e303e404888e90176040c47484e7059601c453285a7158a069c4ad40bb8596035c15f834f0176169c55e8a692506466a05dc34f057e0b2c06b83a70b9a17a447088e324d63edc53489b9289e2c2c3938d5112bd01c64748071034e2af2038c8e909ce0b2c0d385cd0bd2238c406810326d24f0c02980bb26ee0514534807112bd02ee4ff8ac512910246069834b0122217c2f488e31f6e039c48980bb1492294c0558a648177034c1a58091004a0b2c06b8003014a217c2f488e31f6e0454073891326d603541df88ed104e1ba4078935f024e2d8405d8d5903de0a42093c34b0bd2238c7db8a8519b6353a073c0030696009416580d7014a) (ReplayFast.packedGroup 6 0x5b664e802282d71834132416782ea22420adccab0045035e16580d682ab0ef45c140bd851602f20a9c185027504f6652813c829f05dc63e4145896e05120a5cccb28a9042e91e81c6814f042c09c80a6819b155c25c85c9263e03320a4c6c707ee13140f5869d090d04fe1ce813e828b17342a685e4827f168c092805c82730384493405d8b9a01742f441378b9a16943794127873606cc09341298b9604a206fc5c90a9a207a029c7dd077e05c410984d70a8e23842c18b8326d64bf433093690912122c029864101bd04d62d3870a825f0edc35a93bc825b187c10941298782190a093c33725e1045626586e911561dc459d410d8776031207cc92701e3038402640eb8a960132053c5cd0b5217a46ad807991c23ecc8fc88e3101a16a403c944d014e0434015cfb30055039e42680e19f6624cc29091f8801b0cd400640718eba0dd403840d38e8e41f2068c85107dd033619c87670b71031619a80b2817f23143dd40bba4a62034471855319a22df205acafb15ae00ba057c8e111c624cc7db8afb017102ae153899a815305343ac40a59f66009c0c9401d8a9a0072051c3bf072a17342f4864301462edc47040a3872a17342f085e881230f343b940718dd21abca2e4041963647e420c87611b9500ae8fc886b179900761e2814d169615fc9b4400d829a087a002c5cd19f9000e00282cb01ae000c2ef800d17c606bc1ea825102e6219a006c0050596035c001800d005600743628ba7003232ac56c80910e2a010402a80bf1a56321c1cc87ef124e24bc7d98933113617bc2f48e8d163604a2020c01912ea25ac03880a8804b294c18d8a56803b00ac00680050596035c1288003003a00a400c8cab047a217c2f588e111c63ecc01280c50d9e0e147e8860d0dd61e4a012cfb71956006405a80a3056e17bc65d80bb0929007600e879d0056003400282cb01ae094400180250032029456c80c50d9e3f4430686a91a260ee402080d9017e34ac1cc8c87092e1e3a012c5df003a001416580d7075a0944064809f1fa2340c35c8091196e170c5a8812701a21eac6ac831901d615cc8068bed004a327a048c5df001a0332020c97912d60aac4b0401d8056001416580d704a200741ee8029003208f442f8091018a1b3c7e8860d0dd6344a00ec00d0bbe0014001804100322b640558b6b0039010600685df000a0b2c06b8251000603247e88369225632dc09386a31b8615ec7d28f57044a01041b240a58032017c05780d301b202fc05280db829a3c8c23b84b714c5034e057805f12de25e44bf896b12d212dc1e0874e815f006456c89751456282c4fb8a5114ae25546ff8b688057003401540918156003400282cb01ae0944001805f0bd6238447188ed1f6620344138b5f0932024465d894913f60aac1f581f5130d02ae00c800d000a0b2c06b8251000625d45158a53141627dc528833d16d223b4413891d0556255439489928057001416580d704a2000c2ef8594801b001416580d7075a0944001845507a242f40d380ab001a1b1435f8ba7003202bc3ca8057003a37f49ff87550c7208d2006c0050596035c0d380ab157a000c0068029003208f442f85eb11c2238c7d98fb7016a00ac65d894901774bcc4ff40b594aa49044aa400d800a0b2c06b81a701562af422a8003001a00640b28795015e00ac04280571a56238c7709241092902be00c897514aa25549308a56815742f41e883ad04a21f8467340a992fe23f44b440a5929202a44fd40a396be252c29d8a12812325ec6de8968809325ec3b3896880531f8c1ee8d79075a00a403a863a80530eb412880c9013e0fc4681819d003500963e881f318fd00361d6825107a242f4064807519590016012800500060b2c06b85df005200340488545009211545dd858f15b606ba048c005005223a4655803a80931e8c01ac54d147d00360148005001a23a401a84e3009228d413e8a6880930014014800d11d200d4271800300920d4c15f82cb01ae0f546558db5109a249c04484690fdd022651989b716ce2572024c96f12fa258c22c893e806b00a400688e90596035c22a80050032000c01a80491a56036403489b91402150499c40699e4627ca024c0af12fe3e644b44035803225d45158a5714aa01a4505400d800a006400180290596035c00693c7006a0124044854d12f628c45338a6508b24ce4048895a8113012401a8029000a006400182cb01ae25d40f38a570112024605189268093003400180490a9a07544bd4049800a00d46558019000625d40f38a5314ae29540d383e3017d00d64748028801b001400c800315b200a427382cb01ae00d40068cab0bd223844718933101a3edc05780bb0092022404880a3146a4ce44dc40a392663ecc1ea92d908320a1405a409194ca516453440899456295499c89ae8093141c0f3945901a5003601a802911e6003201ac0050032000c56c802911d232ac2f488e111c63ecc7db80af0172040c65d804914ad00a601280050596035c64e8029006a0aec01d84790f4500ee00c885f046d00d60028019004a0b2c06b802910be1ba464e800327ca17a44718fb712e200ec01a855f12264dac06a935f17f201b64db8043854a266a01ac03b006a000c012800500520b2c06b89710032217c64e93e50bd223b441388e31f6e23847d98043122602e40788cbb14a5))) (q (q (ReplayFast.packedGroup 6 0x1c60288053266a28fa018c05300960efc00185cd003200c44ed89e10b4a01c44f284b716d20aa465c88e1134203547d981db19762752038c03100a6000c028804b0d8601c41ca89a08063014c025800300a2173400c839300e200c45158a2f001a27c40f881c08063012c028800300a60e4c03885cd003201fc52884b716d200c403d407f809601440018053072601c42e6800d02f601ee2d2804b00a2000c029839300e20efc2e68cb90bd6035447088ed1f66209c2f793a302860ccc1a0807b13f62bcc1548151134501ee0f892350fcd01c61df85cd19120aec579807101aa2b1a029c07b00a6000c3fe89c480a701ec029804b0b9a365c113407b803228e4513800313ba012c2e68393001a014c02889f302b60e4c1df80df147e43e43bd816b0dc22714520812d031e28dc0408d7e80a7006451c800300a2012c03f807b00a602be4f282a91341014e6b885cd072600341df85a501be014c057820d265a43e445e40af8b9a35cc0f2407b80fe000c3ad804b0316014405785cd072601ec00689f0815f177c40c81ae80f7012c2e68393001a01fc1df80510b4a037c22e807b117501fe00189dd0d8635c41c986c300960efc2d280df227e1714456811d00a64d840bd8a3703be3012029c23314bd01465218a0702aa000c02585cd0032014c0ad805113b628ac06c83930cd228c40da889d11c24e8c2f483410a961462028c0530006012c057805113ca04d44f44051815e014c0ad8155009617341c98187027204c4028813500fe07ec49341399e46335c09a89fa82630e4c02585cd25fe368444e88e127462da405cc341132d02be029815b02aa000c0258019015e27844f48f230732275409881b516522682057c7a30726014c0ad8155009617347918131032e02bc05c81390bd106d6070926b066604a20cbc6690726012c0da8d7f147e37c439889aa8263014c0ad81550096065c0988cd701f303e49ae4053944e0554001805313ba012c2e68019072607a45288b690552238465989af1b4227da0fdcf2301c204a405185fa83d3012c1c9817b0369014e0cb801914721bec2d2804b0b9a014c1e685a50ee628fc9b08a36836b3c8c2d285cd0bd623840708129066649ac4f941559486281c00c8a39000627740da815b009627141c9815501c2249c0da815b0fde29020daca43036a08946b889c519c228f20daca07003228e451386fb032e012c2e680190b4a271414d86c3036a086c9b080531359039e0738136836b000c3ad4197a27e012e4b881a30095061e00c8a51045a0612025c971033e012a0c1c21d14ad059e504812d1425012e2ef81af00be000c00c8175032e06d41ed80ed0096275c4a389e513b627841cb84b7055217244d08497174627a436d81d5286e21ec4f5404b81da0f6c00c804b140a061c507894b0b9231345b48839142623844d281db02ce24cc25e887b0389012e00c81e9009607a41118183038228ba0c1c8170b920e4c02f822916d2238c40681fb030508a602f84df101a227c471802f010a3a2c4fd422383d2205c0768223071a28ba111c5c900be0064111808516d2298c4d984df016a213415289fb12662c844cb422391c2238c499880d09be2d9c4dc821b04462c841b541e981da0f6c0ba805f0032094414681d303d2002443d885f02f6050c0ea85eb0f22238c7db8229045508b66268a54845728bc4f88dc10df108a61148c4d13fe370464c4229a5e62982004cba307b603b400441e997461b6c07683db02ea017c00c894f12aa25642e48c4d096e2574a1b81d510f6257a0dac19715ee06d40f489a5137e0a7450741e9836a00640f4820d036a172418681e59386273441c899e836b0794503805f0032217c0bd85eb11c620341069253045206d404ec09d139108a61148227844e270a114c5eb077a0a8c0e68a60844f273462689d0836b06d41138393039235aa113c9c70b7a1c42106cd67128907960f2820d044b28144df8ce1141d087600c89c914a233840c241e583ca274a106c05f02f628f415189d3097e50da0cbc197041a083e00189dc841b2ae4106820f140d086e4d789b90cd226d2107c7a3148626ac33480b5147e27cc15280ef131d08365d18c190db61b0c50389510417290c4188a40832f2bdc0cb81f9912a27120cbc6c303f2065a103ca1308de2842100c9c913a211bc4e741f999f2017c0fc89c483a323b441381d1039200bc4ad8e8b1291065e361819683f31e8c6308a3f08de072450941d191c6203492988ed104e0ef4017829f07ca073493e83331496266c4ff8a650d2a18420cbc01910be25444e28a27140e290c52083e9032e0b5a068c8e311da209c0fa80d1142a257c0e88a6881a333e44a88a0701a229020fac8ed104e238c67c89bf128a274c06889d083d727244df89d30cd2273a0f4c9b11391079e2a6895a83cb35ec50a41d584a2076c2674197872e05bc0ea8197109a249c42d8fac83ab0b341678d6883a30ef40e641cf8f5232ea0e6c39d11c64ae447641c9877a037a0e3c39d0b52037a0e1c5cd077e15220dec3bd033b49f47df934c8337035419a8ac6832f0f2c3ee8274831f169c3ed83bf0b9a05c41c993d10bd609cc47188ed11023edc4138e09059e4e8a09ac3990b9a04d457a41878032282a0c2c019145506062a2873282ff1b1499f417b847a008a060c0c107e1) (ReplayFast.packedGroup 6 0xa4c14780d503c61d7c56340998dd2006403880c707261724532897d0a9a00741a181c3077e021432180d5069606243ae4091803201fc520846f05361b144da4071803201a4038812d08de29244bd8cc105b501c6532897d077e071a034c93f12ba129c4ad4031940e01a403d85c90a3600641c9807f00e202d4334808514ca25ec36285a7006206d402588e1054a03ac1c389991442151434b8c5080d3281c28d81eb00d201c403ec669147d01a628d80190d9a01a203dc07d157201ea042c9fd08de27fa03dc01900fa067c04886c119f201ec4a58a15142604b4504804d0a8a152c042407b80321b0455e84cb0b9201ec04c8a69025a293443988408133006436080ed0b9202d405484790b9203b400c86c1016a02a42a5854507821b14001851b0132033c068c7851431033e36080ed099627fc51180ef15fe05fc430899a81530f045d285e925fa0d040e686db13364d7c4ff40998b9200644db81cd0bd216742a28785134d01ee00c86c10006257c1e080b5129203bc15a83e500f6227a048c19f00321b04103808980e2146c00c8089078219a453281cd05b600c2044c95f0cd2256a03ec01900fa21240cf801900fa1b0467c851b0402081c00c86c1157a07440e4821305b6292203ec19f0b92006403f8abd00fa252c509812d141203442f4859d0a8a02163c28a0280fb067c02f8d7300f901ee7db807a80ff1b0400c407d8b9200644a285a90d8207d44e882130bd216744e385450f0a270203dc0e512b901a614d804a80bf1b1400c404b84362692018c2cb0bbe1b649f28575191a3ea200cc7a30062017c04c805f00a228cc00c815b009617340bd842680bf006400180510062012c2e6805f13d2279424b81a70835017e00c8051009617345208c4d147900ee2378a5e8033000c4ee8a27007600c40d3800300a2012c0c580190bbe014c1948a4112a2073c4f94053947e11bc520403b80a200c402580190076295c02989c9034e295412d926112a9014e018804b0076014400c8a57034e173400c800313c229541cf83cd030a096c4aa810b180e294c7d98933273e064c9a2827f13ed00ee001805102b600c40258069007627ac1e68f230ee627544f3939f06ae49ac03d403b8062069c018806900a2012c52183d100a6017c03d815b01c200ea03dc92703c1017e791939f05a2335a029c00302b6014c02f807104a20f343b992d914ca301c4ad4069800601440ad8031009601ec4f583cd0ee6279c0d3806880f700c40d380510062012c03d8069146a257c5348c0708b23ecc4dc8cbb273e2802034c031000601440ad804b00d2036451983cf256a0d5c20d83731b6a44b2034c03100a2012c03483cf273e4ad41ab83731b6a213449380892672301c4a1406980d2012a03dc00302b60064100805f079201c43b98a6512b6106c0788c0680e329a42378a6680bf056c4ed8a35146613dc51840518062012c2e68019075601ec0d3800300a24ab402f818514a227844aa8a4518562da202fc0310756014495681a700960244028938f0061014600c8a3900a202040254051803228e4038807b006201440d3805f010a239441088e3101a0eac94881f11646141c26f81d70666153433687b90f6e1c9c3b081690a6501c603d8031034e0eac9488a3f00be021451e88e51042000c2a68071138a0a844c2407180e20a844c74071928a260c05d834517ca271a028c07b0062012c2e6801900e209bc0289383271e069c0b680d900fa295c528895516d212dc03c8c4880fb000c0c58105154e036c24a8547027e2752028c03100e201ec02585cd003201440c28a5714a2294c2d283cd16d212dc4708a7312323ecc49989af0eca106415389f703c6264a028c07b009601f408180d90b4a036c028407d948600c40678071009600c403d808511c23684054407180f600c4025807d00e24e0c0b680df01b22a9c03f80db0a8e28046ad89fa81bf00c403d807d271e01c203ec019030501c603e8031009601c4067c1a700bd01f603d804b0b4a01f448180848153069c029407f93a626f405489c680fb16944e989cf028a273203dc031075601ec340803100f6069c025801900fe28e4040807d0123000c51b89dd13e645c44a84081947e00744f9407f806201ec0d3805f0756012c2e68019271e140494893e50bd2238c40686c3138a075c14c89aa80f700c40258019034e1b0c51c805f0756062c02992b5270603640828aa7029a12542a381371345014e02f807100a6299c4ad89b501ce033a038ca35012228c2029c54d28ae2384499945912be04dc4dc405194021dcc4fe4031940e000c028804b0b9a0064029803102b601ec4ed89e113d20e6424b89e50dd201c44ea801d029a279c23b8af11afd01c6028805300f6000c01889e913b6012c2e68399092e2794374801913c2056c1df933500e215349e1880701aa4d7c3af407b8062056c029804b077e01442e6839300f6061c06f800d09ca01fc51789f1022e1be203fc04b0b9a0e4c018807b030e003403f89fb189a27fa03fc0310096173403d839302b60efc0c380df09ca014c028811702f617ac476882727460d044cd8c4d132d01ee1c9803102b6014c02583bf00a217343d180df001a01ec518933513e101ee02880530dd20e4c018815b00960efc2e680df001a01c44ff89fd163a2bc44d18d7f18d1)) (q (ReplayFast.packedGroup 6 0x19cc2d785d90092000c4d0896713ca279c4f0801d13aa4a441538984809302ac00c83ab0ce6176402885af034e068c062804912b624fc4a18955003a252494880cf854e2502024c0ab003219cc2ec8a390b5202ac06280190b8214cc393805116460ccc2d781a301b2036c47088e311ca3ecc406882118da028402480df019e0a9c4d64049860a32ec024897b0a9a1ed2067c0c500a200642d78b23034e037c52480cf06aa27d206fc0190b8214cc39386730bb216440288b23066616bc14081bb13fa4f046ec89ee81b7515c51f40c5803219cc2ec80510b5e069c0d180ef12b225e452f8a5101be007414089fa8157083c06282950032069c51c8137015612c425c8a41143225440968c4b146d02ae0628295034e2af40d181990bd6238c7db80ab073e1fba055c0ef00a2031414a8a39034625c40d38abd033217ac4708fb3197626dc53089ff022e02aa062c20f0032069c07780c500a628e45208a3d0972286451f8951199202ec51b40c5834625c42e68a410b4e0d242f581bf136900ee01d8a60810309441d480751a01014607780c500a2271400c80d70d9a0412028c051018a03bc00c81a70d9a036a028c0c500a24e0c14a83d30032242436685c10a661c9c07380d9146d0146062808117260142040c0c5003219cc2ec86cd01de28f404089af053a2722040c0ef018a006451e86cd01020f5c4b24081818a00641d586cd1356020494888f4818b068c0d389c5026e290406b8131027e0a5422b939f159a28e422b80d7018a277209fcabd027e006406489dd147e4d343978927125e3ecc44d8971003217341e481910bd617a40c98143096212e42a280d5021232540a285d925de254450c845b160905164478954827f014c4a3896704f6279a09bc0ef147904c607789c513560a7451e410593420a744f240f992ba11bc4ad40f1806228e2077c01900622b4c51c40eb901a31b2074c24d259d01860308162818b27cc062898e812f03ec04b40e79392264c14c89ae81cb1b1c36f40e185720cdc7fa40df94be13e452340db9376251206cc5470a39031619b80c4819f250427c8990818b0f241104033a2be0edc39593611906439c35a8c050c56229439b86cd007a17143f083d921f21ab440a80ad1d26304c7a7832d006603a41ac87cb08d5030e3bb90aa8097083c0cf88a1009604b451b804b0152030c096846f003200c4062895101da21ec165851b147e034c06786b313e632d41dd8a19039a1672067c1170556263a062c959148e297c06789fb1b7e0312067c0cf1366045c25a40cf81a603b443d814307be404c12886ed051a074c3c889fb0ef646f464f40c38132030a066c2a3138d030e0188a3c8153067c450804b0fd217244a880a904161c0458340a9825a00c42e4801914c6291c1e081cd070e16742a28785143d026e4a88a43078224f43c389c48097067c02580351481022615189ff13a2045c64c40358062006401a85af0d6a204a01ac03500322e4c16580310112252c5078a110b522b0c05d88e311ca2824406882118da5154050811d0b0e2bcc4f680cd0ece280c3da84c507ee2972044c031003201ec56188ed104e00bc044809b01da21ec1ef81750a360aa40ea85871345026e00c82a305521b344cf4089805e00c400c858713f501ee4ac805f85521b344a1404b833e068c0258a41059600642e0807b142a257c04485450a9621dc02f8a24811300640188ac311da209c0178a010d9a26e414d82a513a6173c4ce407b80321704165851b00f615142a58089283a280c02fc74300bd022605a8031011203b404d89f303b6208a04dc0ed13f6076c2e784b51365022601880190112026615189c4811327343668d7680f700c403d894b141e16a45618d5b11c226fc49980ed038a076c2e78085934a01f6153898880f702d41e083930fba00c403d80ed00fa05bc2d48ac3174a4bf4471889b0db620345c2945504960b341b7407d92b2252415481db128501ee1068ac311c227144998786809700c428d801900fa1b34025807b142a0aa4531407d8112284a03dc07d140d017e59783f7196a030c950850e8063000c4ee803100321b040d3805f00f6068c08a88ab0d621af46678085013604b42378098813725f400e8a6480f700c402f8019034e1b0455e80030a36177c021812d08de026436281a3065201ec4a889ab13e60e7c15c826080f70e7c3ed893f12ca258c4b4816f049a0f0c15c832280bf010c03d8a43003200c40d386c1073e2af402f407b80f625c204cc01912b629241f682da80f7068c018404380321b045204031841e281c00c803100861b1408a807b0b920e4c04c812d0cde003404d88bd01520a6c4e340a9a1f21dec0b586e10e7246f49c9409b80321b144d540998d8227443628d8c808701ec03f8043142a25ac50985a7073e017e02680e12259010e03f803100f6000c2e480190726017c3628043013225fc4dc800d1402024445440998b4e0e4c05a80f900321b14001896912c6024404d40438032017c362800312fa26dc66b804301231b1433f405f8032290402f89d30d8a360202fc12d012228dc2d383930032132c02f82f9072600644cf80eb278a05844e0409192ca017c6c9403180fe081c28d807b006201fc00185c900320e4c03880c7012208041ee86e9013204b42378a4912f60efc00680850312) (ReplayFast.packedGroup 6 0x2e0348a07003201fc6b9803300160034362809a80ff281c00c87511b1a0a8c3608d7680d3067c019c03312e1010e9e2899e80672714021807700d2035c00c89dd257628dc2dd8033006228e40858cc9147e06e42b1893710b22c6c9a291f9179a1d8436d814301aa01fc29f403393ba00cc51e407fa27a0c9a034c0770086169c06b895113ba069c1cf82f9140d010e0348077008601fc04085a901ae006451c8a3d0f0e27741a684b9126e2864406814a810329041e485a90ee6365c51f9383140d01fe06b878713ba28dc858925280ef0034521406980d22542038c00d12bd01a60218d9700b3069c503403592e604b44b340338b4e0e7c18a400d8006003200ec25107ba03b4146887b064a4a62006c9dd0066003401a801d00b220b4745803100fe282c52a8955021a27da02cc033006a016403480190096027c03892bb0bba05d43f18a39146e034c821856309661622038c00d12a101a602c8035003216bc52040598066012c02c8035105a027202cc01d006600d4025882d1415014600c80d1146d00ce034800d806a014400c800d033e0454362866f006a014400c800d0062045436086c50cd600741df868d198e1c1445e400d833e006401a800d006601c451c4033801a00cc2d380190b86031c028803505961f8c03b83dd013e011c4b88a390b9a0efc2ec87791a4a2d6c3768c21124e24bc7d9889b032232fc1c385eb028603542a284b126da14fc0848b39076a4812006c0330fd200640638051072600d416585c900b20204044804912e20efc00680ab0552287c4fd854b022e02e440340ab8b92014401a89a3134e045c2a589810682201a044c3dd0b860ecc45680cb0c62094409592f5051a02f498d408180a201de04c8a3c80b300cc09685c90032170c02882cb0fc6020452383d916b60334023c3b3008e22b2019c01900a20e4c01a803326c2067c038897d14c229540cc800d011100ce0cf803300a201dc03d80190b86031c028803505960edc2d78141007a0dfc3bb8c83013a176466380590342406440a865902f2150c2b487cb0b2e2ecc1018915048a043a019c05100ee00cc03dc18d14c100ce02585c90032170c0638051076e1fc41bf8727023a00cc04085a300f502061c98973001a27d203dc21309ae151c0ee403385960064063837f190600d41db81410c1a16bc28d87e307b200cc87c814f0a8a05647588815027901de3a8801880e31de42ec81730fc6136482185630a7212342478cd510ea405432b88090e5501262628214808f09444348152806b00d402480190d82297c00e8a1105521b344da40358092011c03880510032067c360803500ee227c451880d113602042a280bb14a201ec05540bb8bba05d43f184d920860484246848f03fe12cc66e91a70b12195c83a40ab92aa217c59e408180321b042f68a3d00f7067c01a801909721fdc51c8a190b52052a03bc19f006a0d0c1c980190d8200bc93e83bd00ee0aa41ff815d14a101de03b815d0d9a268a03bc9f7135e07c44e44071808e012400e80190d82067c03b80710d9a0aa44a180bb135901de4ac80bb148d01c650480bb1295011e00e85df035e011c028801900921b0403d806f0092006436081730fc60204363807114a226cc2ec829b2086273424683dd0ccd01c602480190d8202040638077096212e451c8a190376123c03840778092006436080810d8e32bc451889b068617341c9821f028617b42a282a3015601dc2ec913b0f061bc2055c54500321ecc2ec80e5227502062e68caf1146226c20a8b5a80f70204024404780a20124018808100de014402380490a9a00c42e4834300320efc5d4807a808f00c4028804900320edc3958081015601bc0248393195e070c45180d511364b9c1db80190e56031c0188a3d097228640dd848f008e4052055c5c9023a02ac0188b5a8157168c05f841481031b3400c4071a38a15841fb8b45076a107c80a4053915a04ac0ec40499482169c024807107660064395811d00a21e9c0298a5300321ae404089cf07ba37cc333408180320a8c3628a5e80e328fc520805100e2012400c85a70e5e12940ce84cd07721b2c35c866712ea31944fb4071809601c2028c01d140d012651f8a410b4e0124237872f00a21294266819f12ea41e44b4405194824d34496888712621cbc2378049073e1f6c165801d134a282c0cf907912d62bcc4f6805502e20ae4978825f1131012600e8abd00a2252c07c895b12ba01244aa872f06864a643c684c71291014655e801d19f201a402892bb0096281c04080c5021a27f2040c72f269a0d0c230892d125e0db4443882505ba305c13189aa80a3014400e806925321d8467c8a1314ca012c0768a5510f642ec0a189ff11b64e1c07e4051803a01444a5894512b606f44ae405180d2007467c804b010202ac37a87db02de4d344938931104e036402889a481b32ed445e40aba576007405580c508c20ef4100815d138d0316524815d14a502ae504815d1415020600e871c80d300748954051937e03a44f6404980d2252a00ec05100320074014804901022772024c0c9009209441d486b904da340c01483d308ae22944028d1b1cb216142c8800f095e03fc8b140818032014400e86cd019209441d4805307a6340c35c8667147101261e980810dda2c2200ec01900a2068c07780ab0756)))) (q (q (ReplayFast.packedGroup 6 0x26449c48986806725644a082a712850016015803100321b040198c950d9a003401a81a3000a01dc4d5803d009a33c402485a9001609bc03c85eb09722862026c3f722fa022c35a8d32807b002c00c86cd00621b0401a802b192a26ac1d583d10a8a00f49f382a70093287c2ab8a5e807b1b1c04f87e1238a45f40a4873d076a05dc08881131a22352420e80b0806b00ac0198a390b52002c00c86cd04de146c2a6804b006a4f1c4bd807901b500ce000802b0032002c3668943073600c403886c112b200cc03480488077268c4c080e1135900ce0f387af00e233344a4895b05724b4419c8557126e00cc4a64035801a15345334031940e006436686c10e2d00ae0058031005601dc3ee85cb006a05bc2d4839d0bd2238401d8053007a0f1c15c92fd11261b6c1258b850099014e2e585a90bd2238c40692531f6e0064006805300b2230c42880a9174a282450587ad142100ee01a85a900ee172c2f488e1073a05bc3ee802b0062002c01d803d078e0ae497e88930db6092c5c28970807b068c4b4403b806a16a403b85cb0bd2238c4069455023a494c476882711c224cc018803b26ee2bec0178a1114120b4c505403b80321b344f689a305521b044fd403580560124018802b00ee00d42e5803d078e00044ae803b129500f62e58001151a2a241e0803b881e201a01ac0010092017c4a5402b806200d4015803b00560f342e680010016252455e895d0bd24bf49e1839f11c232cc36d80d5061e252c12592d680571734005826f0b520e7402e85e90246047c47088e3005603aa01dc035006200642e0800b0d9a00044a489430736017c4a5803d07a2168c44589532706256a01ac0310b9a002c137800d006a16a41ce805d0bd2048c08f88e3020620349e1936910d631b2018c00b04de01dc2e580310b520e742f488e111c6203463694550246047c015803b00de068c026c04d12f901be005826f0b522384471880d18da5154091811f0056003402c80a911a2282c2778a5480b325ac277897c8077002c13780770b9600c42d485e911c2238c4068c6d28aa048c08f802b00321b3401d86c1271e002c00680730152234408c403b801609bc03b85cb006216a42f488e111c6203463694550246047c0158bb9001609bc03b85cb006216a42f488e111c6203463694550246047c01588ed104e003401d80a911a2282c63d8ba4807720ac4b54031807600c4024c00100b100c6005803b006201dc2e5800100de01dc018804880df0d5c93588e1157a17a201dc03100ee000455e803a8063002c00c86cd00ee00044a1803112aa234449f805f12961b0494180cf12b1017e00080190d9a250c15486c112b100c6000800b00321b344a180310096256449f805f129601a694180ce80bf0004018895900be006202cc1a3127d014e50989ff066a2e92024c5cb0092169c2f488e31f6e230c000895a809300044ae403b8076252a01ec5cb0bd2238c4428001001625244a5894326ee0eac4ad929f0fe22504393812680770f041c980010016198409492fd0ec20ccc15a86db162500d60008070806722148e282df22f90006000819f12e10006000803b0016006400180770002016401a86c516ae00cc52089ab054a263c0488c7113e500ee2d38a40806b01640008077147a04d4520400180321b04366819f00b201bc00c80c706fe002c01d812b013e4054019874300b21b343608001006a26cc52884d90ac651b425182a50212020c4cb403b80b2006436686c10076168c5ad403b80ee01641e0800b00321b3401986c10b96000c063803513ca26cc1c980a3161a0a944cb8df10c36066c4fd403580b200643668822800301dc00c85c30006069c005804b006200f4000896712d625e44be80b5006a25a4154805312c5000601e803100ee00642e18003018e00cc005800d0002016409c805316ae0124023854b0076169c03d4047944604d450f4001807a00c403b80190b86000c0d3800b001a0d2c03e813907aa00045ab806916b500063188001008d01f6001816713ad00f6018804b0032069c36680730006002c00c86cd007a031c1bf803100ee069c04f80331e46020480a807d015e0064063807700161b3404080330e86069c0188003007a3c8c04f837f202a01f403f8393011227ec32881ef132e0d04274408980321b34154800b13461944155870880fb283c4d289ed0ca201f203fc0310006002c5038089014601fc01d4089806200642a2854b01122cbc50f403b801600ec56e4089803215142a58b2f0552269a040c07700321b3401881a70102168c5ad8a08810300c4001800b140e2d6c2a38069014601fe1c989a080d3002c109803b83f62382019c00d0066069c001803b13d227ac4f3877f13ad00ee0cf8a3f034e01a401d800b00fe01641c983c124fe08440ce889d12fa295427a89fe80ff172c1a5807f07260f041a183e30c86154c525407f94264f2c0f68a088077012c018803b00fe25ec508813514c901fe2378669142501a60d3800d14d2299c50a84a7033e25fa019c0330032069c00186cd13ae268415486c113c900ce1db800b001a006404f81a70e561b340cf800500ee00cc360812b202a04bc50388710726002c0f98343239a3742019c0190d8201dc0068019033e001436681a7140e21c41e0927d1146226c20a8a368017271400581a30065) (q (ReplayFast.packedGroup 6 0x35c019408f811e00ca077c8b5006503b6802803280cf019c019402f805e00ca075cc59006503a6300803281cf225c01940e5857a00ca04ac09500650386576803281bf402401940db8ada00ca06cc567006503562da803281a315c401940c98bae00ca04cc5f9006501ee2fa803280af16dc0194029947a00cc0d68a07055200cc06480570fe600040d68a07147e26ac03d8a410b6601644b884a513ba00a404c40c982ae00ca02bc0331486069402b40c38be200ca02bc033035a015a060c3f30065015e0198971140e0aa44d5807b00ae2902055c1a90065028e2fb803281370e641e083e51ba2227c2be8d7c8123003c786408599d607dc765405f9f2e3dac0668f90807b02fc057800d1c59006600c803d1b62028c612403d817e025c6164019807a30a2004c0190011015627580d4809f254c01d895d12960cec4ad4017802e3d9c71780b91ebd005e00b80d101563df200bce37014e38fa00ac607002e0054212403d9b5a027c6e2402b8f9a013a00cc019014a02d471a40199c7a031c7b240178c121004248400b872e0e544a140099eda390c0558f808003290c00480330046002c00086cb0031000601184c9001600ac3b08023057a175c07a85b70002180416a8545007a06b400b8a0b13da25ac4448a08807b27ec4bc8a511112291a00bc15f00aa0aa44d783171345002e00581ad03f1002e2eb80230352132416a81ad000203d40b284c10d8a032435c86cb114a2dfc94b837b06e20df4136926d0016165c247805f102a01a400b81b11479005e7e88091002d002652181a500460f7c004803d10fe030c305939280e315c457640218066008c03e86cd004206b404280230d9a01f415594788043026c1998071130a03049c18021271e06ac4c88727130e4e244a040c180461b344c0807d0182265a04dc0230d9a01f404d8997130206b4060c2a91311026e01d80230d8e01c436681cb00fa021415589e5246226ca042c085141d021e12382491736021a040c4c300450176007840c80af008c1e680570136055c0d68a07127a4d1436280811b42213444e892700ba4072040c4bf1479015e0d4895101b2015c4ee83cd0ba60204060947f0ff5030601180c9018212fc3f240c1857e0eb403a825101820f5417a826c81b306b4503409b93e60e7c0ab81ad0b7e281a02bc023019206a402b89f31e461a944aa895b128e22d42b38959054625141288fd1060e156444e8b5c80af174c1f0879d183a25244ea807f06660c7404d402580ae009206ac7d90fae035438740d785b215c462c86a91222035638c858c811f16d404740d39eea00347d140d188922862067c44b143103362238a188197155450c40c7888a2862062c443143102fe2278a18817b153c50c40bb887e286205cc43d143102de21d8a18816b10e450c40b1886e2862057c435143102ae2198a18815310c450c40a7885e2862052c42d1431028e2298a18813f114450c4097889a286202fc00100bd020e0838096808f189c02340318bb200c2038c2050065009e1d28026809b0cc40388988806b496ca2d80048003020c000400d88822862000d359006a0004006808900790036151809e80030a54000804d0019027e14a8000810f49b40344083804617642b38050802f021c041801a8027004c00b808c800b00142438a18813b350c9c9409ba7d2026c0be8a1081370d1c19f89ec8083121402040918276046a020c041143101a6240806914310226362802281030d44284406789a6019a03fc39907820f9444e85d3043e227c40693d50b661184052407d8d82008a03dc6cd004501e6417802280ef17540194059834a00ca029c4cb004500a60148022809709a4902404180ee01ec03c807d1c7100ee0d68032803b19f4344824e801300240d180588013012c006801d0df6002200ec0ed003a012c01d8053001900ee00e803b009601fc02080ed10f6050c1ed879103a60034128830a80970aa403f401d80fe0074025407f8346000203ec07b086e391203dc07700f2113421a8e3a80f31144227828280ef1c6c67b8453087a3dfa005c4c9001501ce232925a80e30cc487b89d680df2efc892406980d221bc23388f680d321bc0348445085a38ea034ce3308723d8a02fc42125c6195c5bf40518b6e014202ec85b1239016600082a30069014e43d83df0fc605d41288fc322ca3f4405b84bc80a313242fc404d853600d2025c2a9001901262d984f6808f11cc84c400180022832020c00113c500f60008a58807700045de403580022e7a019c001147500c63c48de0804700040114019803200aa017c0010982008a015c3dd252d006663a9350801b00045b6400b8b6e1572002c2090302001412e84451edd0016228942e80071dd433a4001800627740158001006200140198077003215143c285bb001616a407884d9032a24dc42c889f0082002c4b888d1034627cc0178a06800b000401892bb0b520064002802b0a8a00cc2dd8785001a13640ca88e300a201dc2e583fb0bd500360068217006a152c52884b9160d00d601a800b143e28740258133008e029c5019261134d00d600694508067000401892bb146d00c60028a40800300044a840058002002c01883d10756006436685c10d8200149c18909271e0f9c3f8933f02760ccc3938001006600ec01a81b3054e3adc0928a46806b) (ReplayFast.packedGroup 5 0x2a00dc01f003500964868025003f007c05280c51f0d0096486801b9eda006c7cd400b8066002c01280b51c9500ce7cd8f810176390a012c0b10015007e7b68f6501623dda00dc0a91f01005e0228086802b108c210860700b9003623880392619002e7c3809f1c79001e011800d008a001c019862d0192171c01c80fb015600ec02c801f24b60054014870f0d821b14275800b00aa009400b808d281e018c01a40178db6290c50383c10ff624dc7db8017028601846dc801b25e625f2012c0250f2a025a00bd2351086005a005c015008a00cc014870f0db61b140648a430b8e02ac01d8333140e002c6e8403792d6282c16289ec806b0054018c037131d006e521893f12aa256c6dc804f0cd2050c73f8946802f48d406e832c802b001c00a864d001a2eb4383804500ae03a48104015803e28e400a8017017a28fa00bc007001a00e400b80fb05223a5c4e24015805200340038039002e03ec193800d000e2eb403386c50072005c07d82910076010c4df4007801a011400391930211001e006804501ee00d40358093002a038c03b80070036126c821401b808a00d4071800d002a4404303806b205644f400d80ab00b200ec936840d04860bdc01880290d8a03bc5218a37019626d4508895b12f626641d0875709d100d6022801b006a02fc05c8f80806b38f40578e42803f003402280f10051006e72380f7008a006c94a80351ce63e3c00f8c8f197900d600d80e301ee006c014809f007a01ac049800d00ee00d49368ac90d8a001c8158e771e2e027498682630432197c5678980807b01ac04980e300ee14bc815800d1b8e01e201acb8701cd006e7c280b5008a3e52006c00d0051005e03191ce801b006c011800d00ee0382006c0450202005ca2d800c8037011401e8022801b0114006800500ca03ec08080ab00461b04076913d240a00d496191ff0096165c2c8848f01de14f400d93d900a2017c74b89c7139e1cb44e8401b80ae4044288811100350146002800d240a4f6402f8a37019613c44ad836314c90116029802880331f1c3449212802b0054048902a802b01145c7800709b201dc06a80190b42005420586b7001e016a022d05b080e01142048607036e0102006c00d00a100f602b84af0b22026200bc017007a005c0478e31014a38e204bcfab1f4202bc7c5408f802e02d40638f60801b003404b808e801b029c057800d1ec5029e7b480a71efd023e02880b7019a3d7a02dc0d5011e0064008805a80bf017c0698097018a3dc2078c07701820384564405180a23d9c7b080b11edd01460288f7d01523e32028c0a5018a3e0a019c051006501c6038803281af))) (q (q (ReplayFast.packedGroup 4 0x2bc4316941b0159002e0778022801316cc2e88763079a0124966945918c624dc49d880d10ba009c0c840038146000c3e680d101b2036c004801d00163e6c72180cf002a3db2005c00d002a002a006c0c7018a392a005ce35013e3dda004c00301a2028c3e6800b01b6003400d400381460364068801728b6008c00780db015600a403e86950d8a007c0048013179241040158003136e27a4918899a8007007c000801701a2008c06d80290d8a003c06c945b00122f24055869500264104015805900de0f04344867d0fe61f043e3803b020203ec0768597091a00440018019005a013448b83270166251200fc03b140d000e1968003167d005e06880d9001e007c0348b9b004600ec06d80171c3200040148021131226444cd80ab0d8a1c3c54285ab00b21b6c4598960803f036403980d1001e006a00ec0d900e5003e01180db001a003c051803301a2002a007c059001d00463269172801f034406d80250146034406d941f007e01ec0008047003e003c008916724da00ac3e080c300ea00ec06c8109005203cc00e86950cfa2c042d08723006a0cb42cf804d1326261c4b0861d130900d60fe8287065500ce06c80db01a2005200fc0d9177e034406d941f01b649b4051801f048a2efc0b283251f761f42012c49b1591007e012890d23f6) (ReplayFast.packedGroup 3 0x4362817f002a284c4eb800d2576020c57f8a08802b15dc036401386662bc436d80ab000a004403e800112ba026c4a5401186ae003e075862b01ad00364eb878b13490016005808100061a4c03e8005028e016457880550db60ccc006800f1485003657886db00b200ec01b8a42800b016404a8727000a290c00680030d261f5c199807d15e21b6c007c09b13fe2954162897c801b01f401d80ab14262bc436d8fcb001a2a22002c0890009003654982c514d900160118005014201c42c880df01021a4c0458c0b010a00c2002c0a10d26000c040804102122bc4002806b01de3ac2002c0030d260204020800500fa)) (q (ReplayFast.packedGroup 2 0x452180230d8a03940fc400181560004029895100b225c400180c1007628e450380090cd2290447489dc8007008c02c8971015625440008a370076281c13589f30d82290403f88d3000a3052000ca3f0002000c003400596620ccc93589c4800300bc002800f06b2002c009800506a60ccc008807d0046) (ReplayFast.packedGroup 0 0x290076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46455 : (runProg 6 (evenMask 217) (s46455,get4 s46455 0) p46455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h64 h72 h76 h80 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have good : Claims4 f s46455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3258 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R (R Z5001 u12 12) u76 76),Z989,Z989⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6718,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3553,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1167,(R (R Z5094 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1867,Z6106,Z1867,Z1867⟩,⟨Z2661,(R (R Z7067 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3821,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1358,Z5342,Z1358,Z1358⟩,⟨Z2175,Z6284,Z2175,Z2175⟩,⟨(R u24 Z2850 24),Z7525,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4937 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z5526,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z6554,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,(R (R Z7775 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5018 u12 12) u76 76),Z1005,Z1005⟩,⟨(R (R Z1812 u97 97) u103 103),Z5994,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2532 49),Z6815,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨(R u24 Z1208 24),(R (R Z5168 u39 39) u103 103),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1961,Z6148,Z1961,Z1961⟩,⟨Z2678,(R (R Z7144 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z466,Z3863,Z466,Z466⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨Z2199,(R (R Z6398 u64 64) u128 128),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4953 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1508 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6590,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3055,(R (R Z7817 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1829,(R (R Z6027 u64 64) u128 128),Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z6857,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3690,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1286 93),Z5207,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z6196,Z2067,Z2067⟩,⟨(R u118 Z2774 118),(R (R Z7277 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4905 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1424,Z5405,Z1424,Z1424⟩,⟨Z2240,Z6438,Z2240,Z2240⟩,⟨Z2982,(R (R Z7617 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z923,(R (R Z4969 u12 12) u76 76),Z923,Z923⟩,⟨(R u29 Z1557 29),Z5695,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1098 24),(R (R Z5052 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1851,Z6068,Z1851,Z1851⟩,⟨Z2626,Z6952,Z2626,Z2626⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3758,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1335,Z5318,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2815,(R (R Z7397 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4921 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1457,(R (R Z5465 u39 39) u103 103),Z1457,Z1457⟩,⟨Z2270,Z6518,Z2270,Z2270⟩,⟨Z2999,Z7734,Z2999,Z2999⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z4985 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1606,Z5776,Z1606,Z1606⟩,⟨Z2440,Z6666,Z2440,Z2440⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3263,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z993,(R (R Z5005 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1760 u97 97),Z5960,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3574,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1192,Z5127,Z1192,Z1192⟩,⟨(R u45 Z1879 45),Z6120,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2665,Z7086,Z2665,Z2665⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3842,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1368,Z5353,Z1368,Z1368⟩,⟨Z2179,(R (R Z6292 u64 64) u128 128),Z2179,Z2179⟩,⟨(R u118 Z2869 118),(R (R Z7530 u64 64) u128 128),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z722,(R (R Z4941 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1496 93),Z5531,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6562,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z7795 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R (R Z5022 u12 12) u76 76),Z1009,Z1009⟩,⟨(R (R Z1817 u97 97) u103 103),Z6002,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),Z6833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z265,Z3632,Z265,Z265⟩,⟨(R u24 Z1216 24),Z5176,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u118 Z1967 118),Z6162,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7169 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨Z1408,Z5381,Z1408,Z1408⟩,⟨Z2223,Z6410,Z2223,Z2223⟩,⟨Z2949,(R (R Z7566 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4957 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1528 93),Z5592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3062,(R (R Z7831 u64 64) u128 128),Z3062,Z3062⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨(R Z1041 u88 88),(R (R Z5039 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z6036,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z6871,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3715,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1299 93),Z5255,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u72 Z2071 72),Z6208,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u118 Z2778 118),Z7311,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z528,(R (R Z4909 u12 12) u76 76),Z528,Z528⟩,⟨Z1435,Z5414,Z1435,Z1435⟩,⟨Z2245,(R (R Z6446 u64 64) u128 128),Z2245,Z2245⟩,⟨Z2987,(R (R Z7696 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z929,(R (R Z4973 u12 12) u76 76),Z929,Z929⟩,⟨(R u29 Z1567 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6638,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1139 118),(R (R Z5056 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1855,Z6076,Z1855,Z1855⟩,⟨Z2644,(R (R Z6958 u64 64) u128 128),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z331 72),Z3762,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1344,Z5327,Z1344,Z1344⟩,⟨Z2145,Z6256,Z2145,Z2145⟩,⟨Z2822,Z7494,Z2822,Z2822⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4925 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1464 u76 76),(R (R Z5481 u39 39) u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2276,Z6526,Z2276,Z2276⟩,⟨Z3018,Z7742,Z3018,Z3018⟩⟩,⟨⟨Z970,(R (R Z4989 u12 12) u76 76),Z970,Z970⟩,⟨Z1712,(R (R Z5793 u39 39) u103 103),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),Z6690,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z5009 u12 12) u76 76),Z997,Z997⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6770,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3585,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5141,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6132,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2670,Z7092,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5359,Z1380,Z1380⟩,⟨Z2184,Z6364,Z2184,Z2184⟩,⟨Z2893,Z7537,Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4945 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z5548,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6570,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z7800,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5026 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6841,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3641,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5193,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2030,Z6170,Z2030,Z2030⟩,⟨(R u118 Z2763 118),Z7206,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,⟨Z1412,Z5389,Z1412,Z1412⟩,⟨Z2231,Z6418,Z2231,Z2231⟩,⟨Z2962,(R (R Z7596 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z883,(R (R Z4961 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1533 93),Z5613,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6606,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3072⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6047,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6903,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z3725,Z293,Z293⟩,⟨Z1317,Z5278,Z1317,Z1317⟩,⟨(R u72 Z2075 72),Z6220,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u118 Z2782 118),Z7323,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1441,Z5421,Z1441,Z1441⟩,⟨Z2253,Z6498,Z2253,Z2253⟩,⟨Z2991,Z7710,Z2991,Z2991⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4977 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1581 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6646,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1149 24),Z5071,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1859,Z6088,Z1859,Z1859⟩,⟨Z2649,(R (R Z7008 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z343,Z3793,Z343,Z343⟩,⟨Z1348,Z5331,Z1348,Z1348⟩,⟨Z2152,Z6264,Z2152,Z2152⟩,⟨Z2835,Z7512,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5485 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2285,Z6534,Z2285,Z2285⟩,⟨Z3026,Z7751,Z3026,Z3026⟩⟩,⟨⟨Z980,(R (R Z4993 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1735 u33 33),(R (R Z5821 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u80 Z2468 80),(R (R Z6698 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1001 24),(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1789 u33 33),Z5986,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),(R (R Z5149 u39 39) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u118 Z1953 118),Z6140,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2674,Z7101,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,Z5372,Z1386,Z1386⟩,⟨Z2188,Z6378,Z2188,Z2188⟩,⟨(R u113 Z2921 113),Z7548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4949 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1504 29),Z5557,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6578,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,Z7806,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),Z1030,Z1030⟩,⟨Z1825,Z6022,Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z6849,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3647,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1255 29),Z5199,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6184,Z2047,Z2047⟩,⟨(R u118 Z2770 118),(R (R Z7226 u64 64) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z507 u76 76),Z3883,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1417,(R (R Z5394 u39 39) u103 103),Z1417,Z1417⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,⟨Z2975,Z7606,Z2975,Z2975⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4965 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1553,Z5666,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6618,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6948,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,Z3733,Z317,Z317⟩,⟨Z1327,Z5302,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6228,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u118 Z2786 118),(R (R Z7369 u64 64) u128 128),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z555,(R (R Z4917 u12 12) u76 76),Z555,Z555⟩,⟨Z1448,Z5453,Z1448,Z1448⟩,⟨(R Z2265 u12 12),Z6506,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2995,(R (R Z7722 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z4981 u12 12) u76 76),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1592 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6658,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3545,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1154 24),(R (R Z5080 u39 39) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1863,Z6096,Z1863,Z1863⟩,⟨Z2653,(R (R Z7021 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u72 Z383 72),Z3799,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1354,Z5336,Z1354,Z1354⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨(R Z2839 u103 103),Z7518,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4933 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5508,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u76 76),Z6542,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3031,(R (R Z7765 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4997 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1750,(R (R Z5827 u39 39) u103 103),Z1750,Z1750⟩,⟨(R Z2482 u128 128),(R (R Z6706 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3259 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z990 24),(R (R Z5002 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1756,Z5919,Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6725,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3555,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1186,Z5099,Z1186,Z1186⟩,⟨Z1868,Z6108,Z1868,Z1868⟩,⟨Z2662,Z7082,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z392 72),Z3823,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1359,Z5345,Z1359,Z1359⟩,⟨Z2176,Z6286,Z2176,Z2176⟩,⟨(R u24 Z2859 24),Z7527,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4938 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6556,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,Z7776,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1006 24),(R (R Z5019 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5996,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6817 u64 64) u128 128),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z255,Z3618,Z255,Z255⟩,⟨(R u24 Z1210 24),(R (R Z5169 u39 39) u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u118 Z1962 118),Z6154,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2679,(R (R Z7151 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨Z1396,Z5378,Z1396,Z1396⟩,⟨Z2209,(R (R Z6400 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u113 Z2939 113),Z7555,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4954 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5563 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,Z7820,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,(R (R Z6028 u64 64) u128 128),Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3691,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1287 93),Z5225,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2068,Z6198,Z2068,Z2068⟩,⟨(R u118 Z2775 118),(R (R Z7282 u64 64) u128 128),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z512,(R (R Z4906 u12 12) u76 76),Z512,Z512⟩,⟨Z1426,Z5406,Z1426,Z1426⟩,⟨Z2241,Z6440,Z2241,Z2241⟩,⟨Z2984,Z7620,Z2984,Z2984⟩⟩,⟨⟨Z924,(R (R Z4970 u12 12) u76 76),Z924,Z924⟩,⟨(R u29 Z1564 29),Z5696,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R Z5053 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1852,Z6070,Z1852,Z1852⟩,⟨Z2628,Z6953,Z2628,Z2628⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3759,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1336,(R (R Z5319 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u109 Z2128 109),Z6250,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,Z7490,Z2817,Z2817⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4922 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1460 u76 76),Z5466,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2271,Z6520,Z2271,Z2271⟩,⟨Z3005,Z7735,Z3005,Z3005⟩⟩,⟨⟨Z967,(R (R Z4986 u12 12) u76 76),Z967,Z967⟩,⟨(R u24 Z1617 24),Z5777,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2446,Z6668,Z2446,Z2446⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z994 24),(R (R Z5006 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1761 u97 97),Z5962,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3575,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1193,(R (R Z5130 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u45 Z1880 45),Z6126,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2666,Z7088,Z2666,Z2666⟩⟩,⟨⟨Z406,Z3843,Z406,Z406⟩,⟨Z1369,Z5354,Z1369,Z1369⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨Z2872,Z7532,Z2872,Z2872⟩⟩,⟨⟨Z724,(R (R Z4942 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1497 93),Z5542,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z7796 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,(R (R Z5023 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1818,Z6004,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6838 u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z267,Z3633,Z267,Z267⟩,⟨(R u24 Z1219 24),Z5180,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1968,Z6164,Z1968,Z1968⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7202,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨Z1409,Z5383,Z1409,Z1409⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨Z2953,Z7578,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),Z5595,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3066,(R (R Z7832 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5040 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1834,Z6038,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z3716,Z290,Z290⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R u72 Z2072 72),Z6210,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u118 Z2779 118),Z7313,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z530,(R (R Z4910 u12 12) u76 76),Z530,Z530⟩,⟨(R Z1437 u12 12),Z5416,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2247,(R (R Z6448 u64 64) u128 128),Z2247,Z2247⟩,⟨Z2988,(R (R Z7704 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4974 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1568 29),Z5714,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6640,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1140 118),Z5058,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1856,Z6078,Z1856,Z1856⟩,⟨Z2645,Z6965,Z2645,Z2645⟩⟩,⟨⟨(R u72 Z332 72),Z3763,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1345,Z5328,Z1345,Z1345⟩,⟨Z2147,Z6258,Z2147,Z2147⟩,⟨Z2828,Z7495,Z2828,Z2828⟩⟩,⟨⟨Z564,(R (R Z4926 u12 12) u76 76),Z564,Z564⟩,⟨(R Z1465 u76 76),(R (R Z5482 u39 39) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2279,Z6528,Z2279,Z2279⟩,⟨Z3022,Z7745,Z3022,Z3022⟩⟩,⟨⟨Z971,(R (R Z4990 u12 12) u76 76),Z971,Z971⟩,⟨Z1723,Z5799,Z1723,Z1723⟩,⟨(R (R Z2459 u16 16) u64 64),Z6692,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R (R Z5010 u12 12) u76 76),Z998,Z998⟩,⟨(R (R Z1786 u33 33) u39 39),Z5974,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6778 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),Z5142,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨Z2671,Z7093,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z440 65),Z3850,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5360,Z1381,Z1381⟩,⟨Z2185,Z6366,Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4946 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5550,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z7801,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,(R (R Z5027 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3642,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5194,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2041,Z6172,Z2041,Z2041⟩,⟨(R u118 Z2764 118),Z7209,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨Z1413,(R (R Z5390 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2232,Z6420,Z2232,Z2232⟩,⟨Z2965,Z7599,Z2965,Z2965⟩⟩,⟨⟨Z894,(R (R Z4962 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1534 93),Z5614,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6608,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6918,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3726,Z298,Z298⟩,⟨Z1321,Z5284,Z1321,Z1321⟩,⟨(R u72 Z2076 72),Z6222,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u118 Z2783 118),(R (R Z7331 u64 64) u128 128),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z550,(R (R Z4914 u12 12) u76 76),Z550,Z550⟩,⟨Z1443,(R (R Z5423 u39 39) u103 103),Z1443,Z1443⟩,⟨Z2254,Z6500,Z2254,Z2254⟩,⟨Z2992,(R (R Z7711 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z936,(R (R Z4978 u12 12) u76 76),Z936,Z936⟩,⟨(R u93 Z1583 93),(R (R Z5729 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z6648,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨Z139,Z3505,Z139,Z139⟩,⟨(R u24 Z1151 24),Z5074,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1860,Z6090,Z1860,Z1860⟩,⟨Z2650,Z7009,Z2650,Z2650⟩⟩,⟨⟨(R Z352 u103 103),Z3794,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,(R (R Z5332 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2154,Z6266,Z2154,Z2154⟩,⟨(R Z2836 u103 103),Z7513,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4930 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2290 u76 76),Z6536,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3028,(R (R Z7753 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z981,(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),Z981,Z981⟩,⟨(R Z1736 u33 33),(R (R Z5822 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u80 Z2470 80),(R (R Z6700 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3327,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1002 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5988,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2526 49),Z6808,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),Z5158,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u118 Z1956 118),Z6142,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2675,(R (R Z7106 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,⟨Z1388,Z5373,Z1388,Z1388⟩,⟨Z2189,Z6386,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7550,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z768,(R (R Z4950 u12 12) u76 76),Z768,Z768⟩,⟨(R u29 Z1505 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6580,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R (R Z7807 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z1031,Z1031⟩,⟨Z1826,Z6024,Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z6850,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3649,Z282,Z282⟩,⟨(R u29 Z1266 29),(R (R Z5200 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6190,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u118 Z2771 118),(R (R Z7247 u64 64) u128 128),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z508 u76 76),Z3885,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1418,(R (R Z5395 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨Z2976,(R (R Z7611 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z920,(R (R Z4966 u12 12) u76 76),Z920,Z920⟩,⟨(R u29 Z1554 29),Z5669,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6620,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1091 u81 81),(R (R Z5049 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6949,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3735,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1328,Z5313,Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R (R Z7376 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z556,(R (R Z4918 u12 12) u76 76),Z556,Z556⟩,⟨Z1450,(R (R Z5456 u39 39) u103 103),Z1450,Z1450⟩,⟨(R Z2266 u12 12),Z6508,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2996,(R (R Z7729 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z958 u17 17),(R (R Z4982 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1593 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6660,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3546,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1155 24),Z5087,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1864,(R (R Z6098 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2654,(R (R Z7035 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3800,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1355,Z5339,Z1355,Z1355⟩,⟨Z2166,Z6278,Z2166,Z2166⟩,⟨Z2840,(R (R Z7521 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z671,(R (R Z4934 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1489 93),Z5512,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2294 u76 76),Z6544,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3032,(R (R Z7767 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4998 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1751,(R (R Z5833 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2490 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3260 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z991,(R (R Z5003 u12 12) u76 76),Z991,Z991⟩,⟨Z1757,Z5954,Z1757,Z1757⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6730 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3564,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1187,Z5100,Z1187,Z1187⟩,⟨Z1869,Z6114,Z1869,Z1869⟩,⟨Z2663,Z7084,Z2663,Z2663⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3825,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1360,Z5349,Z1360,Z1360⟩,⟨Z2177,Z6288,Z2177,Z2177⟩,⟨(R (R Z2861 u54 54) u64 64),Z7528,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4939 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),Z5528,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R (R Z7781 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1007 24),(R (R Z5020 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5998,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z6829,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3619,Z256,Z256⟩,⟨(R u24 Z1212 24),(R (R Z5170 u39 39) u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1963,Z6156,Z1963,Z1963⟩,⟨Z2680,Z7154,Z2680,Z2680⟩⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨Z1406,Z5379,Z1406,Z1406⟩,⟨Z2212,Z6406,Z2212,Z2212⟩,⟨Z2942,(R (R Z7556 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4955 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1510 29),Z5568,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6594,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3060,(R (R Z7822 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,(R (R Z5036 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3708,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1292 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2069 72),Z6200,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u118 Z2776 118),(R (R Z7291 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z524,(R (R Z4907 u12 12) u76 76),Z524,Z524⟩,⟨Z1428,Z5407,Z1428,Z1428⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨Z2985,(R (R Z7622 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z926,(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),Z926,Z926⟩,⟨(R u29 Z1565 29),Z5697,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),Z6630,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3088⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z5054 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1853,Z6072,Z1853,Z1853⟩,⟨Z2640,Z6955,Z2640,Z2640⟩⟩,⟨⟨(R u72 Z328 72),Z3760,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1337,Z5325,Z1337,Z1337⟩,⟨(R Z2133 u97 97),Z6252,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2818,Z7491,Z2818,Z2818⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4923 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1462 u76 76),Z5470,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2273,Z6522,Z2273,Z2273⟩,⟨Z3006,(R (R Z7740 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z968,(R (R Z4987 u12 12) u76 76),Z968,Z968⟩,⟨(R (R Z1629 u16 16) u64 64),Z5783,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3318,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z995 24),(R (R Z5007 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1762 u97 97),Z5964,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3581,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1195 u88 88),Z5136,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),Z6128,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,Z7089,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5355 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨(R u118 Z2878 118),Z7533,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4943 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z7797,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3353,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R (R Z5024 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1819,Z6006,Z1819,Z1819⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6839,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z268 u8 8),Z3635,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5181,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u118 Z1969 118),(R (R Z6166 u64 64) u128 128),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2720 113),Z7204,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z3876,Z495,Z495⟩,⟨Z1410,Z5384,Z1410,Z1410⟩,⟨Z2225,Z6414,Z2225,Z2225⟩,⟨Z2958,Z7582,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4959 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1531 93),Z5608,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6602,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6045,Z1835,Z1835⟩,⟨(R u113 Z2602 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3719,Z291,Z291⟩,⟨Z1310,Z5265,Z1310,Z1310⟩,⟨Z2073,Z6212,Z2073,Z2073⟩,⟨(R u118 Z2780 118),Z7314,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z531,(R (R Z4911 u12 12) u76 76),Z531,Z531⟩,⟨(R Z1439 u12 12),Z5417,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2248,Z6494,Z2248,Z2248⟩,⟨Z2989,Z7705,Z2989,Z2989⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4975 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1569 29),Z5716,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z6642,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5062,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨Z2646,(R (R Z6970 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z334 72),Z3764,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1346,Z5329,Z1346,Z1346⟩,⟨Z2150,Z6260,Z2150,Z2150⟩,⟨Z2831,Z7498,Z2831,Z2831⟩⟩,⟨⟨Z618,(R (R Z4927 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1473 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2280,(R (R Z6530 u64 64) u128 128),Z2280,Z2280⟩,⟨Z3023,(R (R Z7747 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z972,(R (R Z4991 u12 12) u76 76),Z972,Z972⟩,⟨(R Z1733 u33 33),(R (R Z5817 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6694,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z5011 u12 12) u76 76),Z999,Z999⟩,⟨(R (R Z1787 u33 33) u39 39),Z5978,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2522,Z6803,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z201 1),Z3591,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1199 u88 88),Z5146,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z6136,Z1937,Z1937⟩,⟨Z2672,(R (R Z7094 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5361,Z1382,Z1382⟩,⟨Z2186,Z6368,Z2186,Z2186⟩,⟨(R u49 Z2902 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,(R (R Z4947 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1502 29),Z5552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6574,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,(R (R Z7802 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z5028 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1823,Z6018,Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3644,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5196,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2042,Z6178,Z2042,Z2042⟩,⟨(R u118 Z2768 118),Z7213,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1414,(R (R Z5391 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2234,Z6422,Z2234,Z2234⟩,⟨Z2970,(R (R Z7604 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4963 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1535 93),Z5652,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6614,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z6052,Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3729,Z300,Z300⟩,⟨Z1322,(R (R Z5286 u39 39) u103 103),Z1322,Z1322⟩,⟨(R Z2077 u103 103),Z6224,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u118 Z2784 118),(R (R Z7352 u64 64) u128 128),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z551,(R (R Z4915 u12 12) u76 76),Z551,Z551⟩,⟨Z1444,Z5437,Z1444,Z1444⟩,⟨Z2256,Z6502,Z2256,Z2256⟩,⟨Z2993,Z7712,Z2993,Z2993⟩⟩,⟨⟨Z941,(R (R Z4979 u12 12) u76 76),Z941,Z941⟩,⟨(R u93 Z1590 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3102⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨(R u24 Z1152 24),Z5078,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1861,Z6092,Z1861,Z1861⟩,⟨Z2651,(R (R Z7015 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z380 72),Z3795,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1350,Z5333,Z1350,Z1350⟩,⟨Z2156,Z6268,Z2156,Z2156⟩,⟨(R Z2837 u103 103),Z7515,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4931 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5493,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2291 u76 76),Z6538,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3029,Z7756,Z3029,Z3029⟩⟩,⟨⟨Z982,(R (R Z4995 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1737 u33 33),(R (R Z5824 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u80 Z2474 80),Z6702,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z1003,(R (R Z5015 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1799,Z5990,Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1205 24),Z5163,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1957,Z6144,Z1957,Z1957⟩,⟨Z2676,(R (R Z7127 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1391,(R (R Z5374 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2197,Z6390,Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,(R (R Z4951 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1506 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R (R Z7814 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z1035,Z1035⟩,⟨Z1827,(R (R Z6025 u64 64) u128 128),Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3651,Z283,Z283⟩,⟨(R Z1278 u17 17),Z5205,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6192,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u118 Z2772 118),(R (R Z7264 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z509 u76 76),Z3886,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1420,(R (R Z5396 u39 39) u103 103),Z1420,Z1420⟩,⟨Z2238,Z6434,Z2238,Z2238⟩,⟨Z2978,Z7612,Z2978,Z2978⟩⟩,⟨⟨Z921,(R (R Z4967 u12 12) u76 76),Z921,Z921⟩,⟨(R u29 Z1555 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6622,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3081⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z5050 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1849,Z6064,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6950,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3739,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1329,Z5314,Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z6238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,(R (R Z7382 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z557,(R (R Z4919 u12 12) u76 76),Z557,Z557⟩,⟨Z1452,Z5462,Z1452,Z1452⟩,⟨(R Z2268 u12 12),Z6510,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2997,(R (R Z7731 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z959 u17 17),(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1594 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z6662,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3547,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1158 24),Z5091,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1865,(R (R Z6100 u64 64) u128 128),Z1865,Z1865⟩,⟨Z2659,Z7039,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z386 72),Z3803,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1356,Z5340,Z1356,Z1356⟩,⟨Z2170,Z6280,Z2170,Z2170⟩,⟨Z2846,Z7522,Z2846,Z2846⟩⟩,⟨⟨Z688,(R (R Z4935 u12 12) u76 76),Z688,Z688⟩,⟨(R u93 Z1490 93),Z5522,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3033,Z7769,Z3033,Z3033⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4999 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1752,(R (R Z5834 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2491 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),Z992,Z992⟩,⟨(R Z1759 u97 97),Z5956,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2506 113),Z6735,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3566,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1191,Z5101,Z1191,Z1191⟩,⟨Z1870,Z6118,Z1870,Z1870⟩,⟨Z2664,Z7085,Z2664,Z2664⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3829,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1363,Z5350,Z1363,Z1363⟩,⟨Z2178,(R (R Z6290 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u118 Z2867 118),Z7529,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4940 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1495 93),Z5529,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6560,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R (R Z7786 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1008 24),(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1815 u97 97),Z6000,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2551 113),Z6832,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z264,Z3620,Z264,Z264⟩,⟨(R u24 Z1214 24),(R (R Z5171 u39 39) u103 103),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u118 Z1966 118),Z6158,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2705 u54 54),(R (R Z7157 u64 64) u128 128),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z483 u12 12),Z3873,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z5380,Z1407,Z1407⟩,⟨Z2214,Z6408,Z2214,Z2214⟩,⟨Z2946,Z7562,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4956 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6596,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3061,(R (R Z7829 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z87,Z3424,Z87,Z87⟩,⟨(R Z1040 u88 88),(R (R Z5038 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z6034,Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3710,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1293 93),Z5247,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z6202,Z2070,Z2070⟩,⟨(R u118 Z2777 118),Z7310,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z525,(R (R Z4908 u12 12) u76 76),Z525,Z525⟩,⟨Z1431,Z5412,Z1431,Z1431⟩,⟨Z2243,Z6444,Z2243,Z2243⟩,⟨Z2986,(R (R Z7629 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z927,(R (R Z4972 u12 12) u76 76),Z927,Z927⟩,⟨(R u29 Z1566 29),Z5702,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6632,Z2382,Z2382⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u118 Z1128 118),(R (R Z5055 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1854,Z6074,Z1854,Z1854⟩,⟨Z2642,Z6957,Z2642,Z2642⟩⟩,⟨⟨(R u72 Z329 72),Z3761,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1341,Z5326,Z1341,Z1341⟩,⟨Z2136,Z6254,Z2136,Z2136⟩,⟨Z2820,Z7492,Z2820,Z2820⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4924 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1463 u76 76),(R (R Z5473 u39 39) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2274,Z6524,Z2274,Z2274⟩,⟨Z3009,Z7741,Z3009,Z3009⟩⟩,⟨⟨Z969,(R (R Z4988 u12 12) u76 76),Z969,Z969⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5792 u39 39) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2457 u16 16),(R (R Z6672 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z996 24),(R (R Z5008 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1763 u97 97),Z5966,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2512 113),Z6766,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3582,Z194,Z194⟩,⟨(R Z1196 u88 88),Z5137,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),Z6130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,Z7091,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z420 1),Z3848,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,Z5357,Z1376,Z1376⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨(R (R Z2891 u88 88) u128 128),Z7536,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z4944 u12 12) u39 39) u76 76) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),Z5545,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z7799,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R (R Z5025 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1820,Z6008,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6840,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z269 u8 8),Z3639,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5190,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z1972,(R (R Z6168 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u118 Z2762 118),Z7205,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z502,Z3878,Z502,Z502⟩,⟨Z1411,Z5388,Z1411,Z1411⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨Z2959,(R (R Z7587 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4960 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5611,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6604,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3068⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1065 u17 17),(R (R Z5042 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,⟨(R u113 Z2603 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3722,Z292,Z292⟩,⟨Z1311,(R (R Z5269 u39 39) u103 103),Z1311,Z1311⟩,⟨(R u72 Z2074 72),Z6218,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u118 Z2781 118),(R (R Z7319 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4912 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1440,Z5418,Z1440,Z1440⟩,⟨Z2250,Z6496,Z2250,Z2250⟩,⟨Z2990,Z7706,Z2990,Z2990⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4976 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1580 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z6644,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5065 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1858,Z6086,Z1858,Z1858⟩,⟨Z2647,(R (R Z6991 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨Z2151,Z6262,Z2151,Z2151⟩,⟨(R Z2834 u103 103),(R (R Z7500 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4928 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2282,(R (R Z6532 u64 64) u128 128),Z2282,Z2282⟩,⟨Z3024,Z7748,Z3024,Z3024⟩⟩,⟨⟨Z979,(R (R Z4992 u12 12) u76 76),Z979,Z979⟩,⟨(R Z1734 u33 33),(R (R Z5819 u39 39) u103 103),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6696,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5980,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1200,Z5148,Z1200,Z1200⟩,⟨Z1951,Z6138,Z1951,Z1951⟩,⟨Z2673,Z7100,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5363,Z1383,Z1383⟩,⟨Z2187,Z6374,Z2187,Z2187⟩,⟨(R u49 Z2907 49),Z7546,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4948 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z5555,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6576,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z7805,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z1029,Z1029⟩,⟨Z1824,Z6020,Z1824,Z1824⟩,⟨Z2575,Z6848,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z276 72),Z3645,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨Z2044,Z6182,Z2044,Z2044⟩,⟨(R u118 Z2769 118),(R (R Z7214 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z506 u76 76),Z3882,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1415,(R (R Z5393 u39 39) u103 103),Z1415,Z1415⟩,⟨Z2235,Z6424,Z2235,Z2235⟩,⟨Z2973,Z7605,Z2973,Z2973⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4964 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1536 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z6058,Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z6946,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,Z3732,Z314,Z314⟩,⟨Z1323,(R (R Z5289 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6226,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u118 Z2785 118),(R (R Z7361 u64 64) u128 128),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z554,(R (R Z4916 u12 12) u76 76),Z554,Z554⟩,⟨Z1446,Z5441,Z1446,Z1446⟩,⟨Z2259,Z6504,Z2259,Z2259⟩,⟨Z2994,(R (R Z7717 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z953,(R (R Z4980 u12 12) u76 76),Z953,Z953⟩,⟨(R u93 Z1591 93),Z5752,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R (R Z6652 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3517,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1153 24),Z5079,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1862,Z6094,Z1862,Z1862⟩,⟨Z2652,Z7016,Z2652,Z2652⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3797,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1353,Z5334,Z1353,Z1353⟩,⟨Z2157,Z6270,Z2157,Z2157⟩,⟨(R Z2838 u103 103),Z7516,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4932 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5507,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2292 u76 76),Z6540,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3030,(R (R Z7758 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4996 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1749,(R (R Z5825 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u80 Z2479 80),Z6704,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3331,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5017 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1800,Z5992,Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6812,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3615,Z244,Z244⟩,⟨(R u24 Z1206 24),(R (R Z5165 u39 39) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u118 Z1960 118),Z6146,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2677,(R (R Z7136 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨Z1394,Z5375,Z1394,Z1394⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7553,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4952 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R (R Z7816 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,(R (R Z6026 u64 64) u128 128),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6856,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3689,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1281 93),Z5206,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6194,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u118 Z2773 118),(R (R Z7271 u64 64) u128 128),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z510,(R (R Z4904 u12 12) u76 76),Z510,Z510⟩,⟨Z1422,Z5404,Z1422,Z1422⟩,⟨Z2239,Z6436,Z2239,Z2239⟩,⟨Z2979,Z7614,Z2979,Z2979⟩⟩,⟨⟨Z922,(R (R Z4968 u12 12) u76 76),Z922,Z922⟩,⟨(R u29 Z1556 29),(R (R Z5683 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6624,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3082⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1096 24),(R (R Z5051 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1850,Z6066,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6951,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3756,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1330,Z5317,Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2810 u39 39),(R (R Z7387 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z558,(R (R Z4920 u12 12) u76 76),Z558,Z558⟩,⟨Z1454,Z5464,Z1454,Z1454⟩,⟨Z2269,Z6512,Z2269,Z2269⟩,⟨Z2998,Z7733,Z2998,Z2998⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z4984 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1595 93),Z5768,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3550,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1164,Z5092,Z1164,Z1164⟩,⟨Z1866,Z6102,Z1866,Z1866⟩,⟨Z2660,Z7054,Z2660,Z2660⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3818,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1357,Z5341,Z1357,Z1357⟩,⟨Z2171,Z6282,Z2171,Z2171⟩,⟨(R u24 Z2847 24),Z7524,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4936 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z6548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3034,Z7770,Z3034,Z3034⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5000 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1753,(R (R Z5837 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2492 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46455 ok46455)
