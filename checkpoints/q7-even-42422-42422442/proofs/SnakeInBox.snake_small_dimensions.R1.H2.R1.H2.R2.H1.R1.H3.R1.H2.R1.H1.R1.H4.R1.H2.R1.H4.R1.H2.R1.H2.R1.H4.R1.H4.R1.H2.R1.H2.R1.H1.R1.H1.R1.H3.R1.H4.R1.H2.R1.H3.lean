import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s26634 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 794649) (lf 8264843990133075312664) (lf 794649) (lf 794649)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 6124994649384040972300) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992653) (lf 131951596797976) (lf 12684992653) (lf 12684992653)) (node (lf 59929625468997) (lf 9298167925027583557696) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404873) (lf 8560181044298291658772) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9298077833243826683932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 698140415009931276) (lf 16309199059) (lf 16309199059)) (lf 141303419363561)) (node (node (lf 7896026205551489900678) (lf 918834384642531382) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 819750793317302312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 7231754255613330292744) (lf 778315) (lf 778315)) (lf 1153060609204256988))) (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 954846689523728408) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 900818886755680308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 8560172032700990390284) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 9297870667660967264284) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 1135019264605536332) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 8560036937906308562980) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321931657363) (lf 1080971123422527516) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 9298239962830412316700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 1044920335231418382) (lf 117112149942421) (lf 117112149942421)) (lf 16443662547)) (node (node (lf 12416393367) (lf 13422362691) (lf 12416393367) (lf 12416393367)) (node (lf 4094074909) (lf 954875276826345512) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 6789068426640514777096) (lf 6510321741) (lf 6510321741)) (lf 70926889525313))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 810731501045317656) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 138550545711156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 6125057700878335901710) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3277173) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16107700396) (lf 8264916049926136627228) (lf 16107700396) (lf 16107700396)) (node (lf 100949364644900102929465358) (lf 16912449614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 8707908128071660404772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822122132367603810436) (lf 1008893184392585246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 7527082316872943042590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 1044925283906158628) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1135041812513980628)) (node (node (lf 121506572181645) (lf 131954482479182) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 7674593206973476683784) (lf 16980353229) (lf 16980353229)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 918817892102406168) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 138550679928886) (lf 15638012101) (lf 15638012101)) (node (lf 16577798375) (lf 8560117990604973473806) (lf 16577798375) (lf 16577798375))) (node (node (lf 95667109314694) (lf 3506557) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 8264961085922410414108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 698140414741495816) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 9445669815625443835960) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301511) (lf 900814488306475052) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 9298077834343338311710) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255881) (lf 936857584546742342) (lf 15101255881) (lf 15101255881)) (lf 16577781975)) (node (node (lf 2080612377) (lf 16107044931) (lf 2080612377) (lf 2080612377)) (node (lf 1581121) (lf 1008900880974069804) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 8560226073697495678984) (lf 8657838161) (lf 8657838161)) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 711652306692849688) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1135002771931119662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 7674584201973245181964) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3539291) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 954873077803106376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 9003056024455457079316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 774708756574732316) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 10469621788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 828747552983023628) (lf 1744981) (lf 1744981)) (lf 16175194321)) (node (node (lf 13745439023113) (lf 954868679756505152) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 954862082686615592) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 8707493781512778776584) (lf 1810643) (lf 1810643)) (lf 1139544861982818492))) (node (node (node (lf 4630585349) (lf 3178809) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1134990677302902808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 8265060178308352278580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 9002902897670079692812) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020136461) (lf 3342697) (lf 3020136461) (lf 3020136461)) (node (lf 96218744414351) (lf 864776894657396764) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 117661435084876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 8707691955289546227748) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 1134996726765027356) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 918821190502776862) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443416773) (lf 698140415546802196) (lf 16443416773) (lf 16443416773)) (lf 1108019665060905138)) (node (node (lf 12416393353) (lf 954875276826345539) (lf 12416393353) (lf 12416393353)) (node (lf 8389107741) (lf 123151745400872) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 8707529810309797806088) (lf 8389369941) (lf 8389369941)) (lf 17249050865))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101424440460528091144) (lf 918834384776822838) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 7822203199355556839452) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 9298167936022699835476) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 8560118003799113007142) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957885309060) (lf 13087522846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 9297969747952281223198) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650899) (lf 936839992360697894) (lf 16577650899) (lf 16577650899)) (lf 9298262528114529304756)) (node (node (lf 990895282651873420) (lf 1008922871206674499) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 9002758780282980319240) (lf 6510338127) (lf 6510338127)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3490127) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 9298077831044803428376) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399305) (lf 8265060184905422045248) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 9445624756539425865742) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739465) (lf 702645109250031640) (lf 1006739465) (lf 1006739465)) (node (lf 101716973740181) (lf 7822284264148849655836) (lf 101716973740181) (lf 101716973740181)) (node (lf 7584096337) (lf 828747552714588168) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 8560226106682844512324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 1080958476085649452) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897460) (lf 1134993975838097438) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101239449) (lf 1044949473161969744) (lf 15101239449) (lf 15101239449)) (lf 1024123)) (node (node (lf 253977) (lf 16912449603) (lf 253977) (lf 253977)) (node (lf 12953559225) (lf 8265105209906579554348) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 9445669789237164769288) (lf 15101305041) (lf 15101305041)) (lf 3326231)))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 138550143057966) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 7674593209172499939340) (lf 1925315) (lf 1925315))) (node (node (lf 109961364447364) (lf 3440993) (lf 109961364447364) (lf 109961364447364)) (node (lf 11142328842320922066958) (lf 7084261378811794538524) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724082829) (lf 116561655005256) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 7674674279463350894614) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 918820090991370268) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424767508519) (lf 8855392004271011168284) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 1044920335097200652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16175177937)) (node (node (lf 31337759301641) (lf 12885450816) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 1008906378532012072) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 6051171642093026263048) (lf 1827019) (lf 1827019)) (lf 16577847519))) (node (node (node (lf 2483200005) (lf 3473723) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 12080234548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 9002947933666353479692) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3285391) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953444525) (lf 1008892084880736284) (lf 12953444525) (lf 12953444525)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 7674737337554715590692) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516071190661) (lf 864780749256523806) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 6641602572536254922782) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 747687700647411739) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936101522781798452)) (node (node (lf 1286299) (lf 13690830915) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 14362001448) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 6789140484234552836104) (lf 8389369885) (lf 8389369885)) (lf 17248952513))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 864774696573861912) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 954863182198456374) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 9002749776382260445198) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3449251) (lf 5301985295) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 7527082315773431414812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434569) (lf 138552827412566) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 7674737338654227218470) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832446984211) (lf 112163272884264) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 7822284265248361283614) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 1062950677531951160) (lf 16577650887) (lf 16577650887)) (lf 65427854778423)) (node (node (lf 86441664369572064459407374) (lf 14362001475) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 8707691939896383438856) (lf 6375989279) (lf 6375989279)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 1134990677303214104) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5302231115) (lf 1008911876090347584) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 8707908115977032499214) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435940873) (lf 83568118751256) (lf 5435940873) (lf 5435940873)) (node (lf 103916265447589) (lf 900805692616146972) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 1044920334828765192) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 8560226107782356140102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488007) (lf 864790095440904244) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881048) (lf 8855446048566051340318) (lf 105565532881048) (lf 105565532881048)) (node (lf 123159665344664) (lf 1099005862830047336) (lf 123159665344664) (lf 123159665344664)) (lf 114852675792889672658419772)) (node (node (lf 6510092319) (lf 6346382606463792283672) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 843877) (lf 7231763265011608305676) (lf 843877) (lf 843877)) (lf 3359007)))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 8855148807692109463576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 7674674273965792755724) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 7895918118056491204636) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301381) (lf 954875276826361932) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 9445669796933746163734) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 963856087936163868) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 8855446047466539712540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509764628) (lf 738675560569667598) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 9445818464107210014928)) (node (node (lf 3825410057) (lf 918844288233209928) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 918844280247222312) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 8707502788712033533960) (lf 1663131) (lf 1663131)) (lf 140753462083774))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 95667712540696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 117659824472116) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9003074034455920082956) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886327468) (lf 6715389547731715719196) (lf 12886327468) (lf 12886327468)) (node (lf 61028197523471) (lf 1080987063388209230) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 8781587017975575740452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670533) (lf 86866653634590) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 783713201815928862) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 882795697320525860) (lf 65427317907527) (lf 65427317907527)) (lf 139104664576181)) (node (node (lf 1286173) (lf 117653516173347) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 16107044904) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 9002749773083725561864) (lf 15101304989) (lf 15101304989)) (lf 141304224555201))) (node (node (node (lf 4764852231) (lf 3391821) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 9298023787849274884120) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 116560447045686) (lf 13490512009) (lf 13490512009)) (node (lf 7986798663) (lf 7674593210272011567118) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965263) (lf 138554572243056) (lf 7583965263) (lf 7583965263)) (node (lf 13503516619794991923246) (lf 7674737348549831868472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 1597480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 918821190637289502) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 936856482887630916) (lf 135804116066455) (lf 135804116066455)) (lf 13798700558169410289718)) (node (node (lf 999903581552459926) (lf 15033172035) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564855) (lf 7896125292435443646508) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 8560172030501967134728) (lf 1827031) (lf 1827031)) (lf 3211529))) (node (node (node (lf 2751537157) (lf 3408215) (lf 2751537157) (lf 2751537157)) (node (lf 15906218155) (lf 117657945423896) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040680) (lf 7674584206371291693076) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 663565) (lf 1008889885857701912) (lf 663565) (lf 663565)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 1098963530357309448) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577380161132188991568) (lf 8707908152260916215888) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 6715326495144419672198) (lf 963869282075697204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 138549069316126) (lf 516147) (lf 516147)) (node (lf 778333) (lf 5460866824533992112136) (lf 778333) (lf 778333)) (lf 141304224719085)) (node (node (lf 532509) (lf 7379400274593406222360) (lf 532509) (lf 532509)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 8707502790911056789516) (lf 942183) (lf 942183)) (lf 3309861))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092313) (lf 8855139800492854706200) (lf 6510092313) (lf 6510092313)) (node (lf 46734412161093) (lf 9298077843139431333934) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 6125057699778824273932) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218125) (lf 9298239960631389061144) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 131954281152576) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 8560226080294565445652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 1134990677303123992) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 954848888547295260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 738667312957390860) (lf 14295916691) (lf 14295916691)) (lf 132507192074449)) (node (node (lf 7896026205551422750854) (lf 918839882200670272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 95662746484776) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 7305541231908302716936) (lf 680011) (lf 680011)) (lf 1153060609204256956))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 963853888912687128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 109963242962996) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 774704900767809564) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 8265096220299510841420) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930661) (lf 8707610890496253411364) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516071190675) (lf 10940022812) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804037) (lf 1062934733740933134) (lf 14832804037) (lf 14832804037)) (lf 16443662515)) (node (node (lf 101715094446217) (lf 1135017065582231619) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 1008918473160097832) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 7305577260705321746440) (lf 8389402717) (lf 8389402717)) (lf 70926889394241))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 7822230218754297856024) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 6789140487533087719438) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707914) (lf 3309941) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 8855211860285916020764) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 117661971955796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167116) (lf 9003074047650059616292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309074) (lf 1008913529518686238) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 810734799580200990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1062939682415673380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1135041812513980596)) (node (node (lf 846763051944411276) (lf 639043) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 8560036922513145774088) (lf 14832738461) (lf 14832738461)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 7822338305145354944536) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 109964048269376) (lf 13490495625) (lf 13490495625)) (node (lf 15638257863) (lf 7674728318260832927758) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988618) (lf 3539325) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025196665124454420) (lf 100066027552796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965261) (lf 738675560167014408) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 8707908139066776682552) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985504407) (lf 918841537910636588) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 963857187447881758) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255833) (lf 1044943975603830854) (lf 15101255833) (lf 15101255833)) (lf 16577781943)) (node (node (lf 253981) (lf 1135039055815114819) (lf 253981) (lf 253981)) (node (lf 11806492703664705601592) (lf 1080958476085739564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695248) (lf 8707800026287440527368) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 116559910174766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3318163) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049777679) (lf 6420178592157042720796) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 1080973869248528456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 7674584207470803320854) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1134992876326469660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 882790748511567884) (lf 46734814781461) (lf 46734814781461)) (lf 16175177961)) (node (node (lf 31337759301653) (lf 1008911880586788928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 1008905279020367912) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 8781280757807751200776) (lf 1810635) (lf 1810635)) (lf 17249001711))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7084324427007554584600) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 112162266251316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 9445624755439914237964) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167620109) (lf 3244397) (lf 5167620109) (lf 5167620109)) (node (lf 131403384971407) (lf 918820090991149084) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 8855446073854818779212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 9002839860469435924516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657349) (lf 1134992876326379548) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 86866653413406) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 936833944576983060) (lf 14295802005) (lf 14295802005)) (lf 2007157)) (node (node (lf 828746454143238280) (lf 963882476215304259) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 639016) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 9002677715489687502856) (lf 6241820701) (lf 6241820701)) (lf 17249050849))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 8265060179407863906358) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 8560027918612425900046) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080497675) (lf 3277175) (lf 2080497675) (lf 2080497675)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 138552693194836) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 8707691956389057855526) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 1134993975838007326) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 8264961087021922041886) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134423) (lf 1044926383417786406) (lf 14430134423) (lf 14430134423)) (lf 1135041811574325428)) (node (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 7305739390291907379208) (lf 6510338079) (lf 6510338079)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 963853888912998424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638012041) (lf 112163071557696) (lf 15638012041) (lf 15638012041)) (node (lf 16040911015) (lf 8560226076996030562318) (lf 16040911015) (lf 16040911015))) (node (node (lf 122893) (lf 878287699444989976) (lf 122893) (lf 122893)) (node (lf 99517816152213) (lf 8265006121918684200988) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 882790748243132424) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084202601) (lf 8707800059272789360708) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118209782161559) (lf 1080971124496269356) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 8265096195010743402526) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14295834777) (lf 1062963871671484496) (lf 14295834777) (lf 14295834777)) (lf 2072701)) (node (node (lf 4362330137) (lf 16913031292) (lf 4362330137) (lf 4362330137)) (node (lf 17248559293) (lf 117659287601196) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 8707908112678497615880) (lf 17248821469) (lf 17248821469)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 8264961099116549947444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 8560036924712169029644) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 7526983236581629083676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 123158724870216) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 8707691947592964833302) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 918841536836894748) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 1062934733606715404) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17248952553)) (node (node (lf 1677893641) (lf 13087801408) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 12214255656) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 6124958618387998687240) (lf 1826971) (lf 1826971)) (lf 140753999085790))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 7084333434206809341976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8265096207105371308084) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9445669791436188024844) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 3309935) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174669997) (lf 10469310492) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898083468) (lf 138552156323916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 8560181053094384680996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235077) (lf 864777994370547742) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (lf 13724904574675183108148)) (node (node (lf 1302683) (lf 13691805772) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 1080987063388209192) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 7674584199774221926408) (lf 15101305045) (lf 15101305045)) (lf 17248821441))) (node (node (node (lf 4764803079) (lf 3408201) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 7822284261949826400280) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399367) (lf 1008906378532208694) (lf 14027399367) (lf 14027399367)) (node (lf 7986864231) (lf 9076536752677232869390) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 3187075) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 810733700068573212) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 131956428636256) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666995278) (lf 8560226090190170095654) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 47832447049751) (lf 116553870016547) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 8265006123018195828766) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430036119) (lf 891820488761327684) (lf 14430036119) (lf 14430036119)) (lf 1684411689229664342)) (node (node (lf 105014031999119) (lf 1135024762163740739) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581247) (lf 105564659515436) (lf 1581247) (lf 1581247)) (node (lf 15101321431) (lf 8781478916191355863048) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 8265096191712208519192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 12885540928) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 9003056021156922195982) (lf 1908841) (lf 1908841))) (node (node (lf 663567) (lf 954846689523949592) (lf 663567) (lf 663567)) (node (lf 103916265447573) (lf 109961632350236) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 1062934733338279944) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084153425) (lf 8707800060372300988486) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118208171532423) (lf 864790088998453300) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 123155906297886) (lf 516157) (lf 516157)) (node (lf 117661972889752) (lf 1071986464089030764) (lf 117661972889752) (lf 117661972889752)) (lf 114852675792889672658288700)) (node (node (lf 237593) (lf 6420169582758764707864) (lf 237593) (lf 237593)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 876645) (lf 7305550241306580729868) (lf 876645) (lf 876645)) (lf 3178789)))) (node (node (node (node (lf 1597579) (lf 3506479) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 8855301945472603127860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 8560117989505461846028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3195235) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 8264852999531353325596) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 1008918473160114252) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 8707908120375079010326) (lf 16040943787) (lf 16040943787))) (node (node (lf 83417800140907063963435012) (lf 1008895937198424092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 828747553117241358) (lf 14295916741) (lf 14295916741)) (lf 1990771)) (node (node (lf 101715094462613) (lf 109956397858883) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 1080973869248479272) (lf 4362575917) (lf 4362575917)) (node (lf 999920077649821850) (lf 9002650693891923230728) (lf 999920077649821850) (lf 999920077649821850)) (lf 135255903944894))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 7084360455804573614104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 123157382692916) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9445795892225754628108) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 16107552940) (lf 7527046286976412385308) (lf 16107552940) (lf 16107552940)) (node (lf 100949364644900102929465414) (lf 15033172046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 9002947946860493013028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 936838887815544859) (lf 52232641372183) (lf 52232641372183)) (lf 139104664461525)) (node (node (lf 1946329101) (lf 117653516173379) (lf 1946329101) (lf 1946329101)) (node (lf 16980091053) (lf 16912449576) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045)) (lf 141303419248833))) (node (node (node (lf 2617434119) (lf 3440973) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 117659958689846) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 8560036925811680657422) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 9297969746852769595420) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 698134917183275016) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 8560181064089500958776) (lf 16175194347) (lf 16175194347))) (node (node (lf 84023517546408279848181766) (lf 138551552344104) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953443865) (lf 8265060166213724373022) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 1044942876092203076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1684411688424226870)) (node (node (lf 999903581552459918) (lf 15033983072) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 8265060173910305767468) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 7674737322161552801800) (lf 14967038111) (lf 14967038111)) (lf 3293449))) (node (node (node (lf 2751668233) (lf 3424599) (lf 2751668233) (lf 2751668233)) (node (lf 130303739125901) (lf 8855446045267516456984) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 117660629778496) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 8707691946493453205524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 663561) (lf 10200834072) (lf 663561) (lf 663561)) (node (lf 134702591025301) (lf 8265060165114212745244) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 1107970729612066824) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107241) (lf 9003056057440805912656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7895918115861830975622) (lf 1008905279020490804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 918828887084204072) (lf 516139) (lf 516139)) (node (lf 761939) (lf 6051162634893771505672) (lf 761939) (lf 761939)) (lf 141304224719037)) (node (node (lf 794653) (lf 7526974227183351070744) (lf 794653) (lf 794653)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 6789068428839538032652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 794689) (lf 85772107743256) (lf 794689) (lf 794689)) (node (lf 97926681115943860034904130) (lf 1008901980485697582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 6789140486433576091660) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3473755) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 138548666662936) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 138551351017536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 8707800032884510294036) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 878288799225069596) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1008892084881047580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 747674506507804684) (lf 14430134419) (lf 14430134419)) (lf 16175194345)) (node (node (lf 1253401) (lf 105564055650368) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1008901980485435432) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 7674476113383164837896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153060609204125884))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 1008889885857480728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 918833285265195060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 9002893890470824935436) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020005387) (lf 3260777) (lf 3020005387) (lf 3020005387)) (node (lf 16040583343) (lf 783712100156768284) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 116561923440716) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 7674674287159932289060) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 783713199668396062) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482325) (lf 1153006726288506894) (lf 16443482325) (lf 16443482325)) (lf 16577880275)) (node (node (lf 10268876937) (lf 1135017070347386952) (lf 10268876937) (lf 10268876937)) (node (lf 4094009373) (lf 13690830888) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 7674512142180183867400) (lf 6510321693) (lf 6510321693)) (lf 70926084087873))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 8264952076524132401176) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 105565330604086) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7231862345302922264590) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 3162487) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 94568469331996) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 8855446078252865290324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 9445795905419894161444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230218758660702340) (lf 10940039198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 8264952079822667284510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 1098968476816801819) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1135041812513849524)) (node (node (lf 990878240020267148) (lf 1597518) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 8707610875103090622472) (lf 16980353181) (lf 16980353181)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 8855355973274968883224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 918839882334961728) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 7674737325460087685134) (lf 15638257831) (lf 15638257831))) (node (node (lf 95668115988614) (lf 3383707) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568025198314593222676) (lf 7379562406379015110684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 747672307484549128) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 7674737355146901635140) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171548823) (lf 1008900880973979692) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 1008893184392675358) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430052505) (lf 1062958374113345606) (lf 14430052505) (lf 14430052505)) (lf 16577650871)) (node (node (lf 4362330141) (lf 1135039060579942512) (lf 4362330141) (lf 4362330141)) (node (lf 12953575609) (lf 8265096202707324796972) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 8781587002582412951560) (lf 15101321425) (lf 15101321425)) (lf 3162391)))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 6420178589958019465240) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 123156980039726) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 6789149493632830849036) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3375457) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142112669538808283150) (lf 6641539521041959993372) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082885) (lf 13422411848) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957033582792) (lf 8707610882799672016918) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 891797947766325260) (lf 51132995510293) (lf 51132995510293)) (lf 141303419347153)) (node (node (lf 1677910025) (lf 1008913531800387648) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 12080021544) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 9002641686692668473352) (lf 1810587) (lf 1810587)) (lf 17249001695))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 7822194189957278826520) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 954862082686828596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 8560226075896518934540) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167751181) (lf 3309933) (lf 5167751181) (lf 5167751181)) (node (lf 131403384938639) (lf 85767141785628) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 7674728330355460833316) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516339658901) (lf 1135014318951071772) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 1008893184392364062) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416725) (lf 1044920335768289302) (lf 16443416725) (lf 16443416725)) (lf 68727329169461)) (node (node (lf 237595) (lf 1008918473160097859) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 14227767336) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 6789077433839769534472) (lf 8389369933) (lf 8389369933)) (lf 17249050817))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 7379562404179991855128) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 112162400469046) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 8707601871202370748430) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154370575) (lf 3309943) (lf 3154370575) (lf 3154370575)) (node (lf 12282388627) (lf 95667980976156) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 123159664394326) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 7674728331454972461094) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47830836387863) (lf 107213926793256) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 100066161770526) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577716439) (lf 1062940781927301158) (lf 16577716439) (lf 16577716439)) (lf 2023543)) (node (node (lf 1302559) (lf 1135023662652096579) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 864785691690139692) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 7674674271766769500168) (lf 6376054863) (lf 6376054863)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 1080947480969461784) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560226109437932765320) (lf 9298077853035035983936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 8707800029585975410702) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940877) (lf 878288798956634136) (lf 5435940877) (lf 5435940877)) (node (lf 134702322573477) (lf 105563585773596) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 891797947497889800) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 8707908145663846449220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 1135001672419401772) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857240) (lf 116558836432926) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101141145) (lf 1098992666072973339) (lf 15101141145) (lf 15101141145)) (lf 70926889558125)) (node (node (lf 532511) (lf 5829873772398985314328) (lf 532511) (lf 532511)) (node (lf 17248559289) (lf 8855446056262632734764) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 9003056017858387312648) (lf 17248821457) (lf 17248821457)) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 711652309242986520) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 864790089736650804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 8707610877302113878028) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 711654508266242076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 131954818023496) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 8781478923887937257494) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 85767142006812) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 9298113862040845713436) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 1071941932861472780) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16175145169)) (node (node (lf 3825410069) (lf 1135012667535679552) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 1008911876090232872) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (lf 140753999085758))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 783709903281045528) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 116560312827956) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817455) (lf 1134992876326158364) (lf 16174817455) (lf 16174817455)) (node (lf 61028331806791) (lf 14227767374) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 8560226089090658467876) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 8264916051025648255006) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 747687706351681572) (lf 65426781003847) (lf 65426781003847)) (lf 13724936101521842143284)) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 15033172008) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 8560027915313891016712) (lf 15101305037) (lf 15101305037)) (lf 141304224686305))) (node (node (node (lf 1543626759) (lf 3457353) (lf 1543626759) (lf 1543626759)) (node (lf 10920724715757726105608) (lf 8265006119719660945432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128107132035271) (lf 12214452278) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 9445471634152094990350) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 3219847) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192783) (lf 9298240000213807661152) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995246) (lf 8707800042780114944038) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84022336846697872777953286) (lf 116561319460904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542185) (lf 105563719991326) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650839) (lf 936856480001851419) (lf 16577650839) (lf 16577650839)) (lf 1684411689229664310)) (node (node (lf 855771350710796430) (lf 15033172003) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 7305793433487435923464) (lf 1843423) (lf 1843423)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 1135012667535769664) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 9003074035555431710734) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 106505) (lf 963853888912908312) (lf 106505) (lf 106505)) (node (lf 134702859493557) (lf 918820091125661724) (lf 134702859493557) (lf 134702859493557)) (node (lf 131955422757064) (lf 1071941932593037320) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577380161132323242064) (lf 9002947965552190685254) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 118209782210711) (lf 918833285130903604) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 9298167906335885885470) (lf 499755) (lf 499755)) (node (lf 123159665246360) (lf 1099008059235991579) (lf 123159665246360) (lf 123159665246360)) (lf 114852675792889672121417788)) (node (node (lf 4362313753) (lf 6641530511643681980440) (lf 4362313753) (lf 4362313753)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 942181) (lf 7674485122781442850828) (lf 942181) (lf 942181)) (lf 3195173)))) (node (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 9297870665461944008728) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9002839847275296391180) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3228003) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 8855148809891132719132) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1080976068271784012) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 6789149506826970382372) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104703966975552176150) (lf 9298167905236374257692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443416787) (lf 936833944174329870) (lf 16443416787) (lf 16443416787)) (lf 7986913395)) (node (node (lf 10268893333) (lf 1080973874818842696) (lf 10268893333) (lf 10268893333)) (node (lf 8389140541) (lf 13422362664) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9445372551661757775880) (lf 1810525) (lf 1810525)) (lf 2105473))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 7379508360984463310872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 9298167918430513791028) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 6051198666989325418510) (lf 15906676933) (lf 15906676933))) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131954281660588) (lf 7822194192156302082076) (lf 131954281660588) (lf 131954281660588)) (node (lf 100948774286038799349235726) (lf 1135030259721961550) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 9076734923155465437220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 963857187447791646) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 95668115193886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 936838892849070116) (lf 65426780905495) (lf 65426780905495)) (lf 139104664461493)) (node (node (lf 85837127663780156267462668) (lf 123151745400899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 783720898397323308) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 7231871349203642138632) (lf 16980353237) (lf 16980353237)) (lf 1157563658807279808))) (node (node (node (lf 4764917767) (lf 3457357) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 123157516910646) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 9002758783581515202574) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 7527091322972686172188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 698136016694919176) (lf 5436448841) (lf 5436448841)) (node (lf 16175194343) (lf 8560226100085774745656) (lf 16175194343) (lf 16175194343))) (node (node (lf 87421443301523) (lf 864785697394393132) (lf 87421443301523) (lf 87421443301523)) (node (lf 11511025036863824265240) (lf 8855355976573503766558) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101255893) (lf 1062957274601717828) (lf 15101255893) (lf 15101255893)) (lf 16577880279)) (node (node (lf 999903581552427150) (lf 1135030259721961539) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564847) (lf 112161729380396) (lf 1564847) (lf 1564847)) (node (lf 1826975) (lf 8560181037701221892104) (lf 1826975) (lf 1826975)) (lf 3326217))) (node (node (node (lf 4899151881) (lf 3473751) (lf 4899151881) (lf 4899151881)) (node (lf 11611185293) (lf 123155503644696) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 8855446067257749012544) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 9002839851673342902292) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225023080049508360) (lf 10939990040) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 103915996881045) (lf 8855355975473992138780) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1153006725885853704) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 9445795929609149972560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551489900690) (lf 1080962877555081268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 954857684640038952) (lf 417835) (lf 417835)) (node (lf 761931) (lf 6124949611188743929864) (lf 761931) (lf 761931)) (lf 141304224653501)) (node (node (lf 6510092317) (lf 702645109988229144) (lf 6510092317) (lf 6510092317)) (node (lf 1663171) (lf 918829986730311726) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7305577262904345001996) (lf 1892581) (lf 1892581)) (lf 3162407))))) (node (node (node (node (node (lf 1138821) (lf 3375401) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 9297861658262689251352) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 11677581358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 7231862344203410636812) (lf 1925351) (lf 1925351))) (node (node (lf 83572078723204) (lf 3490139) (lf 83572078723204) (lf 83572078723204)) (node (lf 8707709974640019669132) (lf 711654505716105244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 112163608428616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582820) (lf 9445669795834234535956) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 107212853018652) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1080949679992717340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 747682759690207244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248952559)) (node (node (lf 1677910037) (lf 105558351306816) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 918833285130780712) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 8559919828922833928200) (lf 1827037) (lf 1827037)) (lf 1153060608667254972))) (node (node (node (lf 2483101701) (lf 3473719) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 10200875032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 7822338320538517733428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167489035) (lf 3309929) (lf 5167489035) (lf 5167489035)) (node (lf 16040452239) (lf 810733698323644444) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629901) (lf 9298113888429124780108) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 8560118002699601379364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 819741997224230942) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 1152999578523361294) (lf 14832803989) (lf 14832803989)) (lf 16577880243)) (node (node (lf 12416393365) (lf 112155421147203) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 117653516173352) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 8559955857719852957704) (lf 6241820749) (lf 6241820749)) (lf 1729453183732678720))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 98966247473176) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 109963377180726) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 7305649321597894688782) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828892453707908) (lf 3211639) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 783712102304301084) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 7674674288259443916838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957683957892) (lf 10603749406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 98966650126366) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 828753601303609382) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1103514964915290292)) (node (node (lf 990895282651873428) (lf 138546787237955) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 7822239236948668891180) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 8781397851398063046664) (lf 6510338135) (lf 6510338135)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 112160387203096) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 7822338327135587500096) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 9002902898769591320590) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3244417) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 7527136358968959959068) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 747682759421771784) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 8560181070686570725444) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 1080958479508570156) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 10603839518) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101239497) (lf 1098987168514752539) (lf 15101239497) (lf 15101239497)) (lf 1112522164304265398)) (node (node (lf 6509813789) (lf 16912769148) (lf 6509813789) (lf 6509813789)) (node (lf 17248559295) (lf 116559775957036) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 9002947931467330224136) (lf 17248821471) (lf 17248821471)) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 6641539518842936737816) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 9298167915131978907694) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 7231871351402665394188) (lf 1990891) (lf 1990891))) (node (node (lf 109961364447366) (lf 3408225) (lf 109961364447366) (lf 109961364447366)) (node (lf 11142328850567594852390) (lf 6715326497336932417564) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323595) (lf 8265096218100487585864) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957033566408) (lf 7231952421693516349462) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8265096193911231774748) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 936833944040112140) (lf 64327135043605) (lf 64327135043605)) (lf 17248952557)) (node (node (lf 3825410071) (lf 12886237248) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 100060793061416) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 9445363544462503018504) (lf 1827027) (lf 1827027)) (lf 17248936159))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8264916047727113371672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1008905279020580916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 8707800028486463782924) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3244399) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 954848888546983964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 8707745998485074772004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525703317) (lf 810734798842003486) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 10603528222) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1062934734277804054) (lf 134704470204565) (lf 134704470204565)) (lf 13724936101522781798484)) (node (node (lf 253979) (lf 1080976073842098252) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 1008923970718318632) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165)) (lf 17248952545))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999397) (lf 7527136356769936703512) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 9298077847537477845046) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 8781388847497343172622) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301854223) (lf 3342711) (lf 5301854223) (lf 5301854223)) (node (lf 16308953267) (lf 7084360458003596869660) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 131955757547606) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 8707745999584586399782) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 105564055535656) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558569) (lf 7527136360068471586846) (lf 35737953558569) (lf 35737953558569)) (node (lf 14967038103) (lf 1044936279022436408) (lf 14967038103) (lf 14967038103)) (lf 65428660084791)) (node (node (lf 2080563215) (lf 1008923970718318659) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 7822284272944942678060) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 8560117987306438590472) (lf 6376054815) (lf 6376054815)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 10201186328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 954868679756595264) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 9445669792535699652622) (lf 16577781927) (lf 16577781927))) (node (node (lf 122889) (lf 878307490654584856) (lf 122889) (lf 122889)) (node (lf 134702322573461) (lf 9298023790048298139676) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 936833943771676680) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186217) (lf 9003056050843736145988) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782145171) (lf 1135014320024813612) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897432) (lf 117658348077086) (lf 105565532897432) (lf 105565532897432)) (node (lf 123159665344712) (lf 1062977065811017832) (lf 123159665344712) (lf 123159665344712)) (lf 114852675792889672658419804)) (node (node (lf 794655) (lf 702645107438092312) (lf 794655) (lf 794655)) (node (lf 1153027620231151800) (lf 123156845821996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3440943) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 7822131139562495524888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 7822284277342989189172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 9002758782482003574796) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 7822131141761518780444) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 138551887888456) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 8560226081394077073430) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 954848888547205148) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308434414017740820) (lf 1098955282677194764) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17248952529)) (node (node (lf 31337759285257) (lf 918844280247222339) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295240175770) (lf 12885426216) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 8559928836122088685576) (lf 1728667) (lf 1728667)) (lf 140753998954686))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8264925054926368129048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 9298113875234985246772) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 3375473) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174817453) (lf 6641602571436743295004) (lf 16174817453) (lf 16174817453)) (node (lf 44535523106831) (lf 14362001486) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 8707800041680603316260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626117) (lf 918821190502998046) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 94568603549726) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 828752501791981604) (lf 47834326425623) (lf 47834326425623)) (lf 139104664576213)) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 1135030259721961512) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 8707601867903835865096) (lf 16980386013) (lf 16980386013)) (lf 141304224686273))) (node (node (node (lf 2617368583) (lf 3375437) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 8265096208204882935862) (lf 15638012103) (lf 15638012103)) (node (lf 7449927719) (lf 6789149494732342476814) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 8855247889082935050268) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223439) (lf 138553498501216) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 8707908129171172032550) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517438318590189256710) (lf 131952334995496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 109961766567966) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068439) (lf 936856485035114564) (lf 135804653068439) (lf 135804653068439)) (lf 1684411689229533238)) (node (node (lf 999886538786652302) (lf 15033720928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 918828887218683948) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 7674728314962298044424) (lf 15101321375) (lf 15101321375)) (lf 3178761))) (node (node (node (lf 2751537159) (lf 3359063) (lf 2751537159) (lf 2751537159)) (node (lf 11611234445) (lf 9298113859841822457880) (lf 11611234445) (lf 11611234445)) (node (lf 1053954476615417994) (lf 8265096213702441074752) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282160193960349040712) (lf 9445795893325266255886) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435924489) (lf 963877532842246168) (lf 5435924489) (lf 5435924489)) (node (lf 101716973625493) (lf 7822338307344378200092) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430988) (lf 1098953083653939208) (lf 131956429430988) (lf 131956429430988)) (node (lf 13577380161132323209296) (lf 9003056051943247773766) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 118209782145159) (lf 98961281540148) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 131951999451166) (lf 499739) (lf 499739)) (node (lf 123159531028632) (lf 5239505895649074839560) (lf 123159531028632) (lf 123159531028632)) (lf 114852565098911132447113276)) (node (node (lf 6509797401) (lf 7084252369413516525592) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 827459) (lf 8559928838321111941132) (lf 827459) (lf 827459)) (lf 3260709)))) (node (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 810731499300388888) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 9298023803242437673012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 9445561705045130936332) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 86871887822876) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323533) (lf 13690847308) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 7674593222366639472676) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 1080953531236483100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916693) (lf 936826796073680910) (lf 14295916693) (lf 14295916693)) (lf 16577896691)) (node (node (lf 10268893321) (lf 13422362659) (lf 10268893321) (lf 10268893321)) (node (lf 4094074925) (lf 112155421147176) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 6124985639985762959368) (lf 6510321749) (lf 6510321749)) (lf 70926889525345))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7527082313574408159256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 131953475846196) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 6051207674188580175886) (lf 15906676901) (lf 15906676901))) (node (node (lf 918820095354028164) (lf 3195253) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16107700398) (lf 7895981168451274506268) (lf 16107700398) (lf 16107700398)) (node (lf 100949364581849158054887438) (lf 16107044942) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 130307497500845) (lf 9445669804630327558180) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6641530511650192507012) (lf 1008895937332641822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 9297942726354516951070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 936838890701586468) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 139104664330421)) (node (node (lf 103914386137229) (lf 131948912164931) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 8264925065921484406828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 9298059816646293913624) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 131953610063926) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 7674674275065304383502) (lf 16040927463) (lf 16040927463))) (node (node (lf 86871016292486) (lf 3473789) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593337380) (lf 7822239228152575868956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 698139315229851656) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 8707800052675719594040) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879251) (lf 864785690951942188) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710617518104) (lf 112160789856286) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14430150809) (lf 1098986069003108379) (lf 14430150809) (lf 14430150809)) (lf 16577880247)) (node (node (lf 8191210140077751713934) (lf 16107462768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564831) (lf 9298077842039919706156) (lf 1564831) (lf 1564831)) (node (lf 1843297) (lf 9002902895471056437256) (lf 1843297) (lf 1843297)) (lf 3490065))) (node (node (node (lf 4899282953) (lf 3359067) (lf 4899282953) (lf 4899282953)) (node (lf 15906218149) (lf 9298167903037351002136) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960348811304) (lf 7674737328758622568468) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 112160655638556) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (lf 16175194349)) (node (node (lf 7896026202252887867526) (lf 1135006070465912884) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417819) (lf 1008900880973791272) (lf 417819) (lf 417819)) (node (lf 778323) (lf 6789032397843495747592) (lf 778323) (lf 778323)) (lf 139104664527037)) (node (node (lf 532505) (lf 7822122132363240767512) (lf 532505) (lf 532505)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8559955859918876213260) (lf 1925349) (lf 1925349)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p26634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18043a246cd802e02cc79346c98d9a17fc364505788d217ba82ac5b709e21ed42f750538ed216b40568fb90d5609c4828c8df101f22f4407504f838a040c793504d8c9e19f2825c89f11a641263fe8849045e03447fa504784b20a4a822c645045115e626c8578a087025c05e47438e3e1d0a820c3890706175c0ed503f865240f61928396a07706ec58f503987aa0cf281bd0131e7f286c0f68a5683b30f6c0ed81d90532036479f8396a06b216446d8862a06707bc5064c9b89b213a42718c9a9da3193c3288ed0a063025c070502f812e037280ec0970181406e7a083970e4e0b4280bc1b30b0e405a094c1292035286680e8a7b03de286280ec1e904022dc211fc66f047d404680e820120213ec67d881f31406078c50c502da05628140f18a1aa05707a40f98a9e84bb038412e8097050d40a6102820114ad40968129027840207fc63f502594ae081453e4833870220ec419482591a22092811c201204307ec502501f83d207cc54d501da02207a45b9501b8b7e3c0a80cc1e9040207fc5a9501781c2076a80ad011202707a40ff8b54a023286c0f78a7ca01f2844806c1f303fe2bb2508ca0503f2295a0e4c1b1039127b650881ff03da07e44f64a11a01a27dc0f18a10a01b07a40f98a9094ab2954805c205201307ec57650079f5e2c6c0f98a7ca00b06dc0d880bea0071404394500191aa22fa7ffc09701bd3ff6107825d003d3fee18882309ff30a243724ff78026186a7fac65d1fe70fcc2124ff1854e0afa460c8b111813fbe16383969fdb03cc6cb4fa9833e3ea27f5c04702813fa644c87d69fcf042c2a585069fcb19ac032823a9fc7226444f4fe18022005c06f4fdf8a223f7646e887191a221c278bc7691e2d3f6e1fc84631fb300f420f4fd79632078c5b84fd58cbe1a1a7e9c5670f793f461e183e29f9f168c3b74fcd87e2101a7e5c8d310913f262c685990955085e10382169a53018c044476f8ed21dba526ca4d19c2061c66f4a4d8326063469447718ed20e8c3b849f993f229327e3c3f10c4611042034fc584f20e5a390c7210b353f0e104805b061e08bc7e0c35d0ffa234c4144fbf8e7e1e127dec3df1f69031e2ee83df0f31030e0618007018d3c961eb8f249f7717643b287968e6f1cec39b861a9f730e9c35587749f6b06cc0ec457d87a617543d987970cce0ec42db87870d260522245c5d51f69121e243857d09153ede2d686a51e2d3ed63d98fb387a61e627d8ca0303d22a727d7c2011f5b07ec0f789ec94ab3eb450081f914a93eb60f981ff15d53eae2e0878682931e143c3871f0c76186a0a1c14300120522048c091000a023a7d4c063011d3e9e023841a8f8b000c3e287c29f4b1a6423b4fa380e20fec2ac866d08613e861ee879a9f3f18dc20c4f9d8c4a085a7cdc20d1f353dde1fd8f769f370cac11e4f9987b21e527cbc52d0ae13e562a8842e9f270834332823a9f23192c375867e9f1f1d642fa867c9f1b1c7c19787668a47146c291859a859f0b3c1cb4f8b8b7612ba7c4c2c7067d3e1e02381449f0b0b6475d4f83802e05ea5eecbdd15fe02b45624f81820605fa7bfc3f90416012400f48c39efe19f23e3c7c711853dfe3fa88a09efb1914024841c8feb23543fa4f7b8e3e1d9a1b5c2d306d5115622a8f798cc63dc27bbc55308a610ba3fdc105072d1f263e487fa814306dc0504f75853a0a5c1cb4f7387f610aa7b8c3fb08593db61fd8f6c9edf08fc335866f0f353db6338842c9ed719bc11e4f69821205e2784c5b91e113d9e1dc81c690c32184472888c9ecb04e4094801e824b0494099801e838f16fc0e34f6387f610c27b0c3fb1ebf19c42184f5583623d527aec5b509d612aa640c7a90f6232027a9c1b11ea53d5e47288608d5b101c7ab86ac9157232445548218e3e1d023e9c7d310413d6e46a883e9eb319c411e4f57915623244204877911a219e47288768f9f1f3c433480b91b6202a3e6c7cd10f53d360d88f4c9eab170c7a9c3af03911fe6422888b0ff13c2e2e18f0a9e1b3c3441e4f4d8b8a3d327a8c83f11aa22827a7c1b3036e037a7a6c3bd03913d2e34986c49e93207c46888dc9e8f1984342468f8c6a1d0c30486848d1b1a342fe868e8fdb1fb447048bb8f9e22ea796c3a51e593d161c882ae9e8702dc0e44f41841e08441cb4f3f8212007a79ec4750b353cee1dd86c10f113ce6030808b000e037a79bc06901bd0c6e1e0831a8fbf1f2c1f147d18fa21f7a79ac0db03b53cce1fe83ff0b353cc627f8542843b02e410e82869e2b3c5437c4f2f8d4e09c2796c5b10d4e1dd246cc2c70fab096c1d983968f973c4c41b45798ed20e9c35386f5116e22e43ea87cb10c223643ba85791e1d3cae1da8f29825a3c0a4fcc1ff03f227e2793c1c9038a0ed40a2431b858a0c6a792c1b302c60762791c641083d3c863f9889991a61ff2071c0e3001e039241cc7d3107120763e9881c8f831f0444c85fa903322f440c4f1f98c607b45ab4f1d852622dc409c8e510253c6e081801e9e3306cc0ed4f178dea1dd478ac8b91e27236c46c4f1180c2037a3f8c8e50fe13c3e2be84c09e1b234c44c4f0b836202ec784c3b903913c1e2e485cb16cd1fb63e887ec97bb02a40558bdc838f06c409781c69e0b183c30381b303b205940b187669e0706c40e34eff9dfe3c0665884cb197d3bfe26a84df193d) (q (ReplayFast.packedGroup 6 0xc5411887fd11a61f5c84651018cc60fec880475b8cc60fec014875aa203115c83b50fd9c9243ee14f8f929f07182c306801e8cb3014c3ec8ebd21ee3a7c87d8e8b213a1f6475e805321ee3a7c87d8e8b0412196469e80ef01ea3924704809721fe02040c2819903263a9473c803f037e040c7c190fd109d3e0e1f984271f0614cc0e980e102fe0a641918396a1ff08243ed90fd9116200c117828901c13e0e1f984270a663e0c06f50fb87e60c5484290c9216f42dc42750f79f26439e14f90a48fb3198486b87d8a1c3129420e47d98fb243da251c4a3092a166a869c63721c1432e04080251cf11f668658e9f00a23adc86387d9010206140cc8193031a3a9473c8e8b21ce434a86dc55502fd1f663ed87d911160c3486d50f98a1e3aea865d0cb21ef3ac47cac3fb0cc2115c7ca50cb841a1984029823b047a0cb419d8ea51d16064486590c70101432e02987dd106a3b464288ed121963ae432a8ff2a1eb17643cc4279853209e404e82649fa70fb47e950f383360db27cfc3f908c214a434687471f3e1d0438983b71f550ce63168eba86670ccc19c83968eff1b0c363877f1f8943c644588cc9fa71de47e98740a1df18cc33090d4a1db083411e47c78f8e2112462c8d31189113e331844f0c6e1a2a866c71d1d761184294868d219a1d047cf871305ea3eaa875c6e70e261c1475c8691018e1b4c25c8fd8a1d3064c73c50e7865e06347454fbd8c021c6c34385fb0e0a3ef2872c7130e0a1e527fdc65b1ff5438e34986c6a1c3113c34250df865a08f286ec6930dc9436e40190c89f03066c7c050d98cca435e31990d58e161a1a44dc3f91135434e2aa8f80a1a31c7c3bc8740a19f1c14346475b9d5a113c21647578eb617e43ab50cd8e361c7475d86350e8d432e768829f1d7212e4724489b808e226a864c2090cba08c206ac5090a561024756409382aa000c0e6809301aa039c72450c7804200a40128e791d5a14ac1fc86371137118420f47d98cc2197410483f30fb21f743ed90c711aa20d44458705113621444018eb921921a4438d85faa1930fcc104865d0462109c18685330ecd431e32e820907e61f643ee87db11aa20d4445889b10a2200c213822f0a660a243b3860f0e361b942fd8fbd8d223ae2768c2a11f250d76150823a82a3054476884331f7a36cc0328e9f218a3a9412490911d76019474f80631d160014008830f031e42fc8378e790ffa069429588d3028a20a4169835c9f7b03bc21f8e4900da3ac2768c15100963ef46d9806700ca01847588e9f1da2392486382491d4a06a42318090a1831bbc86083ed1d7d431e82488d3113e19f2862c1a901213ef675b804b01de3924035806d00d23a7c768824b218a234c44f867b0dd21bbc75c8ebf054e1e3c7de80e2a18b08243fe822f0512038c861c3df0bba3ed2860c2090dce0afc1448233061a0dba824c209209142fe18782d91f8241ba85ec005002a1904858c529083d420e295814082a33adc0258ead02a236cc014844501de3924035806d00d23a7c7688eb11d16092c858818d210540de1408277072d054681b8150a09720d442850379d5a00cc73c804b00ca019c76880631d163a7c00080611c92073c8258ea5034600bc81b8e08a177001400890698a5a0bec0a2504b8412063c187824902aa41a411841519d5a019c75880611c92019474f80631d163b4475b804b2096092475281a902a2024285cc7670cce122a85bc88b100505460258eb71d5a019c75880651da2018c7458e9f00c2392482582491d4a10dc0a88e09010640da850c84f214219da81bc0631d16018472481cf1d6e00140078d3d206e0fb41f28ebf03aa1bbc8088b77205a0adc2dc80c10bde16442545037a06e0dbc1eb81d482a308241f880950906101c422883d1116234c40187bf1092000c7f9842702a242d60688232a167213c4458803114e08cc33b82890dce0afa825c209086e412c858c43707e219ec37486ef1d723afc8598805106a214484290b0a167422c858c78b1d7942be14180c108f212947568029080d42b6002800f0c3e3adc31182831d5a129406050ab8c3e19f2854cdb3214f01a4852c0ef1c91428e2a7854b0b35428644588a6a13f3f2c44f509d804a39e408180291d5a0fe401180211a7a03bc7248097003e084410781bf072e074c151902e837f0a040df9042a1371b143078740a1331df41cb4fd99ffe3922228c3fb08a23f627b6c0731ed9425e38f86410c3542568429087a10e0562849c18f1d49424632085291fb53c8e1fc8f22a11f013c0ac8001010142360c68080a1170c5483740278866113433e86231d59008e01380231c1142261f9842702ae421e833884ca10b196429e8426a107229c040908191161f6a83fc19f1a510d163368067085d0d0e1a1838b068941f601b901ca0f718d434550798e820b2c3a2506f841241ba83bc553085d41d6004800502f141ce002817aa0e30824123822f1fd20202837c65100b608c2836c3fb085141ae104810103160c3c118815920d32004833c8b10fcd41962358090861701b4216430786160e141834f5980e63d62831c5510851231e2fd875311362354463506188be18dc342505f8b0e41761ec8796830300dc043800f018105f60c0801102f9416e1aa8f26a0b3082c02082209e4f291c1ad8c1c8e971cb458947458e96) (ReplayFast.packedGroup 6 0x3afc75b808f0cc21a2c83d8ebb0eda22b473c830721f20b6461a8fbd1881023e62d819f011d316e75e8ea51d3e0c4474583430a7a316c854c5d90f253e1675880771d6a10e4756882b1f0a4292853c5290ae522d64028835116920ae31b882a9f0b3ac46478e9f1d6a01dc21c8ead0c6e3a9412390c700be10cc73c8197210e18343308ebd0cb21ffc46a87e10cb60fe40218097083e007c284852901fe3e1408f50879d623ad403b84391d5a18dc219868aa0cb017c877504b8f5e3f6e2ea85ee991f3ad43328077086643ec3458e490c6e3ab421c8db3011600dc44dc0eb1c1120ae295889a81ab2394415838080ef01dc64780d49f7b16f43c04c8f80ce36cc36ac06d2149035603b8eb520960354340c1a920c9153618a868085d33e4c7ed8eac85470a6c1cb40d59d6a035403b41bf8c0e1a1a06ad0a91b663a2c0c6845b00ea3a2c7588e9f0cba08241f9804b01aa3af429e9085062a213c426888b1162200c3f38233220e056a06acdb301ea3824863845b00ea3a2c36a8eb11d3e197482583f3009600140088d3d191e14cc2a684271096213c46a888b107e200c7de8e79037e03540a282e905460dbc1f283971f6a0a6407142a384120c34151836104660a2415c4fbd87e6109c42688b10fce212c46a87e102024224786c15903c60c3408d82d306d9323e3308db3218e1b54758845b1d3e1974104904b07e6001469e8c8f037e3c34009800f06da0dbc3b382e907ca183c81b839705320992786c013001e0ca419282a3072e0a6413282b901c61a6c1f680c6991f34f473c8f0d0546410c80e85c31e060fa41da83708dab36cc8538eb108b63a7c6d9904b00963a2c0c283f3218e069c73c810101ea382436a8ebd0a7a421418a90868dab069c73c8101030a197410483f30cc21b5478685330abe158c2b290890d1607bc87c8c8e9e1b19847bd87671d761804345868708c21c2c7568eb70a1e18b47de8f0d08111b5632e82091a7a0c341b282a305820ae437387050e160a2475c8eb704661a444028835116a1b52883c289220b073407150f98c6e18d487c8eac88b7116c6d9504b9d624414832806500c60184724804b01061a340c28e9f1d4a3a2c18781a51cf2073c382810102aa3ae43f4904b220544167588db31d4a012c882806f00d23a7c72490c70332197412383f320e20204144828b0fba1f6c75c883511161c1432f88511006109c32c90c90a663af418686e50c1e1d9a882d0c71d4a012c7458fe908b63a7a7f4c1911fd103567c980d48197032c00151038caa12e47f95101a14a36ca87fc60f0dc9425629e831321293fa612380811fd2029222dc06b2149029618790c880ef3ad403b8db308b60292456c1a500720222052ceb500ee36cc052846b011d0296758846b014a067c74540a5811600e473c8101006e382401e8ead004201741f9868d0dce03ac724870b0e0a43ec75b8eb91d3e120c31486910412101c422883d1116234c45687bf0d5e0294001445b87f6198c22d842ca1fb08347ac50f78072021a51ece791d4a3aec18382d9147943d61fc841ea1e3065473c50efa192196418690db1d7943ae2df81c4a1cb17fc37250e18c6a198434350d583aa073c50d444f806e022a19cc8d30fc901de75a8077089e0ce2768c3130eb1113e331861d21aa113c768508d861e08c27fdc4a5084117de1fc804321c117c62fb85f50be214f484283130d03213c878875886731a040c280770c3a066475280f5031a064c7048e8b1cf2040c7c9803f1136051475682fb06711b5e25c86d69f2714ac29683391d591f662aa832f02f91ab617d852d0e8d1a0603b87d921ee3a7c07780f51c9238241238ea51d62014c69e8ffb1d7a1ab474581a11f26197c340836f07da0f943ca49f985320e5a340d03107aa0c8c14c9037072e0fa41b882c1076a1a044fc4f938c3a435c7c94ed19da23ada7fdc61d0cc243bc7c9c68b1d6e1184768c6291d591f6675890c70fb1267e17982e9072d1f6602980770be202043ec87dd1d3e20d47688f928fb3014c04087d711a6412472490ff012e196a32cc2091ff5194e724845781d2382203bc65b00ee198c22b86530d1a1c1475c42a3864a0ca481b40778cb243dc74f82471d4a01e403d807701de39241518eb11d7a1ab474581a10fb20dbc1f683e520620a9c3ca47d99d623af43568e8b1a7a0c8c193903720620a641cb83e921ca0b02356c65d07e6082418a853d210a213c426888b1162200c3f3823302b60a240e6902e85470a8c75842f58e4e0e5a151d0ef1d6e19841238ea51a7a1f6415183e907da0f9481882a705321ab2151d0ef1d6e198404b83f3048e3a9469e899f06d2423415182a705323ae434890eb05821b9c3898ebf05ea1ab61cb872721ea1d9a17ac3b505ea030c05e8ebb08f2010c3b686ad1d5943ae33082b30faa1a3439385650ecd423681782bf1f2b1c4c38280c68fb3025c69e830d064a0ca481b87d907d20e5c14c80e08fb3197410487d8933f091c752836f061a0dc4163865d041234f487783291d6e40dc3ecc2b905820a241198805106a22d4875475ba1ce08ea329c44f1d5a0fc41fd84571f2a41ec217868b1d7a3aec29986330ca61c7475b8691133e231a32cc65900a2013487e8e9e8cb703d470446598cb23ac43ad87d91d7a43dc74f865b22023a2a32dc65b0412))) (q (ReplayFast.packedGroup 6 0x36cc2f880010cda17ca2facdb30be2000433885f3831a008a2f8c00100ee1f743ed8835111622a4401823f1d3e1944845906f1d7a0c343368f7b1d7610c6310867c847f1f7441a88a9009a00041fd8077041a01cc338842f1eb20cb42f8404d80020fec6d988b500ee3a940268ebd0c9a000421886711d3e196440288351152009c5ce404d9b6617cc028804f009a3a7c7458e49053e08fa2f9c0010cda10c62188db30332008e00083fb1b6601dc0408029004a008c7568e79089a14ac7d3842f094a42b40a8443180020fec6d980770fba10c441a804b00a2013c02688a91d3e3a2c7248671053e10bc11f85f0886300041fd80770fba1f6c41a888b1152200c21880710be63af43268659004e3a7c338842e8be701dc3368559004e192c3288eb90fb23a7a218c7db1116200c3ee8835115200041fd80771d16115c74f80730ce210c421785f18bf63af222bc2090ca24232218c431000336cc03b8eb107e6193c02980010a66109c427888b114e413431086231d763ab4294871b0cb50dae75b82798d2e09e2052c185034e432a000ceb11b66014c0528ebd06d63a2c3d38e9f0cfe17d400085f11b66014c03b864f0daa392422b87330be6227a399c0770e66413475d86231d5a14a438dc043191d17d603b864f061a432440288351152233c82685f50ea919fe3d38e9f04123ac4000836b1d1606840528db300a601dc32783f30ce61f743ed8835111621444548803084a1ccc82690ab0cfe08c41178ebb0c3a188c75b86e7061a0a24368871b1d5a05f475c85d70a5243742b983df0c123f4c3cb47a79d6200041b58e8b041a0cac0378f9b046e19ac14f8eb91c9212e45d5471b8aea15c4294846c8db30cac1b7436b814a3af475880011b66014c1f990850a7a212446987d7031a02045118025034e39e2052ceb1000236cc02980770c9e02940d0832f0db2199c3c587671ef63afc307871b1d76188482688a1113e228c46a88d3119222fc3fe88e70fb23a7c104822f05121b9437386ff1d6e1db43d3873107c20daa3ecc2a1047d1b6600087d9065e17741ef81a10f320fb41b746d580d206467c090e8814b3ac40008db31d16029474f8191031a17c61048db300a601dc32783f301020084014802500463ab473c852b191e228444f88d511a620fc3fe90491d6a08bc7248289206106461048db300a601dc32783f30fba1f6c41a888b10a222a4401842520de08bc18681910cce3dec36a904c83230a2403b864f1d720a2c3688e490cf61874310861f0c463aec75b8ead0a52434406380e2814b3a2c7588d3d041a0cb4337823d04720f7403582a11c923ae425c8ba7171e054c0ea8b2a800317c474f8ea51b66014c00087db014a222c75e88030cb100067528db303323a942f88e9f00023a2c6d9805300ee193c36c819100d220f472485f391a641220c8cdb300a60fcc36c8081000a3ad401140a5841201dc32783f30fba1f6c41a888b10a222a44018425045e0a24855867f1d6e1b9c3688eb90cce4372000cdb300a601dc32783f303223fa418780a50042000401187ff100a200446a8835116220fc42887e71d6a10940aa81cd019e3f622f8cea51b66014c03b864f07e617cc2998427109e212444588d3114e1f5c4638ebd209a17c445948c780ee193c1f98db300a617cc2998427109a22c43f3884911a61f5c42588d5107e083475285550cde3a2c0c8908f01020c3401080231d6a08f22f9cea51b66014c7bc8e8b00de17cc75e88c7041a01dc32788511152233c7af904d046e17d418687549ef33a946d981911ef23af429e8bb09ef308346d9805307e619bc7bc88350fba02040108029004a008c7568e790a56323c450889f11aa234c41f88491d6a3d7c11d4f798cde083403b864f10a222a47af823b00d639248818eb9215619fc75b86e721b922ce745806f1165231e41a87dd1167066436cc053118d17ce03b864f047e0a2414f82a11ebe392475c884f0972222c45388b3209a17cc36c423f80de083419d823e9ebf0a7c1508e4922063ae275acdb300ee003c85690af02a1323e1fc80770c9e4134855861d1ff63ada62dc8a9119e3e3a415c20d1055231e84e8080886319b41fd8430916b012c0288f5f1d3d22be038842a913b014444e820d1d3d10c6039843090f721ec4688882913b01440278e9f1d1620ae1958f588e67188482646d78cde437a36ac6211d751b4e73c802503260202345c76d19b117ee32680268a3f147c2cd455987f601c42ac842e885b016c835408f87f610b203bc08f1d6a198c03b843307f617ec216c067085917ee6d9808f0daa023c03b84331ef23ad2188c7050d11023e75a83111b661a0404783111b66019474f80631d163a941878eb1011e0c446d980651d3e197410480611c92012c03b84331d6a1a3437387050e163ae475b828b0d2208cc45a86d68623023c0258eb100ee10cc75a84391d5a42f44158ebb1cf2421c33286611d3e3af418885fb1d490c460cb82d90621189e316850f0e650c4612383111f821962047ceb1011e01dc21985fb1d5a10e48628db28bf73ad403b84330d1a1c1475c870b1d6e1a4432a86e707e60fe431b868b0c1219943308f9f1d3e3af475d8209219a189c46385fb0846227436988c9115d1f660d087d8811f3ac46478ea500ee10cc75a8f851b661a3438987050e16) (q (ReplayFast.packedGroup 6 0xf4231907e831b1c74310864f07e600cc2878409108a222c466875482533ac40128001035201dc32783f30252109c53c884f0a9e15544458ebd119a06341b7830d0ead06361f683e50f2d04a603b800121223ab43118eb10c9e00940468e9f031a19dc37381a91cf2018c1048533047a0c34197832706463af429a8539030208cc0ec8a7d0ae2076c75f87970f4a177452b8a1b02f60fa40f381291409076e1f687bd0e7e0dc20ecca6f0dce34f43688eb90baa1e5c1f68ff11c92076c06b8a1a83031b9c01980770c46193c1f980011a7a34fc69d87ff100a235441a883f10a2101c204842508f211c428681810b0a38244438483112a3adc470863b03b21dfc75f86930dd63ae211ec0630675063603b8001035239e48488ead0066188c031864f07e634f4450889f11aa234c41f8849080e102421384790a1214cc2b8818d064e0c8c0c08e09037628142dc81c483b31cac3ce87790ede2a120c6c8fd1202289c1b6836f149605f40bf83ab045a175c00481d914710236000802500ca3ac403b81a9031a10cc21b808d007a3ab20c6c0251cf23ac40008065009e3af410683f308523a2c080853d210a213445887e702b20c3411b823d0cd600040d4818d14f110a600081a900ca013c106832b046e08f4335835d0a9e3e8220fc71d0ea50d76000833b82fe0024043418d8bb23e82085c6930c3500967528e7900ee3ac40008025086610dc75690911d76042c0cf8e8b031a3a7c14ec249217d0636000803d02b70194045410b9cf23a9400080771d6210dc75690911d760b641838a46804b3a9473c80771d62193c0008d3f1a760094745819f02163ab4311815b1d3e09240c6904d00660fcc450889f11aa234c41f8849080e102421384250a1a142c2e684710b0a21ec2a1418d849219640c4cfe30cf9056e73c8001004a3a2c0cf810b1d5a00cc03b862300c63ac432783f31a7a0cec724815b0312212c427854f11aa222c41f88a7080e102433b84790a1e3aec0c686e7041a000403180771a7a08f411b85fd0c0e19ac14e8eb903b61ba47b4877f1d6d0cee0008063047f0a7c118c087000e03820c4c03300ee188c00080630c9e0fcc69e815b1096213c46a888b107e229c20384090cee11e42878ebb0312063619b83311136060681b818083131b9c106800100c601dc69e823d046e05fc2fe86070cd60a740848eb90efe1ba475b415b841a3d7c881823b0cd63ae2085c0012122118c51e40259d4a39e475880010202056c75e80251d3e0194085402580ee0924012410b9d6219bc085415b87e64252085c20d047a08ec186829f1ebe392442681cf11621f9c0aa40ffa13e19ea012c0770002115c85f88051d7620d484888a91d5a188c826400180ee36cc00082531d4a0094029889d1d6100960008db300ee092c74f802500e60834338875a804b01dc6d9800104963a7c10682531d4a042c6d9818d00ee3ac432783f31b6610fc0128533084e212c46a883f01fe36cc03b80011d62193c1f9843f004a14cc213884d11621f9c1258e9f214a14cc106829f046e0c34882815a81ff01dc6d98001049603fc74f410b9d160cac0378237053e440207fc00500d63ad43294025804a01dc6d9800104963a7c037820d04a63a9419590e7046d0296106832d0cde08e2012cdb300ee00041258e9f08b63a2c6d9818d1b6601dc00082531d4a009473c81a71d620fcc21f824b1d3e013c75e9085109a22c43f3853d041a19cc69e88f714b611b42958047014a08ec11b85fd061a10840ac80ff003e0504065c5c30d99029675880771b6600041258e9f053e0a847248eb9097229aa012c0771b6600041258e9f08b636cc0c48101004a01dc758843f0c9e0fcc000824b1d3e08341298ea5009e3af4842853d1096213484488d511621f0c3f38159061a08f411b866b053e3ae472484b91372032a027c20d0dad00066d98077000210cc222843f1d5a3ac41fc80a5009601440278e9f1d1619c483b40a59b6601dc00084451d5a0fe421f8eb10866042c2958047083e187430285fd0c7a190475b8ebb085214cc2a885531d7a3a2c32680a50e3a1d6446588b11002229483786791d3e1ba4039835d1d71042e6d9807700021114756843f1d6210cc085855307f222ba085cdb31cf201dc000843f1d6210cc74581010312042c29985511d7a02940ac87e7116220048378f6d1d3d042e03b8db3000210fc75884451d5a10cc118806d217a392475d8621021508c603b8db3000210fc7588433088a3ab41fc842a82a319b4831410b82a203a431e85f71c11013646d886e804f1c842cd810b0a0d008e037820d06763daa000cdb300ee000401185330aa2154c75e8e8b014a009c41a87dd0fd20132052c30d062a43f474f404d831a423a013c64d18b5008e0008db3009a227402680011b6601dc0528e8b047e008c75e864d004e1b4a0c8c209051608ba013c071034201dc7c0830d06563a7c1048231100a20d4454867d004e3e4c2b94023847e00040528e8b00e201346d9866d065e0644011423f800202947458071009a06841fd80770fba1f6c11f883511163a7c454880304121944118830d02fe002433e80270c3a18843118ebb21623ab22f8c3f10811029602680011b6601dc2f880a50bea3a7c32885f31d7a422c4028835115219f401386210c463aec8538eac8be7) (ReplayFast.packedGroup 6 0x1da47dc457d8afa122a2fac7af190117ce2e18f42884f1da43bb421b840e086a10cc207043106f60d681bc880b0fc4202440b87e2102a18dc349063507460d781d0845f0fcc2134209841208ba2c2c3db1e6915663b48f2c8a9f1da43b9454d8ed21dd229dc83b0fdd14e644a88928a6f22544344535912a217a286c8bd10b9142e45e88548a0f234440f442191b6108220dc8db083511de46d8858884b2394212445b91ca208a22bc8b11195000e4698002885f22242c2442b91061612214c8850b09109643f8584884322042c24381905e0e0220ec8310701106e416838080071efc00144198ef218ec84d44098c1e1b12203c1b121d50dae334906c86bf0164881435d834e42ea1a2c05f21910c2e1fd830a8677082c822432987fe3f9a193c05f1fe90c961fe8fa4861b0fe47d342f380e23dda174c1b11e1104360da810c84cb083c132423b841a08ea11cc20d04710b461fe8476838706c40e141c5836207120e5c1b1039508a61058228844f082c11342238416088a112c20b044908de1068236854b0fe420d42a387f2108213cc3fb085d08fe10882d0847b0ffc2834221841608820ebc1b303ad077e0d981de83ab06cc0ea423387f210720eec3f90831076e3368558831b083c13c418787b23eea094c3f91ef903962e08f3a80b7016402f8e40804b127420e400182523ac4012805f1d3e000402d806301ca016411f8e4881cb04a4758802500be3a7c02d800100b23924031829f041a03940b1823682ab057400f412982520fec000805b00c6154c215412988b2000203bc065041a0a7c11d405b8252000402d80651d16017403b8eb08253000402d8065004a01de33884591ee1016e7458e9f00b601da053c0670115016e02d8001004a116486240779d163a7c752830f00ee0924837880111621f9c3fe88d31052016c0128001014e0d0c849835f0252069473c810103da0552094ce9f1d4a0c3c5254111802e02f2085c6691ee1029e22c83fb0aa20d12012c001004a10cc862810a811b18f42fb4025811a39e400081291d16042c0ec8ead0066018c0ed823d041200940c280771d62193c1f98087006e38240888677030e14cc21380a71095061e373800100c6021c01b800b001201dc69e817f064e0c8c0c3818d07da0fa475f83970dde0daa0c6c11d06e1061e70480eb1c91044601983f31142029e46a883f0f8610242038111014e000a094c08d1cf2061c012411d857e1f54160408d800200e40128185023a0234745411d800206340308eb10216076c012818500ee193c04882a311a6227c33b86e7023a04a41f2836f07aa0afa094ce49039e052c69e81d5202215845b7411d80ee076c758864f021608f4000818d00c20a8c469889f0cee1b9c7248209004a06140a7853d1d7a0474427888b100643041198eb705120aec141889a823b01dc0ed8eb10c9e042c11e8001031a018415188d3113e19dc3738025030a0244724814b220604a475c8ebf023a1bbc75b90dd054a1e440ee9011205616e482b42a39c9208f4104802500ee3ac432783f30ffa21242138425029e42d20c7c3d511b1063600080390545047603b864f07e618242fe86670d5a0632085c0251d4a042c21990f100023a940c2811d031d042e11e8ea5004a3ac408590f0847b009403b8eb100023a7c032823d086610dc7568001030a00f4044423d9d3e08f40008e7900720194151c025030a021a0c7c18f1d1508f674f802500ee3ac4327823d0546213c44588a71d3e061403b81db0cee0ba475f83ed0db2061c74542e9841a000403b86eb1d720a847f242a38002060475e8065004a061403b8eb10c9e0fcc21390850a663a2c195835c847b00940ca8ea483b7000403b86210c463aec8488eac830301940274129a2061e2c75c411f906a2012069c24908ad009600080251d62069406984330121047601c8d28823711d425740d381a600040d2803900ee193c47d811b1d3e042c752811d1d16021c0308e49023e0dbc1b8830d058e0bcc85980770c9e0fcc69e8425210a440c0688ebd1d7228e419482a2823f39247458d3d07ca435208ec001034a00e4046411b800201940d290f68217034c00081a500ee193c124867d113e234c3fe84571d16018c081906481a7000403b861d0c460ba2046c063010d0096000808d0866431401240939fc619ea046c001004a06a40468e9f1cf23ac41f9807702523a2c0808a5d08c63ab4311803301a6024c75d850f081229d441e88430ace234c4588a7d0fca1f8c08e811f05a60db418681e702a9034e03b81010c9e0fcc21390891096213446a88b10fc21f9c7864093800206a452e84631d5a00cc03b862311fa2404080864f0a7a3af438f81db061a046c75f80930cee1bac3778eb91d6e199c31d810a8127082403b864f07e60004450889f11aa234c3e187e50ffa2124001815504661094069828901260184724411b8a7a3af400081a900ee076c1948325061a14ec29b8a5d08c63ab401986230412193c1f68a5706e20b4c08d86770dce06041198289057d046e08088a1113e235446987e10fca046c0f2815483b714cc1b78a4b1ef60fb40a98667018e286a0c6cebd1d761c7429e854d210904a67588e79004a00040d480770c9e0fcc0948ebb0c42076475680330a1e102441e88d31092109c299823d061a0cbc0c68ebc83b3)))) (q (q (ReplayFast.packedGroup 6 0x3ae62dc83af1e060f4c3d98eb7834e0fba75ac3ab06ce0fba759c06b046d0a3e12c822d051d3a6e0ed8755067d39c674d81cf1ce12e9e5d388dc85bf141c16f4eb187a63ab63d683ee903b04b40e142938c7e089206bc0d7052620742604ea5874a22f4396853b11c634f274fc63b10f721ec3634e8b8f721e1a73cc5ad0a99041e0838e538e4a08f2727d0510a99393652e81e916ad39263d98fda9c8f01bc11b49b9873e0b141a5821505ba203413948198c7e088a20ec22d079206bc1c0841d104a20644dc4e45904a0e0271ec22d0519382627785b5209536ce321863f0f1134fe12c82709a7b1aac2d684269a770ef43c34d298b5a17da64ec3bd038d323e13882e1101b141c4064c818e5a232a62dc471091130862e985ee975714b42b94ba790e214525c7c23520712c861d1872d0a9d234e1dd88d294f716442574a5b8c7a43d251ec5b905d23c0c01f80b10242007a465c3a31196153a469c5b711a5288e335823891a71ed446949b9862e073c14648fb89160f4c2ea87970cce3dea47bc3ad0f5a239e7a685c505061e1a472c12d06090c66116831891b707bc64948d988e2130246ac1e315e522c630088b0904f206441348d38d761e1a468c8e10a72178a467c5d71e492336336906c91973d2417048c9a172199c87f413b82763c0a463c6ab1641230e43885108a3b14742cd48bf8b721f6206ac2c501a922f61cf85a7015e21ae08c81bc903b207443548b58a6a2382459c643044522c630786c2915f011411048a98c72088a453c5b91ea522965f18c9d015e2c1a451c223044217f4002823a913b16e40e4489b80e23dca44ac3cd06ca0fba449c639111700ec11241c1807e051c0d881c10b3522260348f1a910f041411f4885883620541494883a102229c82648818baa1e5a43fc06d02150c46287831088531f3c214487b8c1e1d1a437c2d3034e050a434c60921fd217e02082248c6f191431b47038e06418242ec5db1e311c8e391823e90b329b42658a7a90ab21e429f485180860a92427c09b06491a6e34d8264909b183c2ff874690931894325867c908f0a7c15d484585f2089a31bc04921e9117e295830c81ff192c37684b501fd009631b845f004914be023852e804b010c0124843891220fe28684288c5f0b5c317483b8c623f32317c62f043120d6239869c8cc7198c3444831858e0d02416c715105920be144811e905b119c34648298ce208ea13ac275072d03fe07f8ff2904700cc16a8218903f21c421547c9806a10dc3e48218900b057c08648038c7208923f7c7f5114219ea3e4c7f5114241323e1c8470f9208623c8c645044d1d6e32282248cab09f4112464f80760882293c6251185119601e84650115147e450867c896704b41da84ad8b863c0a231c2a720611166256858b096505663e1834480bb149c28f405b80b601943f7805d1ec2391a02ec7ef00b60564000845900ca10cc2358463033e392c7228e3f0c9e188c02e87591c9e1d6c376879088b31fbc02d806502b210cc0008087007a00dc7228def0eb2393c22c846b1c95116632a86ed0c4611641a2427b84f61a5c30f47fd82063e1a3edc2c70601098e131861a8cef228433b453d839e14f45b14791a1423fca37dc69b0c3f026413244599ea219da202c65f0c661bec34343278b861f6202dc05b08d60562117c7051fa9056e14482ba80b7056400084590fde39047258e4702b6016c2318e450c4610cc3b787db006e187c44f8fcb064e08bc3ad84cf1f8e101401985091c7a0694366801100c6050471f81c10a7a394c2b8878b0f22415a3f1c3d9072d187e30f8677209a393437386f304920a0c72a86f11c851f6e68c883d1eb63f2c45083270cee41343ad86e70de6092472a8e4303520fb43ed83710582063c1b747db87da1c1c15f46f187da0b0230fc61f0de219da22cc45902b10c8e191817e8faf19a47b1477f87be18b62ee8f1882b305640484345805e1dfa188c62d0be10a762c885ee82b7194432e8eb282b31fbc3f187d706221f6c01b815b1c7e390400081851c8e069471e81a91c860a747258159219e1d6a0acce43061e38f40808e4700ba0c9c426906702b214f4729866120f60c1c72882d918410a7632e805d0492034c14e83450ffe22647288f5b113e424472280330f7e13347e347d9875e3c0a3d3c3d103a90d1618783448ea70b24086431180020c443f180f30fb10c463ed80370fae00043f78e3f0ea61e9c723863721ea15a40d281a9212238f47218e51060e0b64188875b0ff90c4631b83108ea7061403387530eaa392c72081a50352424471e8e43053a39423fec4e5185d1fbe07980008fd3170c0e247e78b2a12aa3f2c5d703ad14be2978f228fc7019c7b947e188ea02823eecb4d06962d1a3edc76f00011f6672384351c891f5e000907f006e1dba3e1cf510f7f188c33d47a79c9610ec7234345864e42dc1a2477f88fa3f1a08fc11f064d1dde389868c8eeb175c78c47738b7207123b7c0f301f237ba3adc4b7096a393a08fc851023e08223acc2a10cd608ea3aac67104f11d4e3318278804f3ccc013473380a241c238dc1b1209d1b663b48fb68daf0e9c82946d5841a3dba369c3a71e5d00961fc80248d9b00dc04346ad80c2021a33fc1a720d10c4632f83108cb70fe484b465987c2416a329c2071f3917ee100901e8bef) (q (ReplayFast.packedGroup 6 0x3d82344c70b0cca1a22040c05b1a362c9c4228d430102353202dcd1b164e211402d8d4308d635326b5c1b703660a7c06e405b964e346c0d881b308d611a46878d6b200e159402d4d6b88d211ac2b0805b80b6093c69080f31ad135962a98fbc9a3721140db81b31aca3c4468d4d65908a06c40db80eb1a1200dc14180bc9abb18fc142822483cf079c0f281f11239079e48781e7131934be0d881b31a5d354649a890503fa250a6a6cd410482352a6a1cd43049e09246994d439a6e09146a3484583522112697cd2f126a07e44824d2f83c607b44874d2b893e4012688cd1101d6348248dc91b03c624fa691c9d71a27248c0f3894499e73fd46b14b27807601424abc70b0c661b1a331c70b0c66198a422c5930b1a024483383ed20ae03da417c1b5036e4112340c3890b1a1b24363863b0f090c3e0da81b70c22184c00f40f7836206cc80340818e161a32029c6670dc9014613f8292804b01446b580250d0220bc6b28053061e357407b8d43006a009421980511ad6119c6b78251108a02040c28883836206cc816484581ee350c01280511ad6119c6b78251105e35941878d5d0c6210cc441482f804a01442298d6a81ef03dc01d8cf3008203d468940f7804a01446b580f70d0311a467944658c86211207bc0f501ee344a187c0511ad61174012c0511ad600947e0830f1a4601b40308d6519e610fc232430f861e35740288d6b08aa03ac689430f836623540288d6b061e33cc2228465905a35ba187c401004a01446b585990b1a0184032806700c6348c6b284371ade0c3c69584b10e2a13d2187cd2f039e35341c783930366350c3408d51067a09041878b26804b00946898f4f01d6348a012c0251ade01446b581b308aa3574232803719e6111446a4465804a35bc0288d6b08ca35940858d730c960fec22a8d5d0c4606d40d881b71f0602f4076801f0616099c6a6820b1a46350c02b828b006a09147904465804a35bc0d9846511a91156021845488cb01446b5843f086e33cc6ae803708ab1274802402580a235ac0d9845508ca3594679802500a235ac2328cf31a263d3c0748d22804b00946ae843911a911962cc858d089e1c5423284b109e9014602880f31a4503b60da81b7041a01cc00f40519f76350c0768d13098e16642c681b70366418c133882f00da255c06e8d5d09520a24153829f006a18c48028d731a9a00dc32b8cf304860144790cf21042d20be7dd8d431e9e0184679806b1a9a090c0d9882f20cb0a9c071482f9aca197402f8f4f00c233cc21e81b31ae612d441780e292af03b4689804307f2131c8318fbb1a8606d40db81b300da037400f8f83054e0a7c1598d731a9a434c6b782450dda255a831c599036216340db80c3017a010c2544fbb81da344c695c04101ef06c40db827d017903b607680f719e5343e14f8d0e81db03b48328d229a3b01bc19582369a1f06dc0d98d0e834706dc0d98d1d03460a7c687c06b01cd068e388870f0e163474831858d0b2617bc0d881b3200e2a440d180f920ca336a0d1c1b1036e06cc6878d691a9233bc03081a301ba34ac15981bb1f762ac41228000a0cf06c40d989eca0cb01847a7506381f603d4687506199de03e466d505b8b620ea42a64d1d8e22416c68780eb1a39416e07980f919fd20a6039882881e3416c07880e901da33ba078ccdb01e2343a82dccdd19fe03dc68e5053836a06c4841504f99da10ec7f48fdb19dd2e061878b80a0933fa467846898c661a22686c65d0859342e6858d11086e3432822c6030c0a007a3f7c6250fdd407e21d84411aa53eee01d8fba9ed3045c7b44ffb836a06dc1fc803d003d3fd621a8d5a85ef06d40d8804505ee069c09f4fe588ba3f927f8c6650d0d3c86790820885ff011417f4fe999da10dc6754fe79fce11142238d569fcf33bc2208cea9fc718f47f14fe58a5207727f1c49b1edd3f6631e8fd89fb718f422e8fd9893608ca7c1c1b5036e3e0a43dc4790a120b4c43d4fd3836a0e3c1c981b302f6060c0d0833e9f8306cc46a47038cbe1c0a69ccd39009200f46714d3999d600ec69c4fbf85e63ef62a883409f7706d40db82250416180c00f447f9f7611fc23d8d0a9f77343c2418d569f7316f41db8fbe9523081454842f985f2088a7dbc6990b353e9e2df809f0b353d667a6803f1e3505ce0b68173003d0bfe17f8f589f4b0fe41fe84a89f3f168462d4f9d8d6e1ac430d47398e721cf430d4f9b87ae176c0ba8fb49f2718242fe87469f1f0f5c0b181d49f0b176c0b281d69f0312f47bec7cf10f93de62ed81651f6909ce05b81ca84df09cc1ba826e952307ec0f78a90921b07ec4864f779dd2378421c8ef09edf1bf48714f698b521cb42138fdd1ed13db61de87849ed715242cd4f6989fe145269dc5c51a753c6e2e28f1a9ebf04b41834f499e920b923a4c63b0d8a183c3a44f598c8608a2797c5c51e5d3c7e0978406903b0ed440e45f78b4223442fb48d591aa3c7a7a8c7af1e871b7c79dc3dd0f313cd62dc8f2a9e5f04b478d4f2d8b6e17543d585ee9e370ef47814f0d877a3d3424f8faa9e130f4c3d98eb49d1716dc745480d901a09aa75fc66f04713af605181c291b7096436b42e18e5a0b8246acb5711aa236a726c3cf057523567268b571d72235247dc7b3076216dc3c28ebd0ac623ea75ec3b10f72225275dc3b10f0d) (ReplayFast.packedGroup 6 0x33e43108f5b01ee024c6718225023f0084022811e862b009467a840519e2042c7ad81890d9203dc3bc82d799fa1bac5dc42178042011c10c82db19bd062624d8844821722842028cf10c9603dc01281b3086233e47c88cfd0bda106433888d481e31014678864b01ee009430e863d0c7e18ec6758ce319f2147c049c0350f86337c0d88f5b0fea17c431782190a1221bc6744057880a33c407b802503621a4c02b8cfb0c9a024c078810b031233e4310871d0cfa22847ad87f5200200b47f18ceb0ca61b247b7876b0c7e1cbc3988ce30a12143c16982d719be050c0d38ce8831303dc012863b0ef21b14361826704fe11e424d8ce3042e33aa085c0f101261014678805719f61934012869301ee042c31d87790d8a09fc016852719c5042e078840519e2015c67d864d004a1a4c07b81b503620e4c2cb81b719f21ca4310871d0cfa22843fa9001005a042c0c483f90c7a1fe430d86c70d8a3dfc005840d0ed6338c39882d305b6051c66f418999e233ec32686210cfa227c44c88a11eb633bc675846d068a0fec66d818901da339c8458ce100e2154c7e94189804200fc08fc31119bd042e7e080f180ae0094349840519e210cc08f887f02163f9c04680f0821700942028cf10d26015c08f843319f6193407b846702160a24150906d009601c4673853304123384400831508ae1d5a08fc3930b2e33b47f4904f08760fe431e800b19de186c24d8fe50e51024e02b8593071e1e5a02bc83b023e113408f883b080a33c4675862300ae1544677843301ee009422a90dd0f163d8c673828919fa012c32886f30126082202bc11f107610cc2028cf101ee0094233828905420a9c6738cdd0ca2015c0c48208823f20ec21980250d26101467880f719da1e2c22a90dd19ce0a9c08f865d19ba12dc3f9883d19de00b47f18681108b33ac329c479093e19940178cda805b101467880f7004a099c141827f19b6338c0168652823f03dc14482a1023e339a41dc78b004a1a4c2028cf11f8220ec0a8c3fb02a120ee7f4863d07f233b41c4858d209e10ec0058cef0292126c3614405880a20ec33090d7004920ee2c9838f0f3510162028024842f18c410b482da03e358421b8d56904706c40db82850179047e02f811e842f00d410b47c386220b6c3e1465d8cba017c44c8ff904111fe600a8ff6842f3f343fc8216823f197408f47c78c62208a378c0051e9d19963118fcc8897112c7ec44678d2619a437e86e486bf01046ae420d808a01420dfc04900a103de02780248103343c66e405b80b6020441d405b99d20834678404f80b616642c6804f01ee0d7c31f805104fe010402484ab037e114c687846688a7114c6788ce7049233a2233c04f06be0144020805b01e10d7e07b805b03460d7c674820d21b233c21afc05b01ee068c1af90d910750d7e02d80f70346436404041a386be338c673824119d103de027805b01ee119c319870b0d0e19940d1828320c203ec3e341a38c66101438586870cca1a34230839503620e3c0db81b3037e0aec7e482af017a00147ff40f78b320e242c9858d0c7e014413f804105f2012411184ab0de217bc3c286c903460d9c07b46f18e1e1bc2233c53d1a1e119c67780f319b9119e23380f3000209446b447c78002090c6a441bf8e1606fc4ab4689808e414a29ec53d108a33c2313c7c70c4d119e69082511a31115633582a121b9114e344845286bf0d7c12682471a650d7e6a382431a6d013e027882d06be00140358d2b10550d7e416804f08aa119c6b5835f108e09440778d20908f03bc68c483b9a9e094469b408184a60202415c0ef01ea33fa1afc45d0e220e241c783930c7e014413f804506be088c41582c0905b013c22a845d08ce1c4429e805104fe0114160835f08ce14f431f822307120e3c1c9882b860a0fbc20c85ed0ce315ac07b453d8a7a352c1218d408a7b092c1288d3288a7353c1258d4686bf09fc160863f0446014402085990712163417c836707da1e143648f5d01ed013e22a845d08ce1c4402d81b5036216342cb81b319e233ac0278ce7049209146748ce30c7e014413f82f705f2010400282230582337c2988cf919b60d841b381bb0a1e05e452689fe809f1154233805b19e21c44338820d19c633a4027800500d634ac331404f88ba33ac01a845319da10cc0da81b31ad61d640278cdd19ea33ec1af84b910963d6c41d847909ee15b42b0817b0a7a3382338c71100b6014413f8041108e198e66d80eb19b9115602d838f07261154331882d19e234444158ce90492339c33890fd1f7e1d52688c05b000a01cc028884599ce0914671482b83662354331805b19e219d43888395071e042c7a78cdd1056339c1578245057609fc671482b836620ac67081cf16ed20b60d9807f11a911560d988d500fe11523eecd630872356a22ac1b311aa1c4402d81b1105a41246788fdb08aa011c33a8cdb2076337a344c253048e352a106c24f04a6338a040ccf1049a350202dc389071e0e4c0d98845164e346c02d88d5010208340328ffb0d1222b41808d110ce219bc6a68711012235ac0cf83410fba359469081cf1a59344659388450102019402d81b311aa1a241068ffb1a3601dc8768d431a9a1c442278d111acb06cc1278675197e34640678b769a9b33cc127901f000133ce6798d689a8701941c783931aca))) (q (q (ReplayFast.packedGroup 6 0x1654254435d8d4a39e21a2c40f0c8d0cee1c8828686470a1c12d82be863f02b4138431d8a6a204218ac3b51e05047e085811e862306c47d3430b8c621f22065c00701950be62e38f3085ef20b467942f387463da2177c4cb1f3d00ae0158fe885af0ed447242a38776239a145c10906450a1632182f884ff16a4590421987623ac2019c0330621085e1d38d3c827716fc09d420987a21dd2103c1b10be506fe0d9858483230ebc0e340598c7e016201ac2ef0069062e024875a83130ec474541598b8a3db2039c0730ea90536024833a823f177406380931e4a199c3b3410b87a23de207fc1c91eb20302078cf030392025c7b240ed8baa4172073c3b91479034e3d88fb2812b175c3dd85ee812717741ef8796811b058c1eb833c81031b047d5405f87be075202cc041050a08a202bc4930942166a02ac31f06f20c72028c5cd09fe3e042a04035820a1c8a016c14d029e2d32015c43f088a354a010c38f0b261e62001c02500061bfc1c785930e1e1e62001c40519e203dc01280030c92182c0158ced00420014025904f005a4134450889f006a22647e58cef1fe603fc25b8cf519ba19ac333806919ce33ec8458ce0805b101467880250c46189467581bf19c500860158ced0006181c2fe840519e200947c1802100a201542198fe9086e011c24d8d3919be1b1c36181dd1fca00b43b5850919f21fdc16d88c10e6901562028cf100063e0c02880210c9203dc01a851e80a3188c3128d38806b000c30385fd080a33c40128f5b0fea062401686c6804333bc0158ced080a33c421d805100063e0c01a802080a3017c02c808119cd00d60db81b3096a12dc67a803519b90086010802b19da000c30385fd0c92101467880f7004a06c47f9884b1eb61fd401686c708f219946758d39008e104420a86250432337c5788119191100d615380e68057000c334838f0b2619b43cd4003880a33c42c9838f00ae33d40498433005633ac7f3904907e20c2c66e82f319c2000c6718207006a0144046805504f215443cd405580aa1014678864b01ee00940d881b7000a01cc1ae8ce719be0a2c08082090ffe1fd43e2802d012a336c24f80c4811b024c202802b209233c47f382f319c210cc1858cdd00ae33d407b8395071e0e4c674808d00e6339c157833d05162e02046cce900a200ac675800319c600d40498405209233c47f382f30c4610cc02b8cf50c9603dc012838f072609e42a8834101a61fcc44f802d0f8e086433c8cdf05a61bac296808d0e91034e2028cf1012600ac82484331fce0bcc670830b19ba015444c80d3021501460158ceb0006338c01a8093086610146788fe720920c2c66e82f319c2015402b8cf50c9603dc67c805119d218bc3f98899118a034c67380730eaa14cc2a88cfb0e3a3b42028ccf9005633ac0018ce3006a024c219840519e23f9c824830b19ba0bcc67080550c46015c67a864b01ee01440d380f101da0dc41f682d681db0fec169813d043203b43f98ce711320642078c64b036a06c40a08143000a0b4c13c82190a6615443f98cfb118a107a028ccf919c633ac1c4858d0726165c66f85310612143c16d8b888007024c219840519e200ac7f390490616337467582f319c2015431183f101ee00940d8858d0b2e09fc0788cf9023e0bdc028835f19be14c40108cdb0a1e040404a8b7d155e254c00180af107a102a08fc0f1004a09fc31f838907260834182822281e3009413f863f01261014015904919e23f9c1798ce10866015c67a864b01ee0e3c1c982ff19be03c413c85330aa20be46748341085a042e87e8ce681e3009413f82ff19be18fc0498405005641246788fe705e63384219830b19ba015c67a864b01ee001403984650452339c67482d30516062c7e1402b812610cc2028cf1036a06dc01586250c42338c67c90bd1efd00ae0498433080a33c40158cf901e233bc21d8ced217a3dc2078c025005633e431e849b1fc902363bc8cfc8057024c2198025011a336c200805719ea101467880f707120e4c395802b1a72011c024821719be0c243fa82db114203c4677849b02161bac67e85ed09f5042e0d881bb15ad03c632586ed0cf100ae0498433004a023466d83f9080a33c402b8cf50c9603dc8278a5b089633bc376852b19be00ac0df8cdf01da339c39581b507120e4c0db8ce306120b6c4be8219003e1fcc025806d11320562049c40519e2015c67a864b01ee00940da81b1036e03c467786ed062a0a8c67c86210cf622843fa809319d60fe431e811f19c603fc10b801f061e247c4b3810b0d8d03fe376864b0cf6227c44c8005009603fc67680ed00da339c0acc19119b9047e0df80248127101467880f70dda192c310867b11423d6c012809302b2338c66d811f10450a8e2028cf119ea192c67786ed062a03dc1518ceb02b21efc66d88a11eb61fd4218834519c510c60d881b705fe010466f80c5006611e47e34345880a33c431180250c7603dc01a8fc70be221ec10c42a3804a18ec2028cf119ea192c67786ed062a03dc29482a317350c562028cf101ee009413f802d0fde338a151ccef19ea06c42268ced096a2f8c583810b03620a8c452804319b5042e25280a919b503c602b8cf5004a03c413f802d19c61fd42028cf101ee228442440f180ae33d408580f103660c541a28ceb08ba23521a2c40519e2) (ReplayFast.packedGroup 6 0x3ed43a686cf0192052c1978885146e3ad43bc4a379a9e28dc02ac22d0522209c02a47799ad6024c1d683d307de17747da832f018e06cc1588d730ef1289639681191b55221604983ad07a60fbc2ee8fb5065e1dfc06480c70d9e0ac45128b9115622e147268eb51cc206b41e38bb71716095c3b483a9058a221266ec00719b91de63bc80529cf3001c00280de9cc30f4c0d982f5023d39361e987971f66199c1d681b31f6a042c08f8f8d0e4e3f143c14e43802e004406e44a19e6612842cd4ddb869631726e1ccf3057d36ee72b8e43048a39826d7c23f072d367610a8bee9ae704246b7c727047d35ae6b28d5c9ad313dc7174d6599e60aea435c3a110d5350e78d81211a863e3a435c5ab10d5358e11b849f00de06aa6b0c2151769357658d81e316e5356e0d681af1535355e0f68b729a8f170c0958d4695d72bac0fc81ed15352bae57581e316a51f2e3e58fd09aa741441374a25944a07cc5584a37959607cc51b4d4f95c207cc52446658bb619921aac35518fd35361228de0829b22cc40c9059029a22bc67c4d4b9c9a0fba6a4c8b310321e0a400c64b10022fc26a3c0b70389350e7ac86528cbb164432e441b84b20e7c20d4d418746109a69ec25917dd33b63258caf17e21aa466a464b99da1a943254ced99da2fb2040c3bb01011ace1dd8396881b11cc029437d8b7612c420684ae851b0f7c0d98f410d661e1a115c37d058608ac1464d39802e0044070440d881a13e2472c8b5083d1ace35988e49a6f16ec2cd84950a6103561e380d49a5b31fc6968c5c9a670e8c1ae4d2d869230ea1c0c2a708ad0b7e16f83808e531ca45a94d2b8d3e3aea68dc50707011a6e15382bc85570aac34d46719e0a014a11dc7b10f8502367c781630476023214ac67111bd0a4614a837b052134660ae823e8f2301243c84c4380c2038260ccc1918260d546214c1986960d3c60c4d11876e254c1f74cfd8f521f0a655c73f026a32ac67e444d8dc21132138c39b04e132ae1af83068ff3326c3fc8caa9a1f003c00280c099ff006c00680bc99fb0edc39f8cfb8b7a1e22679ccf30efd33e62dd84b10b2a14c267acf8f053e0232679c2a7018d33c61da885f825a217c40e4ced8d5632aa675c26101661f82674c6390c6a0c1a673c0cf19751be633a84e70df12e3e0b88b8e99c719bc3b34ce18602322411242a9855240e2303c6070d89337e01f8041060d19ae33590ec88cb119463f4cdd800a03824a9c95302b11a6e04e869a8fff17140d88d3b11ca1a4c06342738b860ed4139462f9f661e5430786070ffd08ae115833c819704ec1da81b10b8612cc10380cb0c5e0c5242fcc8910be0c0265ccd2920a22e6a644c3010c860c125f1c3a704e24144213440b858e102a136c303072e084c12b826c973702b4355826e85af0b5c1c58eb4868309641a04b81868232b25bec5c10d721e22590c63f1e9505e6034817895e309641354a7b87a61ec475a4a4d8f6e0fba51ec76708ad25f61e88f1892cf16ec2544341874e085c828831e847708ec1a049579b7636bc1278dc290971774799465f8cbe212a4a9c2fb1e35247e13e830091cf059c5c748e58126031c2ee86670fed2316006801d028123061e883ee91570e2c1f740a18b2202c405048a58046115a450c4371bb5227e163833c9133138c244482d905a367243dcfb500d23c6209bc3b3026e02d40e146cd810e1b3401c81c290df3f54343884b8cc21e6a357c03701111a4634888ab0d5d08ee337806b0475211e0308847010d2126030808b108f001c06e484585d60e5a41dc2c9072d20b66cd876d1b31097686e825c84630184118482387a60fba408ca231d7e1e52340c5dd0d0111962328cd68cab17741ef865486770ecc19d830090031aa465747ff8bb21d9a3fcc4cf19711fde79981488feb19bc22b47ef8d723eaa3eac6cf0e9a115a3e4c1a11f691f1e2c4859509611f1610886468f871b7c06347bf8b0e29ea3bcc25f072d05560b081548eb7018404547578d4e09641364755833a3ed2316c3df019218b23a4c4d3084612f239ac1b505921f52329c0db0ca51cc62aa85708e5f34a445a842c84e704dc1394729819e31c238ec6eb10391bce1168bb48ddb40bc002901c8dd73c6404b84b68dab01bc11d46c18bba3c92340c3970cfb3c6404e84b68cf71d041824679824e04dc00f46718156143420f46698e1e12ba216c5ad0d5610b2332c1731f69197623a84b68cab1b54035862c872b17f4872426387220e1c1ca82628ca7036400f46518b521532326c2cb0e51189e31380328c971a9c5ed46498962117425746478592007a318c13b18ed10c63b184308c5f049c00f45f39e0617cc0e442639e82098c1cb46258082200a310c0412085187603590ec8be700fc06045f183923c0c01f901c8b0b30342c28bb48b2f0b2c1cb4585845a31722a8c6010bfa1d9a29ac33b0611149e03786d48a3f147c60280cf1675147e06680d116c912de7da8f1900d20382173c08708d909d61d982e704e912d600b817e89431c9430d449f80ca08da24dc09d04c9119e173839688cb1e8466944578bba0f7c3cd44558b521a9c2a6444d8dc6186a225c2e7050d10c63af861a81e316fc078442d815a107e2678c5a863f1aac18f440f8d9e1bd2205c3d7072d1016020865482770ed409d438f8d4a138c78a835c86e3)) (q (ReplayFast.packedGroup 6 0x16ec09a853081ff17141de8d3b0fde03fa68dc3bb0d761e0a07fc6bb01fd316e2668c5a85bb346c16e4f83877a072a7c0c01d002a0cbc86d4f7f8c1618543b38f7187be3de27b7c5bd0a611f7e1d187df04fd3db60d885c51e650cf61638361079a0cf248ec4cb0bed07de0fb88eb040224727b4c8ef126a07d447641f7920207dc4ed4d6b8612069c18149c18e12031a255cd6b120912a626b89c08507184430183fd07f212a425582830d8927ae3d189ea837b120c28781bc9cef03843bf49a5932626760fc892691df267447781e1121d26760f581e511d526664cc899d0c22180c4d286c30d4a00947804df98b6e0ff41ff8e769b3303ac0778d889057366407a8df88cc73d3c41586629eb706c42dc8f009cef06cc7ad4e3b9c7603ac73b496b9ed226bc355896a9ed31a94353896290bb0f4442e4f6183f207b44824f5b8bae166a7a5c3db1ef128f62c38f0282cb182c30a816514793cee2da8fa4914311144504f3187b63ed22f3c5eb0bce3cca3f5c7eb10e2144a790c4cf13813c062ea8f3292cf16544b34b898cce1bfc86e4aaf822e044c5574aa797122a9c08a8a1e9d0f0e9c35385a30a9935461d780f0805f18a4017468b965e19d45bb41e783ce354233bcbb519a619d464946278b6e3a1a311c6ef0d1517e67808cd28673021c04581a90ad6069419c40338c4600cc3138f5b0bf219da017c02f1e413ca60f78a1c88d311a40d280909e43120c7e64f1583da078c5764aeb95222baa788c55311353a1e1d88e86913f019444f414182823ad40a34ee1875e070a3f3c5bb0fce14c2764c5d707a23ed2758c0610111189613e86249d4f16ec2584ea18482370254ec1fb15393a761d682ba9d3734ac2274db79d3636dc6e882411b893a6e74d824d048e3a8a74dcea904863b2a74cc2b10dc93a2e1d887828ccb0f443324e878f721e12225c3b30722112a72fc3db0bba1dfc7da815d0ca5396635c87a90f0138fe1d887b70fdd36c61a483e28e770f743ca46bd8d7a1cec3c44ba784fe1cb45d347ff8442088c00285fd21d90f261de87fe85af0d9c16b419b8792066a6d5c3af118136760388e9a9ae70e9c2a7480582462012695c00f000a02f2673c25104863b4a024c0490549329e2fe8278802f005c00480c0991317143c44c19813a0e5a205c1b308152f8e66f901c900b1414402462b89ca18aa094c12903ba0c34320830696fb17147a6809701fd18e631a863906050bee17d8b7c8a6b16942d0859f15ed01260248534972b165c3a04b718b8212a25b0c5c309512b960558a88955309645f14a938c7e222a402c2c9100914962d185a50b422c0206ec007000a037228ec5250a39255e10281fb15c9250e10281fb1551076e22b83df03b63ed223fc47f004918f631e81dc913f00ec0454467815a02a454942f185e2119a3f1c2c70fc520064008943113e0914128895692872004129824912ad227e6d8824b1d392006400889f048209344ab489f9d92090c6e748019d4e3a841238db48ff3177c52a45358766010c02385348fe701a4035889e8ef3168c2d08b608c8f0ed40d88f410c8e0e5a394c6090bfa1d0233dd0791ebd18ae2708b9886330f1c18c45858b4616842cf8ca68a3f177c80a44b5860a1c7c19ccc890cf5097627284e1190d086e2e3853e839f003c25a419b8b9e054c0e841578c2a180c3a3411d836635940ef41058316206482c84588203163469580f6809716f439b878480631de40d8825d020a066c16983b5202a40645b889431e5e3ca4259881d025a161c3fc84f7023a11944008e87057e0a0c13b827d04ce02c405a83dd0e6a3cec77e859700023d043cb801f20ca1b8c31587670062012c0b48e6f0a66086c74c81cf0fe6040419c8156823b066c3bc810503620f64163811c833704140cd83dd057d066e082825d0336161460c851f0ef23c2c5b883b903620a8c3fc84f71d620da472f87291dc1161628f87791e1613dc3fc83b904ba04140cd81b1057e0a8c2c284651dc23a2c6738e6e8b0b0d5461d451f820a0b02256c167046a0d0a0cdcb9503da2cb2082c25d07a6041475a9010820b36ac1e98779075e09740d88eb1020a0ac4785851f10221fe427b85851cb104163bc825d1b560aec08285d919ce066a082c3d3075e06c47d9879705360e5c6b780170012041478181c30b8603020cdc77904ba0f4c6d58d7303620ebc7588cd31da20db45da8b73197631746668d9d09b2054c0008e3f09ee066c2564d9d9b3a30ea768d059115e070a758c0e320ca0a647f0901b0f293a2e8328299207a3e626d5cd7306ca36aa3fbc1b10fed39860e387468fef17143fb4e4d8dc61d9a673cce716e5390e6ab8c7e9b8716fc0e44dab84ba40426b9c7791ad70ebc411498d80d205ea400c8010ff213dc3648efc8e531ca40f6898c96e331f40f68b709acb09d41cb498d8f422dd20bcce4302f1250e4a181ed1319353e1ef81b1077a3d043ff425d84ba370a19ac0b50256070a13ac3351ae5097604980c70cce0f7c2ee877903620ebc460877f10f633cc5c28d6504ea09725c2c093075e23041ef85dd1f6a0cbc3bf80c7036235cc1cb82ab206e43cc0e147798ef22bac52a83df0bba024c0638cf30ce1221644280f901f635fa51bc0f51bcd221670c80f51b991de66ae8d6b075a0f4c1f782b1068e024c06385dd0efe) (ReplayFast.packedGroup 6 0x346a8461b801a397a30cc00d0cc9185600687c48c230034323404b801a012a305c00d0cf1055600681548c0700346a1444d801a1132065c00d0195179e006865284c700341314431801a10c2078c00d01e1039e00680e682e700340b94125801a04922bec00d1f3915de0068738895f00347b244ab801a3ff2254c00d0e6d120e006857c829300340a4447d801a186a00fc00d003d0ffe295819d0ff90ff652d84af05490fee27f83f98b522e9a1abc03d05490c061c8838706010ce610a826e8617289c5c68357172d0b9e5578aa685070024839400d85063d6c4ed820500190a0e4ce800c84d321c442d42278baa1e4a101cf1b175605620fec3d90f310036006899281131f24460401b8bba079a006c0890036276c00688ec83ef0d847c441e78f5a3eca0b2c28b072d055e1b38f5e801b003422b85dd1efd04061e98794815f2344743408980361cc44ed404f9c5e03d46f1401d8876111c6ea401b8916003604489db1eb6003200ac5a909fe045c5d3400d8112276c00e800d09de1bfc79d400d809e26cc00e89a5056e02244ed892703fa16cc0fb801d0c06005400683f9003603143828759044a02ac057815708f6079c08040af801a180c11286110d96006c06283f91c5e059405741fd803a022482589da83ef007404489db134a1bfc0c441e79c42383c1228e0682cb05940f382451d5e11f470541e79dda11f471a41659d9e11f470a40af801a006c0628603044a0fec1fc8951120e25544ad894d1d4a02bc71a8e231c160c2c7134157801a180c112800107f204040ab826912c6120c76682451dd1055e70882451c5904064a8895b0d562532044c1650039013e384801d809e007426381011e763cb40444101803a040479089ae8203138c4d940898c22180c36185b50505013e254801d809e0074044810103ce055c305860307f60fe47ad85d503ee0ce42b6868511aa07f42da85e907fe3bcc77584371df107f6006801b017a18620fbc5b71eda0e243c341e79b5e17740808089003a013c006801b03ce3d6c2d98df91f7616d42f480bf118a0ffc7178e850376089a0f3c3df0bba3ed46d785e70b7e3eec0fb410181120074027878f020217ac4ed84ab03fa07ec48741019b5e3ccc0d8802502020ffc3d581e6820306c41734089803a013c30886030d8a02246d7810102af080c4ed41019a5e3db2044c6110c062524363401d8aee04040ab804f0c22180c1fe83f919fe007430a81891eda23ec3638f5d011118560278157020215dc00e89db07a6185443082190bba024c7da811f1f01186630886030d8a0ff41fc8662803b184430186c519fe0ff41fc884b13b6175400e86190cc73ccc25883ff0049186630886030d8a33fc00a801b0b6a17a41ff8e2f01be03ac736401d87a6003400e81410c22180c3628daf0b6a17a41ff8e2f1d0a06ec493457782ae1ecc42589da8203055c080879d0f661eb402786110c061b144ed86cf19fe15dc1ff861903f6248230cc61903f6242a30cc9130c320e9c78b461983f624b21ffc96b13ca25bc35489b682030ffc30c89c502022562044c015001a33fc04486628c33055c02786110c16180c1fd8015001a0fe43628cff0aee212c4ed85b30ad2159c4cc8f0101121a1468580f5209115de1fe83f91d4d0ffe0ab85dd0baa21844ed42e7801a0ff41fc801b017a12c20abc04f0c22180c1fe83f91eb618641738b611f4a1b142ec878f02b21f742b884b302ad0b9e7ad83af07a6013c1fd800d07fe006c17388eb0aee15bc2ec80c1038606740d3855b0f160fba475cf5b036216fc0c88f330bb215d2173c619009e003400d80c1075e182c30183fb07f21a1c173846d034a070a30ccf5b0c323e9427b46198c22182c3728f5b13b60ebc0d883d3003a18542ec85dd0f1e0a6c27b83970c3215c42598895047d18660c88618809f18443058e99009d1cc61008900809f013c7ad84ab0e62013c7ad89db0c22182c4f586e48fbb14b478d47318bba36bc1ef85bf1f6a179e04985dd1f761cc219cc8ef1ed22412015c02b0fb90b9e305860307f6005400683f905cd013e0278926844f17544878d2f1ec207fc2f38fbb11d5013e7b7804f0c22182c37282b10bce33cc0f181f91269013e6eb86110c06013c361860b0dca006c00680bf04b6005430a839307120a1c11383390cc5013e1dd8f6f0b6e1eac7b68787009e25627b7c1fb13b53db62db8f009baf184430586e503f6276c2da8f01056234ba173c68705cd27ae15882028fbb1f7482449c587fa0fe41ff805d0a3a3dba255c78f1eda1ef2101c203095525262e086c491db07bc4a4486183f607bc482484b83f6249a254c9db02ca13a4254461983de23b2255c1ef12690f2621f8dd682cb12ac30c8fbd02ca1ea41e4820282cb12ac7de81650362170c425416593663e9c4e284ab1f7a06c40b2884b9096080a0b2c4ab02ca080e0f8894882cb11c426584ab07be161c2e489eb04061dfc7da80c912023c940b286cf098221842f14fbd895607f60fe89269f77024c7bfcf251efd36be0d9884a89573eec4c981ef0f62184400d82b7056a09940fd84ab11db080447644ab87a6007430a8905095606c41d7836706ca36ba7ddc99307be177400d87b10f8612da7d5c6b91a753e9e2d185a1136d3e960d885c31e653e7e1b083ee922716942d089129f23))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac2b188c510da21cc7ab850b11a21ee44d1844912052346495861b0b6a174c2f78f0d138e252c2e888d0927f24ac2da87d9021e3c2c30d856307e20fdc2d4851310e621c428588dd127e251422488fe928b231446a493f8b5224ac2e988c5098e17bc3ce87bb127e0e9c2a686a713c124fe4b484e712c124b6267899a922b06b448a492b90aa2642489c65f0d09076e3bf887f03b5233679687ab1e1921960218f2290ab244c46283f707e60fd442a89a113861dfc8618f710192052c4e885cd0e9221943e685408d631ebc83688cd0d6124a61dc82e901623c0c05a8646920f0fc41fb827f0e5a3f7a42ac1ed128d1bf621088548d631b74113444987e20fcc03e8448892f1ebc2dc904b036217544838d3b1e9a3e4c31d86b10dfa125c2508226903f207c2894927918a2682192c3250549248e2dc83b905d200fc78148c5918a15b4489c1ff11fd24362d883f107ee144c08a88fe920b013428948c5932223142b688fd83e623fa462c8c5128e186c49248fb8bae16e42f748eb8f720ec41e88ec907de06842b087fc907f20fc24248d187e60fd406784bc918b15b40f488fe83c3173c0f5804d035e0fc41fb84210ed227344ca851303c2043c45f892a9187230c215457b87563fba28bc5170af61462257c5bf095e14c232cc65906151fde35d87a91a7510861fa83f708411ce661d8cc70e5a335a2abc6610d0e1d9c11787130aae1e6218fc3bd16f9051612c842d063a0c7a005c3d307621704005413f803e04fc0a280b11b851cde2d4834b058a32020f3c38b1e89002e00581e68e63002c39b403f801600fa365c00b1189020e00580828cb7002c398414980160522323c00b0e710036005800c81e3002c078461b80161b2a30cc00b0c8d1846005861a8c1b002c30c44a180161282025c00b0095182e005860a8c0b002c3fb415580160552301c00b0c051136005844c8197002c06545e78016179a218c00b086105ce0058172824b002c092457d801615f22bbc00b0aed12be00584ae81cf002c07344d58016196a254c00b0951120e005848288fb002c23e401f8016007a1f3c5871f690dee02e8572842316cc2b9420f8e261c2c69d4019833a1dca009c6a709aa168c78b400b8016004c1f583e711d60dec009800b07ce0fac3dd8d2303663d02009c00b042224a4009837a80170dec302800b124e004e00980190f8639da105c5a311a209fa005c60513ae0814302837b0026006400582b3041d002e4ae860506f61c5c009820b0032261448684d70002002c107c0e10efe249a005c00b041e004c00c83dd129e184410a89708c0b181430688fc8c2f175c48584b68c1b07fc4c74605931e23ec1bd88cf0c1a185c2b1876712250dee1bd89de842306c41d7821086f718141bd89e68c270ca42cd46058c0a184c0fc89230772241447dc1ed12891e4e1ee892c8c0b18141604613931e18161bd879307d624fc4a483ad075e181430986c50016006405e801301c24104018879f1c7607ec47d4949927e1e4c1f58cf2927f1e4c1d7892891d706c47a04793842224140d889288f1317043c4433794463afc3c94331866e0cc41cb46c7947a3ed20e9c60f0d8d05e6034817901c2074c60c442f8b5a11c42174325800a3dca04dc09b09220c92296cf1b0a5a241a450c3bd191108ce11990f509331264246851b0b35065e0cb8a1e90c30024002817e83cb2e5c55981e5165d110622088a08d3b1ea434e469391d61a4a35ec3dd10c107de1e681f68ca7170435e4263871a098a24bc4970ca50de63cf8e8684570de411540498c7a01223a4c5cd0e910c7e1d3831e8eaf0e9c3ab41db8bba076a146c3bb051924d678582c08e6f17641d883d303cf1eb439b81e69263168c5dd491b8dd63c7a487c13b17090846107821111df0f4c1cb437b921e23ac1bd88ef07be249a1bdc37b07a623aa1bdc37b11de246c1bd8d1291df24c447e81ff11dd24c648783bd1262241a477c8ef0f72263a477c98f121e0ef447588a7079e0a8c47782ba9263181430b8f351cc124b62ea8798921f243c494c94503c6248a487c90f06f706cc1bd490f921e263a477c7b511dd249e4938931040a24fa493c1ef03da262a490c1a106dd244e3d78092921f07e4491490b8baa3d42482c1b3120924262e08e58920f1eac0ac490587be3d02480c5c51f050dee1e883b11e8109c646f88e3101e20e4138837b07c523ee49486a7121120ae6cc882a91db06bc2e888ec91df002c00c88d30fde0302476c471108523ae0d883bd1e811a7635888eb0f32161c2c88787070e1a72475c383071a1e1c2c5869c918b10c47cc47618ec242a2444c4cd11b1218636f879a90b313a426b8a6c9097177c425885914c9212e26a84df14c102fe0078005017d1ff61e885d710f63b2410481b3076206243dc83ef02cb06340b247dd858e0d8c18247c58ed216a42104795890a160c289475d87b61dd23acc42309851ce61ed800c8e6f05243cb46cb875e16e444e86cb1e0503c678c887b01e11cc63b0875d08f91b2e764803f04111b0e2ea87b307a61e5a006c5d70eea00347da4083810a020c00f403f812e00fc006469583162a4c22c46938b6e175c1de8f03113a3d643ba8fb5012e00320a4c6670f0e1a4c0a4467980da3dca332c4ff0b8e1502331c7e30ecd194e34a809b05a1003600688888c8f) (q (ReplayFast.packedGroup 6 0x26a4289886d009a219c447854102960b842f1879d040a07bc4c1893705460c7c3d341f18a7e109c02884e11e36043c0978f4d0146121c4e5405187ce07c402884bb0b8e12f41f883f5040a260c2708217035e086c2f185f7111e257c23b83b91d7a121210dc9330f3a19243a680c7130e1b3c28b42178b8e1da4210850b111e1d342f181ef0c91014625d81f11dc206441f384bd0ed2085c25e821b00a20b8626b89a680a301440f7893680a31f642c383f307ea16bc1e88f190296032402889a68437171c77080a30ed20fc41fb83f307ea1384242885710b611dc433842510e2223c33281af0a22178c0a5872b0e5a1e742d782d7125d085e2e380a307e20fdc1f983f513521384242885710ce10942a081af02961fba0f8c3e7097a1da41f883f707ea043c097812d03e2085c05184510b8e086c4d484e1090a215c23b8425111e06bc2f187cf1275086e22885c7075e12f43b483f107ee0fcc289881f10da01341bb837f10ce223c10d866505c2241c2f184e112e90b861f884bd07ee144c43a87d30f3a178444a8487130225d418982e088a307844e489ad090e133c4de41f1825a04bc0f081f1139225ec429879d098a25040d785cf08a107c6097812d094a043c25e85c703e21d5410289888eab171c1f883f707e6144c436804d10ce223c10d874d0c9213842f146498f3a1e8c0498932894b07844d68983135212944ba4217825a04bc08783e70ed2078410b89ad135225d42e38853103e1e740d78b85126d085e096812f021e12f40f083f107ee19244e4897b0a26214c39688710f3a23740188217056e2592324cf530b0e19240f789468c930f443aa43e783c20fc41fb83f3136a277427085c70b421924087812f139a144c243886d014602b4433896d0a820ee40a5820503de07244ca83e7129519260f089dd0c923b84462464983c227742d085c709c20fc41fb83f307ea028c242885710ce15040a5820503de26542d7894a897b07842d185ad135912360f0848d1392169c4d644a58f46214a246c59f0b4226a2228c1e113921f144bd41f1835e07c443144278a7e129443e8427032212ec2288205126511466a384511e3d109e25d887d0b86109c49d8d47040a26247a984518166055486144278976171c43e88c30b46171c2e183f107ee0fcc1fa84b31a8e08142138973125e1f647a9810f016612f44bb44278b46171c29983f107ee0fcc1d188530f8a1cb42f0851110e22374213869f0e8a35b46b38d5f093a123432484511a2e03d467b48c39296273446188c5840a2652461cd470b3e170c1f883f707e60fd43ec8f53021e02cc4e384bd8a26055426b886d0f4e3d5c06484bc90fb07bc25d486393121f144b9485587b6179c0ea48538b52241a3e2c76907e20fdc1fa85a90e5a230a252c53f03c21f143ce8fab00621e747d585c7094a26443d289e0894b1e7469d83f103223c6c7a68f0d021e12944298855103e272a42ac5e11ab1214e2f08d548f8b14fc1f883f710a638fc0c88f1b021e12ec2e389cb0b3e144c026888f0f8a178a40fc3f107ee0fd42cf881e90a707844ec8205132114fe29f88fe8fdf16bc49d43e787a20f9a3e7c79d121e272a3e2c4e909ae26fa005c5dd00151bf61d783d101e111460338ca708a116be1e883e70fb114fe10084ba89930f7c2ee86eb1dc1131606386cf01261d340f083f707e60fd44de85cd0a7e21f43e7862d098912ee0f089d88893430c7a68f1b007e1dfa0f0c92b0dfa142422488c503c2132425d8918890f0fc41fb83f5090d132626485af125512ee75c857283c307843e286fd0b560fc41fb890509751f1649586fd0892045408c88f51e1225e225dc4bb03c21124495848b0d9e132443189bb07e60fd425f85d101921dfc49e44bb83c21124495848313a6122c36781ad09921bf41fb83f307ea1f1443184bb137507863f785cf0dfa16ac0d6892b0a120fc41fb83f309061b0c3a6853f0a1621e43b4804d03c2240c2898f09023225fa3f7c4c912561fbc495820901921bf41f984c907ea3b240a580510b560fc41fb86c30e9a151443c804d0a26045408c88f11e1225da3f7c48b0d861b3c3a685171271132649586fd099216a43f787b913d11fbe37e84c90b5223143f789a309a6271a3f7c92b0762132437e85a7118a26c43f789a109ce2782264c8c51342131c4958e490b7216d442985b71256215446885cd099226d436187690e9a142a468c5b509ba269a42ac449135613244dd4853835a244426489148dfb21544c889cb0f6616cc2ea85ef0892274426385af8d861d3424586cf1386145e1fb83f307ea173425d8f7d0a7d142e1fb83f30df901762f285b90fb2229c0d8848b01360172243c5a704d3121413485128893145c4d8892711fa24ac2b1855d07e20fd428588f30892214c23b85af122e229c0518485090e16b434f8189139916be1f883f5015616bc242450b9256158c1f883f70b4e142c4398513021e22fc492890d11a1142e49388fd1256158c1f883f50a1614342248485014602ac45388e891fb231428b88fd125a265a47ec51709ba134c4d345178aba272c28b856311f923462d5892b0ac60fc41fb85130a22045439586271205145e49285b51256174c462893f0a2e131c2f787b90f76268c27389e28a2f24fc49585b50fb2043c1f888d10a2e1cac31389e891a3) (ReplayFast.packedGroup 6 0x24a024c1dd0c820122431c4e909c22bf242dc4e115e91d963b2834290af167c589438b87162de2429c5a30b4a2bba2cac59516e1207e38b89c08ffb135c27284e919151fbe2aa90c28fcb21fc02f47cf9bc237943748de28d331a6404f82d08f97014c3cc47539812033c59f470781261c1c22b46e5983a32143968c788ce31afc35a847c87933ddc22083c91dc905a605880b502e5057e0b4815e8ab7176c1ed8f191f6a05b42f344bb89ae1384632428789ae138464f406583de07ec1438065153d12162ef901080cb0194158848487172db43968b4682bf057c00f4065850e121403282b70f3a07bc151806796f21e7c5bb4065890a0a1c2ef84bb202204dc09d81ef1e160ee414385df0a663cac797812d06ce201440e85890b0e02c42b2801f11aa05a427281ab00ca019c2ad84b507163ad415b827d0eee13ec34580011de23b4c74b8edd1d06090468644bb850e177c808848511ee07bc1438b7903de3c2c1438b5f090a06440f7828716da07bc1438b3d03de0a1c5a38485056e07bc143827f11ae3d5c5bb867116cd12ae2558396890b0a1c212c20506e707bc5aa42878366176c7cd842507723c2c1b983db04b63c647da80d9090a05cc05a8137038601141438397056622c4443437389760f4421283b906e61e741f786e517090dce100842509760b840858a85084a12ec78585db04020f447da816d10ba032408587530dca36ac3d88a6714722a041b98a6e8f8b1cb453a47618696289a3a9c3d110f60ee407086eb000e04fc77046e58bb60f447da816d10f606cc09b84ab0dd6267c77044bb9ee240a2212d00b0216408a1f2c01904061ee402c84bb1999016600c8203076206c42e2875303223cac7a98f1b084a3aec0ac889500b200d47c986e5056a09ec11c839707ca1c2c0d2880117611b9600c842504061d4c1d88f1b0dca069c6a546e58032109415141d3806a221c450860103a5109600c82030f7210943724753884a2dbc0f48a788dcb1d4c66644258406109400c42038f961d843e280191e9a080c05986e50f6a03fa372c0190f8a1f3c372420380321f143e7869304060af23e7c76100321f1434988d3057d080e46982031e360c7c0ce87e48dcb0af4349c3db0d251b1e3d582a28ce3172406886338da2222225dc1fb162d0cce199872719c502861ed825b07720cd420488550bce05540508f188813057409086c68033334400c87ef0c6505ee3008408803305ec25d80190f6633ca0bdc6330fde05ec25d80190f9e18cc33887ef097600643dd8633037205ec1e88ec9056e15a475a80c30dca1b643a287fd0e2238e45f586ab19511ff671880fb033e3632338c6330ce21fbe0f18b6e8ce312ec00c817b07a219c23e9ce3101f636323e7c3d1084e19c62eb848b0ce21b0a319c4bb0032017458b401982f612ec00c86330f971f2c63d463398f607e448586110c66351c58b4633995218cc65b872f162e19245f54295875216c4352829506b9006663d81f918f612ec58b817b00321f2e0f68b6e803317541ef90c30dd600623b0cc7b03f22c5a3aac56d09e912ee25d8ccc8db31d8461c44bb83de2dbc3e283e103f61b641588b17047605ec3aa84bb196e2fac3978ca88f8b33341028c7a866b0ee419a46d998f61b6466646d3a0a21b4a3e0c22d042a390236cc1fb162e07bc5b781ef0db2108415d47a7816e3d523c0c60f047d1b665b782b7075e1b640bd47618e5a330a2e5c7b11e8512f62e584bc8eab170c7aa8d470fb202cc090815510a91d4e0f78b6e8dcb1b9405680ab157d1b965ec80a915f11b66861815d07a2177443d877f0d8206cc332845109561bac1cb8ee1110e1a766b7860f8c12183c37284568cdb1e743cf80308ccb04ac05a8ee08cc70244400417b82f629e2324c5b9125118ce3d08cce80a301443e0417b83fe05ea262c0d106e71b441b9417b94f213143194111822205ea319c1f3162d1786352889886eb16a43968d4086e71a9427186d90dea0dd41b98f1c898b13140f48b6e88ab0e9c22a45af8c66244a186c851061a1dca262c4c50c3631ea2bcc6d101a215e229fc5e719d50c661628318898b131466645178b9229aa009c3a70025142e27085f68a0b165c33144c9911a204c14844c5840229e225ec5c916c512ee3cf8cce85eb0f7c0d983b100361eb408f82ab05ea024a252c2c719e91236163808c890f3acc11b806f0f4d041e675801e80bb22fc45385b90362175424586c31c92026c02e81070b35080e2eb87b520aa080a242cf1b007e3d32228c137103a025c0aa40898bae0f441d887b901121ff2213c5b509de0252212c7ad1a9d10863bf85dd07be06cc3d882b701a636ac5c28cf30556267c26443f18cda0fc21fbc3bb0102077431e86410f050fd632081dc80a312ec0fd805087e716f4254878087e33d8c7d1806d00bd0f9e18e8d3e86ff1b6c34e43778f7a00c210dc3d10bb6086c42e41df8bb605cc0ef40b7816602dc00f41498f1605220f0cf55007e1f62028c05103c10c4e36e876085c3176c42e83d11e9a3c6c10dc03f1f6907860f089d0842f172448e41e1897607bc25d81e11322251c085820111fd07c635e87bc83c3078410281ed03fe273c4a08f7111f104be3e58d28824f14140b681270ea5014649284bb0a7e109c02881f11e36171c02883f107ee0fcc087812f091a))) (q (q (ReplayFast.packedGroup 6 0x17741ef871d20111fe6496881a8197032c3fc9022925f07ec48f47f9875617741ef81b30efe24a4861887b0cfa34e4240817e8fc707ec58140cb8bba0f7c0d990c310f619f425b87f9076a032c3f1855b039d144e0dd8512925b14e429b8f0f0bc524ae1e88f2b0b0e1c72494c55b0393170c3ec821b0391249e1df8686924b08045234923940e27c44fe80131405145e2e38516923f13a426b8b0690b7135c42d48578b4a215a48eccdd203924662708a6683af04b440e8315016a02c42c3815503ae310c0d5491789662f8c40e468783660f7c06380930efe1a1c86148e58f3a1f0a16ec2c5078e0b72452c27f0e5a04647a447bf849639023c7cec507da3aa2086c38502190026004800503051d666e881931cf51b2e2fe822285430a84452468785563592330c6ff0e1e031a120c6610d0e093c1208ed68d0f3b041248ea28cc33b8c75482451d9515f62be86610492094c6e246619dae091c6f5457d9dc637441258eca82932cd40a48b448627040c7f540218b1a164c365802084cb1ea42be83b7018e0c4c36e82648ca7182c78d44d58f7e116426a879687e71ea41bf8093018e199c1f9463990022ed20fbc361058e18e43438ff10cc207da17ac2f50efd052610a8b2c80af13443ac404b8ca6170437086e30292113402584a90a02400c3c787890a620e4c02b46cb82921e5a022c3bd0b8a36cc0224577842a2e42046c3d701190c4e3d483130aed15f61bf87a90d96417c3b1857c89130d8c1638cf086ab0d545da43e787ce1222091c1230262007a349c5c51e56327469d8e9f02b1174653e85d110d61a4c76485550d85230e10482b50b6e230a2d6c6a51a6616b4472469394ce1a4c48b82b7056a29bc518814514711d262388749206a10b248bc86b01122a12444c889146a033c506486b80ba40b2349ca670d2616cc724856709e91fb63f6886a8d272a04241805d0032138c54287690b5a1a9453a8a0514de02ac27f81ad0d2522d64f781e31411229e2db87b90bdd17863a28e308ba3295c2f08a7d114e17440e2c90b03891a4e23885cd1085178653e86931e7e1dfc861892314210e7634c845686bb0e742f088b506b91a4e53e8f3f1502295c533869314621e841ce835d11be143435285ad015a316c5374693950a0af43498a108ba307b450d44cd8f321e5c434866700a61d9c2a48fb681af13342e880d691ff11241bb443194be01fc514434f869e292a1c3c43101d90dee1c382610be507163d780c701260f7c0d985d50b7223ec27886eb21861dfc0e285550d320dea207c40f055d229e0fc8a04904f27dc5298119147515ee2bd8a5680bb1b0c2ea848b036216e4453805d1c92026c7b5426584ca024a147c827051d1b2e3d4837f11fe17f4365473da0a20ce22bec75f086215f439e4115822a2b4408b8af6822b044c08a8c268d971b743654915856a3002482cb1f0f3e2c8a132c767018e1b6c3e1809307be06cc38f87271a360e5c132849b12090ece1d9840a920b073c02f467d8bba0f7c33e48f586c21f6a463cf7b08ad1416333850490db0984482430587220e1c182455b91ea156c46384850f3a33ca2adc4e100ca080424285db118e0f6c2ef891509ee156c78c891714de0814056872f10da11243648a8312321aa47178efd07da0a7c83e80411b6e28a2436c5df14aa2444436491780ca28c248ac4850bb6231c032820107b63c645188915063e245c53749198e5e296248bc72f150924562ef82b514a92446153801a85df0bbc639490f819e31ca482c3d51fdd0d660568ab886170c2c1ac8f2692032cbc10a8b3689bf137c2fb48c7918e23d61008a6680271b4400948c7918e23ce1008a38918f23d4480902308421cc4032820111e6231a480c8f520461cc403285d9120a08044808f290d56243c47988da921f034c07184e10dfe1c244448e6c851f0f1c147490d83de080450940d784b20f2c23886d101ad241e2ef8a18920b0804819490383f627d2480c1ef1415231e54288db146121b60fd8a06908b1aa44634783815a02ac56247318b8a1cc23b0c7b1030d19b60568ae48cb327bc5108119143d19364808c7280271e7c00945e18b5a1782217c769085d185e1ef86168b93132c2e442fd85fa2112302c34d0ec115ee1f0865889030f342bd446590da11921cdc6e70cd909c61cd8270837b12040de42e7830a0b9a2c4c3bd0c090f161e183c5167915de3d4837f076e23fc2bb85890f061adc2be865b0c9924063d18cc091ff0edc2bb87848e7b0edc39e878291fb045460b48f987363f4247ac20511e904be1ce812e91eb019428f87f911ea08045278a33145629440a28d4f14b123d647a80650f3a1fe41008205063e28ac5278a3311b62962114c22918e923d63bf851e8453319446d8bcc808b08a40228041120123661e68f9e895735bc2554411882211b243ac875180e033c59e45c98b922362479ca810f3e2a123c3c7870f0616f47c948f181a22caa474c4d709d232fa468c001118b23146e682431d8d23161268ea08ce30004338824f04823b4a338cedd048a3b1a10ec6710439230e66e83d10bb606cc7da860d013e428a458c5870b2212c23fdc1b50ff522662d185a114d1222606680d1142921f648f81c290eb03440668b6690db21b43d287a319b121b6641879f190908761d9821c86e316241b847ef8fde) (ReplayFast.packedGroup 6 0xbe40eb80592186052c3bf80c907be11242ee81b300e21bac09383af08423b841cb888704ea183a093c0cb067a049c1028228824f171c2cf84d7015e049a19ec5c7067a2ff45de850b18110cf62e380cb0b3e135c057820b1805049e2cf85e30416225c5ef8c6d189e20e409342f98b3e002c13090c302961dfc7b8844900b2171c19e84211dfe178c446886705f21d341c0433d8b8e167c2ef81f10e9a0be43e688910aae178a130d0c302ba0f7c2ee887b016e06743f4423b98a21cbc5e341d3978630b4613872f186d04f608683db03663c6c2e28603077a04842f98261072e1c8c09e41bf840a3212086cd47021a057429f8154821b0f6c42a8fb5024210242c7810c827b0564450870f03a5021610182f50031002e0fd813d010a002c57b8b03037e1cbc17a8b14827b07ec11d80cb2186052c3bf80c91ee2002c29a813d05ea00642e38411015e138419e44119602216c105423b83f63dc4005813d05ea08ec00c88630b4904d643b85e281a712ec2f140af899611c42f1888d1eae219c26087d505f1002e42b81fb0bba1dfc3608f710192002c56f8b0d037e171c17a8b15157a02bc58885cb01a62b2458184110d9e04d2057c4e9015d002e861814b1ee2177400585c1027a00642e587b10b8e032c049874d05f221e43e68f13112209fc26f85e28b830f7c86185dd0366170467e89090cba009a005cf710016006449785a58b8e01c456c820b1645002e005813c8a53020c2b744df89ae2c2a19ec20b16150aae1028ace827b08145764135878e1fe48234127869223e2038c0710b4a167c2d08135027a049c155813b040207bc50b42ab80e216942cf85a1026a04f40938fae827b08044fd813b14c5049e09a81270276408a093c13500e204f416986d3024e0cf209ec59f0b4a08044ff413580e2167c2d285a30b3a0b4c79581ef026a032c5488aa1124a2a5a09ac0710b3a3cac10285a10b4a04d429a8525124a2b9a09ac0710b3a3cac2d285a30bbe04f41558367056a2c8c09a873f0ad632ac27c85290fcd0aae038859d1e5608142d1892d12660b0209ec0710b3a3cac42b407180e204f48144273840a2d3a0dfc1fb040a2ba209ec2d30bbe04f4139813b025a3cac40e84b30b0e343c0df80cb07b63de479282ab0f92137a2abc205097509ce09e807105a62a4406583db0bba1f241698a9101961b041ed8f790c221b7c22b855121863e8c09885df09be0b4c54880cb0efe1b043e186df08ae09cc8618fa3103e3e542ab84e50ad6255a2abc9430ce2062c445846d0792255a26fc6df08ae154467e8821060e062c4458f950fc51296164808286f31c7c72641bf80e2109209ec2c100e306fc09e807102760eac494833c837f01c4811413d890a01c61d582d306ce06fc1bc83d101960ad4038408583f62af2038c2d3019612947bc81b30ed617743bf861121860a9c14c814b00e2115c2cb8f050aa2155c36280850276208448b4085810a1dac00c85c709be1c4c42f85e30bee223c7898d730e5604f40fd8afc90bf1d342e385e3111a219c0fd82f916211c4e2e380ae810b021477f44df83f62b121bcc86d025a3b8405184b3037e07bc16984df0e2629ec59b88db06f22d7226fc4b3056a2cdc78384df0a162d7226fc4df16bd06fe1b383ab05a624ec797813b025a3cac7708587127a0f440658f791e4a06fc4be846310be245c4819078927b24ec0f78f2f16f124ee1b3821903f62c8a436c1ef11e51fd610b8c6e8cdb0f4c10c87ad06ce34447d744678cda119c5994123858e239c091867b836e21b2112cce1044a19ea0c1c81d0966005c68781828a5314a43fa47fd833e430a3f1c56f103e11b20f8c5dd03e2024a208c4d70fc5021626387fd010a10423d1ca570f462a1249cc5a30b3e29da496c1fb15dd12f62e384bc92573f844c64107853e08d408347f5831614ac18347e192ce14c209ec415027a337c67c461d80de43b219ec5df0ae10ab616383ab1eea0cf2139c2ad0fea1872038c0710555077e13087e0824f0f6c09382730bce33ac0ef40138026282a46cc3ab11b124963d68fb8923f2ddc3d28b5491e707ec54f46d381961212009c01314290de612c86d306f11f5e1008a1c8f3f096471e478196aa1e8c5bc44df8f3e137a389c0cb03de2cf234ecbf90f463042065c20501961a745fa8bf903f624ac566469d91e6032e34e87d7019608143898c1d075a1bd636090c302ba0f7c2ee887b0efe06cc33e8cdd072e12ac3c0469d8fae032c10287130d3a249417a86f503f6247c55b49038aa2115a34ec7130bba0f7c3eb80cb040a06cc2248f252186057448183af03ae0e5c34e823e92072f0460d8c1f00263052389c0cb125a032c10289028ce31c5c3898670925b07ec56c492583f62b3a48fcadb00262b4a481c42118391f5e06589248e3b080451d46f583f62b5a264ccdd1d61126e100890285570fc43eb845683af1dfc2ee83df09360aac78284568197032c7b8871d125a0f7c75a86c106ce086415b83e50efe03243ce81d707be177437584b7013e13240fd85df123e2c7c5848ae316462acc36884c5045a2bfc148837d10261a7c45b86f48993215c2e381fb123e2c7c5848ae31566178c368822d09911c76065892d07be3ad417a85dd0e3a1ec40fd8937963e2c245628013164524b6102892d019524ce3d48fb8925b)) (q (ReplayFast.packedGroup 6 0x19c24681010cd9019e1b481ef00ce0406080879d081110a668f8428891b1e740f78101168e102667980ca86d30da4119ca7b056a08ca1bfc1e9148d0da619a810104b90cd6080879d0f86032a0e5d059115e072a14dcce50c9e34c20aac1b3077221ec19a8409095504060aa879d0bbe0404232829b1a9e09ce0fd82728537055408081ef123d09ce58f87a515d904060aa82d30f3a0f4c08081b3170a024c063866721861dfc13a8273076208643438397031a01947c68e8a84e707ec48241018f3a09cc08082a310d904061e9879d04e600841d882d304320da443685c502b234ec7818f4d0c7600d41cb86970c3e0a6c080836d0e3e06443a3436987621e742ef8187112a401c2e281591f2e3c0a147c4e909c22d72139c15503de019a0aac79d04e6031c36780930e9a1f0c0aa8421056e430c10081fb140a2b340b18ac515662b8c147831884e707bc0aa82b707a60b4c3ce8b67166e07ec1008a9f14360ebc15a889501c62cf44088b4d01a22cbc76887c082ab1e741b4820502aa353c8044155840a0da4169879d0a3e07bc5488f4d1e360ef40ac8d3b1f56071c051810f0e561a7c139815506fe080a22dcd1b0d761c7c3c3876686ff17641bf81591a763e4c2c486ff21510da61b482010f450da610281ef0f021b04622879d0f86195434e864d09ae0b4c1b48b97045a0d2c40f8ec686330d2c18c42df858a096410a822d069634d416f411f873e047a20ec92313e50e061c08a0b042a282220aca89042a2a1a208c82707e623f20eacf73113601b40ea43fb8232100c3f588bc87e7044c08b8ae882ab05545a843f18402298c1058a68877f29c40578a768743082c2fb8a2c870308cc0658a0e824b16a4092412386c6048a1aec3a11149015e2e6805686b3239423241f7875607da1aac7a106b90cf61f08354826b0f5c09a4217842e3f5a097c399025d0cce1e3879e864f0ebc494431b92221dfa17cc9190ba10bbe42585d083930ebc0e440218712008211dc8990ba108ce16986d283af0ee443e41a787220cca09ac3630919036e2968496810b1174119400b83de02140058191034d002e0f780db026a159411d8085001601c400c85c703ae0a1c12e83fb041607bc08784d709c21f642e18b58850f07bc5bc41d7847601c400581ef03ad09a60f78b76847702140d2823a84bb07bc5a341a7801623ca0d2cf1b034e086209ac00b11aa07bc038813509ca002c5bc8b471e0e082a09ac1ef010a08ec78d810f1e9a028c09a800b034a38fc5af41a584763c6c038804500162d1c005868d0d162cbc480807f034a36d211fc10f064d08ee005886c84530d6456e421783de2a720f8c1ef03f62a320ebcb4716da2dbc54f8b7902320fea0aac5a109fe1454439850d05dd047e12c811e826b168426d8403026a223c2f185810afe09a209ac477009a1e52099c72d196504be1e08db0824f09fc5bc408583de081404241258e5a09fc7ee8518823f0b141a5841c81b7002c5b6408580162d52025c68b16ad002e0258287010a047c3d8800b0096064440f80c301b5047e042811f0016064417a81fb024d047e04290c302ba1b04038877f07be06cc67983eb054e0a6480d845681b72f7471940858096002c3bf80db123a3c7c005804b0ad60974025800b0ad6047c06d855f010a1ff43bf8125025e01c410b412f8a4a171c2f1888d1eae177c27980c90bba06cc04984570d9e1c0443f8699025e148c1e4412f991a172464340db823e002c2af80850b8e17741ef87c90ad61dfc3fe804b036601c42ef81f101b2036c3a6812f1e3e16fc79290c30c223c1402085510296010c1688743094212bc32f866f09fa20042a1862b126204d2097c11f00e20efc2ef81f10efe0f7c0d990c304ea27e2092c5df0f7a1a6c063411f8efe012c2ee800b036616f408f837f0f520fcc06380930d6e199c34c84a0823f0af467e82c08097012c861800b0b760f7c2ee81b30bbe15ac0ce81250cba1bac2cd851d0a02146c3f3811f0f8e1c3427c41258096430c0ce85dd07be002c2b5810b0efe1b0417a85bb00e2177c2e5861109f210541c08f050aa21d0c36287e08097002c2ee83df024a157c02541259e3e0434375404b8016012c27284d70ad63232025c12500e2012c1df82bd03ae1c1a092c071009602142e3800b0bbe1dfc06c80db03e204940978155111904be2f1820510a5012e005813311d2002c09982bd0096002c86183f102c615440974217877e075e86183df036609d4340415590ce430c3a685bb0296058c0aa85430aa2105427e87430a61074e0b18d1882671ae41f9412f99fa184420a85df0ffa15ac4ab84f91e8e0f22025c00b00e2177c04987a908ae0f7c2ee90c30d82057402584b710d208fc097404b81261ea422b85bb0c221b8c3708133082a12a4025856b0a621df427c8594825f11d40d98f190dd6027484c837c824f24dc566400b83a6002c7b880590b8e11241308585024e1b040eb82291816329410b88e10a7204bc2f184211dfd08a62248cca83af074c00584490bbe098409390c302961b040388ccb194a08ec0eb83af084213dc77f8ed100022f9c10a8bac83af085c46b845b0bbe07c43a6831b03ad085e6948be683a7049c0058261089201c40e9412f83ae085c1a4812f17cd085e6288217178d075e3fa8bce824f002c13086c11ee2) (ReplayFast.packedGroup 6 0x2d5a033c1a70ad2032c03381a700422ddc1e28b3d16da1e8427f87df017615b45ab40bb96da09fc46f880f11ba21c42d4872d07f2144408782d508061dcc3ab8b5f01762cda0dfc72d0846399a0d3c00b16e6032e0f6806681371dac1bb40678196017415c809b00ce032c29985b907723c0c07385d50f5e412c19b84f108d2067407186b100e9026e03380cb1ece16e41dc8f0305a6039c00882e90a6617543d7904b07b21e64076809b1ca60702065c067015e002c5b9800b03220b4c010876b0e8a1ce415b81a7035e002c606800b075e0b4c1e987b101c63b444088e511cba1bcc00580ca835f002c06780cd1809069e1d787b1112906360058c0c80cf063402e8b55031a0174033818d00420af463c8c83006b16a427f82e901463c2c3b48c6b09c61a9401a418d80162dcc0058c0d001600c43ce8021031a064463e8f67034d06360c68020834f2f442bc8c70831b002c1e580cd0b9e06bc018879d07461dac3b482d30a6606c463f8cd3198e1ce41d785a904fe0f4c46b88dd11c61fc440985070336074462e814b06ca08ac419825704b20e5c5f782cd1e1604dc6568bb5021e0e3c465824f05c504de0c88ee1035602c429441278016355a078c5a7083d034e0f68b788043034c5bc81ed0041036e0f68b7481a7034c16980718f5601c2069c00b1aae0082065c577179103060058cc6815f002c63f40679ece0af201ac8ed18e5008601080351e16026471f82ba806b3214010800b119a31fa010c067013200843ce8067075e22540d881591a763d3401a8f1a80cf3214010879d05a634ec34f80af0fee019c64e8f4d0146036c0058c6917ee31dc5e884cf08e2169c1cf83e680cf019c057c0210f3a019416980719e9a32740ac8d3b0c7617140d885d51e5a3e4c42687470b121c8404d822680cb002c018402185a600840328071013301740094071875e06c47a68f1b00e21edc0ac8d3b112a00d613d803480e323dc0574065990a038c7a68c9d0146019406d800b16a631a463b80cf099e17d427f85a71a76349c34f88ec80cb01943aa8f2c80cb002c07185cd16a631a45fb8c7718fa13dc0d780cf099e11c427f85a7085218ca010c02100e2032c04c800b00c902661d781b11e9a3c6c7ac87b70182056444a8099006b00d447740cb98ea019e16980db00cd01c615b87f718e90086010807105a602bc00586c9032201746768caf16ea303c5f887450e7203340568e390dda39d2057c7ad0d2501c601082bc80cf002c63840218016008447b806580ba32f2010c00b18e21b1c63a401399ae002e005806700e201941ef802101961cd4009877f0bce04dc805406580261092005c20500ce06340108013024e034c032800b0e3901963bf80c92186052c01080cb07be177400980671e1601941dc80a10402080c28b80f1047628fc52080af14850636010801301a61124093c1fb0555034e010825c810308cc5454021824e0084009844908490086100801300ce008404085a30746034c81083b91e16156c28f82030bba0f7c2e380f10f8a153c470853905f2178a069c081074600841698013024e081478583b9038e019c03282030b8e168c372854f11c214e406941278026402a040c013037d0086102801300ce002c52b401380260ac404085dd00ce002c038802107a6177c24d83af064e03c42b8408180420804033800b00e2079a010c013056208040098021034e019c00588590efe0324861814b063617741e98081075e0c9c078801b0032145c49c83f107420efa040c06700164082010c01300ce177c01087ad0562002c7d7873102b23e5c78d4021834e019c01084850016019477f84bd03de1de44798f670bc6223c789812716d900860108f0b10d9008603385df0016404200dc77f0b86078486140138036032c00987ad034e19b40f882a30575006e00987ad07a600841d882d30036080400987ad034e019c2ef8081031a23dc18f8eff09ee002c134408180261eb40d380670102002c1058f0d01c62164134c8891cdd06360c680130f5a069c03385df1dfe13dc0718e6f159a0334119c0d11529063616980130f5a0f4c01083b10466006e00d80930cce0864861877f0d0e0cbc13a80651ef61acc0c68e8a846706e410580130f5a069c2ef8eff09ee019c07188751cdd082e00987ad00ce177c040800b200d004e10082330416032c2ee8013034e019c03280190b8e09a478586fd05de08ec1f885e3111e3c4c5408d33150909a681082338416032c1698013075a069c1e981d38d82430c0ae85dd10f61dfc0d9867d19ba0e5c255860f03a5082e1058a39002608cc10581a700ce3ca4785890d120e07bc2628a1484673eb4105c01310da0644785858500ce019400c85c7034e0a1c0f78269051e178c4478f1316da2d7c10586a5168e3f3c40e872b04fa055a009c1a700ce002c00985dd019608cc19386fd00b224e42e3833507461f142a788e10a7221642f1433580ce002c5424233834e019c00581fb0839004e033800b034e40cc033800b0bbe28640f780130fad069e15b82b5034d079e0f78a0e834f069c0f383af0f6208cc5c28ed10402038c03388891caa07bc1c042738ea603440668b6883cf408c0d3c067056e002a033c1e7034e07bc033879d0bbe11946a7891e83cf069c0338272834f0814033833506e504060d381e680cf)))) (q (q (ReplayFast.packedGroup 6 0x2c62543738016328a1b4c00b16d50d660058a7286ab002c664434980162fa219fc00b15350cf60058b5a866f002c5a5433580162d12193c00b17890c7e0058c28863b002c522431b801630ca188c00b18790be60058a4885df002c50042e3801629fa168c00b14f90b3e0058bc8859b002c59a42cb80162f82164c00b17b50af60058bec8567002c5f242ab80162eba151c00b17150a560058b7e851f002c596428780162e4213fc00b176d09ee0058ac084eb002c57d427180162b52134c00b161d09860058ab084bb002c5d1423b80162eca11ac00b197908ce0058b048457002c5ff422580162b2a10cc00b180908460058b188417002c66242058016334a100c00b16c907ee0058c2e83e3002c65d41ef80162dd20f3c5d5042217ba0f0c5d70eea0c4400641d1854a214401e8d84838f071c55180ad1555071e05480ab16f507061ee888083371fb41ba418380162c6c0fc8c7e82ab173427f84230a8105260058d5c826f002c58d412f80162ac45d18bb717522ecc1cd8294825716e418a4021806201647c280211ef1049e45c840e821b05ac3b240f18062159402c40e780160522069c00b1925029e01880590ac6002c04c86651e1600c402c810b03221cc415b87450e72159400582a509f619dc3468efb1dde235421a84431dee029c6f640a18062026e2b18058813300c402c8563006b002c01880591ee2390a018c031003600d41b38f2b0b0e0f3c15884891e5e064429980991e32245c1538729118d026600580311e6a00d40c8801b076a12cc79783670562122415a86c919da0f3c75a879d002604b47708d0f0a66060c0d5856f08d641f401b8225013617f473890ed00e2054c5da8e9304923a32038c00b18b900d604c80311e6a006c0388489076a071c05d83db1e56161c78c80350a661af42a888210f92245a04cc00b00623cd47214071806a00c479a801b0566049a01acf2f006300c402e80350036043406940358062006c48580e70142004401885b9003601c42ea8c1d09ea17bc3ce81ed006a0262073c03100361924069c011026e3072050c56d006100d6308812b0ee6028c01a409996922cc45a1872f168100d66208c2b187e30c42388354802300c400d80110f3a00d41d783cf1d6e22fa01ac0110f3a00c42dc801b0baa242c2f7856d126a13d2008c03100ba00c400d890b006215a401880710022006c01a809903da034c62c8b6d069202840868be702aa3292069c27f11c620e406980a1021a04bc5e58c4d0e5e3152069c12f16990266018801100e200d400d8c7904fe235c04c8b55014204345e98c6b0e5e31ca04cc7f1188a243c0cd4035803632141cc8c61199633641a483c107c620dc23b81ed16f202840868bf31966330405686a901e100460698031013200d416085d500360f542dc853303620ee412d80e705d23c2c05882cf002208d4051823d0b3611bc42782d11f420abc2ff903f04fa0184437880117720d545d24035806a034e7b382c0806b00c44678b551906026416082e91e1600d40518c670b5a31ba04cc03100e2233c069803100e23212018c00b1876026400d82b5006104060058c5718be09fc353873c8063002c0e8876b013206443a28739075e07047688101027a00c40eb821507da376c75541d18016026400987ad0061070600d82b10131040600d80990382002c3b583af112a0ad41588ed106ca064429981b10e721d1409e81d10b863d546a387d902421e9c08388e7095a1e2c3c68e530202166c030849103ae085446880fb1b71075e0058bb483a3002c09e876b0c961b246b08ec28383004c04c8365043106fe216831d1735026e0058b3516b61cbc5b24099801602bc00d8099021a355a04cc09b001602bc04c876b00360d646ab409b801602bc04c809b027a0cf465681558d5602b41388d28827b002c5f7409b827a002c04d8098827b0acc00d41278f7a019204cc00b0036036c050813d19ad019e0058b728037026402e80990a66019c04c8f350036049c09bc1ed168d049e04c8f350036307204cc0990efe430c09384b3103a114448e41278016006c61d40db8016390a04cc00b0036026406d8191198d036e00580cb076a036c0f681c716d5036e00586308133006c04c80cb024e02bc53d82ba8133002c284801b0a6602643b580db024e02bc33280cb025a0d9c40e8d6303ae09f405882c9059618540ab81370e82018c31a863881b7002c3b5850907b230ec1dc812d058e0d8c3ee84b5067e1ca436a88308133036c47b809881b7002c00d80af01963cbc06d40cb801630ea010c3830be1006e29980210036019e0d380ca8037002c606800b0036019c3b5802105a61b042ee83df037e1e7404986eb02aa3c7c5f782610e7209645c041bf80160f8416986c11a5a0f7c2ee83c30fbe246c060401b8016006c010842118fd006e005806707461dac3b4802105a61b0401880bb0f3a006c1d781910e8a1ce40df86f519da1b243b88d7511ae34f406a41bf801600c43ce8c5f1896131462941a7a18606fc3bf406780ce0084861877f034e06fe30b819d012e1dca0d3c02100ce14cc065d0c302ba0f7c3bf85b90bae06c437584b71e3e027c2cd8e530c1e08f205dc00b11fd019e010800b0892335a010c0210ed60b4c29981a70b72032c033904b09e215a407186b10e8a2db443a8b67037e) (q (ReplayFast.packedGroup 6 0x22a4457864f116601941f58ed1000a00cc02082bd042230fc05480770232082c0a68cfb07b9010640c88b3006601943ce864f115e22a410980410d4e0f8c13d8327029a0acc1ae872d144a04641298e88808304f440c88b30066193c45788a920b21aa4020831107ba0e640a680a906aa046403bcdff1bf6094c6bc40418f120e3a019c23b052a1aa4353825d0f1209fa002c2b50562000c32788a920b22064002823b056a0194158800320b220641f588af0c9e036402088a9000a1e74459803304fe1e240a9825c800b00142be40419032009432788af11520a541e5857d03561ffc14b833080671dac768864f1152206410980330afa05b413040339032193c82c8005853e20aa001c171000a0eac10982b5056201943ce80330006028c3128041080a17f43218077200e085c0418d2b017a00ec33d827b073243b435383a70afa09bc74d880f0ad6237c328826880ef01041098077052a0b340f483cb00621224259834907ba343c876857d0aca022a03bc0a300ca1e741e78077077e07bc0f482e3025a1224259830507ba2f8c687839b04de43b4271880b024d01de09d80650f3a0e9c65c804f09662864353826f101e237c2a685a906b207a41b4404f874e0f741b9826f0b52393a001c033056a01943ce8171000a0eac15883cf0006013c0d8881d1dc23d5400582fd03d2095c16681ef0dae0cf2027c0650f3a062c1099007042e00ec13d83990d4e0e9c65c8025105609d444586950f8e077c3218f9104d216a42a688df101e09b425284f880070eac1e7829900060bf40e181488077051c0f182cd0d4e07ba019c2b500ca1e740b8800507560ac40c58213079e00dc027803b006608ec130829504fe1a9c0b6403b8c421dfa019c1b308b213e421988b11e320a6414f82a700ee165c17e8397106a00ec10f847d05da33e432f812f0066384c6c382471c3500ce14f803304a6092c706403380ee00ec0198d7e825f0a7c03b803b0afa06cc14c839705da0bf415380f5025e00cc6e98da10dd206ec108412f9b4e37646f681bb0a1e09a2019c07700760a7c33982490afa06cc1698299053e0a9c03b82fd072e00ec1768dc71b92367c6de86e9006501de0d982991076179a027c3dd025e030c20784f7009e38bc76f888b112603ac2fe8ef91cda01dc1248ed482e30ad40b4c7ad00c9054e27184790d5202b46b440f78466078c100400587560f3c1f787ad02a60f3c1d583ef0f3a08341af81c305620a4c002863f0d3e084c15a8b21028e03dc130414783c60b340b481ee81ef03dc73c814682a70ac431f82b50366054c0bd80791642098c24090c308ae15543b3416d815209bc40788df0ab2004a0b4c0a91aa6416a0a9c3cf07563ab20a3c3cf02f601e413182af090243b209fc8a3103222a4327857c811b22541b28385011901e62fe860680db2aec3538b0080d72b0c4228afc80570b9c32c4003910606cc001806b06ce01e414f82b50d1a04fc7a788d500da018401540798366000c46a8147053e01ac00182b50d1a0d9c2b181a90a7a00ac158806d0d9609e2015c53d0f2200aa035c389079e01ac1f785ed00f1051e0d881b31566078c5974079856a01ac00184f880d73d3c15a806100da01ac0348003036201e41588d2a80f30e4c00281b5071206c42c9858d056201e409f85690bde06ac346814702d20c0c85e841902a505a60c5829302a73f2417b847f173104fe0d881b3010709840f1828e800706d40db81b1053e0a9c15882b50de2007c821806900060fb42b68064800706dc0da801f056a0ac41c9828911ce000a03cc1a31006114a001c1b5036e020c0c283890366352c2b2856d07ca04fc0b4800301ea01e40a98d0082d310cc09f800301ea05a2001c5990b1a000c677869f09ee117425841699a0e342468a86570e6504fe26380f901f6336c001869f20c5005e78d8e3f075e17143db87851eb23d3400b867e806f0f440b885db10f6042c1d786cd07a205c47cd85db1f6a064c2938421075e00dc0b481c302da042c0e4887b10ba186c0d88cdd02f213dc207813f05d600040fd88c503ad064e1588036810f0adc03240378c3600dc2108064806f05c40e4885d07a2176c43d82e10216186c3ce8037051210841ee86c90dd63374043804e81b30fb40cc4037843205c430d81c905c2217406c860d006e042c005842107ba1b2427b840f1d0a064c6f1421982e2186c0e482e110ba03643068037043610841ee86c9009f13dc207804e81b3036411583c1078a1cbc10c41fb8362182c04e899e80731cbc0fd4037807200dc770441d9b1203e46f1417187a201640188171083a430c0e785dd096d10760b8805900621dfc8618069053210740bf441f87da01920b8d0c302e21dfa0ccc759033206546d4417182e2186402c80310c3615c220ec3d1075e06c420e8fb502120e5a20ec3d1075e161c3fd87d8881f326c2fc4409a04e0b4401ac0af006a0d0e0fc813682d70b1c018812d076a04ec79780590fb612d40b583430356159444f42878f3a01920a9c28702a60a3a201c61b0131002e00585d087f3002c39c43f1801619da1f3c00b1ab50f8e005864a87bb002c67643cb801628ba1e2c00b177d0f0e0058b3a8783002c60743bf801633521d0c00b13a90e6e0058cae8733002c58e438f801632b21c0c00b15c10dde0058c1286eb) (ReplayFast.packedGroup 6 0x2a044c3d1084e175c0d985b50f66021e67984cc80af175c0d985b71d9202240c488c30f7217bc0cc848f017901462ae82a4804701bc33580230e76391a017c15907a200bc04383ad0f620ac40e9404d87da2212017c0a7056204d40ac862d02b201c415880a707a2042c15b80870efe430c0a585dd0f5a081400183e503661e741d683c70742004c0eb81370b620ea411681f10cfa1bac25b86d1098a13642e68397013e0a441c78f170586205440b881b10261a7c35086a3009a20943e88537116e0df4190831700ae130437b80c10ea21d3c2c1825300a203f441e802f0a2505660538148826b04d40a440a78cca00dc7858087014e00c4096881d06ce0ac402c80b1100a057c2b2801f0356018415b877709ee0fc420781931cd504ce1d88a4c80730eac47a401182660e2c00280370022056401c8b1282b300dc396815583e62c8a099c15903d20046099801114e904ce002872d02662a1201cc03903e629d201cc011013205ec5894011800a332c1fc8155071600e400881e3162505562b68c9102160adc104842719862f9c0648ca50e9232d2099c3f90ada00143968c9702aa2c8c2d581e30716042c15b842700322fcc09984ff07f50556008856319a100160aa8ad9034a1b940cb800503c60e2a0d2c15503f22b620aac3f9188206943728155032d06961f080990349065e0cb837f071506960ff8a46832f0014523803703e62b620aac0310073158c36c400587f2175c61a8c4100720f6c7a5875d1f6a30c436c80c90296100c2e684ff15b20554615800502f505561d481ad0b521da40558471085e133c421883f0a7606f2002c4270ada30fc61180050d9e122a01cc3f9186a31045fa81970412042c76480c90db2052c0aa8c2b084e15b461f8c23007230c20aac197006e2b640d683f91d92052c620810b0db230c461a84ff188216a43b483f908e2173421587cd02aa15b4611419782f6026456c417b83f21b920acc1ed0dc904fe70f8e05116604fc3b68e1c823f0e041168224815b07fc1684045a18601a43bf4035a04e002a007c00f05a2004c102819700420adc1028013032e00840ac80a715d60eec3d4809302f6116a010c021006a069417a80828043056405685c5077a02647a985f1008a083c01082b51a1e005c11b8193024636ea056c159018602b401a87b70762000c6a48687024e0f9c0738d03035e0cfc1c0811f04e106be12c81e3074a0cdc19a826b01aa20220accf2f02b21edc75a83d10291065e10280131c7e00d20c9c1af00cd0566797818281ff0e640f181ee801f003c81340ad8f0606d4164400f840a07ec00981e9001e081203bc335006e09c2007c00f030a0adc1d882b51c7e07cc07f8037032609c41128ac5018609d40568077090e065a07fc2cd067e0cd419b833d07860964056839f1a76056478d82c5069a1a7c395810f191d003e0c282b703e60ad4132833f02b203fc78d8953001e0bfc87b823700ee083c40041fb8f6e004a0fbc3910551077e6df86791b2505ae1b1816a8387070c5dd41c98e962c8a0e1cbad0e5a2e320dac0ad015209d2089c41107e62b3a031cc3f0226018a0d1c1f315fd06662f490a281f31f4c07c8a36832f352411682151c05064e1c081f305f1063602081f305a105ee7b88a5482e31e84659416d849a0b540cb415782ae365c72d82431c95055e0ab8d93048a36420abc2510f7d05360008ce71a9a37020a3c395045d04c60988b96825714ac189401d82560f24220801c82770d6c1a98c4482630d6c1a88b9282570f240958443086a3772095cdd9087a3b9a086c15106d6089a083ca5b054a3c8c3c441018b160a7205ec5d7114e23ac27a40798baa0e3412d825f0f962202031cc3f022e2c42027c7b3030d00ee1da889d02561dfc01f90c280731b44002403389162324361400582aa3df402b4003828e063415881d7027a02f415a8003056200cc03c80050072004c06582b5007602a409b403b8d4e01943ce8339101e237c2ac8136807301943ce803905c6002c18e82f90d4e3d54051803a807300e4009403b869608544dc878f021e1b2425387d8807301943ce8191007200c400c80370d4e00ec0a688df11761be42b288d4807701943ce8215020226e411f804e8073028c0568f551dc20e6c18f837306ea043c39b4005806602f415a8005056200ec168819100c600e4056838e8073004c032879d009e085401c831e809f01943ce8cb9009d00ee03c8033017a0ad4032879d00760b8c177831d0d4e416c054873c807701e401982b5056201943ce86c101ce00ec09b4079856a0812031c2b500ca0fac01882070b8600643ec8121020e0432019c2b5040a02f415a806507d6001400182b1079e018c00986a705a200cc0a486111e961774861877f02620a8415383070f363dec87080790481018e15a8065027602f41f5800500060ac4031801305a21a9c259881d02ae04b467886c91a1e1ca483c90ed19d209020a9d011006e07cc09b414d987e0c4422a831a828f05c40c64063856a07dc031412f84e2078c19a4127859a078c13d40e781ce078c13d821504e1048e038834b0195036609e8215019502f60f981e9008101de1308037051d018e33d87db058e06c430582ad1eea018c400404180ce00dc09b403382461f6a002c2b5083d000e15a841f056a0ac4001881920b2))) (q (q (ReplayFast.packedGroup 6 0xadc04d80170f06030c15a84f1019e02446f78f090c9d020606d80c1056e026c00b878301860ad407180cf010235da06dc0c10f760adc04d80170f06030c15a807b01b6062c07d8d8f1b02042c6bf82850c4e363408c8d8501e611ec6bb841d01ba0a4a08cc71101c636246bb876d04e5042e6c080ff0e2a13c46c3824902f604646be40ff9b02361423d8d890e16361c00e8249105235f207dc2b701b603043278f09056e193c3dd88d911161804048856121721b0a06dc0c100f6008415b809b002e1e0c0618d7b01b603de15a88470ada212206dc021056e005c06180c10ede071400040c1856e026c00b80210dce1ec480380f7024e03040df80fe8117033c3c1870901b5020e0e185e08043008415b809b002e1e0c06182b501c6033c04180811aee022c06dcdf5099e2ab40f18b2a811713c400880908103033c0718783018603ec6fa871509e237dc03e84f3031e069c0058df31be215a42b1832480430adc04d80170f06030c15a802100f6022c06d810b012203446c38709048a038c6c58d7d1aee020425c81199052360a085c09b056e005c0618783004201ec04580db09e2042c26780818102022c0058017056a07cc563410b9b0a38b4122824f1c2238640c086c281b701ec15b809b002e1e0c06187150e1603442358d851b1211ec2308d8081a302440d28d848117022c01040bb9afe093c6c3408180420204045c01700210206010807b0f760adc04d80170f06030c15a800b03e607a420a8a8d11b22a3c11680810ac205f454c814f1c020f4c4084081812235f475980811aed01ee03d807f0ada002a010c0170bf6002c15b804101b6005e01b82b50176005c00180a1146a07a459c4017875e0adc04580d10016064405d809b00420f3444a80170f3a0b2c46d801280430adc020809b0dce003c01083f906820b2a068c08b017600dc0f48200811702ec01b808b001607a45b340bb8136034408581190176002a08cc2b70dce006c04582ab052a05143b0800e821700dc15a8003164a07a4050800a81a3034400180a1001607a415a80371679034601b82b501c6026c15b80bb0016006c0c88059011601043b080d10dce003c0a282cf05660c9c116834b0e5a042c2b2807e8217042c24f82391f26366a085cd930352395a05dc03703d20174033409b8136002c05d803703d2017419e40bb8136068c005409b871e245415b808b01362aac0e380bb03c62ca205dcb9f15560adc061856d0f760ad42b482091d92015c085815d07a207545d08cdd00323ad40a0813b170e04646fe409b922a1eec045856d056e0ad403f809b119e15a41048ec900ae042c0ae83d103aa121c0648cdd00323ad40a0875b044202ec09d8af517ae312464c8ca1184a06b41d283c70e5a0b7a05dc0c31b46360c0ef81bb045a08a204dc2b7122a022c061856d056a038c04d8b5908ce03440cd81c51be9026e48a808b0ada02ec2b1809a8177078c57a409b922a026c066819b0276122c35887091cc9026e0f18af88117006c04d4011856e0ad42b68bdd0186051c2b482091d92015c08581610cf2337405d808b054a1d140088d8d1c4a060c7144147828e0716384848a828f120c2b18569056e030c5ee82b50ada21d4071848b1e121ac46f98df5028e1d1400881891c6d06f627585ee83730f7c09c877280ab15740e1404b809601540f18b1e80ab012c02a81e3156506d6282879880a30c8c160403d807a01420d7cf15153e07e45aa41ab88663f3202ac67500a9069e222805480ff01fc02a41a589ba01520cdc4d300a906662688054832f139c02a418f887e01520c6c43d00a9062621d8054830710e402a417b886e01520b5c44700a905a60c69024828f1c140a3413982720782089c113104d058e169812282bf0614185412b833a04aa00dc289003504b61018483003103be2618581097d039e0738e6b01de3782073c0fb1fd9036e073808281af096c1d683cf072d033e06788f11649033e06680cf170501f603e805481771eec1d5836711820ad40714041827a0e3c02080db02c602ec0b5812d0006003c06b8234825b04b418a859d103a028c355815f0f3a0b5c001872b1551010606d81630372010206dc16301b602ec0188019103a3e147a5891c82c7060c53d80fc82bf236c001415b8aa600720acc5030a6104ee211805482270614089413592160ad42044131826204ec1a78a56826304c4513401d88da007402a40bb8ed604d40ac800f0dce056c0af80bb14a9057e0e6818c82b704d48084159826a0b1c0ac9015200e0f3446c81b11e9a000c3db903702b505661638135076e0564144867b02be2e3c329800314a9057e0d98159031e0edc205813506c229542e28f1b01760bec1bd4159876e19f42054135876e04d40ac836307ae102c7c78163013a1fcc0fb80e082b33cbc0c1876b001e1b9c0b441359e5e0522099c5470afe151200bc017026503f60ad800281a7146c1b840c18ed60ec444a800e814f0afc32482c080ab034c0538c6300ba2bcc2418c9700aa2f5405480c1192a1a9c0f98a5d0ad23c24648819b1845030606980a718c6120c64b890b1c122fec64381451919015606988d5014e318c10480c91d92052c24586cf0d861d343d983df075a0ac41f78bfb068e0cbc5ce8055188d02f60d381c4814f0f840ff81f914ba0264579409f83d2) (ReplayFast.packedGroup 6 0x15b4704800a80b31ecc41140358ada15a4094400d806a00dc04c800d1e1600dc2e180591e06081c44e80b30c8e0ae202cc5d70706410443d808100b20222040c00d010213bc0444081876a00343f483830bae3ed408180831e1600dc04088fa811300dc053400d801a00d401b80bd0581020e7c385210271020622c870f058100d60418037013202b2006c00d006e020401a4083806e02ba01acf0b006902067b88030801b0ba405880b5077216e478183df001901ee0f981ff15cd01e62da811a80ef065c0d28cb080eb06bc0f681ff0132286a039cda70312368a036c3d500e6367481c406b839e2184062404d80d62b14354806c807f06d43cb403b86ae00ec01f8851030a065402681ff022500fe01d81dd0c820d5c31e8645022a01f40d28de91bce378c0e880010eda02ac3c182db07ee2b6a01dc18503fe044c00784f4803f0bcc00c401380261b9c00582d10b6a17741ef8567007616bc347891308261574032801f08b212c42f68cf30cb9007e861877f0bba0f7c43d85b5036600fc04b8d3702b2007c06980b7017217b4493403b85a2002c3bf86e7007617b406382a700a500ee168855d00ca1774005856703b606cc01d801d0a36128c0dc8a1080771774168855d00ca159c1ef887b0d5e22b42038a1080271b9c168803b1422002c0098f9b01110196007801385a2004c764886a80270b44009805d0032015c816401394de004c3d982d0804b05f40e783d10bae12da009c0650026002c43580650b6a175c0de401380261ecc2ba401382962a040cc813b00ea004c43582868027226c2ba805d12560094734801301d638aa03ac0650412032424586c30d9e1d340778f7d0265014e2ea85b503660f7c06380930cce10342cd87250a9234e486e823d0a361bac2584025801616d42ea85ef09d6009435a86bf070e01dc24582b100a5009603a8025001601dc24580539c1221a403c85d50b6a0f4c36183ad21720fbc3338555012202941b6821d00a500962ea800b0b6a17bc7858e09030e07f407685730ebe01ec38184990826009422690651112348469286ef1f6101ee076875f0ec6002c2ea81fd07b23c2c70485b500f611341c3868501c6222423984b100ee0eb41f7827d01220cb40ab88b480f7002c2ea81fd1c120e5403ac2b100ed014e07184cd02a2014c03a830e80ef002c78589ec80e3003c27884ed00e202bc0ff80f1001501c627880af09e20d0a02cc097026a0382018c03100b1019e1c386db03f901860e083790f2500860ff800a803737b477d818d1ded005e152801c80270a0c6958110801f003c7048011856e000c0088259027900460eb802100ee005c16980110006003c71f82b7056a01c4009808100f6170c00d81910fb2048402c80670aca1d141fc87a7019a01fc72880611b7101ee007807700e2004c0a4407183ae008403b8011002e003c71f82b700e201ec0a44081820a193c40c822111661c5c2768cdd00fe064c416407b800601ec1d187690b8606443ec8f55021e028c040816305ba0b9440682ce81030b4c1fc407b85a60f9c2e183af0322072c3a283f91a8901c60eb8021002e0b4c15b82b5006e121c03881ad023e0a6c69880f520b23412038c1d70022005c1d1876900060adc03882cf00f60f1c1628e45063101c601b81d70042004400b83a30ed2000c15a8071023e0e041e382c50696035420d88071012205412a8af101d20cca038c01700220e8c0018769004202a4135880901aa01c2010c02103ad01ee3a6870680270f4401b82b7056a004a03bc15305a1008600b8215056e04f200bc2b5002e008403b807b200e0f442ee87b1218612dc3f781ce80f70adc01080770756003c15a81b10b860c547aa83d30f620fbc4cf861f0df618ba03bc7b111b1010601b81e900cd008600b831d03d201da00bc017001e12cc0654017856e29ec1388327025e02a400780031c7e207c15a83d10cba0a8c3d885dd0e0e031c33086c10caa1bac33386db09aa0ddc7c5822d07f2385a009cf251f1e023432e8cdd0b0e410c38b86688023003c71f8012801f010404d801100420adc00b878301860ad4041800f00f6023404083e90d0d01ee007809b0022000c15b879d11b604f2007c0830022008415a86e7001e01ec3db808c8107004404180208083004401081cd056e010203bc1f300ed020e0e681688103075c06c8123027d01ee0088012808301040b4401180420f4415b809b002e1e0c06187bb00ae020400880950b6601ec04e808b034a01f40058eb5010502763c18d85034a022e2b6800b03e62aca03dc0210022026c15b801701861e0c04083d10bae21ec764820903660ad403d8d85034a15842b6808b1af6062c6c0810b08f635fc20e83e902c9022e010809b00220adc00b80c30f06020403d8d85034a15b42b0809507a2175c43d8ec904120ad404580bb110a118407f408b87a206cc1f4828b072e027480b401181360adc00b80c30f0600840408ec90bae08241e881b3056a1c5425b8cdd013a004403d8d87011635ec05d82451a3a35f2045c18b0442042c1788d7e8023008415a809b056e005c02b808b03e60044005408b958a2ab45528145156902067648209056a067c1184021856e026c00b80c3056a008406087bb01b6020407b80dd0f06033c0458def164e224c38c40dd8182020407b80db0042)) (q (ReplayFast.packedGroup 6 0xb61c288aa8057005c3464005871600140f181c8804f009c00b8a6f005600840f581f516ce043c584402b802e02c453781ff18e500a627a8021903e003c0148b55002e02b40104029802e02b404f4007800e198403880430129001e00380bb01721a0c0338029018e1c1c36d865b007100a605d80b9000e1a0c03380170052003c0984029817602e4003868300ce005c064817d026a01c4373802b001e0dbc7498e9108c211ac7478dad0c5200a423d81ab0e0a0ae44208e9504ce1a42015c0c90236001c05d80b90d06019c00b802d01ba002a003c081000e003c8094007801e0324015803f008e04d40388017007219f4082877f0766001c35680411109011e09a800f057100fe01f804700e2010a01fc0710086003c00b89ed00e202ec13b828104fa038406487190dba1b6c05c802f03661c1c1ef9037007e1c9c3a2811d08fa118c1a280be808f0374061402b80e200ac021c09d01d100ae0078017008600ac19790c313d9010e00b80c9001e27b401cc0172186073c08240178182005c384800f014e022401880c7035d00ae05d80ec802f02ec01580cb00721ff408280c701ba001c38280168073022401880948037006c01c818f0312379a01ccddf02d63bd2015c089001e00c40ed81ae804f003c639401380e6004c76c816b1db5004e0c7818d1db900060098053004e016c069817702de011c000809d0226010c06d40018092014c0ec805b0aa6004c013817702de011c01d8175011218dc00081e5007200aa000c55302ee05bc023803b02ea022431b800100aa05d40448637032e27b401c800f00c501560cb8a81001e27b2024c07f0091011e22f812b07fe011c30580b700a9012602d808900fa289a000cde100020534127832b00e500ee024803b1d020634741405b804e014c0ec801300a200c4360816700b6019473c82a48087010c24a90f5105e180430940659cf23ffc06f805594b601e2028c0130ae500ee024812702d639fa013c05500a6076400980270112154c0288119013a020c095800b0346002c03e80d100760122028c0270a960224069805500a6076400980a500a20a9404681730e363cdc02dc11f01cd014605280270aa6022402a805303b2004c83a81b3214601441f6892080a301bc023879d01a618dc200805b00a2044407b83d1001e0192037c4930c7901960378065110901be024807d00fe10c45108125143d01960ca800b150219740cb82a7000205b43e7405b8366011c31b8129060e0c0420b806f00a304c4442402780aa014c009863700b6009c2c885990202019429783f51e46190424984750ae600240d0805106020cec0378105058101be08883d107562e52028c74500ae1dec05e805080cb004c2b9805b004e040402a805303b2004c31b81a1033a0c1c03782a521ea17f406a806480df004c0298637033a0684183805b004e040402a81d9001201bc03288011c8e0a7c07f406580ca03ec07280bd058101be0ee8551073a1dfa02dc0530026020c05282a503ba002430085fd0ece024a013c05500a6004c013805b10c20ff2013cf23001206cc059802680b703cc0d0801300a618dc0ce830700b601540ec8065838603e202dc1d9002618dc02d880100de43b430485fd065243d42cd80b30011015602980130246010c4288865092a43d4300832900aa019405c84a281ab18744004065802643d40ec863703660e4c0d88389105e05f40838d6b00de068440081c300c9015600990f50c6e022485181b3072606c41c48689105e041c184806f06da198c02a8065823e35c2029cfa91e220072009c0cb019a0314029800b00ca037454080d513da004c05a828d05810356065800b01ba0334032893480a707a40ff8053025a4032029c02f018a02bc077800301aa40ac07b84f519e6014a06ac0d5018a1c24077412d801a2d5201fc0b9007d03463c180d080e737346e581891b9d01260398da48077012401d4127831e06246d24123818a020c4284121813206ba08fc1af001e012a046c083036e3cf2008c08d002101e603c801080b30164008408b8116004201ac03500210206040801080c30184008403d807a0042050c0a10021019e0338010804b0094008405580aa0042029c0530021046e096801080af015c008410d821a004208ccc210021013e02780108203040400840338066004208ac1e70021044e18680108223229c008410f91f60042085c2270021041630b801082071b0c00840ff8eba004207ecec9002103ee313801081ef082400840ed81da0042079cf2d002103c6784801081df392400840e9a0960042070c8d300210376704801081b71dcc00840d98906004206ac48b0021034e2e98010819f179400840cd8aba0042065c569002103262b08010818b16cc00840c18ada004205ec7b5002102ee3d780108173175400840b58f560042059c5d7002102c63dd8010815f1ecc00840ad89de0042055c4eb002102a62f78010814f17b400840a58bd60042051c5e9002102762dc8010813716dc00840838b6a0042026c1f3009901760e480048083057c2bd402f8ace0046008802f05a2020c204402f83e604dc02090268007017401b800f00060a2415d802f202102262b180890811025e16c8004812b003c0d7408d97121b0c15f408b9c1202f2044c02f001e03f2041c02f01f9004600884088103) (ReplayFast.packedGroup 5 0x4001802b2059000e00080130142000c0008b5503d2295a000c001000a00348074005800a001c00a800a800f003c02b803703e6004400480af002e2364003401183e6006400780fd000a03dc034817f021200dc0f9802500ae06cc05780150022035c030801700d6017402686c9004500660078057006e3e6c00a8011019a001e0038ad8802f0314017802901dd004605c800f008a03f407b81b3015e3ecc00283ab007e01640bc82bb206200442254009809e020c00480ee802b040c04180fd01de1554004c0ab0011004637f801080270f8403a400782aa07cc589801303e60054003902b163e3e6c352801e802b004c002801500323e6c81640138e5a045c1698745000a050c0f982d3000a0db473e860515c5003e007801b0026003400b900d14ad006e0fc8013001a005c0ff8a048027003c0108017008627b2004c00100a1001e0038005001607cc003800315fd001e00d80091f2a00240038001001601f409a8013003a009c43a819b0122365200ec13501c5006e00480070002004c3ce801b003a00b43f280c6805b1e7400980010012001c005807d0036007409a802701c621d40a8819b0216365436e808e803b00748618007001601f409a802701c621d40cd8e651b2a04ec01e8202803b007409a8007004e13240cd805f10ea39ac731817b1cc9006e003801b022a03340c39075054a41fc0ad401b8016022c03d401380420024002800b034600840018009996205c46354001800202d4000809b003602a4059802a8003030400b868d0012004c05380c10001004e009801b819e028c00b802b03661b041ef80868027004c04180b90151004e06080170d1a006c00481a1033a00b406080cb003a00ec01a8012803700240608f108027004c3a28097003500b60cf8008805700140904009800a02640d780b31e62001400b82be800b002400280171d3a0162011cbdd1c71002600b8365000a02240194005811200c406c802b079e03040658089002e00e402080a71d6a1d1400486c106ca00b403688e70046113c00240098082029c06583cf1d6a1d1415880390056030400480fd008e3a6c002cf39000a030400b804b1c6e03ac73940478196029c0608089002e0434011c74500461274002804b1c6e03d46f640238e8a001402580468013032c1e78041014e3ad43a282b1019e00ac0608089033e068478883ef0712040c01f80230aa2002411180851002070c08f80479dee3bbc0c18dec8057030401540418072020c077403f815e33ca01cc017018201dc06580af01e21a34158874509ea1b240618bdd1c6238b471786231c65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26634 : (runProg 6 (evenMask 217) (s26634,get4 s26634 0) p26634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26634 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4916,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1712,(R (R Z5556 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6919,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z165,Z3735,Z165,Z165⟩,⟨(R u88 Z1135 88),(R (R Z5051 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1941,Z5745,Z1941,Z1941⟩,⟨Z2660,Z7259,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4112 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5163,Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6038,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2871⟩,⟨⟨Z563,Z4479,Z563,Z563⟩,⟨(R u29 Z1483 29),(R Z5328 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z6721,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨(R Z930 u84 84),(R Z4945 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,(R Z5609 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6995,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨(R u88 Z1181 88),Z5071,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,(R Z5794 u103 103),Z1967,Z1967⟩,⟨Z2736,Z7495,Z2736,Z2736⟩⟩,⟨⟨Z486,Z4176,Z486,Z486⟩,⟨Z1386,Z5188,Z1386,Z1386⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,(R u113 Z2927 113)⟩,⟨⟨(R u108 Z601 108),(R (R Z4579 u60 60) u124 124),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1506 29),(R Z5383 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6753,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,(R Z4983 u103 103),Z991,Z991⟩,⟨Z1830,(R (R Z5650 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z7082,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3847,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5097,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2001,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2001,Z2001⟩,⟨Z2780,Z7552,Z2780,Z2780⟩⟩,⟨⟨Z507,Z4235,Z507,Z507⟩,⟨Z1409,Z5238,Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z6378,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z2993 u124 124)⟩,⟨⟨Z715,(R Z4636 u103 103),Z715,Z715⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6810,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R Z5021 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),(R (R Z5705 u60 60) u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2603 113),Z7122,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3878,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,Z5133,Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z5966,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u127 Z2828 127),Z7711,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z543,Z4331,Z543,Z543⟩,⟨Z1440,Z5283,Z1440,Z1440⟩,⟨(R u108 Z2273 108),Z6570,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u16 Z778 16),(R (R Z4711 u60 60) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1606,(R Z5483 u103 103),Z1606,Z1606⟩,⟨(R u16 Z2455 16),Z6857,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4921 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5564 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6951,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3741,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨Z1948,(R Z5761 u103 103),Z1948,Z1948⟩,⟨(R Z2677 u84 84),Z7280,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1358,Z1358⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,(R u88 Z2876 88)⟩,⟨⟨Z567,Z4527,Z567,Z567⟩,⟨(R u93 Z1487 93),(R Z5345 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6726,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R Z4950 u84 84),Z934,Z934⟩,⟨(R Z1812 u103 103),Z5620,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z7006,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3800,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1186,(R Z5077 u84 84),Z1186,Z1186⟩,⟨Z1971,(R (R Z5804 u60 60) u124 124),Z1971,Z1971⟩,⟨Z2750,Z7517,Z2750,Z2750⟩⟩,⟨⟨Z492,Z4182,Z492,Z492⟩,⟨Z1393,(R Z5199 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2176 108),Z6170,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u108 Z611 108),Z4595,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1510 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z6759,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z4997,Z998,Z998⟩,⟨(R Z1840 u44 44),(R Z5672 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2575,Z7087,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5108,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2031,Z5845,Z2031,Z2031⟩,⟨Z2784,Z7582,Z2784,Z2784⟩⟩,⟨⟨Z511,(R (R Z4244 u60 60) u124 124),Z511,Z511⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u108 Z2218 108),Z6418,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2997⟩,⟨⟨(R Z721 u80 80),Z4655,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),Z6815,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5027,Z1114,Z1114⟩,⟨(R u108 Z1862 108),Z5720,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2613 113),Z7144,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4051,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1336,Z5141,Z1336,Z1336⟩,⟨(R u8 Z2050 8),Z5986,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2841,Z7742,Z2841,Z2841⟩⟩,⟨⟨Z547,Z4355,Z547,Z547⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5290 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u108 Z2281 108),Z6606,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4723 u60 60) u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u88 Z1643 88),Z5494,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u108 Z2472 108),Z6862,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4926,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R (R Z5584 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6963,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3760,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),Z5062,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1954,(R (R Z5771 u60 60) u124 124),Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z7345,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z4155,Z463,Z463⟩,⟨Z1369,Z5174,Z1369,Z1369⟩,⟨(R Z2157 u44 44),Z6078,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u88 Z2882 88)⟩,⟨⟨Z573,(R (R Z4543 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1493 93),(R Z5358 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z4963 u60 60) u124 124),Z960,Z960⟩,⟨(R Z1817 u103 103),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z7013,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨(R u88 Z1229 88),(R Z5083 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1975,(R (R Z5811 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2762,Z7531,Z2762,Z2762⟩⟩,⟨⟨Z499,Z4210,Z499,Z499⟩,⟨Z1400,Z5209,Z1400,Z1400⟩,⟨Z2187,Z6349,Z2187,Z2187⟩,(R Z2968 u60 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4611 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),Z6795,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z5004 u103 103),Z1005,Z1005⟩,⟨Z1848,(R Z5680 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z7092,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3861,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨Z2036,(R (R Z5860 u60 60) u124 124),Z2036,Z2036⟩,⟨Z2797,Z7597,Z2797,Z2797⟩⟩,⟨⟨Z528,(R Z4280 u84 84),Z528,Z528⟩,⟨Z1419,Z5261,Z1419,Z1419⟩,⟨(R u108 Z2223 108),Z6514,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3019⟩,⟨⟨Z750,(R (R Z4683 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),Z6834,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R Z5034 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5727 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z7158,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4091 u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1344,(R Z5149 u103 103),Z1344,Z1344⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨Z2852,Z7770,Z2852,Z2852⟩⟩,⟨⟨Z555,Z4426,Z555,Z555⟩,⟨(R (R Z1465 u84 84) u124 124),Z5303,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R u108 Z2291 108) u124 124),Z6662,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3180⟩,⟨⟨(R u16 Z787 16),Z4906,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6891,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,Z4933,Z907,Z907⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R u113 Z2520 113),Z6984,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1177 88),Z5067,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1961,(R Z5789 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z7376,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,⟨Z1382,Z5183,Z1382,Z1382⟩,⟨(R Z2162 u44 44),Z6114,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2887⟩,⟨⟨(R u16 Z582 16),Z4556,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),(R Z5373 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6743,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u84 84),(R (R Z4976 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,(R (R Z5640 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z7028,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5090,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1996,(R Z5828 u103 103),Z1996,Z1996⟩,⟨Z2774,Z7542,Z2774,Z2774⟩⟩,⟨⟨Z503,(R Z4223 u103 103),Z503,Z503⟩,⟨Z1404,(R Z5227 u103 103),Z1404,Z1404⟩,⟨Z2206,Z6362,Z2206,Z2206⟩,Z2979⟩,⟨⟨Z671,(R Z4625 u103 103),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z6803,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z5010,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1853 108),(R (R Z5690 u60 60) u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2589 49),Z7099,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨Z1323,(R (R Z5124 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u8 Z2040 8),(R (R Z5869 u60 60) u124 124),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2813 u63 63),Z7697,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z536,(R (R (R Z4304 u60 60) u84 84) u124 124),Z536,Z536⟩,⟨Z1427,(R Z5277 u103 103),Z1427,Z1427⟩,⟨Z2235,Z6539,Z2235,Z2235⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z773 u80 80),(R (R Z4699 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5475,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6842,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3352⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3718,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u88 Z1125 88),(R (R Z5044 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,(R (R Z5735 u60 60) u124 124),Z1924,Z1924⟩,⟨(R Z2650 u60 60),Z7207,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4103,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨(R (R Z2081 u72 72) u103 103),Z6018,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2866 u24 24),Z7803,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z559,Z4447,Z559,Z559⟩,⟨(R u29 Z1473 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6714,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3195⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4911,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5539 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6896,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z796 16),Z4917,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1723,Z5557,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6946,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R u88 Z1137 88),Z5052,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,(R (R Z5747 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2666,Z7266,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5165 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6047,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2872⟩,⟨⟨Z564,Z4519,Z564,Z564⟩,⟨(R u93 Z1484 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6722,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R Z4946 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1770,(R (R Z5614 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z6996,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨(R u88 Z1182 88),(R Z5073 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨Z2745,Z7496,Z2745,Z2745⟩⟩,⟨⟨Z488,(R (R Z4178 u60 60) u124 124),Z488,Z488⟩,⟨Z1389,(R (R Z5190 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u108 Z2173 108),Z6150,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u113 Z2928 113)⟩,⟨⟨Z605,Z4583,Z605,Z605⟩,⟨(R u29 Z1507 29),(R Z5385 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6755,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z4984,Z992,Z992⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z7084,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3848,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,Z5098,Z1254,Z1254⟩,⟨Z2002,(R (R Z5840 u60 60) u124 124),Z2002,Z2002⟩,⟨Z2781,Z7558,Z2781,Z2781⟩⟩,⟨⟨Z508,Z4236,Z508,Z508⟩,⟨Z1410,(R Z5239 u103 103),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z6382,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z6812,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z5022,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1859 108),(R (R Z5714 u60 60) u124 124),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2604 113),Z7129,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3879,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1332,(R (R Z5135 u60 60) u124 124),Z1332,Z1332⟩,⟨(R u8 Z2046 8),Z5974,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u127 Z2831 127),Z7718,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z544,Z4336,Z544,Z544⟩,⟨Z1442,(R Z5286 u103 103),Z1442,Z1442⟩,⟨(R u108 Z2275 108),Z6578,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4715,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1628 u24 24),(R Z5484 u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2456 u44 44),Z6858,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R (R Z5569 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6954,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3756,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1167,Z5059,Z1167,Z1167⟩,⟨Z1950,(R Z5764 u103 103),Z1950,Z1950⟩,⟨(R (R Z2678 u84 84) u124 124),Z7312,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,(R Z5170 u103 103),Z1359,Z1359⟩,⟨Z2145,Z6062,Z2145,Z2145⟩,(R u88 Z2879 88)⟩,⟨⟨Z568,Z4534,Z568,Z568⟩,⟨(R u93 Z1489 93),(R Z5347 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6727,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4955,Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z5622 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z7008,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3813,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1190,(R Z5079 u84 84),Z1190,Z1190⟩,⟨Z1972,Z5807,Z1972,Z1972⟩,⟨Z2754,Z7519,Z2754,Z2754⟩⟩,⟨⟨Z496,Z4183,Z496,Z496⟩,⟨Z1394,(R (R Z5200 u84 84) u103 103),Z1394,Z1394⟩,⟨(R u108 Z2177 108),Z6202,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2946⟩,⟨⟨(R Z612 u80 80),Z4599,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z6761,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z999,(R (R Z4999 u60 60) u124 124),Z999,Z999⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z7089,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3855,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,(R (R Z5850 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2785,Z7583,Z2785,Z2785⟩⟩,⟨⟨Z512,Z4247,Z512,Z512⟩,⟨Z1415,Z5253,Z1415,Z1415⟩,⟨(R u108 Z2219 108),Z6426,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z2998 u124 124)⟩,⟨⟨Z722,(R (R Z4663 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1567 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6830,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),(R Z5030 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1864 108),(R (R Z5722 u60 60) u124 124),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2614 113),Z7146,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4052,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨Z2845,Z7743,Z2845,Z2845⟩⟩,⟨⟨Z548,Z4356,Z548,Z548⟩,⟨(R Z1462 u124 124),Z5293,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2283 108),Z6610,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3158⟩,⟨⟨(R u16 Z783 16),(R (R Z4724 u60 60) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1647 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u108 Z2473 108),Z6869,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6965,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨(R Z1172 u24 24),Z5064,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,(R (R Z5780 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7348,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,⟨Z1370,(R (R Z5175 u60 60) u124 124),Z1370,Z1370⟩,⟨(R Z2158 u44 44),Z6082,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u88 Z2884 88)⟩,⟨⟨(R u16 Z576 16),(R (R Z4544 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6735,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,Z4968,Z962,Z962⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z7015,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,Z3824,Z282,Z282⟩,⟨(R u88 Z1231 88),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1976,(R (R Z5814 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2769,Z7533,Z2769,Z2769⟩⟩,⟨⟨Z500,Z4211,Z500,Z500⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,(R Z2970 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4612 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5408 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6798,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,Z5005,Z1009,Z1009⟩,⟨(R u108 Z1849 108),(R Z5682 u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2586 49),Z7093,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,Z3866,Z314,Z314⟩,⟨Z1307,(R Z5119 u103 103),Z1307,Z1307⟩,⟨(R u8 Z2037 8),(R (R Z5863 u60 60) u124 124),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2808 u63 63),Z7606,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z531,(R Z4285 u84 84),Z531,Z531⟩,⟨Z1421,Z5263,Z1421,Z1421⟩,⟨(R u108 Z2224 108),Z6534,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z767,Z4687,Z767,Z767⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5461 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2409 109),Z6835,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z5037,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z7160,Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4095,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1345,(R (R Z5154 u60 60) u124 124),Z1345,Z1345⟩,⟨(R (R Z2078 u72 72) u103 103),Z6010,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2857,Z7771,Z2857,Z2857⟩⟩,⟨⟨Z556,Z4427,Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z6674,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3181⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4907,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5506 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6892,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R (R Z4934 u60 60) u124 124),Z908,Z908⟩,⟨Z1760,Z5604,Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6986,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1178 88),Z5068,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1962,(R Z5791 u103 103),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z7383,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z480,Z4170,Z480,Z480⟩,⟨Z1383,(R (R Z5184 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u108 Z2164 108),Z6126,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2893⟩,⟨⟨Z594,(R Z4559 u103 103),Z594,Z594⟩,⟨(R u29 Z1502 29),(R Z5378 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6745,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u84 84),Z4980,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,(R (R Z5644 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z7030,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5093,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1998,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1998,Z1998⟩,⟨Z2775,Z7543,Z2775,Z2775⟩⟩,⟨⟨Z504,Z4227,Z504,Z504⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨Z2207,Z6369,Z2207,Z2207⟩,Z2989⟩,⟨⟨(R u16 Z682 16),(R Z4627 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6807,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3674,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R (R Z5695 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z7101,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1327,Z5125,Z1327,Z1327⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨(R u127 Z2815 127),Z7699,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z537,(R Z4308 u84 84),Z537,Z537⟩,⟨Z1430,Z5280,Z1430,Z1430⟩,⟨Z2241,Z6546,Z2241,Z2241⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R Z774 u80 80),(R (R Z4700 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5476,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6848,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3719,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1131,Z5047,Z1131,Z1131⟩,⟨Z1936,(R (R Z5740 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2651,Z7243,Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z4109 u60 60) u124 124),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨(R Z2082 u72 72),Z6022,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2867,Z7805,Z2867,Z2867⟩⟩,⟨⟨Z560,Z4451,Z560,Z560⟩,⟨(R u29 Z1474 29),(R Z5318 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z6717,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3197⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4912,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6906,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4918 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1733,(R Z5561 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6948,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3738,Z182,Z182⟩,⟨Z1140,(R (R Z5054 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1946,(R (R Z5750 u60 60) u124 124),Z1946,Z1946⟩,⟨(R Z2675 u124 124),Z7267,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z5167 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z6049,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2873 88)⟩,⟨⟨Z565,(R Z4522 u103 103),Z565,Z565⟩,⟨(R u93 Z1485 93),(R Z5335 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6723,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R Z4947 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1788,(R Z5617 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2526 49),Z6998,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3797,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u88 Z1183 88),(R Z5074 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,(R (R Z5799 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2748,Z7514,Z2748,Z2748⟩⟩,⟨⟨Z489,(R (R Z4179 u60 60) u124 124),Z489,Z489⟩,⟨Z1390,(R Z5194 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2174 108),Z6166,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u108 Z606 108),Z4584,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1508 29),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6756,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z4986,Z993,Z993⟩,⟨Z1834,(R (R Z5660 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z7085,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z298,Z3850,Z298,Z298⟩,⟨(R u29 Z1255 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z5843,Z2003,Z2003⟩,⟨Z2782,Z7560,Z2782,Z2782⟩⟩,⟨⟨Z509,(R (R Z4242 u60 60) u124 124),Z509,Z509⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨(R Z2213 u44 44),Z6389,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),Z6813,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z5025,Z1091,Z1091⟩,⟨Z1860,(R Z5717 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z7137,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3881,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1333,Z5138,Z1333,Z1333⟩,⟨(R u8 Z2048 8),Z5977,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2836 u103 103),Z7733,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z545,Z4351,Z545,Z545⟩,⟨Z1445,(R Z5287 u103 103),Z1445,Z1445⟩,⟨(R u108 Z2277 108),Z6582,(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u16 Z780 16),Z4716,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1637 88),Z5489,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u108 Z2466 108),Z6859,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4923,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R (R Z5578 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6960,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3758,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1169 u24 24),Z5060,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1951,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1951,Z1951⟩,⟨(R (R Z2679 u84 84) u124 124),Z7327,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨Z2154,Z6066,Z2154,Z2154⟩,Z2880⟩,⟨⟨(R u16 Z570 16),Z4536,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6728,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,Z4959,Z941,Z941⟩,⟨(R Z1814 u103 103),(R Z5625 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z7010,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3816,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1193,(R (R Z5080 u84 84) u103 103),Z1193,Z1193⟩,⟨Z1973,(R (R Z5808 u60 60) u124 124),Z1973,Z1973⟩,⟨Z2755,Z7523,Z2755,Z2755⟩⟩,⟨⟨Z497,Z4184,Z497,Z497⟩,⟨Z1395,(R Z5203 u84 84),Z1395,Z1395⟩,⟨(R u108 Z2178 108),Z6270,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2965⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4603,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z6768,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,Z5002,Z1003,Z1003⟩,⟨(R u108 Z1846 108),(R (R Z5677 u60 60) u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2577 49),Z7090,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3856,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1292 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2033,(R (R Z5854 u60 60) u124 124),Z2033,Z2033⟩,⟨Z2786,Z7589,Z2786,Z2786⟩⟩,⟨⟨Z519,(R Z4256 u84 84),Z519,Z519⟩,⟨Z1416,(R (R Z5255 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u108 Z2221 108),Z6430,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z2999⟩,⟨⟨Z724,Z4667,Z724,Z724⟩,⟨(R u93 Z1580 93),(R Z5456 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),Z6831,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),(R Z5032 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1867,Z5723,Z1867,Z1867⟩,⟨(R u113 Z2615 113),Z7147,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4056,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1342,(R (R Z5145 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2068,Z5994,Z2068,Z2068⟩,⟨Z2846,Z7754,Z2846,Z2846⟩⟩,⟨⟨Z551,Z4363,Z551,Z551⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5295 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u108 Z2286 108),Z6617,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3169⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4904,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u88 Z1650 88),Z5499,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u108 Z2478 108),Z6871,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R Z4929 u103 103),Z894,Z894⟩,⟨Z1756,(R Z5600 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6966,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),(R Z5065 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,(R (R Z5783 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z7349,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,(R Z4159 u103 103),Z472,Z472⟩,⟨Z1380,Z5176,Z1380,Z1380⟩,⟨(R Z2159 u44 44),Z6086,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u88 Z2885 88)⟩,⟨⟨(R u16 Z577 16),Z4547,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1496 93),(R Z5368 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,(R Z4971 u103 103),Z979,Z979⟩,⟨Z1819,(R (R Z5635 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨(R u88 Z1236 88),(R Z5086 u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1983,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1983,Z1983⟩,⟨Z2770,Z7540,Z2770,Z2770⟩⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨Z1402,Z5217,Z1402,Z1402⟩,⟨Z2203,Z6351,Z2203,Z2203⟩,(R Z2972 u60 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1010 u24 24),Z5007,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1850,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7094,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3868,Z315,Z315⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨Z2038,Z5864,Z2038,Z2038⟩,⟨(R Z2809 u63 63),Z7607,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z533,(R Z4288 u84 84),Z533,Z533⟩,⟨Z1424,(R (R Z5265 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u108 Z2225 108),Z6537,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R Z771 u80 80),(R (R Z4697 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6839,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3341⟩⟩,⟨⟨⟨Z139,Z3715,Z139,Z139⟩,⟨(R u88 Z1122 88),(R (R Z5039 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),(R Z5730 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,Z7164,Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4099,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1346,(R Z5157 u103 103),Z1346,Z1346⟩,⟨(R (R Z2079 u72 72) u103 103),Z6014,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2864 u24 24),Z7773,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z557,Z4435,Z557,Z557⟩,⟨(R u29 Z1470 29),Z5305,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6677,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3182⟩,⟨⟨(R u16 Z789 16),Z4908,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6893,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4935,Z926,Z926⟩,⟨Z1761,(R (R Z5605 u60 60) u124 124),Z1761,Z1761⟩,⟨Z2522,Z6989,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3769,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),Z5069,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1963,(R Z5792 u103 103),Z1963,Z1963⟩,⟨(R Z2731 u125 125),Z7490,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨Z1384,Z5185,Z1384,Z1384⟩,⟨(R u108 Z2165 108),Z6138,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u108 Z595 108),Z4576,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1504 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6747,Z2329,Z2329⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u84 84),Z4981,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z7039,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5095,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1999,(R Z5830 u103 103),Z1999,Z1999⟩,⟨Z2777,Z7544,Z2777,Z2777⟩⟩,⟨⟨Z505,Z4231,Z505,Z505⟩,⟨Z1407,(R (R Z5232 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2209,Z6370,Z2209,Z2209⟩,Z2990⟩,⟨⟨Z696,(R Z4631 u103 103),Z696,Z696⟩,⟨(R u93 Z1536 93),(R Z5423 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),Z6808,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1855 108),(R (R Z5699 u60 60) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2591 49),Z7104,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1328,Z5129,Z1328,Z1328⟩,⟨(R u8 Z2043 8),Z5958,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u127 Z2818 127),Z7706,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z539,Z4326,Z539,Z539⟩,⟨(R Z1437 u60 60),Z5281,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2269 108),Z6550,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z775 u80 80),Z4703,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5478 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6850,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3359⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3721,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u88 Z1133 88),(R (R Z5048 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1937,Z5743,Z1937,Z1937⟩,⟨(R Z2652 u60 60),Z7245,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4110 u60 60) u124 124),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1350,Z5161,Z1350,Z1350⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨Z2869,Z7811,Z2869,Z2869⟩⟩,⟨⟨Z561,Z4454,Z561,Z561⟩,⟨(R u29 Z1477 29),(R Z5320 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6718,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3199⟩,⟨⟨(R u16 Z793 16),(R Z4913 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6908,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4919,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6949,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3739,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1146,(R Z5057 u84 84),Z1146,Z1146⟩,⟨Z1947,(R (R Z5758 u60 60) u124 124),Z1947,Z1947⟩,⟨(R (R Z2676 u84 84) u124 124),Z7271,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4128 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R Z5168 u103 103),Z1357,Z1357⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,(R u88 Z2875 88)⟩,⟨⟨(R u16 Z566 16),(R Z4523 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),(R Z5343 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6725,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z5618,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z7004,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3799,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u88 Z1184 88),(R Z5075 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1970,Z5800,Z1970,Z1970⟩,⟨Z2749,Z7516,Z2749,Z2749⟩⟩,⟨⟨Z491,(R (R Z4180 u60 60) u124 124),Z491,Z491⟩,⟨Z1392,(R Z5196 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2175 108),Z6167,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u108 Z607 108),(R Z4591 u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1509 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3286 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R (R Z4988 u60 60) u124 124),Z997,Z997⟩,⟨Z1837,(R (R Z5669 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2574,Z7086,Z2574,Z2574⟩⟩,⟨⟨(R Z299 u72 72),Z3852,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5107 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R (R Z5844 u60 60) u124 124),Z2030,Z2030⟩,⟨Z2783,Z7580,Z2783,Z2783⟩⟩,⟨⟨Z510,(R (R Z4243 u60 60) u124 124),Z510,Z510⟩,⟨Z1413,(R (R Z5244 u60 60) u124 124),Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z6406,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z720 u80 80),(R Z4643 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z6814,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z5026 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u108 Z1861 108),Z5718,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2612 113),Z7142,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3889,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z5139,Z1335,Z1335⟩,⟨(R u8 Z2049 8),Z5978,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2840,Z7735,Z2840,Z2840⟩⟩,⟨⟨Z546,Z4354,Z546,Z546⟩,⟨Z1451,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1451,Z1451⟩,⟨(R u108 Z2279 108),Z6589,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 Z781 16),(R (R Z4722 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1641 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u108 Z2467 108),Z6860,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4924,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5579,Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6961,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3759,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1170 u24 24),Z5061,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1953,Z5769,Z1953,Z1953⟩,⟨(R (R Z2680 u84 84) u124 124),Z7343,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,(R u88 Z2881 88)⟩,⟨⟨(R u16 Z571 16),(R (R Z4542 u60 60) u124 124),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6730,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,Z4961,Z959,Z959⟩,⟨Z1815,(R Z5627 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z7011,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3821,Z267,Z267⟩,⟨Z1200,(R Z5081 u84 84),Z1200,Z1200⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2757,Z7526,Z2757,Z2757⟩⟩,⟨⟨Z498,Z4203,Z498,Z498⟩,⟨Z1396,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1396,Z1396⟩,⟨Z2182,Z6274,Z2182,Z2182⟩,(R Z2967 u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4608,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5403 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6793,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,Z5003,Z1004,Z1004⟩,⟨Z1847,Z5678,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z7091,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3857,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1293 93),Z5116,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2034 8),(R (R Z5857 u60 60) u124 124),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2787,Z7592,Z2787,Z2787⟩⟩,⟨⟨Z522,(R Z4270 u84 84),Z522,Z522⟩,⟨Z1418,Z5259,Z1418,Z1418⟩,⟨(R u108 Z2222 108),Z6510,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3015⟩,⟨⟨(R u16 Z729 16),Z4675,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1581 93),Z5457,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6833,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,(R Z5725 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z7151,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4080,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨Z2070,Z5998,Z2070,Z2070⟩,⟨Z2851,Z7756,Z2851,Z2851⟩⟩,⟨⟨Z554,Z4364,Z554,Z554⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5300 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6654,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3179⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4905 u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1655 u80 80),(R (R Z5500 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),Z6887,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3539,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,Z4930,Z906,Z906⟩,⟨Z1757,Z5601,Z1757,Z1757⟩,⟨(R u113 Z2519 113),Z6968,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),Z5066,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1960,(R (R Z5786 u60 60) u124 124),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7371,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,⟨Z1381,(R (R Z5180 u60 60) u124 124),Z1381,Z1381⟩,⟨(R Z2160 u44 44),Z6089,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u88 Z2886 88)⟩,⟨⟨Z579,Z4555,Z579,Z579⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5370 u60 60) u84 84) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),Z6742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u84 84),Z4974,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z5636,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7024,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨(R u88 Z1242 88),Z5089,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1984,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1984,Z1984⟩,⟨Z2771,Z7541,Z2771,Z2771⟩⟩,⟨⟨Z502,Z4219,Z502,Z502⟩,⟨Z1403,(R (R Z5219 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,Z2978⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5410 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6801,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R (R Z5009 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u108 Z1852 108),Z5688,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2588 49),Z7096,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨Z1322,Z5123,Z1322,Z1322⟩,⟨(R u8 Z2039 8),(R (R Z5866 u60 60) u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2810,Z7618,Z2810,Z2810⟩⟩,⟨⟨Z534,(R Z4298 u84 84),Z534,Z534⟩,⟨Z1425,(R (R Z5274 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2234,Z6538,Z2234,Z2234⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R Z772 u80 80),(R (R Z4698 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5473 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z6840,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3716,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u88 Z1124 88),Z5040,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1920 u103 103),Z5733,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2649 u60 60),Z7166,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z366 8),Z4100,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1347,Z5158,Z1347,Z1347⟩,⟨(R (R Z2080 u72 72) u103 103),Z6017,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2865 u24 24),Z7784,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z558,(R Z4439 u103 103),Z558,Z558⟩,⟨(R u29 Z1471 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6713,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3183⟩,⟨⟨(R u16 Z790 16),Z4910,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z6895,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z929,(R Z4939 u84 84),Z929,Z929⟩,⟨Z1762,Z5606,Z1762,Z1762⟩,⟨(R u49 Z2523 49),Z6991,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1966,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1966,Z1966⟩,⟨Z2734,Z7493,Z2734,Z2734⟩⟩,⟨⟨Z483,Z4174,Z483,Z483⟩,⟨Z1385,(R (R Z5187 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u108 Z2166 108),Z6139,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u108 Z600 108),(R (R Z4577 u60 60) u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1505 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6751,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z4982,Z988,Z988⟩,⟨Z1828,(R (R Z5647 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z7054,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3843,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5096,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2000,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2000,Z2000⟩,⟨Z2779,Z7545,Z2779,Z2779⟩⟩,⟨⟨Z506,Z4234,Z506,Z506⟩,⟨Z1408,Z5233,Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z6371,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2991⟩,⟨⟨Z714,(R Z4635 u103 103),Z714,Z714⟩,⟨Z1552,Z5426,Z1552,Z1552⟩,⟨(R u109 Z2362 109),Z6809,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z5019,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R (R Z5702 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z7120,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3877,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1329,Z5131,Z1329,Z1329⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨(R u127 Z2822 127),Z7707,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z542,Z4327,Z542,Z542⟩,⟨(R Z1438 u60 60),(R (R Z5282 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2272 108),Z6557,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u127 Z3038 127)⟩,⟨⟨Z776,(R (R Z4710 u60 60) u124 124),Z776,Z776⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5479,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2435,Z6853,Z2435,Z2435⟩,Z3397⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3733,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u88 Z1134 88),Z5049,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1940,(R (R Z5744 u60 60) u124 124),Z1940,Z1940⟩,⟨(R Z2653 u60 60),Z7257,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z406,(R (R Z4111 u60 60) u124 124),Z406,Z406⟩,⟨Z1353,(R (R Z5162 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u88 Z2870 88)⟩,⟨⟨Z562,Z4463,Z562,Z562⟩,⟨(R u29 Z1478 29),(R Z5322 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2302 45),Z6720,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3202⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4914,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6911,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26634 ok26634)
