import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s34962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 112163608428616) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151800) (lf 1130517865075179532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1044943972181000200) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3309861) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 94568469331996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127557309112516) (lf 792718756635082774) (lf 127557309112516) (lf 127557309112516)) (node (lf 68727060930605) (lf 9445804904922567524374) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 3178857) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7527091332868290822190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1130531061630828592) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 9003074065242245660740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 138548935098396) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 9298122893429356281928) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1130537660848177232) (lf 6241820749) (lf 6241820749)) (lf 17114783959))) (node (node (node (lf 1409359877) (lf 17249050817) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 2064508) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111747289221) (lf 738675560569667598) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 8707529812508821061644) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707914) (lf 3309873) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715618958) (lf 6420241643651337650206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 1153006726825377814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 9076734923155465437220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84023517546408279848181778) (lf 3162487) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135802102669479) (lf 9372026949020989390894) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1130517868027969592) (lf 135804116164807) (lf 135804116164807)) (node (lf 132506789224625) (lf 8707908152260916215888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990895282651873428) (lf 95669054717996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 85221680726024) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911)) (lf 16443580601))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 6715326495137909162008) (lf 1417261) (lf 1417261)) (node (lf 126457260597382) (lf 1098963530759962638) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781959) (lf 9445831921022773657612) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3473723) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 138549069316126) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 1153011674963247140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584177088541573166) (lf 9445615768031868780592) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 9371909859828724056118) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272537) (lf 1130531062973005892) (lf 6510272537) (lf 6510272537)) (lf 2007157)) (node (node (lf 6509813785) (lf 112161863598126) (lf 6509813785) (lf 6509813785)) (node (lf 4362592287) (lf 108862053597192) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 1153059509825962102) (lf 794705) (lf 794705)) (lf 114852675792889672658419804))) (node (node (node (lf 13356032135) (lf 3162391) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 112160387203096) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 936833944576983060) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 8707908119275567382548) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864371) (lf 8855301941074556616748) (lf 64325255864371) (lf 64325255864371)) (node (lf 131956429430988) (lf 1130534359494672422) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 8707755016679445807160) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 204821) (lf 123155503644696) (lf 204821) (lf 204821)) (node (lf 12953526425) (lf 8265096213702441074752) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (lf 139104664461493)) (node (node (lf 12148121765) (lf 109963377180726) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 140746079297544) (lf 17114325167) (lf 17114325167)) (node (lf 1594336947366314084) (lf 891803990382395400) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304358953199)))) (node (node (node (node (lf 155655) (lf 17249067261) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1130533258238197772) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1044949469739221000) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997285959254020) (lf 3227943) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 98966515908636) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1130511268676403222) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 7674674287159932289060) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6641530511650192507012) (lf 3309929) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 8855256906177794457646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1130534360165761072) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 8560226107782356140102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 139652204838996) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1130533264412213352) (lf 6241755165) (lf 6241755165)) (lf 16577650871))) (node (node (node (lf 2483134469) (lf 17248952545) (lf 2483134469) (lf 2483134469)) (node (lf 127555698294950) (lf 138552693194836) (lf 127555698294950) (lf 127555698294950)) (node (lf 1026932878649892996) (lf 828747553117241358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927751) (lf 9445471633052583362572) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750411) (lf 3473717) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695688749) (lf 6715398556030482104350) (lf 62125695688749) (lf 62125695688749)) (node (lf 112713566560397) (lf 828752501791981604) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 8707745999584586399782) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1130533261190987832) (lf 135804653068439) (lf 135804653068439)) (node (lf 8892402629997261095088) (lf 9003074085033454960744) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080563215) (lf 109962706092076) (lf 2080563215) (lf 2080563215)) (node (lf 12953559197) (lf 85222217662472) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 1130538762238869612) (lf 8523604055) (lf 8523604055)) (lf 140753999134904))) (node (node (node (lf 4764803079) (lf 3227913) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 8264916047727113371672) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 1153059502846640142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 9445615749340171108366) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080969475564880044) (lf 7379481350381815316524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192781) (lf 1130504672680280102) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 9445624775231123537968) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551489900678) (lf 3539327) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526455) (lf 9298059838636526469184) (lf 12953526455) (lf 12953526455)) (node (lf 5704851481) (lf 1130534361507938372) (lf 5704851481) (lf 5704851481)) (lf 13724904574675183108148)) (node (node (lf 6510092317) (lf 131953073193006) (lf 6510092317) (lf 6510092317)) (node (lf 8523341879) (lf 127553751547912) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 828743699054886920) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 114852565098911132447113276))) (node (node (node (lf 1188989884648439812) (lf 3391773) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 9371909843336049639448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 1062934734143586324) (lf 7047094345) (lf 7047094345)) (node (lf 16175145161) (lf 7674584207470803320854) (lf 16175145161) (lf 16175145161))) (node (node (lf 86321931657363) (lf 3244369) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 7822320301741961707564) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1130538757541249062) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202545) (lf 9076861034940148318264) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3825410057) (lf 86871887822876) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 8265105220901695832128) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (lf 69826975260727)) (node (node (lf 15369412773) (lf 123157516910646) (lf 15369412773) (lf 15369412773)) (node (lf 8657575999) (lf 1130484879725854732) (lf 8657575999) (lf 8657575999)) (node (lf 1925351) (lf 891809487940616200) (lf 1925351) (lf 1925351)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1138821) (lf 17249067249) (lf 1138821) (lf 1138821)) (node (lf 15637733541) (lf 123158993305676) (lf 15637733541) (lf 15637733541)) (node (lf 11953940561512800755716) (lf 1130537656284774412) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 1062977062656868360) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 3162411) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 7527172387765978988572) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921869) (lf 1044920335768289302) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 9445615761434799013924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 7527172397661583638574) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130538758212337712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363505) (lf 8707908146763358076998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4093878285) (lf 112160789856286) (lf 4093878285) (lf 4093878285)) (node (lf 4362575925) (lf 9298240000213807661152) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130537662458789992) (lf 16980386013) (lf 16980386013)) (lf 17249001717))) (node (node (node (lf 4630814725) (lf 9482770506746634698944) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783114616842) (lf 138553498501216) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1468229559387750471) (lf 1130512367651176462) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3473719) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369155862660497452) (lf 9371765731446508404766) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 114912724033677) (lf 936838892849070116) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 9445624769733565399078) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 8855337975369133785142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1130538758749208632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913395) (lf 9445840980998586548332) (lf 7986913395) (lf 7986913395))) (node (node (lf 999886538786652302) (lf 123156845821996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091061) (lf 91269867290632) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 1108016360619688046) (lf 17114603743) (lf 17114603743)) (lf 1024123))) (node (node (node (lf 2617434119) (lf 3178765) (lf 2617434119) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 98966247473176) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416071) (lf 1130494775867523092) (lf 5436416071) (lf 5436416071)) (node (lf 1621353597059760200) (lf 7231916391796985692180) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7379508371979579588652) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756680) (lf 1130512369261789222) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1144046262788374758) (lf 9076734929752535203888) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 31337759301653) (lf 95667712540696) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515703) (lf 9298077853035035983936) (lf 1515703) (lf 1515703)) (node (lf 1549285556453179416) (lf 1130538759554515012) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 16443662517)) (node (node (lf 1297089473536032792) (lf 109963242962996) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575607) (lf 130852286480392) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 828744798566531080) (lf 140752589668560) (lf 140752589668560)) (lf 9445872513900345000124))) (node (node (node (lf 1006739467) (lf 3522845) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 1098963531162615828) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8781478923887937257494) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 1130504673351368752) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084186161) (lf 8707755023276515573828) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715094462613) (lf 100066027552796) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 9298239982621621616704) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1153059506604736582) (lf 1728667) (lf 1728667)) (lf 13798732086116386390070)) (node (node (lf 56628540203047) (lf 109964048269376) (lf 56628540203047) (lf 56628540203047)) (node (lf 70922862534705) (lf 1130494775330652172) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 1153022668266995720) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204363) (lf 141304358904001) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 1736788) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 1153059502712422412) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1108015258624950280) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3457327) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 116558702215196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132727140365) (lf 1071941933532561430) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057823917) (lf 8560226089090658467876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447000599) (lf 3408241) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 1130511270958104632) (lf 7986667591) (lf 7986667591)) (node (lf 141303419347153) (lf 9076861042636729712710) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103914386137229) (lf 123155906297886) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 129752774959212) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1153059508886437992) (lf 14832803997) (lf 14832803997)) (lf 17249001657))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 139654889193596) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 1062934733740933134) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 9002947933666353479692) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3309881) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030849709) (lf 112160789856286) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 1062939682415673380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 7674674293757002055728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 6510272597) (lf 1130512371275055172) (lf 6510272597) (lf 6510272597)) (lf 16577880275)) (node (node (lf 2080612377) (lf 98967723868206) (lf 2080612377) (lf 2080612377)) (node (lf 9298023808193998979228) (lf 101165472088072) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587295) (lf 1108019659154571380) (lf 17114587295) (lf 17114587295)) (lf 2056435))) (node (node (node (lf 11208351879) (lf 3244303) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 8265006119719660945432) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528713) (lf 1130504671472320532) (lf 4899528713) (lf 4899528713)) (node (lf 15638257865) (lf 8707754996888236507156) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 3211591) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308920467) (lf 9297969755648862617644) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 1130531060959739942) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341934) (lf 9445804919216218685488) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 31337759301641) (lf 109961363914776) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 131954281152576) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 1130517868967493702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980549813)) (node (node (lf 1315106070263595045) (lf 123157382692916) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12819292335) (lf 135250333057032) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 1153003976569045000) (lf 942181) (lf 942181)) (lf 70927023792239))) (node (node (node (lf 13624254603) (lf 3178789) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 9371657643955939688476) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362699792580) (lf 1153059503249293332) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943787) (lf 9445624760937472376854) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 9372026947921477763116) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 1130512369932877872) (lf 7852433477) (lf 7852433477)) (node (lf 62129454063665) (lf 8707800059272789360708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165338640532) (lf 1277980) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 131954818023496) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1130533262801600592) (lf 6510321749) (lf 6510321749)) (lf 17114783987)) (node (node (lf 1324114369164140550) (lf 123158187999296) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 141300197728433) (lf 1130511268005314572) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 1062957271447273480) (lf 7047258149) (lf 7047258149)) (lf 70927023841345))))) (node (node (node (node (node (lf 90117) (lf 70926889525313) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1638472) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151792) (lf 1044920335097200652) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 1062958370958917640) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 3326245) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510351) (lf 8264916049926136627228) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 1130500273559961622) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 7674593222366639472676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670533) (lf 3211625) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 100067235512366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1062946279485440048) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 9076861041537218084932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253979) (lf 139648446742556) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 9372026963314640552008) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1130538760359821392) (lf 8389369941) (lf 8389369941)) (lf 17114783927))) (node (node (node (lf 2483101701) (lf 141304224686305) (lf 2483101701) (lf 2483101701)) (node (lf 1044936280432230564) (lf 2080894) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840311429) (lf 747682759824424974) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 9445408582657800060940) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 3375413) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 1153059503383511062) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 9445669804630327558180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 7527136372163099492404) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1044936279022436408) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419117745) (lf 9076861048134287851600) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 990895282651873420) (lf 98967589650476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 137998238859272) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135)) (lf 17248886969))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 86871619387416) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575462789254) (lf 1107970730014720014) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 7674584203072756809742) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 139648580960286) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898083468) (lf 1153059504323035172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584177088541540398) (lf 7674737344151785357360) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405154423445291032) (lf 109964048269376) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839069209) (lf 1062957274601717828) (lf 5839069209) (lf 5839069209)) (lf 68727329415253)) (node (node (lf 6510092319) (lf 1425454) (lf 6510092319) (lf 6510092319)) (node (lf 8523358271) (lf 138001997414408) (lf 8523358271) (lf 8523358271)) (node (lf 1056865) (lf 1152998479010824200) (lf 1056865) (lf 1056865)) (lf 114852675792889672658419772))) (node (node (node (lf 891803995751956615) (lf 3277079) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 130303739076749) (lf 131951596797976) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 1130517865612050452) (lf 7047028805) (lf 7047028805)) (node (lf 1908965) (lf 9076861015148939018260) (lf 1908965) (lf 1908965))) (node (node (lf 83418980840616371656237074) (lf 3293515) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 29140480991253) (lf 9298023798844391161900) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430984) (lf 1098969578946330662) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084202601) (lf 9445624779629170049080) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759285257) (lf 131951596797976) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581241) (lf 8855392024062220468288) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (lf 9298262528114529304756)) (node (node (lf 11611185285) (lf 112162400469046) (lf 11611185285) (lf 11611185285)) (node (lf 17114325151) (lf 140754333728776) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1062940778772611080) (lf 1892581) (lf 1892581)) (lf 141304358887647)))) (node (node (node (node (lf 155659) (lf 141304359002353) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 139651399532616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734412161093) (lf 1071941932861472780) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1062963868517138440) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474035109892) (lf 3260711) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131404458762415) (lf 7379562406379015110684) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 891797948437413910) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 9445561718239270469668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3342697) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1098975076504469552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 8707800060372300988486) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 138553498501216) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1071984265065775208) (lf 8389369885) (lf 8389369885)) (lf 140204310421687))) (node (node (node (lf 4630618117) (lf 17248952513) (lf 4630618117) (lf 4630618117)) (node (lf 127555698294948) (lf 139652204838996) (lf 127555698294948) (lf 127555698294948)) (node (lf 1026937276696404100) (lf 882790748645785614) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 9445480640251838119948) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448981879698046982) (lf 3506485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 95668115193886) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871693) (lf 882795697320525860) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 9445615762534310641702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 105565330604086) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1071957876786708536) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818464106941382832) (lf 9076861061328427384936) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86441664369572064459407374) (lf 112161729380396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 137998775795720) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 1153059509154873452) (lf 6376054815) (lf 6376054815)) (lf 135256306679992))) (node (node (node (lf 1543626759) (lf 3260681) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 8855211858086892765208) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528773) (lf 698140415546802196) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 9076861011850404134926) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7527055302971760164908) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 882796796832153638) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 8707800048277673082928) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026205551422750854) (lf 85772107743256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 9371846814931498893376) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510157849) (lf 1098986071620747332) (lf 6510157849) (lf 6510157849)) (lf 112434676543674628493180980)) (node (node (lf 6510092313) (lf 138550143057966) (lf 6510092313) (lf 6510092313)) (node (lf 4228243487) (lf 138004279394312) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1062930883167813640) (lf 123709958095056) (lf 123709958095056)) (lf 141304224719085))) (node (node (node (lf 9740205143286557491204) (lf 3440925) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 9372026936926361485336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416009) (lf 1130533258775068692) (lf 5436416009) (lf 5436416009)) (node (lf 1908937) (lf 7305658333195195957270) (lf 1908937) (lf 1908937))) (node (node (lf 99516071190675) (lf 3178841) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 7822338316140471222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1153012774474874918) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 9445795916415010439224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 204809) (lf 94568469331996) (lf 204809) (lf 204809)) (node (lf 417835) (lf 8855446067257749012544) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1107994370387132486) (lf 1826971) (lf 1826971)) (lf 69826975162423)) (node (node (lf 15369281669) (lf 131953610063926) (lf 15369281669) (lf 15369281669)) (node (lf 35738222010417) (lf 698140415009931276) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 1044931877552914440) (lf 1990887) (lf 1990887)) (lf 9445881521099734106302)))) (node (node (node (node (lf 1204357) (lf 17249067233) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 131955086458956) (lf 12416589991) (lf 12416589991)) (node (lf 11953940565910847266820) (lf 1107970729880502284) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676901) (lf 1071984262045827080) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3375405) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 7822320292945868685340) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 1130531059885998102) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 7674737337554715590692) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 109962840309806) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1153018272033013808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 8781695123058330501190) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6241361933) (lf 1294366) (lf 6241361933) (lf 6241361933)) (node (lf 4362575917) (lf 9372026976508780085344) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1108013062084804712) (lf 15101304989) (lf 15101304989)) (lf 16577896681))) (node (node (node (lf 10000375941) (lf 3162371) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 139653010145376) (lf 11745468587) (lf 11745468587)) (node (lf 1468220762355195910) (lf 936833944174329870) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040927463) (lf 8707754992490189996044) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3178809) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369155863667154990) (lf 7527136360068471586846) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130306155323533) (lf 1130517866685792292) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 9445669805729839185958) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834823) (lf 3416479) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 8855355989767643299894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1153022670079524920) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16577896691)) (node (node (lf 999903581552459926) (lf 131952938975276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12684992669) (lf 137999849668616) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1130538762373087342) (lf 15101321375) (lf 15101321375)) (lf 1040507))) (node (node (node (lf 4764917767) (lf 3195149) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 105563317338136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 792718756500865044) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551800392) (lf 8560081965106489327636) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 7527082324569524437036) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 936839992360697894) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 9445669811227397324848) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910037) (lf 98966247473176) (lf 1677910037) (lf 1677910037)) (node (lf 12416639129) (lf 116561118134336) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 1153029267149291588) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 139104664576181)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 138004682096648) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652176) (lf 891795194289242120) (lf 140752589652176) (lf 140752589652176)) (lf 9445872513899808129212))) (node (node (node (lf 5033271307) (lf 3359007) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 7822131141761518780444) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 1107970730417373204) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 9445561710542689075222) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 3490139) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 882802294390292528) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 8781541999571487998020) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101165338640532) (lf 105563585773596) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 9372026958916594040896) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1044949473161969744) (lf 2056395) (lf 2056395)) (lf 13798732086116386258998)) (node (node (lf 1324087980348203014) (lf 112163071557696) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8657575993) (lf 792718755963994124) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 891820483057057800) (lf 7315726437) (lf 7315726437)) (lf 2105473)))) (node (node (node (node (lf 80273610948740) (lf 141304358772929) (lf 80273610948740) (lf 80273610948740)) (node (lf 15637815461) (lf 1753174) (lf 15637815461) (lf 15637815461)) (node (lf 125908377215173) (lf 698139315632504846) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 1153051255569743880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907278172292) (lf 3178801) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 131951865233436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 1130534358420930582) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 8707800041680603316260) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650327059) (lf 3482023) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 131953073193006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839052823) (lf 891813891691561016) (lf 5839052823) (lf 5839052823)) (node (lf 141303419347121) (lf 9445795924111591833670) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506572181645) (lf 131951999451166) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 130852286586990) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1071986464089030764) (lf 16980353229) (lf 16980353229)) (lf 16577798329))) (node (node (node (lf 13221666949) (lf 3227907) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 6346382606463792283672) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 1130533258372415502) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 8781713105571002810380) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 3359035) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953460911) (lf 116558836432926) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 1071946881670430756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 9445561724836340236336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 3539325) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 138550679928886) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167561) (lf 936856485035114564) (lf 5839167561) (lf 5839167561)) (lf 16577880243)) (node (node (lf 4362330141) (lf 100067235512366) (lf 4362330141) (lf 4362330141)) (node (lf 1564735) (lf 138001057775624) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446814) (lf 1153055655428358260) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2056427))) (node (node (node (lf 13355835527) (lf 3424531) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 8855301930079440338968) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 882790749048438804) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 9445624759837960749076) (lf 1908967) (lf 1908967))) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089971177462849682) (lf 9371756731943835041836) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132506252353737) (lf 1062940781927301158) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 8707746009480191049784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910025) (lf 112160387203096) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 138551351017536) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (lf 16443547861)) (node (node (lf 1315106069726666756) (lf 138550545711156) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12819292319) (lf 138005219033096) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 936838887815544840) (lf 876647) (lf 876647)) (lf 115457138711704186634616894))) (node (node (node (lf 11476787339) (lf 3195173) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 6420241642551826022428) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249747652) (lf 738675561106538518) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 9445669796933746163734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 3162467) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 7822230230848925761582) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 936845489918836784) (lf 5704818709) (lf 5704818709)) (node (lf 70926083956785) (lf 9445669822222513602628) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12349284502) (lf 116558702215196) (lf 12349284502) (lf 12349284502)) (node (lf 1564843) (lf 7896161336625625464904) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1071971070926241872) (lf 6510321741) (lf 6510321741)) (lf 16577880279)) (node (node (lf 12282355879) (lf 131954281152576) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695665) (lf 891797947766325260) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1071964470836232200) (lf 7852630117) (lf 7852630117)) (lf 70927023743073))))) (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 123158724870216) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119024) (lf 1130531059214909452) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 1071965570347876360) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 3162407) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221931) (lf 9297933718055750565916) (lf 131403519221931) (lf 131403519221931)) (node (lf 1486246156249423882) (lf 1130504671606538262) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 68726792429613) (lf 7305703376888051138596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136348821) (lf 3228009) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 7822239238048180518958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 1130533260654116912) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 9445795923012080205892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286299) (lf 94568603549726) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 131955086458956) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1153035864219058256) (lf 6241820701) (lf 6241820701)) (lf 16577781975))) (node (node (node (lf 4630585349) (lf 141304224686273) (lf 4630585349) (lf 4630585349)) (node (lf 127555161342116) (lf 123159530176596) (lf 127555161342116) (lf 127555161342116)) (node (lf 1026937276964864197) (lf 1130494775464869902) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274535) (lf 7305649320498383061004) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 3391797) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 8264916051025648255006) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 747687708499165220) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 9076861023945032040484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546408279848181766) (lf 3277175) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 100617327796375) (lf 9298023803242437673012) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 1130531062167699512) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107210014928) (lf 9445795929609149972560) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8117414155484147122316) (lf 100067101294636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 85222083428360) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1108015261108060268) (lf 8523620447) (lf 8523620447)) (lf 140753999134952))) (node (node (node (lf 1543577607) (lf 3178761) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 7527046284777389129752) (lf 24741897609229) (lf 24741897609229)) (node (lf 126458200121478) (lf 1130538755930636302) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 8707655914397899292686) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607917) (lf 9372026940224896368670) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 792724804284579878) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 8560181059691454447664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7896026205551489900690) (lf 3473791) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405158271937331224) (lf 8265042170506912530496) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510256201) (lf 1130533261996294212) (lf 6510256201) (lf 6510256201)) (lf 68727329169461)) (node (node (lf 4362313753) (lf 116559910174766) (lf 4362313753) (lf 4362313753)) (node (lf 4228309039) (lf 114359611817992) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1152999578522468360) (lf 141302345490641) (lf 141302345490641)) (lf 114852675792889672658288700))) (node (node (node (lf 1188963496369373188) (lf 3326231) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6936768500368374268044) (lf 138548666662936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899512329) (lf 1044920335634071572) (lf 4899512329) (lf 4899512329)) (node (lf 16175145161) (lf 9445795896623801139220) (lf 16175145161) (lf 16175145161))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130537658029604902) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 9076734934150581715000) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677893641) (lf 138548666662936) (lf 1677893641) (lf 1677893641)) (node (lf 12953526425) (lf 9298113881832055013440) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (lf 2023543)) (node (node (lf 15369347237) (lf 1490998) (lf 15369347237) (lf 15369347237)) (node (lf 9371810785588483047582) (lf 698136016963354636) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 1153012772662198280) (lf 1925349) (lf 1925349)) (lf 141304358887615)))) (node (node (node (node (lf 1161938600137375748) (lf 141304359002337) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879637157) (lf 1671244) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565911115726917) (lf 1130534357749841932) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15638241445) (lf 1098992666072973320) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 3309863) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 105563585773596) (lf 131403519221903) (lf 131403519221903)) (node (lf 128656552321162) (lf 1130512368188047382) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057873101) (lf 7674728330355460833316) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957885309074) (lf 3244397) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 8855301942174068244526) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 1130537658700693552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 9002947965552190685254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 138554572243056) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1130534363923857512) (lf 15101305045) (lf 15101305045)) (lf 140204310192311))) (node (node (node (lf 2483200005) (lf 17248821441) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (node (lf 1026937276964839556) (lf 1130511268139532302) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798663) (lf 7305703363693911605260) (lf 7986798663) (lf 7986798663))) (node (node (lf 1215988393071165446) (lf 3408183) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 62126769446957) (lf 9371729702649489375262) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301381) (lf 891802896575283236) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368015970476) (lf 8560181054193896308774) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421443301511) (lf 3219847) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1130534360702631992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818463007429755056) (lf 9076870070726705397868) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 122606218043535) (lf 1409068) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 90170355646472) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1099009161364930670) (lf 8523603999) (lf 8523603999)) (lf 140753999036600))) (node (node (node (lf 2617368583) (lf 3293449) (lf 2617368583) (lf 2617368583)) (node (lf 33538124849165) (lf 95667712540696) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 738675560972320788) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800420) (lf 9445804900524521013262) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 7822203208151649861676) (lf 3691405331) (lf 3691405331)) (node (lf 1513262256791060552) (lf 1130511269750145062) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203773485231) (lf 8781587024572645507120) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 112163071557696) (lf 12953526455) (lf 12953526455)) (node (lf 12691792315561036808216) (lf 1130537660042870852) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 16980549875)) (node (node (lf 1297071879068287000) (lf 139649654702126) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341871) (lf 129752774836232) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 1153002877057400840) (lf 140752589668572) (lf 140752589668572)) (lf 9445872513900345131228))) (node (node (node (lf 1188989885655097350) (lf 3473693) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8707709974640019669132) (lf 6346391615862070296604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 1071941933398343700) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 7674638250666331865110) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 3277145) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 8855355984270085161004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1153059504457252902) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 9445831945212029468728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 466969) (lf 95667980976156) (lf 466969) (lf 466969)) (node (lf 94905178124558540946620442) (lf 9298167925027583557696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (lf 69826975031351)) (node (node (lf 1026919682631049348) (lf 138550679928886) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362575929) (lf 738675560435449868) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 1153018270220419080) (lf 1990891) (lf 1990891)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1138823) (lf 17249067201) (lf 1138823) (lf 1138823)) (node (lf 15637815463) (lf 138552156323916) (lf 15637815463) (lf 15637815463)) (node (lf 11953940565911115702276) (lf 1130538755796418572) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 1071986461069115400) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3391789) (lf 112710479093893) (lf 112710479093893)) (node (lf 131404458746023) (lf 9371846795140289593372) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 1062934734277804054) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 8707755005684329529380) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 8855355985369596788782) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 1153059505128341552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347177) (lf 8781713137456840015942) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537050976269) (lf 116558836432926) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 9372081019704308629600) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1130538761970434152) (lf 14832804045) (lf 14832804045)) (lf 16577896633))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 138554572243056) (lf 11611234443) (lf 11611234443)) (node (lf 1468229558448218118) (lf 1044920335231418382) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577798375) (lf 9445624755439914237964) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3211577) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369155863667154988) (lf 105563719991326) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130306960629957) (lf 1044925283906158628) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574823) (lf 8707908129171172032550) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118207768879239) (lf 3441021) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 9371864823832450269238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1153059505665212472) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443662547)) (node (node (lf 999903581552459918) (lf 138550008840236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091053) (lf 96767425511432) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1153052356893474926) (lf 17114587351) (lf 17114587351)) (lf 2072827))) (node (node (node (lf 4765048839) (lf 3244301) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 7822284261949826400280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 1130500273425743892) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621357445551784008) (lf 7674674278363839266836) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 7822230229749414133804) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 1130517866820010022) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 8781713125362212110384) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677910025) (lf 100065759117336) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054011318296) (lf 1153059506470518852) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 16980549861)) (node (node (lf 55528894341157) (lf 1474612) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 134150821412872) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1062931982679457800) (lf 843877) (lf 843877)) (lf 9335178535360133824700))) (node (node (node (lf 9597722763) (lf 3490079) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 8855148809891132719132) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 1130538756333289492) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 8707745990788493377558) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 3539291) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 8855392013067104190508) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933445) (lf 1130511270421233712) (lf 5704933445) (lf 5704933445)) (node (lf 70926084153425) (lf 9445624786226239815748) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268885140) (lf 109961632350236) (lf 10268885140) (lf 10268885140)) (node (lf 1548443) (lf 9372081002112122585152) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130531063778312272) (lf 1663131) (lf 1663131)) (lf 13798700558169410289718)) (node (node (lf 1324114369164197927) (lf 1572928) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8657575985) (lf 828747552983023628) (lf 8657575985) (lf 8657575985)) (node (lf 7852597349) (lf 936856480001851400) (lf 7852597349) (lf 7852597349)) (lf 70927023841393)))) (node (node (node (node (lf 1089541) (lf 17249050865) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 1835104) (lf 15637880997) (lf 15637880997)) (node (lf 117111478853765) (lf 1130484879860072462) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1153052355081388040) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3211569) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781442908838841073806) (lf 138548935098396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1130537656955863062) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 8781587017975575740452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3195253) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 138550143057966) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667543) (lf 1130512370469748792) (lf 7986667543) (lf 7986667543)) (node (lf 132507057660081) (lf 9445804931310846591046) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 846763051944411276) (lf 138549069316126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107765) (lf 85221546491912) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130534364192292972) (lf 14832738461) (lf 14832738461)) (lf 17248985321))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 85772107743256) (lf 15771984011) (lf 15771984011)) (node (lf 126458200129735) (lf 1071941932995690510) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 9076861010750892507148) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 3391803) (lf 95668115988614) (lf 95668115988614)) (node (lf 16174686383) (lf 117658348077086) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 1098968479434702884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332567834670) (lf 8560172052492199690288) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 100615985488007) (lf 3359103) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 139650191573046) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167513) (lf 1130517868833275972) (lf 5839167513) (lf 5839167513)) (lf 16309182643)) (node (node (lf 6509813789) (lf 105564793733166) (lf 6509813789) (lf 6509813789)) (node (lf 4362592311) (lf 107762541953032) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1153059509691744372) (lf 1843297) (lf 1843297)) (lf 2072701))) (node (node (node (lf 11208417415) (lf 3195157) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 9371810764144247308312) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416069) (lf 891797948303196180) (lf 5436416069) (lf 5436416069)) (node (lf 16175145189) (lf 9002947938064399990804) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 3260743) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1130533259983028262) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974385) (lf 9445615772429915291704) (lf 1974385) (lf 1974385))) (node (node (lf 3825410071) (lf 1245208) (lf 3825410071) (lf 3825410071)) (node (lf 1515701) (lf 139650862661696) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (lf 16443547829)) (node (node (lf 1315106070263537668) (lf 139650057355316) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 17114325175) (lf 140746078511112) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 1062939679260966920) (lf 942183) (lf 942183)) (lf 115457138711704186097745982))) (node (node (node (lf 13624270987) (lf 3227941) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 6641602571436743295004) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839325892) (lf 747682760361295894) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941613) (lf 8707908120375079010326) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 3195235) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 7084369475098456277038) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 1130517867491098672) (lf 7852433429) (lf 7852433429)) (node (lf 111225898279995991998988336) (lf 8707908145663846449220) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12349284500) (lf 123155772080156) (lf 12349284500) (lf 12349284500)) (node (lf 1564827) (lf 8855392028460266979400) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1130534362313244752) (lf 8389402717) (lf 8389402717)) (lf 16577880247)) (node (node (lf 11745419399) (lf 138551351017536) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 1130512367516958732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1153029265336860680) (lf 7315693637) (lf 7315693637)) (lf 70927023743041))))) (node (node (node (node (node (lf 90119) (lf 70926084087873) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 131954818023496) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 1062934733606715404) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 1153030364848504840) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3211559) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 95667980976156) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 882790749182656534) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 7674638258362913259556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283269) (lf 3260777) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 7896026214343152943150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1071953478740197424) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 9445831951809099235396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 8855392030659290234956) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1062977065811017832) (lf 8389369933) (lf 8389369933)) (lf 16577781943))) (node (node (node (lf 1409392645) (lf 141304224555201) (lf 1409392645) (lf 1409392645)) (node (lf 127555698213028) (lf 131955623329876) (lf 127555698213028) (lf 127555698213028)) (node (lf 954875284611965060) (lf 792718756098211854) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986864231) (lf 7674584201973245181964) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3424565) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 9297933719155262193694) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 792723704772952100) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 9445561719338782097446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87421443301523) (lf 3342711) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 7896107282434980642868) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 1062950677531951160) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107210014896) (lf 9445831958406169002064) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 137998641561608) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1108015258960576620) (lf 6510338079) (lf 6510338079)) (lf 1153056760913526968))) (node (node (node (lf 2617319431) (lf 3211529) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 94568200896536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1153006726288506894) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9445561706144642564110) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 16174817457) (lf 6641611587432091074604) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 1130500274633703462) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 8707755012281399296048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405158271937314840) (lf 8855337980866691924032) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510256153) (lf 1071964473856475204) (lf 6510256153) (lf 6510256153)) (lf 13724936101522781798484)) (node (node (lf 6509797401) (lf 123156980039726) (lf 6509797401) (lf 6509797401)) (node (lf 4228309023) (lf 138002668584968) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 675621309442588680) (lf 141302345474257) (lf 141302345474257)) (lf 114852675792889672121417788))) (node (node (node (lf 9740205143286557491204) (lf 3375389) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 139648178307096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 1130531059751780372) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974505) (lf 9445831925420820168724) (lf 1974505) (lf 1974505))) (node (node (lf 83418980840616371656237060) (lf 3178833) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 109962706092076) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1107976778201088038) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 9445669815625443835960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410069) (lf 139648178307096) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 9371900858127027437632) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 1098987171132375110) (lf 1827019) (lf 1827019)) (lf 69826975260759)) (node (node (lf 12148056197) (lf 116560447045686) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 698139315498287116) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 882802288551657480) (lf 1990885) (lf 1990885)) (lf 140204310388959)))) (node (node (node (node (lf 1106053) (lf 141304359002305) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 116561923440716) (lf 12416508069) (lf 12416508069)) (node (lf 11953868503918762827780) (lf 1098963530625744908) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443613413) (lf 1153035862406725640) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3326247) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 9298023790048298139676) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 936833944711200790) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 8707745998485074772004) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 9371810776238875213870) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 1107982275759226928) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363537) (lf 9445669823322025230406) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1946329101) (lf 109961766567966) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1099005862830047336) (lf 15101305037) (lf 15101305037)) (lf 9372058511608756486326))) (node (node (node (lf 4630683653) (lf 141303419248833) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 131956428636256) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 891797947900542990) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9445561705045130936332) (lf 7986798631) (lf 7986798631))) (node (node (lf 1215997189164187654) (lf 3424567) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369129474381430828) (lf 98966650126366) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323589) (lf 1130512369127571492) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 8707755006783841157158) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985504407) (lf 3375485) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 7896107283534492270646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 1130537659237564472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1990771) (lf 9076897092324469669996) (lf 1990771) (lf 1990771))) (node (node (lf 855771350710796430) (lf 116559775957036) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 137999715434504) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1130537662861443182) (lf 15101321431) (lf 15101321431)) (lf 140753864818872))) (node (node (node (lf 4764852231) (lf 3326217) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 7379508360984463310872) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 747682760227078164) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 7674584206371291693076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 3195205) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 1513271052884082760) (lf 891803996086911014) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 9002947953457562779696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 7822338327135587500096) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634328) (lf 1107993270875504708) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16443662549)) (node (node (lf 1297089471254331416) (lf 105565196386356) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341855) (lf 138004547862536) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 747680004065902600) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513900345131196))) (node (node (node (lf 1188989885655097348) (lf 3490077) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8707709976289488437388) (lf 6641539521041959993372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 1130534358286712852) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 8707655918795945803798) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3342681) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 9298077842039919706156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 828759098861748272) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 8560181070686570725444) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825410057) (lf 98966515908636) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 9371954901322555981888) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1153030366660919366) (lf 2056403) (lf 2056403)) (lf 13798732086116386390102)) (node (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 747682759690207244) (lf 4362543153) (lf 4362543153)) (node (lf 133056612319460) (lf 1062950674377408520) (lf 133056612319460) (lf 133056612319460)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1204359) (lf 141304358904033) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 139651667968076) (lf 15637880999) (lf 15637880999)) (node (lf 117111747322053) (lf 1153006726154289164) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1099008059235991560) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3457325) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 9298077833243826683932) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130533258909286422) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 9445624768634053771300) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836387863) (lf 3375473) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 116559910174766) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 882806692436803640) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 9003074066341757288518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85837127663780156267462668) (lf 117658348077086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 9372081028500401651824) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1153049058358591592) (lf 16980353237) (lf 16980353237)) (lf 17249001705))) (node (node (node (lf 13221601413) (lf 3195139) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 139654083887216) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858438) (lf 1130531059349127182) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257863) (lf 8707800028486463782924) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 3277113) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879702701) (lf 8855301933377975222302) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 1130531060825522212) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 9076861025044543668262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 891820488761327684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443662515)) (node (node (lf 8191210140077751713934) (lf 139649520484396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 138000520839176) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1153059509289091182) (lf 14967038111) (lf 14967038111)) (lf 2089211))) (node (node (node (lf 10134610055) (lf 3162383) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292621) (lf 7896071238244798824472) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028807) (lf 828747553519894548) (lf 7047028807) (lf 7047028807)) (node (lf 16175145191) (lf 9445561709443177447444) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944596496403) (lf 3162439) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 8855247897879028072492) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 1044926383417786406) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374702) (lf 9076861030542101807152) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 204823) (lf 105563317338136) (lf 204823) (lf 204823)) (node (lf 106115288703129) (lf 123158187999296) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 936857584546742342) (lf 761931) (lf 761931)) (lf 16980549845)) (node (node (lf 1315079681447600132) (lf 116560312827956) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 17114341567) (lf 138005084798984) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 1071939182068416520) (lf 876645) (lf 876645)) (lf 2089087))) (node (node (node (lf 11476770955) (lf 3244321) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 9297870667660967264284) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1153006726691160084) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 9445615753738217619478) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 9298239971626505338924) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820741) (lf 891809493645049904) (lf 6241820741) (lf 6241820741)) (node (lf 70926084153393) (lf 8560226106682844512324) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101165338640532) (lf 112160655638556) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 112163608428616) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1062963871671484496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13798732086115580952630)) (node (node (lf 1324114368627269638) (lf 116561118134336) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 96718788228421268288241712) (lf 882790748511567884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 1044942872669356040) (lf 7047258181) (lf 7047258181)) (lf 70927023841377)))) (node (node (node (node (lf 872488965) (lf 17249050849) (lf 872488965) (lf 872488965)) (node (lf 15637881009) (lf 1966192) (lf 15637881009) (lf 15637881009)) (node (lf 125908377247941) (lf 698140415144149006) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1153055653616320520) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3244337) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 139648446742556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 1130538756467507222) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 9002947946860493013028) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517438318590189256710) (lf 3277173) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 9371900848231422787630) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 936849887965347896) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314385) (lf 9445831952908610863174) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 990878240020267148) (lf 139648580960286) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 137998104625160) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1099008061853302892) (lf 16980353181) (lf 16980353181)) (lf 17248985273))) (node (node (node (lf 882795696851353733) (lf 3350935) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1053937981860438154) (lf 6346391613663047041048) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117661167575174) (lf 1130534357884059662) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911015) (lf 9445795892225754628108) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3440955) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 131951999451166) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 1130537657895387172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995246) (lf 8707746005082144538672) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532423) (lf 3383707) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 8855401025763917086774) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272585) (lf 1044942876092203076) (lf 6510272585) (lf 6510272585)) (lf 9224480056519836713138)) (node (node (lf 4362330137) (lf 109962840309806) (lf 4362330137) (lf 4362330137)) (node (lf 4362592303) (lf 138001863180296) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 1153056754939986038) (lf 8657838161) (lf 8657838161)) (lf 70926889558125))) (node (node (node (lf 13355901063) (lf 3277077) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 7896107267041817853976) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 1130512368053829652) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 9445669795834234535956) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 3293511) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 7822284272944942678060) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 1071947981182058534) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946281) (lf 7674737348549831868472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893641) (lf 116558433779736) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 7896161332227578953792) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (lf 16443416757)) (node (node (lf 10773348927599370608644) (lf 105565330604086) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819226783) (lf 140747891277832) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 1153011673150554120) (lf 942187) (lf 942187)) (lf 115457101795695841518534718))) (node (node (node (lf 7453250302387237781643) (lf 3260709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 7527046286976412385308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127557309112518) (lf 1130494776001740822) (lf 127557309112518) (lf 127557309112518)) (node (lf 68727060930637) (lf 9076861016248450646038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 7379517380278345973806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1044931880975925296) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991730552880) (lf 8781713136357328388164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 8265105225299742343240) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1098992668690514000) (lf 6510321693) (lf 6510321693)) (lf 17114783975)) (node (node (lf 15503581351) (lf 139650862661696) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 936833944040112140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 936857579513495560) (lf 7315693605) (lf 7315693605)) (lf 70927023611969))))))
set_option maxRecDepth 524288 in
private def p34962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425e011801f1c4d297e0ad851b14bd4256316851f086d424e839804921232424847c06b066b23dc426433386660de419a508d809606a408f508b862607e48048652a113222442cc92310b1421e009800f028542160fb901700d5420e312805103f105460618151062207e40919081911641fe48988628613016c220430586120dc4182507d8b1a41ee2d785caa0f304c42db85309e9f03e42cc850e964b13547a74acfa0f22c941d08acea0f30e5c1c8839315b105262b0855b07ba1fb20a2c149002e05127e5c7831f9541de0658108a0bf136c82f4f4f8b1a172a358c01901223d3a356c6b10bca1ab283ac937112f246c44b50738c461942838c7911d4541be1178280a0db18640f6506b8a0615da834c6710da5419e03a809aa0cb0f6c1ef820aa0c718640f680ef020a006c048842ca0c30f64196505f9052174282ec611096e1ac27a0c2810f663d02822c8c7121522568228894a0b740ec32a50598c4a015482bd03b0ca14156014824f03b5414e065810ea0a301d405c504f80ea02d2826c075013d412e03a801aa0930e3439dc73b05b5411e2b4838ca08b24cc4a050438c86082a820c82d0ba1174e1b184048ba3174c2ad85d092932524462c36d119a231281fc319207b250c457c929115d40ee4808ff50869068e0c281a2a0730d8c1fe50378b66172a81ac18b030a0272819c4e90e7d40c6496891ca05f01d405b502d8fc21b42815c235003540a621a900300d9409e0249006a04b0c4c0fc50238c6210d23a5c055086d077e30181df0e96408643f891f9226247a80fc375070e099280ec03b0215406e31f85ee9d5b011c0248eaca03307e480bc6d71089405613989c28fc71f8c05e501380d221ee43d9011925a211a807c905113f248c44f500d8c9e402e0fb90098dae240244dc92b1135239e7fa88e6a00f10d4802c0692007235c4958844a003005c00c80b69fff27ec4bf81bb13353ff62f787b90e7215da7fdc03b08553fe61df83f68f8315f43e04ff790f23fd649588d69fe7158c2ba84ba9fe3001c04647c38f621f0a7f7c2990da91f063d887c09fdb1ec41ce87c29fd31ee47f44feb8bee117c2084fe98e6a15da7f3c2e50bf200b40ee4fe58bee118c3284fe386863f86442892b11653d1e065810a814b16e41f187ee8143028400880a4972b0f6c7a34b938f6e16d43c687ec8e5b199426b872c96df0f5c3db8779102a1fb22abc3a10d0e1f1a0d9c187036512862d88b6e893f127c2ab84a097231ed42cb87570fa924662c3867f12312dbe3db881b16d70f5c3f747d38fa62dbc5b587f516d91f4e3e98b930ff22e423e9c7fd10062e52203c59b0fa5044e3da87d10fa61ccc30785ee821b04340098112880b101c1b784049fbf00ec213483989de005c298852f0c82110241bc00d107220da7eec67709193f6e03c84a5013d3e3602f8f8c9fb31edc3bc87ed0aca1cfa7c6c52b1f193f5e1f087f09fab182c2124fd380de15447cf884a9fa31b9c7e7c61f0ca53f362fc81da9f970f743f545058e2602f2280c5010a0a15da7e4c61f0dc6194a7e3c7750bb219427d2c0011f493f1623a863708853f0e01d810e9f8300ec284810e91db3eb445a483d907a23b42a84fbf84820b227dec0cb028d1fc63db87f0916f244c45b4fbb807a006a7dcc4e70aed3ede2398fa69f6b184425a842c90bb24b442e4911925624427d9cc3f187a15da7d8cfad12053ebe30c803d0851234e47b88d29f5b24b443d4fab8a2e15427d4c4751f4f18dc220488380720bf4087483f907e220a03fc18b00fd3e962fb86511f473dcc2094fa1920e3e7e48988ec9f3b01f405b4f9b8c8a0a6a7ccc1e300353e5e3db820b0c7e190c3f84f958c8a11027c9c0cb02853e4626a85ca90df164c437410387660682078c10301e2006a7c7c0ed01fa006a0d0c59903413e3632084449f1719142224f7d830a3df27c4c64504153e1e4688855924621527c2c3ab08053dee0c28f7a90bf244c42f490d924624327c1c7b50fa53e0649688ce9eff24cc44a4f6f830a3dba7bec59d1ef70ea40d14f7991a623dc44040998b3a0262435c8a7125221aa7bbc13102f53dbe2cf8f6e9eeb0d8c33587ac8fd71edc3f54f73919e24b44814f71830e062c05b4f6f876e068a7b6c6710d513dae15d8f608dfb245c37e4f69914e24a449a4f6784660a6a7b2c5eb0bda1b4249ec5e30bca1b4249cc8411271245e49e893f122d3d5e1cf8f569ec73cec4974f6186c20ff21c0c38105453d7e04a81a29ebb08cc1354f559eaa281a7a6c4890aed3d2e3d88f4a91230ef47a64869926621a241acf5307ed08c641a8891046106d605981b4914b24cc4524f5b80be11027acc68104a93d5e2c586810f8d3d5615689a89ea724c44644f51875e03dc79a4f4f8346067c1d7810e9e9b0b2c18c4f4b8b161f127a4c0ff02f93d1e0c3812f03653d1630a842a8db321e436bc92b110902f636b85e90db102ee05d80150179232e4a483f71087210c46548fb906a23ec2f04f419e821f727a1c13302f53d064a288999236226279fc0cb00353cf60c381b4928f139c28749198dfa1f1c48c8931926624c2439c93f10e521d64a388f910e93cee49f893c9e730d541d283fc9e6f1784480892b11f502660c2809910df0ecc0d14841908221ba0d0c18501f2068279ac18503413cce33d83870aed) (ReplayFast.packedGroup 6 0x9c405e87810cd6447631b843ca237198c2f7511984e6445e0368fd3a02e07ca467ce990a6a233c7498ddb0f461e6c7518ea121d2146446b892b11d63f4a142c2850719442e0b284fd0aa1281633c86d4919f233c7418e931bb6010485b48cf9d12010402e80591cd2390c749851b1bb605bc4678ea10f2e3a8c5028005211a170c432910b0aa5281628d816f00ce213c46388ef1409445630391138ce21c0435551118bda1b52467c315119d443e18890ca8a6b14d46ed510da1be1cc486bc77521ae223a28ac78906651446288855d0a2942ee02a90baa217231c47750d9862218c4029851b21b210da884c7890a65441e057885911b544162cc819ea207179436a510183ee0acc44dc89b110943fe4958860a1fb1754834c31103f10bd601b906885e30bd4178838ca17742fc85d90dea1f7012486dd0db00d543e60b4806aa1ef19bc34450f58186048a879c0331e7d43c613880b8a1db0c5c84a90d9a19642ee85d88dea15b181c01b847320d312dc21450258a4215da450c629086914d674c88a10a693f4e0b58a058b86154a450c5d90baa409474d8a051d42228474180471fa63a243d187a1215a3a8c74f863721b21804427884d1d1a231c47b8473124e223422181f70a2e09c43b787d70fb23a7438090689fa7011c18981f9110a24ac4228fab82de01b2450cfd3140a43b4749816f00da213c42688c711ee23bc49388b911423eaa871c13702f53eae7508fab042a3a1a7d5c6390be217642ea90e30616082c335827108863eac28b8e9f0aa61dbc3ce8ea307e21fec15950ef894e15da876ca051d4205bc87490d5a00601b2502c5f10c6a1e6c3c98e891d3e05bc300806d1d1a213c46388ef140a3a4c2398faa940b1e6c744816f00da17542f890251d3628147418047216928163cd8e8902de01b442688f71142213c46388e10f2e3a8c31a90d51d260124502820b0cce08541388e8707e20acc3748e9d0ce243ae36890c98ef217ba812c5d90baa17ec2fe8e9f1d1a1e4c3d0879d1d423a24751816f00da213c42688c711ee2384493888d114243a4749847321923a0c0239024a19318e422185170eea0c2c7c48271042a432474350e9809242fa873c70121a5233e0ad862d119d439628b8444a1af231c49348fd925a23f42f04921925624825a2d01100cd233e024851b086e235c46e892b12262114431909c8e8f006405145359d321d1c3038b4521ca3a243d08e9f042e3a0c02390d9108e213c49688c7119e23bc0b586371f5611cc74680250a693eae22190d71f5543960b7806d109e231c47786370c0e19ac22185170aa2154c86b8e9f0f3a170c75150d789e6435a871c345042a0fbc74350d582de01b442688f71142211c49688cf0c6e181c3cb90d520863a8c13882150cd63a1c22183f10ef60acc2f786e90ce23a72870c04721bf18bc812406f8ce21aaa036c06d000201ba86ec02508252d1674c8e9300922d1474190ad0f363a240b7806d21b7213c46388e12045434e33886d49ff705c47de4b458e8e3a647e986391d2601243038cb302de01b4427884d118e23dc47088a1217e3a843cb87931d46281410582150cce19ac1388e8707e20abc15982410dd23a7433886ab0d52166c3e883ab1689281685f8ea1065639a4219c51b086524761f783448eef1c0436a47479d323a6c50287771d06011c8698e8921b2211c496891d0f461e6c3d08ea31d423a7c39887bf0e8e13cc27c84fd1d1a3fec72750d98c6e32cc658806d00d2056c0b2801d004a425c7348e4f1d1a11cc305842b0852110c27385070952149c2bb50d3808e18dc0b7806d108e213449688f7119e247444688b921b20c441898e691d4214ac86950d983f20d0c2ee862f1d421e5c3c98ea31d3e1efc17487471c9e13cc27c8e8d1ff711cc3058ffa8eef1ddc7e9c2171d111dde74d863702de1ddc7c4821504e23a1c331866b0886145c7e98001003a00940368e8d109e10ac46384f311de15427e9c16f00de3f4c42684f311ee22848648ea30f3a3a7c86bc4f909fa3a347fd8e4e9c4f08ec1c647778c6e0c2c3bb8e69064a0ca47138e8d08e61102713c16f004a389c0379011a022233a713c16f196632c40128413082213ec03784f3093a393c4268e27019623dc01988b900360d0c03b82dd071a06660cc81108eef0c2c0b7804500da211c427884d108a24b446388f71256233c47788b910c20d1486a8ea10a3a154c0e181248ee71ddc2ee8772a1ab18dc3c490d38f26110c74f84731d1a434601290a8a19f18bc18b81f8a19b06a47214a05940a3a62865c63103f1432637883f1056540660ac8311203201b2863c27303ed2816502879b2159431613880bea15b3a4c0248ea1217e235c49588452159430e46f90bb03ed28165028e92968b3a8c2e885c307e62d12502ce8902de0124036884f118e238485f8ea10cd61e5c75185d10b862812860c0331e8d42fe3168519086d42f61f185b90365097e484865084af097c12b838c91b33e0446c50bb91ee223285cc5f30ca142de318845902d640a285ac84f118e238421a50b38c761e3c2f686daa1631944857cff5120142b60b5806ca15709d40fb50a98c0214d627c84128a6714cc2b28534a14f01847ca50a589ce14c2851c7330c2a17ba850c4fb0825427e022909d82460014035509b82aa01aa84cc3172105)) (q (ReplayFast.packedGroup 6 0x1e346588e830a42189452f8e8702b642447468e430ca2194c85c85f10bea1b7474d8e9f20ba425c659806a9c87376c493c15b1d45242e6ed8fc10f1a21846588e830a42189428b816522a2213c46388ef1216249c88585530ca2194c74f85d91c8639a42958ea10ede1fec8a04e439bb63f043c68cb11d0614848a8884f118e145c477910b1d3e32ce42688f7111a42643ca8ea0996345743c648d78bee4282430cfc10a2e376c29086491d2611fc3118049086e237c46b88f712562424422914322a23a7c72790731fca17c4746803b225d1e367e0851714be3a1c6ed85211d1205bc85b878d0082011c02280431d0639a472186450a560a1c750820b0616455474c478d9d1242dc6ed816f0a423f04430878d0a4614ac2938ea10c4242447468ea310cb00ec2908cb31962194485c85f10bea3a6c74f8509085a3ed4877478d9d1242dc29086490f1a0184113478d9f82148474490b71bb639a44328ea10c8205bc52f8e87229e41c42ea861f0c4a195474e8e830dba0a24105878d017941c6290909120e23a328a7cddb219b05bc751c90911ee213403648619d1242dc6ed816f0a423f0428b8a5f1d0e393c8a8884f109a231c47b88ef1216249c446910b0aa63a7c2de88610a56149c02f8ea10c42437c74c86512172194c741830b0bb23a6c36e864504161dbc8b182bb1fae1fec75187cb106121867e085171bb63a240b785211c9e4544422892b10c2213447b888d216e297c7438e6910ca456c43180c31d423a0c185811f00c2410c14390cca16f453c6ed4fc194be3a1c6ed852122a6459485b8ea10c42459c0b880cb22d2017c1098ffb1d060c2c02381f9111e231c4858fc0a2d3459c29090b71d4218848b291531bb61924749847f009242fc46f88f706a224247fd8fe50ca2450c0078e8d0be244bc74f5167a2a6297c7438ddb04263a0c02391651bb642dc7508e4f22ce3a4c02f85210c42454c8a8884f118e242c32885f51d3e111431e8e9d1f92450282ec52104c212dc82e86ab0f9619c47518fc91d39459e02490bf2006454285bd16522a6376c19191671c9e3fec020805f00ba3a4c85b8e82a2cf454c52f8e871bb614843ca82131d3e3a0c2fa8625008e19447ad9150a2cb39a46ed815b22a64594741806d0a421894427884d118e23dc485888d0ca242642fa8ea10f2a3a7a8b2d15d22a5424601290911fc9458e144867104161b4c18587d70ee14176130905ca2a714843249153044d219628e8864a2c30a1c8285153a2a64582067c0cf0aed41ae283906aa0e3148432890b90bea3a6c74f90a30ce23a747e49070a2c3376c744914f82de3a4c024914f00d9219618a81591d32231c4324e998c423a628afc4ff0825457652f82131d0d456e3129068a2b3188c21a5157914209f4861514f8a42452e31190b4a27f18ec8694fc780ba0cac8214e999216249c7e34865909e219484f4a5fa296376c52f85171d323a4c29082a50c92089489f8e690a5605ac2908ea10c4211bc8a79155918e213c036514f8a42242c8a7513f8a4211bc0ad806d0a4211bc42788c7121644fc7508621229f194432985f50dee453a89fc5171d323a4c290846f109e231c485864522aa175489f8654a2ab148489f865290c701148a8886302a53a66290846f0c46012421b816b1d313f067f286511d1a17d474f82fb1f81297e52f8521054a1924112915380c23e2a8a8c0212259453e74f91418f3e3a8a52fc5211bb60a943248e9308fe452c11280490a42188c2378a5f1c9e00840b2806b1d32213c85f88c71d42242c8a04a5f8a4211bc8a78a5f1cd2017418f8fbca29f0124290862308de05340b88e991cd2453628d8436a297148432482a50455452637b8652a28f189486351458bee187c373864ea28717d483951418c8644fc3ca864f0bea3a7a89fc5210dba1bbc37b86e71d363a8c74e913d8ce240b289dc6730aed44b60af806aa24719c43e586a6a08b213c822864e9eb741144274e998a42116c86a45358dde193a290d1230a6a111c74c86371eb6148474c87a11d3e1e6c7508731225a18bc028851d062e1dd489cc9251226222c0fc41538186054c0915137a02e0192812c525204944d631b9133888e11027adcf5b1cd144c602f852b088544b674c91230c6e14d422391291d0505460288150a25716542874fe19fc20d12290d12b1d063a248918535088e3a646ed8047225a003c02f8e6906221484750862f0a3a119488681511d1a3a7c727860b225f14242154521a25a003c6ed8e99224618dc29a8447196632c42328e8d0c1610ac2148595225e1484292877b0aee121c2f7512fa2463a6429a844722394436023862f221944b68918535088e3e9c74c512b9d32448c31b8535088e44a60308440a24f0fc41a2512582c60ba489051239d2614d422c8ddaa2430c4c7f190dea23f02bc42bc92b10ad43de12585fd093a43da88bc89b0561427600c80be922b1afc44788c71229233e1f782b2917724fc45d836c90c7218c489884a8a6b3a6429a8041119e018402f8e831cd2376c88b879b0f423a8474f815b062e18bc28e87310eea24944938913118e212c432909ca22f01847418ddb00be39a40208e8902b20c4488f9116910b2214495884500d9447e02f80611d06376c744804100b6390c7348159203218bc750831122323a1c3158e9d0e1a) (q (ReplayFast.packedGroup 6 0x430a904c6032405481e3158047240b09f4034901703ed480e3d08f2ea40311d418451ff82ca386288fd11f108947f670c821702de3ba28afd15f1e5d47ee0308fa6a3f311cc21451f38c52012400f91f30869474670c844708aa113c8e851f5808647d28fbc1551c3147d645091f3a006019a8f8c6f908a6193a8f7c8bf099d47b60c78088a3cf01348f351eb8052091c0ed51e9805e0b940ee506980a241a28f3c07122cd415e02a86250bee113482b51e587de0d1a807c2b1201e19528f1c55b0a6147862f184408c973eb432551df9212195225ec4c51e06074c76b8e3d04d212f4123849714894776018860521420b9446a883f03b9476e1f7816d03a1476612391caa3af063c4b551d5916e0d1a8e9c4f3021d471e37391c6a3a33c8c781860b2015473e28d8451086d47361f791b0a39718140ed8f790825003642a800c907b20f446e51c983ba3a928e3c8f91e59471610a8f2aa387123c26f51c1862221828dfc0f7075e167479a51bd851a02e28ddc5f90ca146e614690509d1b00c420981dd09e63a32804c62520110b8e42388451f5a1b5c0ee81db03ee07e41cc82e3045e0f1441d91b7915a0c62261c04722a112f625e855f098545ce36b90f120e200648b951b58c62015413a90c2a32700bc8c950f18c62015436b90f103ed45763118453086a236c7fa88bf120245728d9c2970c7e082a885d10b21dd46c60ae8344a35f188c81d514d80a645328d6c74d0bdd46ae1c6825984b2467633a919ca20f013c4508277220d08ee11d85eea3533dcc32a51a78a3a1dd2325c9030c95461e7fa9186a34b09dc35f51a38a1210b28d0c2771385467e33c919d80ee08fa8cdc3d5080546663af850aa32f18cc8694f878bfa01c4015824b011a3e1c20851958a32286a473c4951fd5133681188e70999464e27d840ea3230f741c65157a17e14648ab518f8b221f328c6c5f50c95462e028915aa31318f42225187920243da804d1050df240228c2d1850ca944be88286f9225d461648091839fea408a897c6d7225d46061f1917f8b723cf28bec5f70ca145ee185826ea2f33e7c2aa51778ce2428a8bacf8112063f928b9c30b028d03ce07980d2a2e317d432850ef805643ba8b7c6f90ca945b63008412a2bb133c327848f22b945ae2fb8e68a2d3182c214516784e64212520c1a9148145961d48f34a2c70f540d7515d8be210a28abc8dd22a73e7c2a9514f85a2034a7d1c4fb1f45452658c811d1605451e0e48978a28316740cf51318baa1042897c9010cab19542ea8652a24b16cc0d84f458a123d12890c5b9036d443e244807e995f32b46578576a21b125c208510b9ee643da804d00921ed3f7603c84a91fb93e8e87b85f7005e3e8a882c04d228d43f631281f6a1ef17dc32750ef892e3faa876c7af0e661eb27afc04f1ebd430e8619022a1d3184421450e590561012865c82f080942de2d98f3ca16320b4202509790261742849c593033d422e13e9085815e42240fb4f5fa04618c413990c29eb319142214f578c4a422a799c04721093a4e22d909292331ec448c4e698c4a39a229ac5f30a6924fe312914890cb189443249338c52455a496c047224124ae3dd8f3292530e847ac492588ae450a491c043228d246e189910c9227011c89248ff8dc243da47bc047218d23d602890fc91e3015487648e980aa443a2abc7b10aad23962ce8f5e8f931ec43e441978302065a448c33b112106ae0c181aa836b0f7c0da47df8f661f7a3edc7b30fb523363d88f568f8b1ec43e247c78f621f1a3eec7b30fb9231e2318e9290e32334438484f918e213a242c8f70909237e47b88de91c7246c47240c992520322453c929114d20ee499883a917b24fc45e48c19226249245fc92311d121de491887690a724b44294833925620ca2f0c8ff0bc1156647a8558917b23c42ac448591c612121b6c8bf06d9216e460836c907722f41b640c990b60322006c83b001920ce419800ca123061488250818c7a10f2450c04f114140de2c99036a0e30154865505d88b243a2819c7b9206541562ff9054a047015481144078f6a101a5b5c7b716d521be0c2886e81a70624069473f8f721cfa3f4c7b70fd11fb63db87ec8fdf1edc3f7419d830a06720cfc185033d06960c281a48cf71eec33d47d18f6a1f423e7c7b50f9d1f363da87cc8363061c0d841b7830e06da0d7c187035d1f563da87d49e970e8c7a5500d8c8244c25c9c3dd172502963db80a49f1301847c4500b896210a27ebc14103f602ea7e0c623216210c27dac4e70a593a86093801a9d3f0b7483b490b88c6242a479c757106121862fb826f8c4a21840fc426984d20dcc13748c38ab20db446188f282a701440a990812105235e23188d69d3b145c21f4e9b80e202ba74cd0e50aa13a4e01788d691f318f422048d991b210d217ac61105e9230e47c88c29d1b0b74087488f918e223a744c55d0a593a1e28b81469d073f4413a900a9cd309d4373900c9c9f051c00c80b88edf17643b74e438b6a3f5a6edc3e7068d32c631d8a5f8ce217ba485c02f1fca3dcc46b4865a1be218680486508f1b17dc31190568d63167435845219bb6148423785279bb632c474180470a4232c4741862510c23f046ed890b1c9e1e3473485230a4e297c7468865109b242447b884d196705ac0364a5f8a4205ac848478d9bb6) (ReplayFast.packedGroup 6 0x56c78c86e32487491478184712485491619a89091e5a1344795861f1fc9490e4258f9f0c3200f421584f30e523a742a85241807a10aa91fc8451fea45328ffc045003e46964849161866a01a2844c01f0c3e1b94831d04500d1416e2688f2b0bf238640228729023e38f400f8f2d0c3e056c82d485988de3862394ce1909a211bc79546e389a23cac796806100b63adc42c8e4a823f13447958e1908de3cb42688f2b0c3e386408f8ea50bf21b8c39480471d6e418c1098ed70dce3a8c327506389a2047c1158e190e52010c72580471d6e01048b047298dc61344795811f1d4a17e43948f2d0c3e386482dc25f00d53e2e247841084bf0cd412f46e382d6386208fc7291c32047c725804300d2047c7258f2d09a23cac30f8845066a416c48889091dae1b9c32785d72349047e8318e63006a1ca43718f1909a23cac70c807500b6006c060902f034e47fc7c5806b108a1b5c87f90890a2e04ec08f8e7e9f17386402280471cfe3adc09d8f8aa0c7386401a86e31e32418c725805b00ea006c0658e7f008a1ca4034884521fe1b5c06084d11e5640bc05c9089034e09c428b811f21fa056475b923b841e3ba2844c05b0172111413886452475418e01a87292112418c76b50899c32010c79684d11e56187c373827700d2212419a889f12120ac487b864f04823c0c2fa906d05fa3cba831ce1900861ca4034905b9c32010c2688f2b1e5a211436b820d1d6e216613e90fc8e531b8c78c84d11e563cb470c8001003a000c011802500423a947818e630c32236c79186e50e52392c42c820d1d6e09f4057908921f9216679684d11e56187c70c8ed704ee459c0578eb710b2083c4248fab1dd11ca630c88db00ea016c82d825b0e52287a82dd0630135236e23890f28dc738640248f2d09a23cac30f88db003a00dc01a80331e063a9473185f70dc6416a91ec14f00d51b8e70c80490dc60cd489646e389a23cac79686e31e621b9c76b86dd0bee223444091e91f9a3ba412083fb0592084c138923ba1fa3ada46dcf2d1c3201242688f2b0c3e10d446d8f231c32012447088df109e242491084d11e563864011802500423a947818e630c3212c421692398a12249479748db9c32012479684d11e56187c3729235247210d42f885f70bea008446d8f031e5e398c45f8509099e123c21652399c323cb42688f2b246f187c81352358c3e1b9482d52338c0a4282845c60b08ee43ca268ce1909a23c6422c8f2d09a23c648458ed7246646d475b52339e5a134478c86291c32084475292318046409a90ec03b1e8943ce01b900a90a3009481344d189a2386490d8f2310a2000402280471cfe3adc8fe846b00da211c9188f811f5a3c0c911921b1e463864235805b243e487471e8e6300ea43ca428cf2d21163b5c70c88511cc600848ff8065108a1b5c8558eb7108e3eb426892311e06488c90ece19004218140ee91e905d64872918c05b1f6d2146268921b1e46016c70c922b10a200947db8f02a45711ac70c4851a1163b5c79684d124363c8c02d8e1900d2211c42288491f021b5c44f90ab1d6e48ac71e80750066214400d80cb1cfd48ae7d384731e06487c911c2111d49419630591f890a30454796908b1dae42ac75b84d100b618dc03a803310a2082c00d82d5042e0cc483280bea15718ac8554851a1163b5c79684d124363c8c375827105660fbc1fa8ee90f463cc2268d08b1dae3cb470c8e4b09a23ba442886d70d86085c75b485189a23ba488f8e1921163b5c021884510a201a403292231c7a01c491591ff1cc548ae9118e3d088e3864915922f88ca3c0a915d11f0c1600ec10e84291d4a123c123808ca447111c70c91ff1cc600cc8fd8f0308d6182c91151fb88ca386288fce190046087475244d19c32422c76b8f2d223e38f4268801d004600947528f030c1a05bc8fd884500da111c2359223a0163c8a8fdce190dae3fd436191fb1d6e3c642edc0611f6d134688f8e3d1c32422c76b8f2d04ee010c9098847108a3eb436b8ff512221b0c75b91fb1e3213442ed86e904223cc4752879d0d6a3cba8fdd1d111411b0e31588f68d6b0b9c91144d1a1163b5c79682771c32010c90988451092227c46784d10dae1ad486391fb1d6d134670c804321163b5c9098f2d109222fc4238f81088e11d42398f231e061bac85484d11e5e16fc360c79d1e61176e36085db0d85447e70c908b1dae3cb413b8043003e01c488f92139c32483e0b78064a1173cb4908920f1c7a085475b862b242648ac7258071211548b602f8fa6a45738649128f19243611ac791522588b23862909cf2d042a3adc70c920f1c7a007c90892131e464814725921b244a3c62914c48f244f181420852259e5a18ac803d0071c31486e31b9200a40b18ac00f9204a4273cb410a8eb70c56086c7528e19241e38f400f921b240e485c90952238c060772910c16b00d5486e2238e19241e38f400f92111e5a01a44238f81243e486c781521f8c0a443290ecf2f0f423ba290dc4731e3248663149217803e409a90ac4870cf5484e78c8e4b0c6e0c22476c8ed0685484670c8047042a3ada907c21f1dd2482c79682151d6e18ac70c804704363a9410f8ee9242207dc834827104fa39fc9078e4aa42338640119136a3a338648e8844f006e3c0a907c05720a148367df81d6a41705a470c50c384e2)))) (q (q (ReplayFast.packedGroup 6 0x38640219212a2bf030475b8e191c96010c8af81f6940b398c70c82951dd2058c0608eb70042392c0218273140a019479588450dae431c8afc1f30c620c4478c8e7f08ea48b24e8c11f0e261c2c76b8a051e550ace7318e19052a3ba40b180c11d6e00847258043023e01944228849066a1b5c44f890913a21b741598ed70e1a3cac312846d0c9d0ace36e80c11d6e392c08f910504e63cac159870907e23cc24e8ce191cc600840608eb7052a3ba4725804302c6019442286d7108e3e048af8f2b23923b5c13990c703e618c478c846b21423c0c23989f104420cec7aa81e113a1472670c846b052a3ba40608eb71c32398c0108e4b0086058c03288450dae211c7d6915f1e5647ec13881f31fea3e048118f1921423c0c23989f104360cec8e451fb8592086c12081db1d49457e70c8e630042030475b82951dd2392c021816300ca0cd4484862508da194214ace191cc60a547958a051dae030475b846f09861894894c33512121944893c5f904323a927e7c619248128160608eb71c3200847258043220a223419a816500c90a5670c81651c32087475280211c96010c14a44338b7e134a14ac19924050a468118f1883ab428478141998c060bac032887b03b903060608f2b03aa06640608f2b1c32392c7e78ed700860a4475280232426211c4248f8110ee0a5473f81590866281478182dd05ca181473183252252043214ace1902d20a52746c6051d190a561488ea51c96047c31f8fcf1dae03047958a0505ca398c065805d1c32008c0219213108e3eb435a8f2f109622dc0cc879d1e62449c185820b1f26051c14a914b8b6e3cf2148c0c104223caa0ccc0c11e56392c7e78ed7029a066473f82911e06085c774922308673864305804300462814172921305ce398c4228f2f0a1200ec7fa842b088e11cc2198f18852303047958e191c96010c1488f2f03aa38640129213108e3eb435a9222852305340608f2b1c963f3c76b87a11dd208447528a051c32009472580431f9e3b5c0a680c11e5647ec03388471f5a0844752860523d60a4471e5129831a06a41f781cc8523030479582910c0a488a148c2dd1c3200947258043029a030479591fb00ce212443b88471f5a3e04209841109e6123c8508e630066084475281db04820a443a38110864b386401284f308ca104a148cfcf1dae030479581991cfe0534725818d035207341f781d5842e3ba20ccc14d01823cac70c8e4b1f9e3b5c08f863f008636a46d2805d042e3ba4192820b042209c414a82911d4a008c032884710923e047d6889f0d6a3cbc3048a0505ba0b9473180cb07de0abc0ea82471c7a42347818465082613cc0cc838d0e6f1cdc16d508d8066142400d842d01220442502ce190046010c03288471f5a1ad4797884b116e1e74798891d87e20d1a192c0c11e56085c774814d1c960c2c19292231c32010c011806510960ca645b8342864b0c94194924b023e18fc6d48da5123a0e341488a04923b04a41858e191f9e3b5c0608f2b029a392c021908d1e060094032884b116e085c774814d123942361b982dd01823cac10b8ee900ba182c1088ea505ce0b947978e63007614240cc801b221e10b20ccc0330331220e44191e91d49220e2f886190c2e457c78140c19c323f3c76b8e4b023e18fc021914b1e320184899923b1e0600940348847108a3e047d690ff088a145c46b90a91cc63cbc89488830182032c73f815b2119220e2fb8e19004a104c27988831d4a493c74680331c7944a67258e192496452c78c8061023e18fc899804324763c0c01280690bee211c7c09255088a145c208848f225216f42705129829a3864021912900d1495691d811f0c7e452c78c80610c921204220523ba2963c6470c8e4b1f9e3b5c021923aa4a700dc213523b823e18fc03091331c3248ec0348335121219548e3d1c70df211c4791523b823e18fc03091331c32008c00f8ea51c7a186446d8f230df2494a8a5ce191c96010c22d914b2475492e70c8e4b00861b7492592551e32116c9295255823e18fc03091330dba494e8ef923b9c3201a4036802302de48ec7525251803e4922927c5f923d5493630c803d0859492e3338f2aa49301a48efc33523bd491e44f82b0a38b188c22d802322a717e483146798cf208fa894d15310953f3e8e2811f0c7e392c70c8fcf248e111c22d91291e31491e70c8043041a3a940118068a48b00940354fcf9f9e08347524fcf823e18fc2fc8f2d1e320184899833512123f3c921c6dd0ca93f3e08f82891c3218fc2fc8023108e3eb40ee82dd04263ba435a8f2f1e5a3c647c4806110963e7c5c9c11f1c32111436a80bd0a2e17b42f28b9302de154427988090ec53cb619a89091c321ca622d9072823f047c394884d1c3113462fc861f0dce192c8f5411f9e5a1ca42688f2b023e3a942fc861f0ca11b8e12f8653803e010c034411fa48a0cd448487291e5a1344795861f0ca61b8c73f8e191e5a3f3c75b80470e52047c71e92051c96015c922884509a23cac7fa861f0dca3c8c21a8f1902d6490a7e7c4d11e563cb47e786e7041a3b5a7e7d245066a24243948f2d09a23f3c79552458e52416e6598e188dc71ca470c811f1c7a007c022909b0e523cb42688f2b0c3e0cd448486e31e461b9432946e3908a3fd436b905b1d4a386402287291e5a1344795861f229a) (ReplayFast.packedGroup 6 0x212443b88471f0202b40608eb7019642a47978a0512b20c941b6874703a2073c1f981a71e62031418588610f3a3caa3a3c0ad031a3d1408840c5823e07448ed83f31dae3cc414580c486db38641598f03004a220c725804300d2211c7c090a91e5e211436b80c11d6e047c2e085c31e463cc438787e5017a09c43ce90fd1e55065677488831c32392c02182b31e060094034884910ee047c1f3816906da0eec1e983d7032a06340e885c10b863c8c798870f0179124e05680cb11063864725804305663c0c0128069108a3fd40608eb70286051402f85171e3218c421b41959c32220c725804305663c0c0128069108e3e040ca81cda1523cba0cac3e711063864725804305663c0c01280691092227c05680c11d6e25640e68ea50072185c0f68241058206520e6c95911063864725804305663c0c0128069108e3e04502841308221604056832502d2212443b8fad1b46369c0ed81dd07320b7c3a381cd03a2169c0d48e7f0196044401984f51c7a124c12288c28e8f09044ac8e1905663c0c01288831c96010c03488471f022814208848f015a0c947a2808702221d1c71e4959940a220c70c8e4b00860acc781802500d2211c7d689d101590db670c8ee902d20f9c4418e4b00860acc781802500d2212443b88471f5a3e04056895906da032c2de81d1031a42a47978a05064a3d1408889d185ba27427a2ce1905663c0c01288831c96010c03488471f0210447d680ad007200cc7528e3d010e076a1b6c0ad12b2032c08a8e191dd205a41f388831c96010c1598f03004a01a442588b7109221dc4238f81023e28142098411068a123c1b6818d0752074420083fd0b821c442708f22940b220c70c8e4b00860acc781802500d2211436b80c11d6e175430285f7218e3a94795821b1dad0db60608eb7061a0c3c1598f0309ea13cc4418e191c96010c0128069109622dc4238fad015a03546d18da7068e0b74088803900663a9471e81db048a093403880c986da032441b49d183ba0bf475249599dd2030475b8e4b1cfe0ccc0d783110352262a441ce19056648ba42cc11b106d1b8e2fc80230c4a010c42388451f5a1b5c7e681dd124643f40fc82cb073209e413d85079176224c12a42b3856638f43718f2b21163c8c91585068dc738642378507a0b6030475b8e191c96010c42283350dae242442c8f2b0c4a11bc49186e303f23b5c89385071dd121664258f9f108a3fd41598e3d015a00ec0608eb7023e3864319860b21163c8c91590231e3211cc21584f31f4e10f402f85171cfe056c2a846e3866a24240608eb71c321266312846f0ca10ace056803b01823adc7258e1905663cac31284991e8a3cbc2fa846f0dc512660608eb71c320acc79586251c96111c32988450dae010c0fc83351212141c24c8ee88a9b17ac888450781823adc31280ad00760c4473f8651019617c42fc85f51d4a3cbc17e850903da493404c81108933030475b8e191c960acc79586250ca6211436b88f722523b5a159ce19003e030475b82b31e3218c4248c459204d0ace30580ad023e18cc01d84730856140c15985671f4e10f402f8530856702b4305803b08e610ac28391f9023e18cc0408da91b4a12fc835870b087a16bc27142958042119485041d58f3a0fcc79840c58fca0f92056ce631c320a54774816301823adc0108e4b008602b41f380c50a9a3c8c0328847108a3e0436b81d5218e3b5c24c8f2b044e0acc78190ef092238f224cce190042010c0b18065109622dc10d84991d4907567258e190086398c01082951dd2058c2a68f2300ca211c7c085d508d607541598f2b1c32398c01080c11d6e0a547748e4b0086058c03288451fea408c78c847302fa2562159ce191cc6008414a8ee91c96010c0b18065109622dc4238fad018a02b41f38fe705663a922a6ca051dae398c06280ad07ce386414a8ee902c6030475b80211c96010c032884b066a22dc484854d1d4a0acc781821b1e5618942acc46722f90ace01e82b320d9153642588b71c32058c24cc2e5068d12464238fad1f02386401084910be2183444184671e55124601a884b116e0f9c70c816303da0ace16e8346818b090405683e71cc6386414a8ee902c6030475b80211c96010c0328849113e03140caced704e60aba062c2c1015b398c70c82951dd2058c0608eb70042392c02182b30baa21647918065108e211419a8fad0dae242486381f703f23b5c138827904f60c3406282c9048202b40eb8ea4818b047c70c86dd0e1a3cac2368654815b38647318021052a3ba4725804302c601944258f9f108a215c42388531b46369c120825b1c7a01c40468089106e123c24b84910932065406280d91e0623147d78559088e02b42d585a70a99216615985d51cc6386414a8ee902c6030475b80211c96010c4e88a051dae21640358f33108e09c44298fad059209040eb8ea504b638f403891ec83af0b940eb4859940a3b5c73189d11c320a5477480211c96216479591c9108e211410d8fad0dae3a948af82e504e24832159ce631c320a5477481630042392c021806501823adc1598f2b0c4a398c70c82951dd2058c0108e4b0086211419a86d71212456c73f92031d263c62901c11f0c7a017c899865085670acc7918a051dae398c4e88e19052a3ba40108e4b2392211c4228fad0dae47ec138915ea393)) (q (ReplayFast.packedGroup 6 0x3e24186847508e63a9422285c31e4604dc03a84bc818b02b408f8e19018a01040228047009239fc75b8f190c7e0a5c7c48fd7088903160628f191e56047c31e80ad00b644cc70c82911cc600841268335121219540d38ed7238e0acc78141a7834e3a940628f191e56047c31e80ad00b644cc70c82911cc6008412683351212212c7cf84450a2e0c3410c820d1dd23adc90586250ca217dc78184710aa617047914291818a3c6408f863d015a016c8998e1909ea38f400f8291066a0932148cf2b05223c0c2fb8e19018a3c6427a8e3d003e047c31e80ad00b644cc0d38ea5121222e432a86510dba189475b8297041e3e24774830b049a482c1a1884b05ba3e7c5c987aa852338640628f1909ea38f400f8291034e3a9401c8f2b023e18f4056805b22660c346d48da508e23c8c0348845066a1b5c48486550dba471c37a8ed71e620a3410c820d0daa1f8c7748eb70cee456c8358e7f249a3d1c2ce84be89eb069c75280391e56047c31e80ad00b644cc70c80752372006c76b80cb1cfe13d478191c7124e195227ac1a71d4a00e4056805b00ea006c0658e7f023e3cac31e91331c3200942fb84f5108e212c19a8f811f3e24243a390d11e5d216e06682da85233cac0628f19023e18f4056805b226638640a682911e0600942fb806b108e212c19a8f811f3e24248548f2f0e8f069c75282fd1e56047c31e80ad00b644cc32886550c4a1b7475b8297041e3e245c98ee88523386408f80ad00b618f4899814d00da212c7cf830d08e23c8c2228517052103160d38ea51e5638642178747003a0094010801f1e06398c71e8619018a48e4215924d096211fa062cf2b0c46386422d8747003e38f442d8271015a01d448480b900ae031473f485b815a38643a3801f1c7a01d40108e63003a3cac22d8623034e3a9408f885b086e2374470907f111e213c87e8eb700b2083c3f2801b1dd20c2c0658e7f02b2427a42dc0ad1c321d1c00f8e3d00ea0084731801d10ee006c065885a90ef02b402b885b8a3639fa3f2c05923651d1e79586231c32116c80346c180ae42740a5424d80d238620d3cf2b015a029c08f86b31c32368c6d381d30046069c78c804908b6093402c8eb7044a0a941b686c100d50db62fc8023108e21147d686d71f9a077487e8399045e0db2360c0ad00ae47dc73f424d9c323cac0d38f1908b6188c02480ad0d8238f438687471d6e093443c88810dae3fd419a9071086e01b428b814d023245cc73f47479c32012422d870d1dae084c7748fab0bf23cb2386c0232026493a360c1d3015a047c03a91b9044a0c7614b80b8834f074c056811f0c7a016c22281a71c7a01d48dc822b044a46cc14b85c3063a02fc2db81b28b8746cc14b8141017d13d670c80452135069e795811f0c7a02b402d91331c32008c0e981a7054a493c1158225110246cc19a831f00d2011473f41a7823e18f4056805b226638640118ed7034e220419a806d24163ba41098eb70927011c03441a7823e02b476b863d00b644cc70c824d1d6e084c77481a710963eaa0d3c2131dd202b408f805b23660c2c146863d088a145c70c8fd7017641fc73f81a7008a0564092424d9e5638640118fcd048a09342fc81dd023e02b405386b31b46369c023836d07db4584446436d8c4a011c87e81f905960c961e282811132216a187c63124610c3602d88f8856700848a8901111ad0a462e0855283a3053c91f806a839b13fc8b64195804a3a4a064d1831089031646f914c8183189432840ad91063864725804305663c0c0128069066a242406080ad22fa3caa056ce191c96010c44182b31e06009403480ad108e3e0406240c1815a220c70c8e4b00860acc781802500d2211c7c080c11d6e189479580c59c3200943d081cc815b220c70c8e4b00860acc781802500d2211436b88471f5a030475b811f032a02b418581f903e61754312827104e61c32056c0c506da03242498f3d092602b406588831c32392c02182b31e06009403488451fea030475b85b7028e017c14841cf84e21412064c0ad06da032c08a8ee911063864725804305663c0c0128069108e3e040608eb7029a42a47978a0512b20c943a387e5061e0c3406488831c32392c02182b31e060094034884910ee211c7c090a91e5e281405680cb064a25643a380c11d6e0cd448488c31e56212c7cf88450dae18c40f88f1922be017c79185c1039e154c0d38517029503260608eb705663c0c4418e191c96010c0128069066a24244618f2b108e3e048548f2f140a104c27a884910ee211436b80ad01aa368c6d381f704f203242e186c08193073c0e880a907da0322461c6251fc91f964418e191c96010c1598f03004a01a44238a05029a065442286d71f5a030475b811f03e6446443082710e1b3b5c795870d23f50db60bd8ee901823adc73f83111c3205640628e4b035e2902062cee91c32030475b80c502d21f941b68e7f062225521b6c8831c32392c02182b31e06009403488451fea030475b8291018a386477481690fca02b406588831c96010c1598f03004a01a44258f9f00be051c28b836d0aa51f9670c8ee902d2220c725804305663c0c0128069108a1b5c0608eb7023e0c2c1ec83dd03f244643128ed71e561c3405e40c5818a05ea1f9c517087903160a681951dd2220c70c8e4b00860acc781802500d2) (q (ReplayFast.packedGroup 6 0x18ac023891503ed4a9695a92a5180d4ad6123824b19714ace959827704e6337a959c5750ad6158c2b88c2304ea3eca958c18b030e02fa957c0bf184d4ab6956849b092a2fda956cbff093a34ea955c79d0fd943160fb90c51871097e12f8068a5533eb4481864ca54f06240c5801aa54b09245f652a3831606247dd8bf7003a00e45ce8be708ce193c4848335107a058c1078bf4907b062c0c381a7016e2f9234bc519107a42fa346c68d0d2e17ba950c6110c1e142a94fc81d076e167c9418f830e9a1d8294ecf6f0066498294dc1c90396252a94cc13b027e006a94bc4e70a194a5617e92768ec31a5434585ee8ea71d4c3b085eea5270f6c2db814103654a4624084790c6e1112947c3db025e06ba0d8c5b7026206c2946c5b7026206ca945c09503494a262b685670a614a1e4b981bd131901be382806ea50b3cdc3275283876e1f428b9c59f22e549862cf9260a50303dc182526f87260a9c937527f8b3e0edc40e87d0a4fb19243d5527b8c1e1aa42f68762a4f3167c1db881d1f0549de30b81eca4c7167c9315275869e0804110527387c20a863c085b50fd90a76150837b053949c607c9090a4270ebc909526f845e0952936c1fb0665499e3659266a4d703e42865269826a05ea933c3e10fdd49962c98f50a4c703dc93045cf8b2216c440685cea4c30edc79a525f876e3dbc2598406a4bb0f5c40d922ea417164490550cb858e432a92dc74505d943961b082c721c949661b2882108013dae1e98f6a9fbb206c1d585911fba1f4292bc3ab104e13d292ac3d30752492e1b2882d080147b61b291eca4830eac7c1523b85760ff28e4c3d3239121d62d683cf0eda21d291cc5932463206c911522f874a0d5c200522b855208bc341808704a948961e785ad0fb9488e2d885cc901f0f5c4078400a42703dc0ce52118cfe483626486fca3670e7c520874510e224ec8d9520b904e3e0a904c5870f8d141e11785068e731ce42785203863e01747c94f2f85523cba81ed03d0fbd21d608e87df10ea06aa449c8bb1126094a8fec359080147ee3c187ec927346cc49c8196a3ef163457851ed875210028edc825058e10128e8c6170c261f528e4c2bb0805471e1e982bf080546e611782a904a946ce34385870f9145ce1db8f82a2db16c440985cc8aaf161c2ab5161876e06828afc7990a65456e3a29006a25b16bc2e74699903e374a347c6990d1e17ba858c365216144a61ce87450f893da61d38f691e59449e35b8918a23f208420251198d6e1f72888c611085543a61fb8f530f8d427607f850ea0b7164c4378f350066023c074801aa00f0e7473187c4a00713ac0694fdd87ae16c420087950fd93f5e1b0817a9ed33dbc2cf82611f053d1e07b83029e8b0b144158f2c9e7f0d9416084049e6316445784f2f8d6e1bf2493c5e7124d3cb61b284049e5720b4791c4df0ba122c644c88b09e331a747c14f0386c64392774c7f30ba53b5e1eb881508053ade02f8f928dfb1bf43ee4ea58b662e5273fd07504a509fe44c827e9b531ecc3b682cb1b5139ae1e8834d080122ae320843c90830e743a280e105da22ac4538841126a065c3e480810cfa09aa731cf6905d9392e04081969c3320b470c4e3d820a3cd270cc359080937867b187c49ba71d643e84dcf8eae1f426d4c9490fbd369e2c991649b471db43ed4b93905a27425c2c2cb11752bc62d785cc94830e642c08087140b03840cb49d18b1a17324acc03b21d1249e2f686a691db07ec14c48dd8b263dea45ccaf1170a021c54d48778b26068a3a3c05f087d13d61e8834b080112f625e84f500aa014c6e744f5897a37840288dd2897b011402380491cd50c7602384590c6201ac801843685c718148f5424d8d6a0b9c47641d18c12182c78041a7808601920cdc16323d2047e43d806c818b00cc0888185033615da056c11f015a031427a830d1e32069c3188eb7042a085c76b81d10499069e46e88b9023e02b427a830d1e32069c803424d815a38640d388dd117212f41268e7f03aa3b5c1488e3d00ea074c08f822100b20c720eac11f015a13d41868f19018a085410f81d51d6e3ba442286d711d1074608f80ad09ea0c3478c82e3108a1b5c3a388471f5a3e040e88e630196015c25e88dd049a074c45c81a7018a38646d48da5054a0a4471e8075006602fc0d688771e063a340b8812f0fca088243bc0330c163f7443b44bd83a2398c12684f50c0a180c781921d1e5d0b8e46e905a83ab237445c80c5043e12f477441d1849a22e408f80ad09ea0c3478c81a7018a38646d18da711ba075477482171d6e18c40e8892705c644b2493c1d51dd2093490480c483a3047c05684f5061a3c6406281d51dd2085c75b863111ba22e40d381d11c31075646e824d1172069c0628e1905ca058c035884710963eb445b86b51e5e07541a348dd823e02b427a830d244a3c62126c11f015a13d41868f191c3211640628ea5023e02b427a830d1e32084475b88b9034e032412648b9823e02b427a830d1e32031470c801d0046008400f911f1d4a398c71e8ee9042201d48e88eb721b239fc441c0571e7d21de835842a8fc7032c7dd4747834e02b408f8271052e3adc33bc63103ed13d633580c4897b069c70c920b00d50a4680991ea834f047c0628633015a38640208045008e01249088e7f1d6e3c648fe82970422) (ReplayFast.packedGroup 6 0x126e95281db17d9022605492a7003a0dd41c3826b0f7e126c44e80891256292e7b88c349257012437785f308b6188c83140898092092c00e80711256292c69f803d007632d4632905510f221f4440883310aa0cd404480d700c9292e2278f8692571bbc2f9845b0c464114329489d803a292c1258d5b0dde2b5c4238887113a0ac4138892b007631749588c2f220a069c667814f02c618fc1058c8b063e346a495c5750ac613044958d3695af17cc2ba81890ad6158c2b8818b1f023eb482a8caf1f7634dc56ac49d08ce1042525c5750ac618f4220844708e213045258f71049624ac6154a4b9f0e34fc37791df0ca5126e3df824b254e00741ba838704d615d42b184bf15da126c9568d73007a1bbc290924f10f221f4440889f066a0ac413892b11866010c57c81a68f7f092c05492a7003a0dd41c3826b0aea06142b183830f7e074c2ff91eb10f2220419a8ad715aa12fc52580490522019422784551a7635fc01d830718c20bac53e8ad3010a035c4194a4b8aea158c25f85ff23d6220419a887d10aa21e4125801d06ea0e1c1358af7088e292c0328af9803a06144d5896b09364ab4042803b1066035c6304a4b800e010c046849b14952bde2ff91eb11020cd443e885504960a443298007011a126c9568c331aae11cc1864ad58f7e17fc8f58881066a02a4953801d0316061c7d48ad50522194c024804715b730bc56d8cce95ab2b5c22c837504960e1c1358d6703a60dd42b183830ae2119469b803b060e317428782eb09fa2b5256bc5ff23d6220419a887d10aa092c00e8ad7011a001c038829100ca111c3d0845902de346c1868c2895db092c1ba838704d615d42b184bf13552b8622c846b1aad2b5e2ff801d06ea0e1c135849b15da00ec56b844708ee11cc14880491aad2b5e24d85ff23d6220419a824b0de231840b2806d034e1164525cc33061a355a378c48f1faa0dd42b5837d0e161e743d0875f0f262e441ff87ed14962b5c69986f115ee2b843fc8af895af2b5c1728c7695db1274125837506fa4ab4385879d0f420ffc6a98d1715af1bc4565c3f115c11efe054824b254e00741ba838704d615d40c4856303162b2c3df8fbb0072079c10e84c115ae2bb424e8d171996316c0b1804700ca211436b90df0f26353a577c5630ae22bba576c18514fe2b4c2b1857115da2bbe070850d15d52bb662d866b08ca2b9256bc5630aea13041ba81850ae21f542898ad715a629fc5778aeb0e8a03846384ad7893a4ab468b8d4b18b61c2c1748a4b95ae19fc56c47bf84960dd41c3826b0ac615c411087a10faa32f43df848f093a32ac335803b0a1e3f523dfc5750ac62bb438587bf098200ec62683670f4633040b286f114951efe57787bf0f463302576c5750ac612fc2908aef0de61efc5768709198140468088068959702a41088acb2387062c0c38adb852e02fa565d2a30152092c953801d18422b2c038870b15b6211c429808d093a32ac23b91c295b7007456d52a38422085c6544f87893a3e1a565c375070e09ac2ba8563097e1484551c49b1355243e48788d3082129165de803d175924ae24e89aa81530e1c1be80a91ee20a7a3c5c31f210d1cbe5fb8be70bfa0a5232fc189030e05340b1814f195231ec29ac31f028502a69538375070e09ac29a92a501521b843978bad0cbe226c652465f8a6a1cbc32f8bad06ea0e1c13592a701521b84952801d0f16082c495821719522914424889f07de0ad2522cfab254a00742ba856b0ac615c4223816f034e01946108049008a32bc63d921b1eb204dc25f852109362912495c01d0dc22eb43c5822b196a0c7c63d8045125601a40328467029e32ac01d8c4c9257187c2f986e10aea15ac2b1857110920cd444f89091546193c610844708b60c24657478b8c3a191431c8cad196a01242f9845b20c51cbe32f8375070e09ac953853501524a94370905510fa243444f8aa311fe062c0c38acb254a4a9c01d818b030e02fc1ba838704d606148eb8c1a8cbf0dd41c3826b254e14d405492a50ac615ac2ba8571125600745f68b9d0bfe076c43c86d70cbe2fbc02390aa8cbf19bc3708bed0bfe00740ed887d121a1a247d6890311020cd443c837507064a8c6018639042e082c5fa878b255a4ad447d872f0bde182432f8c0f06020b9c56b52b58c522fec90d8be515b705bc0d3478b97ea2fb41ba83830076182c5f382ff0bde0b943978ac711f6189c35d8c130f162b6a951c61f08de193a87ac045029e43d2565c0b518552a8e13b82b081534a9465d85ff1816007482a887d1102215419a88d3015200ec5e88c6d0aea15ac2b185710316061c0af81a7122b02fc7d940a9981600742ba8563030e13046a3849d15962a8c2088bd10aea15ac2b18571089e1184233808d1ac635ec6c580a924363eca29ad2a706ea0e1c1358575031206142b1818b1f7600e426085351a8e302c636849d0496063c53f45358ac615d40c581891f7613049538375070e09ac3708039031606247dd801d03ce245412592a3177a316c29a8ccb113709d431580470562226c0fb4535831606247dd820f0422345c69f81630c3e11bc7518534a547092c0c2849d0bfa23fc5658a7f15a6243c13a88d3082210540708c4f174a08442338c64922b1b84337818b03123eec5fb8b9d0bfa24545f782111806187c951491584ea))))) (q (q (q (ReplayFast.packedGroup 6 0x18843128bd917620c84105820f04e22eb4123924f201e22044698a5e95ef00ac2fb8189030a19444858903174a3e047d6841321520b8c2798bd5175a0bec01c8110952b17dc0c48185152a1944485890312123e047d683351f562e745d2802b05c6104c8548bad09e62f5401c8ae985fa044254ac61d0c3e1884574884712062a547d586550ce22f6436e86f7205a2f7a574c18903163e047d688c714be195448483351f562e745d282e3175a00e400d4a959f562f4252fc6250c42187c30e85f70dba1bdc52f8bd117b244f45ef4a5f804a4344208848f14be36b46dc913d1b75297e3078a5f1b62448c6df4a5f8c1e1ccc3c88db519d619c480d410781122fcc0838cff15d233bc5da801f08de05bc0368847066a3e047d68909152a33cc2fb90a91fca2a8c685861d0c3e343c307873314be341a54ac18903162a5400d4ae986ce041c67f8189030e2ba40a1830b063e33149538af715ae09bc0238bb495d32ba49534aef99e633ec549c61115252ba6640810719fe2ba46628aef15ef11bc5da4aef8c4a2b5c3288909066a2ed4576c15b00d92ba65748cf70c8a33fc00e8c810ad615c45da846f02b62bb46798aef0a621112577c06d108e3e0485487951a152bb6022846f15ae007401e803b194e314c8a88847066a3eb448481dd05d6342c55187951a1d2ba600e8c8119fe188c22b914d00a62384427909b17692b5e2fb85f919e600f46534aa38c42194254ac03d0076329c7f38c52952712bc21441078312062c083801a94ff012487c48d188ca211c4228f811fea434482e8d0b0f26343a44ec77925561cfa397c5e90d5d041e5da889d0c66022430386710bde1c040838cf308ca1cbc7d48cf7196601242328847108a3e047fa90d1217e342c3998d0e8e5f33cc5f98cfb1fe623443974a4583c600fa44ec10719e62fcc5da8465113a33ec24b88d118a624ae0b288d78936464a468c465003a061c01c8ca7243e2354427806d00d205340b7815b008e33bc6409203198922760838cf3176a1194683801d01122fcc1c38375030a15ac1be8717113a00e41328ca70c0a32cc4238f811f5a434420881db1a16123c04386ad0f96344c3f787931a1e1f643358a94913b022438b810719e62ed42328d07003a181c5f9838706fa314c01f816500da211c7c0829523261754247821103c6331414d86ab1e6622742f4827d19ee4804613489d80aa062c0c3844f240a4aba397c03f03c61aaa083c08917e60e1c1ba803d04ca00ec6298bb502ca1cbc08347bf8a320c72397cbb50c0e111c20c847319ee47cc8898d06820f2ed401d85630ae2041c38b84af1faa192e35687570a1d041e67d80a988d6280a044d2a70112340c5f980a9020e33ca08fc6df0c99041e5da811f088e116423781068bff21ec032411f976a00ec6298165007a329c08f9054815302245f98d03254e17f4054824f194e00e45da8c5308ca0594269c2950937455446a4107893633fa054c5630aea1024260808917e6340c24e92a706ea0e1c13580a90072041c0f38ad2820f314c0c28a7f08122bba054c5630aea1024260808917e6340c24e92a7003a0dd41c3826b194e2ed401f84d30152041c17d8aeb09f2342a269cbb5194e12742fe9055110208ac4698411088e113c24dcfa719ed02a624e85fd015205340b88c8108ca01145a28410815312742fe8185021a13cc20a88d5107e4152044c08901522f3215acf71187102a67b8808906ea0e1c13592a70152350c00e8c07093632e401c82b51b0e119c6348c3900860aca15acd43056a111c2278fa71abd0ad66a1849b197231a415a8847108a3e0436b85ff0c96357c26986f18316061c31888f72189192e6348d43030a158c2b8850d232613ec24b8d7708ea2ba40438a928bff011c269c21119b5126e1718881066a134c6c3849b1abe0124227806889a70b8c440833508ce194c03484d11872011c6cd92b1052e336a24dc2e31102234c19a91350ca6487c61c921b1aed02a600e803d00764a9465c8bcd18d202a415a414f808a053c03242b582ca01b40d3845908d611bc61c8d5f1aee486c6c340a9980e211c7d681db249e075c3018d871a4e1e846cf408986ea0e1c13592a7015202245ce824b0936134c47c8bc1056a12745228bbd0bfe00ec82a8fad1206192c5e486ef0c46115c327464b891e158c2b88fd50de2143a15ac08901524a9c1ba838704d62e7426988f91782092c32582b48e1301c4046464b8aea158c204844b09822b92269d2a701122e7424d85750ac6192c204849d0982134a325c447148a2ef42ff847708e22f245e086ef0c46192c82a44d381120dd41c3826b173a092c4d5449b84960dd41c3826b0aea158c25f8aa317890ad65de803b174a092c0c291d6811302a4953801d01121cbc5fd863d056a300c37785f309a6126c7d684411206111c32a44d3803a06240c58fbb00722fdc5f388d702ca2354427883c856b02a4044872f17f618f4953801d0aea06242b1818b1f5212fc5ff86f3056a3eec01c8bf7255a2f9c2fe84610822234445f84d3088a4a5c2df84fb182e1c245c342b581122ffc37992a7003a0dd41c3826b030a4a945f685ff093621f4440889f066a0ad4158827125622f940d381c512d51cbe04492a708b200740248069108e3e047d6872f17da17fc24d472f8312062c7dd80390e5d) (ReplayFast.packedGroup 6 0x36d40ef8c031b162f2404280d7060e335c02390ab110e3eb4953803b007234fc1718cb4860f06240c58645003600ec01c8d3f196a0b8c4408335060e30d464c844719650c1e899865281af021400381df1792041c6018db51b160e1c0c4837506fa062c06b8c99053e30d413b83071f76099465a824713410c1e00381df179202146da80d71932300c61a8d8b1a7e0c1c7ca8cd6860f010c232920481af31942b1857108e214340838c03088e11c469f84fb01ae32d40b2818500da211c4258f811f3e464c183808712f50c1e0c581890036111c6c58107060e4ac461a827703c62b32183c38706fa0a6c3228e9881af007c8ec4085800e077c5e481071806007c6da8d8b01120e1c0c483750316356c02480d704e20c1c7dd84af0036099465a803b048e3194042845922a23ec44248d93113e1e4415886e91b2d0c1e6c58d5b0c522f2400f8d3f089e409a06bc00703be2f246da8d8b020e300c0c5818708b2134405f8c34810b319465a82470092007c1ba81850706363c183860305d606648f58ad314fa035c43c808510651d0e69f8fbb044919b65f78cdf199e134461141df86ea0e1c80281de882b0a6c9584303803e00945fb41df9b6a022418181df0cd60e1c1be866d082a0a7a36ccf5513e119b6336837506fa40e2336c0890e2e041c325c64b0cda269c15489fa8cdb0a9c15589b28c9726844e482ad1379144e3149026882b486c6bf8a0286071c5c30385630ae212bc23b89590c9610920efcdb517a22e74083838706fa077c5d8829b0c564ac48f38ba083bf041c6da80890c0e1c5c5ce81df0d5a1aa4336818b0312006c1818bd1042e2e740838211175a091c3ce8aca86072ef45e8838706fa0c0c20a8ba1053e09dc2894415891e486c5e08629042e08445dc8bd50c0200ac1ba8383175a0c0412382e723d62b6443c888111f6234c3a184148a272f541ba83830422085c5d68bb90602091c1738ac686072ef45ea860117a20e1c1ba837d0ac60e0c2b88bb1053609d49588ba1009a1b6401c821d174a144c18184ff17711b665d88bad23d61b6485541df977a2f441c3837d03be084414d821d0e2e08445d8827515421f2c53d4aa197720dd41be8bdf07fe1ba41f88b0c94f72ee45de85630ae22f54953803903ce2e9428984ff89fe0ba457d41df97a229ec38b8607175a3ab424786ab0cda181412387bd00560dd41c182e310f2085c5dc8acb0f962a845ea830111f60b9c31481df1782102c23a8ad095972ee41ba837d17be0ffc3748aca95431f2c5ea87310f2e2f6253dcbad048e2f441c3818506fa061c5d8829b04ea0b8c5508a7b10fa227c0dd82ae9d5b181475691eaa08b1e8c3d087d09d5b1814123802b10fa220442a88d30e1210445d0921b08962f026dac0890ce21c148228ead1b693e1e011801f17d93ab630386a90c660dd42b5837d0ac61b4440487d10f261fb26dac089208a2bdc003810718062f2469f801f1b6a32d4171860511020cd475682910ca6011c61a91c319ad3ab6223844f11f2356a6dacbc91b6a3e1c30e863d0c7e3ab466b8069108a3dc48314f878ce21c147c390c50086470c61a50c58c2601bc2478af71a7e01a44238f81082218046c7909b2326319284dc0392529418e36b88f7186941161c38375200b4014132502d88fa280a802c18b03123e627d8c049200a41727cdc70521a53e1e1c3837d0316061c36a80b7053136fe31990ea9b6b062c0c48fbb088e23e46bf8bc108962ef26bfc46508b234da003c089070e06241ba818b000e35fc6da8db91f76099457b4db9888e23e42378bc1089a2ef26dac0071b6a11a45e24db588de001a6d8cdb108ce11b469d4db1978a117c5de4d7f800e11bc6bf4dad8aea15ac2b18571195e36b46b14d7f9afe041c5ce8bd1175a36b6373861f0bf24aa49274d7f800e06240c58fbb08de118c5de4c99870e0df40c58187017e3e6c1844af78c222bda63dcf95044931de23d8a0298e309c49584b45803e297e3119026907b2424921476f809247122e1c15f00d914d602a8e6889a301c48834007820e06240c58a5f000e2e745de8fbb175a493c2688fad17a2240c0c581891f762eb42fc865520e61be45e085351789001e0838089000e2fdc2e186551fa21b7437b8d471aa619c465988451fea248441e8d370c7a111489e86d10a2e353c3eb86210ede2a8a41ed05d124a353c3c88d4a8b87007c48189091f5a0cd4927806d00d232ac0b780471a2e083c6654007820e02241c3818906ea06140c58fbb04ca001c5f685f90046170c48189091f5a0cd40ee883d05ba05340ad816517d62f9c57cc03b20ed170e0c581891f762fb42fc86551fa241cc37c8c0b17f62ffc29ac47111f1001e3088535249e170c7d6800712061bdc32a4535831606247dd86110a6a0cd448486551fa21be465d852115ef12bc0374535803e06240c3806d00d205340b7815b008e32a463d85351949170e2fc924f1f622a8a003c01f048e493c38684d110fa22047d680070092011c42a83351206023432a848f0dba1aac2e186711ac5297e0838a5f0111170e2e1863d0c8236c254ac049086d297e54a8847066a3e04484865514be3f9254accb31529170e2b585710316111457b8ce70a6236c460985c30ca6310a57bcf8d15ee44f45768c9895ef2bb46504a95952a2e745dc8af70c3a)) (q (ReplayFast.packedGroup 6 0x23ec2908247042e347c0eb801b0092292c01d844f1a75075e68f8c6114f617fc0eb4a4b848e01a414888470c0a3eb469d81d714f923ee0838085000e003410880828db302243388107000e021400680830e0218cc36a838706fa1b6445ccf7105311b660448107000e021400680830c5b0e1c1ba862d04220992316c7010ce2181c47d86a8898f18c481341e395b2078c20cc18903163e1c7dd830283c72b6400681e317f6115408380850832123c04480070106181c1ba8563204e1874314862d1816304c3388701227a044c35341e3820e001c042800d0106106424b81e3098e2b6469b8455011222e438086d891730214006847916f1131e24780890c0e041c36e86eb0df6351c6a986710c661b4440486a683c72b6400f8107010a10642478007001a020c044838703120dd40c2818b1f76099488a8a4b11721bac2638cbb1ac601240f14a4b831606247dd85750ad6158c2b88a4b195e091c5708ae69497062c0c48fbb08aa2b9c1238a4a95cf19945734ad9883206240c58b9d092e2ef47dd8ad917591066042800d0aea06242b1818b08322bec5d68fbb09762f040c581891f762ef4224847916ed2bee20c8ad986ea0e1c0e98265173a041c12389ac922b0dd42b1904504411066042800d15c2041c0428007001a020c20c8bfb009206240c5891517da3eec1818bf7152301a44238f811521245602480890c0e041c1c3837503a6008c1328069108a21247fa88bf099e302c33887010d5223ec8118bee8833041c0038085001a020c0448575070e0dd42b1801f122a074c3a18265083212ec69b91150db348646a344198db224541ba838703a609944d581890316006c1ba838703a6099420c89a8922b041c0428007001a020c0448575070e0dd42b585630ae224541328caf1497012400f8607243201a465d88450ce21c047fa8afa922b1b6400f8107010a0224003800d010615d40c4856303163eec25d8a4b0422333c0238069108e211442986d70e1242ac48a4a4b809215d40428563031606247dd84bb0db2007c0838007001a020c04480692432211c4298709122b08440c4818b10c63e6488a48638aea0e1c2b5837d0ac615c40c5818705362452267c6eb099d1b6643188451fea1b5c4238107048e09040428089000e003404186070db2292c90c8ad9197619c43808afb8d5223ec8118ca491f70dd42b183830ae223ec80d4ad9a4323e04120801f0aea06242b1818b1f7612ec88a8d471523035c2084a4b848e09042ba81890ac6062c6568fbb097644546b190ab11af084466746d9820e0214003800d0db2020a431c107048e0214003800d0106036436cc049008e333c1088cac81b3007c03440838aea06240c285630316300c5e48d731ab6007c22a80490db2218c1238cb51f7612ec23d8d3f1522020c00d803918ca0364207c84700d103667c0883701b2103a431cc03179235cc6ad86d90092115400f8069108e214c3848a4a8db3012422a801f0312062c24b8d3f1f7632d40f1c29101af1754813400d810a001c08381890316035c00d801d0db2300c5e48d73001a362c37581e31f7600ec65a8c65048e11ac0b2806d108e21247d6889f03ae0ac469182711f120c2c18f83211922364c28e886283c7041c00380850db22f2406b8d3f0316062400d801d180635cc3a18cb50072319424b8461041e348c0b188d6801b041c04280070db22f246b98c030316062406b801b003a02242ba8563001a12ec69f8743196a19c4309901b06ea158c0f186ab0d5e1c0c569c74d0fa11d0e2308742801b022433880070db2300c0c5818901ae006c3228107070e0dd42b186111f76406c1328cb5048e003435586af0e06044c1c185711595003601d8c651792300c00e8185091e1064210830d186a26bc4b5804300e21c2406c800c95971d3439f4ac988ca11ac69d46d98cd63e9a183c16f18ad077e0b182e5149d035e06b9135010a035c2ba81890ac6062c18381df1f7612ec36c41df8112035c18387010ce2041c04286070aea0e1c1ba856304ca077c25d86aa860f0c1c5d88085178a2e7406b8107070e06241ba837d03160a6c5e882750dd62b2c7dd847304ca2eb41238ac895972f145ce85750ac612ec5de8497162219a458a4ac78c0e0e0c2b886710bde1e843cd873e860f041c04280d70aea158c1838bef008e2b2c56384bb060601a442286d721561b646054ac795960c1c5f78047020e035c0c4818b1f7611cc5638f8718162b36034901721552b2e183808508d62ffa183c0d7226a0c1a563c375070e062c0c48fbb04ca035c083808906fa1c04186829904420d8c3254a7d8076318253dcc6102c6347a495c047226e42aa36cc0890c0e0e1c0c48375031619c438086ab1f320992183c107010a035c31b80890c0e15d41ba8563070615c418384bb0db219c438086a70bde23ee3a6873f0f2e1f4236cc01f0312062c36c801b007223ec0238069108e21147c086d7215635ec6a38c6d092e464a47dc6d90316062400d803919a6332c627849712551b6600f86d919a6332c652874385c63de490f46d9803e011c0348847108a3eb436b90ab19760b8c6a343079f6e035a0efc4730e0208841b186d881af021400381070312062c6018bc91ae6335c3a18047003e125c2308069108e21147c086d70822175447b81f718e230d2042c007020e) (q (ReplayFast.packedGroup 6 0x22460381f104822f3423080430e1b1814018901303b502d605a8f7100b21c3466d4743851a02ea386cd5f0c6201545e68455030e430c05d40b58112301c262870d1a0607c40c5818700b60adc05a470d83a2022460384c5070e0dd4152845f84ce07c62ba81850ac6062c050809b006e12e20e8c089180e13142ba81890ac6062c01a81d11f761d0a0e8c83303a2336c0f88d5f08be32543868bcd1a06408c470884f043201b40b48d2688bf074466d8089180e0e1c1be845f18721ddc681829920291dde01a818503161dda22fc089180e00d40c2818b08be340c3bbc25b0135117e5e6811503a2336c0f88d5f008220cc262877711e236945768a0303a2336c0f88d5f1066265c3188041108a0cd436b8ff51212117c6c387950df2193c2fa8d9e932f02246038035098a15d42b18743897240d2386c1f11abe20cc0e88cdb00ae3d7c61c41f1808220cc0e88cdb0112301c01a84c50aea06142b1818b00b6017c5e68c39192a07c46a184b9004a028c12d8d0304e640240348d87108a1b5c0fb81f30c5e0c446d2879b1a4d07c602f805b179a010461c8c951066074466d8089180e00d40f88d870c4a406469382191a0609cc49186f91112223444f8335056201a4120802120da0db617b8c6883e3325461c8cdb070e0df41c184730436087468182991a4e0cb4139831115fd07465e681d10312062c22a84611abe350c0308fba83a30744020806100ba2f346af8c95041e08446938d8702b2188c81441d18112301c01a92a6811302040e88c39106602243a18cda811307c45e681d118721314040836d1b0e1c3410d80888e1b011c0f7805b00ae08743bb436d979a007c0238069108e3e040f881d1187213142ba8563010212fc0c4818b0c9243bc6a18fbb1f5e016c23f41f1979a007c0e88b9902fe32e40f88d8708da17e44cb8cdb008e4224034870d06d9265e0e88c3901021d0e02c8089050e265a0f8c1d1187202040f88cdb042a016400341f1997207c46a18743106711ac5e64743979a011c00f81d1187201a442286d71fea280c22fc18708e6357c3189071239e10dc0fb830b192a145c13886c083e32f3400f84610e86487c68188d5042a213c2498cda83ab117c88541d1979a13142ba8563010212fc1c38375030a07441358a4a83a3075469381d1003e06240c2846b041a08543298cb91b0e211c2fc8f811f5a077490f86b51fce0b746a18d9f18d200ec284811083ab084c0e8c46b0ca6405c038804319b620cc64a801f0ca6211c42283351f023eb47fa80ab1212408c1398d5f1a0607c40fc90830c5e361c41b81d501861e6c6348d2703a2086c65c41d1898a15d42b18081097e487c35a8d4303a200ec8fc41f1862207c418b8d2703aa1e6c6c38219237632e2419ccdb003e010c2358653108e21147c08ff52046357c59f86d703f20c2c4194b3f8baa18943178d871b4a4034239910d1a8520ce4228ff5008613140c4856b0ac6061c8118d5f00be052c0a1852b015a437c69384198b960d8420c411b84fa18ac84240ab90ae1b5c0f980ab023620ca58acb15151a29c40df8a3c962b2c5455a81b914a52c560e281bb14852c4613989c0961b016c9584b098be6193a4cbc18b030e016405f4419830a061c4cb8185030e106257dccfb1af642ac669458b8b160e8c3e34ad982aa24aa563ccff08b633da525c979135a021c5064a2da566270a4cbc99712d2070c4be4997839206ec4cc48fb87e2305a3bbccdb192a357c6938d770c62115480c42af800e23ec5d080591762015c5d48a4b0eee08745dc8311173a2ed41578bcd04960dd41c3826b07060df419689a48eef001c47d8ba100b2292c1578bcd173a016c5e08bb100ae2ea45d6822120aa21e436b9071062e1e6c5ec42af9496001c47d8ba100b601645d88057176a0e1c1be8a2d055e2f4414d82750dd2265c3cb8bde855f292c51686dd000e23ec5d08ac7055d1d4e89e8112855f19c4319860700b22ed43bb82210ea6090402b8ba900b62f0402c8bb1177223a4444889f06220e0c1be832d030a061c13882af12e206ec4c547538ce217bc00783750ac60e0c2b886a903da1d4c3e8913d0e7d28b6525800711f62e8402d8bc100b22ec4318805717522e745da80410ad60df41c18571145a091c5d6821d17720cb41888ad90e0214bc573c51b167d2b665d88bb5070e0df45e8829b04ea440458483f10e2a2f7a563c633158d28b6525800711f62e8402b8ba900b22ec402d8bc1176a01042b5857114fa2f44380852f0a3628b253ec275222e42aa525c00711f62e84525827114f7061c05d4a4b974201645d88bc900b62f043188057175201040fb888d11be453422b8bc0932f2ea45d88bc10ad60df41c1857117b20cdc29b851f062e2c1a47dc00711f62f0402f8ba9176a01845d8827306fa029c1c38299132d26a67d784af04d5265e0c381a9130d23ee003899700ba23ec5d84997885e15ac2b88187175214bc0d4851b132d23ee0038bb50c622e74038804122cd1b660ad851b0639106694389f8882b0d4c09b81e38f120cc20ebc5750ad6158c2b88bfb048e32ba083cc3504e6335a042c8090fa1020e5008975010e26a2006c38706fa1052003c107070e0df404281e30db235ec003829b19a609d44e14007810a078c5e2800d1aae012420c810717fe001c04181890316) (ReplayFast.packedGroup 6 0x75e08380070082020c7c386f500d2211c7d687771ab633dc0eb8fcd19591dde7c38083020e1bd452f8007044a081402e80411f0e020c08386f500d221147fa88471f5a33fc65a8c03186a3244171829109a2425469f86031b16364c8bb8d8e8deb407c56384591ab62fec23684671aae34dc57b8dac8de330844508cba8d872b1c67b8cff246e341a083c00700c2041c112466d88e22a4a1b6c62b215607dc13e8c26820f0df4003805b070e018414c805f0082020c083841908be0db46838cf3198a309c67f8bf308ce48121b6c36d0cda30f461a8c2322d630aa336c27b108a0cd436b89090922248c3618d8a8923335c66f91451995117e23882b4883319c431e87050da90db60418447056a11bc187c4651a7d041e003806104520df402d838705320c3c083846f08d635ca083c05b00be0184020836d1806324461a8cd7020e12421b6c04100c2017c02d821f06da28b210fcc33191e2ffc669827b003e01c4139821e86db020c33886130c7a17bc02d805f00c2010437c836d1846307c5f28625003e01a442283350dae242484c864f188617d43998c4086db017c030856b0ac6061c13d88450dae441463e81a902aa10644a6427b80da194c13d430f86fa001c02d838700c20a6402f8083198a309c67f8bf3190233ec312801f08da481c3298d07108e211419a86710c7a3e0436b890921de42646798d0f2146342c2fa864f0dba1bd436987e11a250ad62578fae856719b4662427b82aa2faa0f8c63f21a507467ca8bb0832712cc81a415fa2922aaa063c1b9132502d61ba85630d5a1aac30787d0811318ec36a4083979a02246af8049016a350c0638cb90062020c223815f192a056c0358083011202d423e8d5f1a86111c42388451f023fd4868905d08bd057e0418089016a11f46af80491a86031c65c8031088e0c3c034870d19b6211c120805d1f0208540e88006811302d46a180c7197200c4041844702be48840c98c69018e32e40448d77010611d46c380b51a8618140188447030a211c19a8f811f5a2424868841303ba2a8c6cf84f305ba36940868f8d0f2a05ea0c9c0891aee020c23a8d87016a350c22382b302bf010402182b4818f02d46a18083088e02246bb80c700722f34634815f1abe11d46c3819182ca126c463415f818e2f34024803918d20074041844702ca019c0638083085e02d423e8d43007231a427d8bcd02ca012400e8447108e3e040e681911b3d031e05a8d430106111c0448d77018e361c23a8bcd1abe0094024821d1a4e086c108816f00d6340c66d884502be1b5c37841918f261a5c05640c7979a02d46a185f70106111c0c48185031600940638d5f0036010402f82b3192a31a40ad806b108e3e0420990d109e62ba46cf40c78c46031a085c2710eed031e05a8d430106111c42840b5811235dc05a81f1180d02d60448d7701062f340638c6902ca02d465c818b03123eec00f84711abe012423b8d870c46111c0c3806b108a1b5c7fa8a95229a145c64a805700ba30e466d910520e2340c185821902fa0512063c0b5197200f40448d7701062f3400f84711abe012423b8d87088e06240c280c700d60cd448489251b3e142457440c7807a2f340c48185029a05bc08482f71a4d02d65e6801f016a31a401d80891aee020c5e6801f016a31a423b8d870bf211c46af8447030a031c6cf8925120647fc7498fad192a053474f81dc818f02d463480891aee020c5e684771b0e17e42388d5f03120614284810b029a3a4a05ac0891aee020c5e684771b0e17e42388d5f02ca3a4a041c083140602d461c805b106502d65018083016a325402f8832816b02d46a18083001e02246bb80c7179a008c00f8cb9180e186480540c7932e336c05a8d43010601040448d77173205fc1ba81850ad6158c0c381f1180e01c40d489690322063c0c98c69243a1f544ce8bcd06da26844238845106e02ac063827b04f209f44628d9b12761c4c3e384e30fe617324d0c08300822bb21b6c0891aee02d46a181f1180e01c4053899719b6020c020800f070e0dd41be8d03053209ac139808b134202ac69392a5108a41b40a7836c95db056c03249979406020c03088339abe11645e647778dae07da248c01f0ca601c410fc0ab1089057e02086310db2325402b8c3907da23da05aca0308ca2f32045c27302b20c447e981a6810702d46c3821f0312062c00d8491180e062c0c48fbb197200a401d8bcd18d2020c2478f71187201c4021815f031e019404588551091020e5e6838709220dd40c581891f7609b460380b51b0e06142378082892302d46c380891aee07c410fcd43179a119c50141f1806e12c481a41d1811235dc8458d430c0a06140c5809b00660a5463440b5811235dc7d48d5f179a02d410a821b19b632e43188023092102d60448d77179a3ea46af80072116350c2278a028113022460381f1006e02d461c81d119722e640bf8bcd0046010c3bb846119b6087c693883300d2211c42286e31f5a1b5c6c386b521be117e6cf87931b49087e5e6846b03e2022460380370eee118466d8bcd08be02d461c804303a232e40118b9902fe01a4371821e8eef2f346af845508be074465c8023204e188c3188d87042a336a22fc1d10112301c262838706ea117a230c1890316018400d421f843e361a0f8c4c51a8602d461c81d11972)))) (q (q (ReplayFast.packedGroup 6 0xc1c0418189031612447dd876f0a4235ec67d8cd30bf20642248cccb1ee2011c24880688edf184446d449199e64acc248430781061b8c0079034816b103c0838063010602d4183800f0082016c0c98cfb0eee334a183c0b5081e041c04183070cbf106466980470cbe1dbc7b8877798660fb4491476f810610661c3837d0831197e041838706fa33ec20cc8b908310c1e05a85f70812103c031830719f6194c01a82248ca7064c04143079ee24acc183804300d2124642283350dae242487e8490860f308c3298191808e39a205ac063020e118401a80330c8a01842fb840f01060c1c0c88c53189a31848a284b318da19c48e187051836010c551870d18e6090489e80b480df3f34307824100dd194e2ba856b0ac615c47b88fb2860f003c0c3890312123e047d68335082601a40368045029a194c625878b060d194e329865e8deb061c6558c5b0bf2351c30f864f120624247d683351fce01b40a78d17029a1e2c643465381be0772207c40f00c600dc26285358902280a207c40f020e018c04181890316118429a848f096e1bd43b78069108e21147c086d70eee3fac66589230036016c329476f8312062c020801a8deb041c230869f83a6089229ac10708c2018c04181850316028c1318224881f041c0318083030a062c00e80250046008408584610df2075c25b80a30482098c652912f201e194c1388b0c83af32ac62d861304c607b417b8228820f018c04181070a6a103c00e802500461a7c26281d7030a062c0518263107e32aa34fc6f50105103e04181850316103c3b7809d0326026c428824104c6235434f852690a3123c26886e28edf1dbc2628083107f11fc17a476f898a31da207c083001e00dc01a8851107e123c2078f8109a234dc3718cab0df21dba428c035001e15d42b585630ae209042078fad1f9a297c657440f881e062c0c38049008e010c56d483f830a028229ac53519ed1dde24784b3096e33ec7f58cf2821706140c5810a8a6b012404181850316042c0418185031614d404e81930136123c25b8cfb0482098c6798feb194e235434fc83f1f9914d63118185006a329c29a803719e62b5c311848f11b2104229ac0a104823f347fb8434820f018c0c48185030e041c29a869f14be358c30f86e70eee45142fb890312123e0419a841300d201b42798041008a05346458143063e346c0b190c118b91dde0418189031634dc01b801b08f601048a946f5a06a1b8e25984b71a751a7e041818903160074001802500461a7c23d91070ca61b0e02c801a88f715d40c2856b0ac615c40c58caf08f634da34fc1850316351c23d8cba8ca706140c58c2b08f6308229ac063010606140c586c30217007429a410780c6020c0c2818b020e011c312810b19ee341c4998c2702fe409c29ac025004633cc653847b896e09ee13180a282ff003c7b8410b820e011c031808102fe042c5cd827b001e007401a806919761b8c431427b8106064c0858d63010606140c58d7b0df21dbc65d82630146075e50184b708f5042e31280471d05041e0318083030a062c6628ccf19be0124373876f194a184c1318035045207b405182f90966338c66985f52469018e04180070082041c031805900ae042c0eb827b0a6a2fbc6678c7d003e188c91f80688a6b001c03180590216020c08381d704f6015c02086250ca6007c5f98bfb17d61ddc6058535203217d45fa8795181d194e3128007008201a442286d721fa194c13a902719ed194e31290271ac509ee003804119fe300c66b8d8b003e2b32085c1070106042c0ebc6f508b209ec6ad410b80c6075c0418671000e015c02c81070082042c3298bfb199e322c00f8069108a1b5c87e909904e202246b54653800e0104083806300b2015c041867103ae042c1ba818506fa061c5a28bf30eee18ec89e8c170dee100c7ff410b9ab6300c66b8c91003e18c447880691b262114085808883af020c338800700c6015c02c810700821b74382885110ae075c329827108b2001c020810700c6016402b86dd03ae179c34f8c0317de1ddc31190fd0e661b5c607890123191a7e36e800700c6016408380410aea06142b1801f00d2211442486d7113e089434f84bb08f628044ba8087056233fc87e8cc48d3f001c0318059001e020c4638faf0d3e08a2463c10708fd1a7e34f835d03d9215e003806300b2020c2f786130449214604187050dba18ec4288d5b17f6333c6458d571ad6007c23683ed213121463bb801f10a2116466b8c9111e2364a428c45b24911dde6018beb17de304c22d88f08ca729ec03141d79ab62fec6ab80af803e11b49244063820e001c020808303ae018c6ad8cf7185e2fec038827b0ca6211419a86d710ae24248828ccf015e09c413b8d630c7e434c3828776906f20cc3818112906715ac1be83830ae21cfc3e587ec8eef33dc8b78d5684f711b46ab844708ce0ad469b4063800e0104031845b0c461ddc02e92170c46116c5f290b504f51dde22d8777003e2fcc5f28f5f17dd1dde22d8a5e89a317dc2084063800e010467f8c03186a007c22c8069108a1b5c0318c9100ba335c31888f680c7020c67f8c351806001c22c84d11b1619c4020801f00d221147fa81d70c26041c08a909500c6364c31f901b0eee09c43bc86da8e0719c43f087030da51dde22c8041003e01a442288571d35) (ReplayFast.packedGroup 6 0x12dc21684f303ad09ee36886a7061e17ba0ebc16b0b8201b48bc884a81af020c031800d013602fc21781850316098c05184b709a502fe0118025030a062c0858303195612cc13d409b8136075c024800d00c602fc10880d700d221147fa86f1009201a44238f81010606140c590270d3e18a412080a3091e12dc9138d4681af06240c586c28137075c04180630c0e19c4380809b0d4e1aa424784b70482098c06b8049152232aa04dc08303ae003404d40d7809201a44238fad01ae076a04dc18503160274352809a82ff18cc380817e861f19c41ba856310661f8408941d7800e020c03181d70566015c02c86070c6619c42f78701009201a44228ff50dae1b5436882710cee31f484a877919cd0ace31986710e020e1c1be862d1fdd075e0248069108a3fd436b806f00c6075c0cd90270baa18a4605829104221bc20ebc00700b202fa0cdc42f05664acc33b40bf898e02fa05ac6070ce21c0431985ef0da2025e2b5837d070615c444e406f8106066c0eb8083001a01bc67b809700c6181c23c80b517e6007c90c8fb11a0e343c33887011b7d02d6041800d0169075e041800d00de33dc04b8063021633cc0128cf700922344034419b801a01bc67b80971405042e23b8a92812f111c227845515dd01be006808300de11ac2328cfb0cda33ca037c06f00b6309c1be800d08c20e1c14c8cc5008e018c31b808302162fcc9028096821701bc02f8c8102b60df40068461070e016c14c8cc5008e018c31b8083021601ac42286d706da025e8738d0680df4a9c006c00f000e00dc0378cf308ca003c003803300de314c01a8ca7006e33cc031800d042e4774677400d80de003467b800f003a018c0418cc5012e341c9038f71184d025e31b800f000e181c338870107fd00360078007006601bc6298035194e00dc679801d0106018c3038049061e33bc10b840f198a341c0068933184d01be0078007006a00cc01b801d00c601bc04b81d70922197c10b819b00921b8c28981630dea01ac18788451fea1bc237acd4723ea30aa289c00f000e00cc00e851318d91b8e2898d2a861f0c3c0b1908f1101066e69b8c5d195a066c68d469f908e21147d68ff5086a175431481db1975197e00780070b87061c81744d388f2280a248c00f000e00dc6bf41d780c6025c31c800f000e020c30386710e02075c80d4097812e01bc00780070106018c303840f001e001c01b8ccb199e113c00e80bf8a26337a04bc00f000e00dc0378d7f03de00d404180630c0e02fc3388701122a025a207c6710e0218cc1ffc5ef03af025c0bfc67106ea158c3688753106502fe00e804700d2211436b8ff52156408c6b1406f801e001c031806f03de041c0238637006a00cc01b801d001e020c3038ac9017e05fc62680690e1a211c42282411f021b5c91390ab091e4454636417f806e2b24023801d00d2211c4228f810dae42ac14a80350106175430281f7197609c430383750ac619c438085ef0da620dc04bc6a7012e1aa205fcac9008e020c62d8cab02ca45444958199108a351c6a586d70ce217bc3998d4f0c5e23dc248406f80c6003c7d48063001e001c01a806f02fe00dc00e80bf042e0594036884710963e047d688b703ae345c9198ca883af003c0038037006600d40eb85710ac6143400e840f195613ec0e68cbd0f3a0dd42b5837d0ac60ffc2e48cc107e216fc5b0440f85ca0c3c35a8d4b0f3a24746a9419b8c0a066a187c60523d10c1e183895301ba25ba183c0e101be252a05fc063001e001c037817f140600cc05f821718ad02fe0078007006a00cc626803718b61814630801d00c6020c0b7806d108e21247c08fad113e489c0ed848f048244540078007006631b4375838706fa02fc14f8c1b04ee19a458d40bf8316061c05f8271119d075e69d8c610a42477468f417f80de003c0038035006600dc00e8ccb189e329430283070b85041e0078007006a06242b58571030e3f1411083670f360d440a1853080df003c89a80638106018c037844705ea041c22d84671b6234dc329800f006a31ea083c06f00c6020c22382f5061d01be031806f19fe041c69f8025081e335c2698d5b03ae18c4023806902fe418c42241d780de103c66b804700c6041c69f80250106075c0348cb5108e184c13181ed1f0208a417b82f918ca07346c744d380de103c66b804700c633fc0838d3f004a020c0c2818b09a6003c02d81d7186a01a465a8847108a098c7c086d70146431c293c48f2261134e03780630312062c2698cb5006a006a269c69f081f01bc03181071a7e061c2938461006600d46328cb50c0a066c2078d23008a32443c5814d09a5103e0378063020e34fc2938461006a32d43028033081e3192293c107010606140c58d5b0a4e32d41318035014612cc63b45278092041c69f81d7006631943028049081f00940348307908e3e0485041d7820e34fc0c8c605004a06140c580690e1a211c1208f811f16028a083c083006e02d625b903480df018c04181850316041c207806f003a0094011802108c21b8c0eb80a30ede098c293406f881e041c0318083016a0c1c0c8865f060e020c3718461238600dc0198035185634ec62d8cab008601a40b2884703323eb40378d4a8323018c08380b50322118401b8033006a33cc6a386e70de912467b88c2a8323018c083840f016a)) (q (ReplayFast.packedGroup 6 0x2f140318ba1176a0abc0418bc90df211a404d8bc108fe013c31182f5086a461c5de409b8006025c5e28bc908d22ed437c806317420abc04181850316026c2308bb104e640248828bbd111212dc44f80a3016b0904158409b978a2f242348bb5055e003c01b8bbd090240240e8409780c6000c1578083070e06141be84b3012e026c14c829f016a2f2405f8bc108c21dbc00e8033006a2ef46dc8ba5175a028427d8241239502fe00180b51792025c157842f08ae4a9c01b902c816b020c031838706fa026c14f87050ce20a6404b8003055e12cc1c58575031215ac2b886070422422c7d491150d4e2eb45de8bc1048200c422591cb09e613e427d8bd5174a1d64062409b812e018c0018083013602d438b86390422434c10b8bb9055e422c5de8bad17422ed40c4818b17a209dc55080bf1782112c8ee801b00662e9205fcbb921162ef41ba8563070615c423080330f3a2e9428682ff09fe2f5205ac09b012e000c0318ba1176a0abc0418bc9016a2f4413b86e70c3e02fc5e084610ede00cc5de8ba508c63e8a05fc189031610bc22b8b13003600dc23e40b58136020c31f8f9a8137025c001806317422ed40418bb104e6013404d8bc10cee223446f80b51792115c49990bf17a22f64382913e816b000c041809700c62e845d8804d01362f04157871721162ef42258933232e2f4204dcbb1055e2ed43b78419177a2f4405a809b179102d62fb84631cd1026e0c4818b020e006a04bc003055e020c007819280df09c413b827317a207c45d8406380060abc0418063001e064c001806300b62f0402b8ba90a3601645d886310ad615c42978041176a020c2b18bc508a246d48e788f117a2238446f8bd9111e242431d867711d209c45dc87030f2a17245ef8bd50b7e24945bf866b1791018e00185c3055d00362308211042e00cc5d68bb923ba2e92003c0551265000e0418063001a025c0018d7f02162b82001c06f001a018c041838706fa1184001800700b60a6406b8a2c8007025c2238063000601047d34003812e111c04182f500c6000c90d8ac88007020c006846100c60e1c1be829901ae00342308097088e020c17a8063000648b404d4003800600946658c2b0236351a04dc097088e020c17a800d08c201bc2328ccb1a8e2b64643409780c6025c04d84751405026e0418063001a025c05f810b0e2e026c03786071a6e194c003804100d2211c4228f810dae02d402c8ccf2156358c33886330da217bc36a830f04e21a9c29381f6816b15ac04d85630aea15c40418063001a025c0858d370ca62fec03780bf000e010403488471f5a0b8c65788450dae0acc6b1836d11ad025e04d806f001a018c0c38097016a355c0cd8211195a008c0bf8d630dd6087c69b81910082010c8178c2e843f020c0c48185031612dc00d80a3008201641208069185e212413b924682ff02d404d808300c6025c0cd86390c0e19c4380817f03af1024269419b80de026c05a8097001a020c0318607030a062c66780470336074c131847b043a028c0128d1b091e01a442388451f021b5c20890ab21be18046b18d6b1ace19c431987330bdd066e05a809b199e011c0378097001a020c0318607195a008c03488450dae42ac6b186710e0218cc0c8817f9a6e12dc353817f0bdd02d6006818b0312006c04b8063010642b4006846100de0e1c0c2837d0316010402f805b0532035c95980b504c60874051848f03ae00940348847108a3e0436b891108222bec0cd85d50f3a07dc6758cdf0bae1bec35f41d7990e332c6a38d170c5640620cdc0250822175430081f719c5035e31b90e6816b035c05a8d3b15f600941f640d7830a062c65d8d4700461c340348241108e028c7c09228816b06140c586eb016a0904051848f01ae42ac8f7888881af329466580232022489a05aca7d194a1c346654097813601bc006808300c60e1c1be8007016a025c0cd846100b6035c14c901f222a28b20cdc00d00de026c00380b5012e010404180630c0e2fec00f8069108a1b5c0cd8059199e42ac6b186710e0218cc13d419b870e0df461782b31ac60a7c8d040d7801a01bc04d8007016a025c020808300c6181c1c3837d08c2017c02d91f905320c0c0348847043a035c5f78beb17ca022c5fa40d787060df4196818701ae332c63e8c23092e01c44c8885913c5035e0eb80d7190e066c60f41d79a2e30a40cdc4971621035e1be838306720c44045832d1856125c4f140b58082355c230805f00b6087a04bc48f000e01bc006808300c6181c1c3837d033602d431b846100b60a644df92b30ce21c0436980970bdd02d60038041013601bc031808317f602d400f8069109222fc06b419b9fe6123c0038041013601bc031808308e62fec00f8069108a212436b88bf01ae1c0431982b300b2015c6678c8b033635bc89e90cf1ad5066e37d843281af133c6b1409b80de0034031808303120614024809b003e008405f80d706063e1c5f38bff043a2fd40b7806d108a21244258ff5117e22dc85f8c130c6a066c9268111091e0b742678c0b0e0244f447d83468337018c06b809b003e01247c3821d17ea05bc03688451fea42fc609863510963e7c36b8083001a02fc5ff800700de13cc2a885550a3616fc5f58c1700ae017438a913d0335035e0418063001a026c05f8023004a181c06b85211956) (q (ReplayFast.packedGroup 6 0x40e2092c5a90fbd0486092800902412fde1ce86fa97eb165c6e74bf387aa3d825f7c2c107aa0e9c81c4bed82322312198c2d506612fae3b6889097cf0744350c59b0d4101661b9805897cb029414691808d431a845ecc7550f99101e2cd84070fa21a4435091ac97ab18dc2f74bd18eae1f325e6c36310420eac5494bb9858e3ba25dac66b04512ec640a87ec975b0b1c7814ba9902226fa5d2c2d5081d2e8627584e905b519e61498678973b0f1435b85a91b512e6e1b582df04a123161e4876d207e0ffa3e1c8c512761f0a5ccc0e124b52dfe3ad874f0e652de63ad87ae96ef049c16d4b6b820e0e325a2c75b0bdd2cfe1d88dd291db202c476430f87a60afc18747338d9a1cca58dc63f0da1016614f829b00b240ba58cc015001e027a58bc2bd10612c4e1d283d324752c4611c8091221d2c3630786a8853b017414e4b09a0ea1f0a57fc6130d512bee0ff829c8fbf1db43ef4af78f76389a09ec5e90d5104e609e813900352bbe0198035060902161d8875901092bb62ca8fb895430f8c44e48bf801e02e233cc07b0cf120ce2cf9173154219c405246e38eb2202425a46538b3a0ebc45f44cf8a260ebc0c2859d237e133c32988330dc52b861ee91fa95b70e8412a90750f912b662c3867f0f9108fe11f838c95af46741c6492381f6248a566c05702852b2640a922e958f19943d74281879a1adc1404aa185c6029431d811295270f542004a918c7e1b4a53fc567011e01fa3a8c74106010b4e276877b0ea20b4a53dc6430f59297e05287990ea50eb60d980571e7904061d6810101260672516c66b044d223e2dc888e9403111c32849bf8f060b8a3b5c5a90c591da63b4876b25092686810874890b316e41f18858932f0e5c3e249338eb249fa0cdc0a50d8a066a491c1e7060924761bd826c922b1a6c20348fb806e143247bc05702e910e633587ae81cf04d421c853281c7039c00280e28e4f199c39340ff81fe0b4446748ed8d960292472c7bb046e0e3246cc12d1d41235e0e98741060923464088fca919f049c80148c789ce3d3a428c0b310a122fe080928a90db225c43648b9a09e003c826489d9e7a01d43c6488f871a3cf4431c07b0f191dbe2ca876e90c312243c648599f2e01648bf48578bc6440a3bec2e30f061df2428c0b10035212623f84af08f90b4e169873e907f19ac3d548378f02390a381c595082e1c0c285483381de006a11fc487091208fa407cf35101e068a11dc23b0719203e019809e8fc3068c79a803320991e360d98f3d0f17015c05c4787806e10b23bec5b907c60b8c0d98f3d0f02015c72747778032051a3b7c41709710226171808901491d4e2dc83e30fe11cce36785ee8867166421947158d960ae4393470d912e49ba382c2370cf5144e1d785128e0715b425c46fb8cfe482237ac4170a2108262f786f104120cba378c77d0f0e17ba371c3af1e691b0e1e68f2e833300b40cc44538c2a42320bfc44d02fd045e016811680df114c037408b808e022a35fc62516111af602390f88d63116453f46a588b23ec234fc453246919de31191f08cd3118c430465f889a1e32329c0110d6118b61e691188c5317d455140978c06025a2ebc3ab24b11756273926a829f00840a745c3875e3d1a261c46f098516fe02690c688f70adc23d44198b5a10621ffc3c907fd0abe1d882ae8aeb015433b45638b0644a2293c3ab101d073623290d0805f00bc0e645138b3238f2029c053212913fe1ea90b689a720d47f644cf830a23920dac18703690bce1d481a08323184c0c8410785e6041a05fc615017d131e1d5920a896b167c94144b380c23d62253c03d20d9125e1eb8b6b19621fb2248c3d5251911ee1f086cf03fe3d9a23cc5b30b9911860d1929d013d10ce79a81a300ea03c220cc3cf0fb5103e0fd906087ff16a46d143ed8b620f743f643838b1e13642e4437d8766416a1b6c6cb068f2044052430f904a3e12181c3d911d90b8e2dc83e30fd90ace2ad856505631d7c84e42af8eb21f3a13dc3ab07aa496213bc7810f51087e01d906b222107c6352840683af0f8436587ea83a31dfc864419b87c616e405287ed0d8e43220c9c3e32241064601a826303d9062625384b50aed05fe01285f71d26188c2fb9073004a240c4808f811fea104c29e8a9482bf19bc35e411b804617e4749411789fa0bac0724107819a1cda06bc04721f903167c08fad1d1902fe01d91a2814718f4368409b837207044be409785d60772037c0552469018e0078440809f0c44137400d895e1a9a001c083070e0df400182af176a018c5d08097178a013c0378bc1215a2ef422e800d17620a641398b1300062ed40318ba1001a2ec4139837d070e0a640378bc1009e020c0c483830316061c04d80a3043a006c02f843917520cb40af40a3800601bc5e0804f01060df40318387001a0a645da8ba1176209cc04b809b178a061c953805f0872035c5d48aab163245245e881170cd249d43758a6281372ed45d08bb104e60df41c38299055e42b45de85630ae200cc5d2850d09f62c5a006c003012e2f1402782af010601bc5e090ad177a1174006406f809e000c04b8bc500c62e845da82af010606242b585710316061c21784511ebe2ec404d8bbd006e0bd400d805d175214bc28d8abd0cd208040fe806f2291026e5e28451085e075a027c003012e) (ReplayFast.packedGroup 6 0x3b24758892b1e390a46148845908d63c3a148ce0f08a2381a0c4c16f02ce37320bccddf08b23a5a0a7c2e505ce399a038c0711bfa1174707407188d6119477d4067889611646fe404b80ce111c487879b0f261e5c7768663009600ec01e8e571d1637c404b845911023b8c19a900d029e39ca025c4471be211ac22c8ee71dc6236c336921b201a176c7178eeb1c8e39cc753801f008601c40ad8065108e21147d6804b20aa09cc25440678f361e5c6f887970f36243c1488e7300ce3b8c0ad87931dda198c33584cd0aa2455447740678f2e1e6c4878793052239cc0ad847302f2419424780450cc6062477388db0cda486c7178eeb1c8e007c0388067108e214c046824f049612a6745821b1d7506263cb86350f261e6c331890f052211cc739815b02f2419426285c1085634cc69a81890952281c8354189921e198c23987970f261e6c1488e7302b605e4215863520ca170428185951a6634d44758189140f149421e48eb8cc618d425f88ab090e1bce3bd85ee8b8339cc0ad8179085616542aac947087905e6776803b007a0c140bc8e571d160bac52744cd89e613f4215803b1cad0a46487879b0f2e0a44771847320190a46487879b0f261e5c776866300920a44753855509e613f472b803b085a10ac24784771dce170426645558f2e1e6c02482911d4e15548c188ea8aab1e5c3cd8049052215547534291921e1e6c3c987971dda19ac10a866704223aec745860300460a44717908b05ea3b9c77586f3140d1556487879b0f2e0324024816b0aaa1704773908b1c5e007c033455182b6146c2a8490f8f2e1e6c76e87931dda37c40e688d5109e00946958069009201147718e730cd640323a5c6310e9523fe24e802b121e23fa695c79b0f2e34ac76e45dd8e9217748344d4ba04207726a3c7f516b9350e1758e549a77055c6e84d378b1e2bc2695c4651be131b61d48c6c970f15b42af850a95eb2bd43438b869a4f15942e44d238b2a142a68fc5211e4e0b9c7734d1b9a3605bc2328edc9a3737f46f8844b02ba381c8068dd89a2f0e9466284009a1f16342858d0b8aca1732269c391055a1a042694d078b1a251a563c36510562b1a552c011001e2a92681d2a10d4e1eec89d4bed85962fb267fc3df0b7246040d9812710a1332e3ac8cca99f70ab41fb469190122f4434882e299ef0eac412891499e70cec1fb4c4b9042312a677c3e10fd5317640e8bd092931ecc11789490c5906ae1e781aa974b0d9c21c46b180461ac2491c3b518b9233e1a78ba490830d6c491438781da233a04bc02d012d000e1c380030cfa0dd413540ab8b062102025c04b0155339e1e48da899c70e843e24cdf826e442266dc5a50b4e267a66bc3e50719110e02f844299a719142f74ccf806e10a23c3c4b70f0d08f611e867a99970ec43ea4cc586f20dbc180409f8032004c04f4cbd8b3e1f5265dc5090975026e2de809a81e713ac0794cb984c64a025afc27516bd2bbe577904c996b255c2a389f69963167c7b7807508c132be304860d06012d7e315910094af182c2154a5594ae29542a08b5e94af151c29c8a56995b49341804cab936e273415389fe8137026c4a681c712d1026e04d8adb837a252a54bc35b1e910b46343822f15b503ce16880f28e5f178c397457b8afa15fc2bd8a96995315f42bd8a14994f27c40e48974994b0de40694c998c2210923c3c6110f0d2b9624e8ae4872b0e541c9839715090b3e3db82cf2321325694d8973038e255a648d2870392070c4b44c8f93820a9c4d54c8b930a0a9c4c34c87990e07040e5898c990f25340e1895699030e4c1cb89b48eef00543bb4c7d802e003c0884b458e9e2d1244ad1b9112a18b25e8c59717a12a4e0c38a93036d2a967c7817c94932a940dc8a4884af095c6144c7b8c5a31de7b186fa98e73d8c3e342078266081c1994c718c0e3db22eac5990ba931b62cc81a298d3185c3b14c65894e07b430984b8952703441c646798cf24122419c3b710650c9e04980f50339034619380d084af0b8c1d48a9307c616e40d98323075a460405281850f6e03441c6867904ae06741508ffa917f004445f4c618022003c05b4c5d8d46316e3aa87ce97cf11f427146918d222f9a068c0d10e752f965f28f2c98af2f942e9458587361612502c36702f516162c28a0498a7183c3b1419f8b3a03d40cf4ba582522e92465c8cb07fd313e1cb833b0ac63d4c7fc4b9d845e2e72626c11d118904961e481248f8716dc85242458732091417382df0f85312e1d58bf498870e44176419f812a067a130c261059131061cb87c68f93398c3e44c358ef630d261ec77b09da14b261cc77b0f0a1a3a61ac7850d1930ce3208ffc90c3159c4304c2f86c2476a615c22f073220ea614c3a92335309e16385d28f930e743e4440f86a2103a611c33d05d916ee2dd857695af498494e810e869345cc25a83b70f6a06141ea8a931ede49842018349020e0aec1608ad683e30ed40f84ad3876a2b4a610c1e504c9302e2ca84c1181612fa111c1e50445307e1b38c1b8cce08a25d0cba10719304e00c80170171303e3c090a49817105c2714319867a0c62603c3a705823b5a084c03302111cf639e84ef05b5300e16b832e97ff0f2481e831a97f71434287875b08510b6616c838c813b0064009809c81bf1d142c180df200d1f7e1e983a7056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e45e7401d8bc618740ac8f33003a0d0a2aac61d1aba35942aa8fc922e235c43c88d688aab11bc5e1454f8c3a07e436b8901111a0cd444588b70bc6086c2a8854f0dba0b0c2aa85bf0b83115c5e545bf82b2116c1a1823105ba129a2aac655179605641a1806b003b0b7400e81ec8aa32eac6498c9b08b63f248b88ca30f2232722a7c54f088e43622a7c54f0aa22f4c6c6845b140515463db85510a362d022a8c6b715cd153e28d8b068a4b08a432d85248a5335542278be28a4b08a4306808c8a0733246428d1d11e234c2266c4cd177e116469c44cd889611945e144a9817601fa24ac45708c634e2239c6f70dce36da226c731234d1126320852b0f1d0fbe31e86da87d71b9467c863d1a110c6e3dd87b9059a17bc6a08617005e3642174c63b0db50b363dd87b90c3217ba148c5fb09f2125420642738c461894668424d8caa1b7405e42319aba35042278bca834f17dc2fa8d4c83333f3c26a924c8313342c287417988b2280a0aec6151a0d053e1a887e482471ddc3c64121824228d43438a1282431a0c3408a14822f17dc226907282170ea40ce40e589f218043a440e3889212542fe843500021042045c3a7058a100a038c3b10b221a62033c3e31591012e1eb8bb0801316cc1ea81b2800b00942fe84128007000c223879b0f2e346c3cb800300e2019c002804b0f26022c004821508ca3792004c7970f26012c001800500ce01c404584650242387c6f68ddf00620022045cf071d5637f477a821124363a447248023034e21ec35a40058f2e1e4c3cd804b0006111c0728f07000a086c0338d1b1bfa3a4477a8023201a042c126400581c63bec2238ec1022e3924026827300ce346c6fe8ef5201a39dc188808b03e60014445907f0246145c4554117a436019c77a410b862239da072c797088e119422580e5201a381a072c7970096000c3cd844b08ca111c08580e5043601c468d8dd91c0e37b490d831100a2371413981f3111622dc1a283ef1bd9042e3cb879308ca387a072c797009613e4232810b05ce03946ec410b8f2e377a071c4c500e1000e3cb800301c6042c08b8290824308446f2411788d6176c6f2410b9d66176c14840e380061e5c071829081cb057408b40e380061e5c0718d8508d62f7a071c7970f26000c061812101c6111c806810b0096198c31a815d029e11ac2908fcf1f5e13cc08b82e901ca397a0a7c0c30f2e1e4c001812101c6111c806810b0096198c31a8ddf1f9e3ebc279811705d23734072c43d0ef6149407285ee822f0c441a188b3022e1b5c47a41219e4e11ac70f40e380961e5c0018447201a042c188866305ce180c071842b09e6045c0ae8342822f22d445990310dae1772085ce7b08d63762072c48720d5038e00e803b03120932061c6630c6a0232001c6630c6a000c046c7b90f7617ba001c0c30006486c223900d00961e4c3cb808d1b763284623815d0bb633ac5ef8311003e022c1268d1304363302046c4470006023400184470c6a018a061c00321161e5c06185db1c55030e84587970096111c001900d1c46057460b87931c823064188808d003a00f41268e28811b009c33187930c6a10ac21484ad094641ac2aa40278a4a22aa004c2e70d6a21fc45b91e480071e5c3c986630096002484580c3004e0234023810b003e44dc01387972116042c3c986630096199c0618009011a011c071800306161e0c83881f903e618ac13880bd1e39038e00f808d008e12a42238fcf02f2002e2ff86b48007009c3cb908b0216007c3c986630096199c0618009011a038c25784a3091e011c25486350842002c032884710963eb445b86b502f2086c07291e505ba07b40018459008e35c4239906b0fce3d943c780bd0a5209c473c831103e5002e27987970f2612a40258117003e011c22c8f1b00ca0ba400f88471f5a1ad40bc800b0436039208bc4591cb5042e22c8e3481cb116476440e3888e137a046c4591d61009e06187970f2612a4331804b0012422c223879b1b8637947038027043605e41738603005204840ee830b062221e443e887f1bb21b5c42a885f0aea038c7ea842909e600ec0468dcc81c700a424784af1c36093c38484a304e22f7c5f18dc501c6373401d842b20d614a40d686c081c713f4046c18f01c5009e6f286311b86111c1108ded056a3f3c7d78e1b09e6123c25684a30496045c6ec810b1b9a44ac4a3802705d213ac090830b011a371402b817d028d02362df870910aa2222005c0270496214c42e80e500160232090cfe320e1042e5ef8be3021641aa08bc51b11d20c44445907f116e3e7c09091b10386153a085cded019614a41f7810b00ae06b40a5830b1fc241c2085cdc31bda18c48f38dc4818705b40254009a116111c108821502f212a4004803b085610a408584f3091e05b406180230d6a21f44408855066a045c0248064822f008c7648e35048e3fc403240c385ce180c6f68dc31c364154123802910fa21fc126890d10aa247c18587090e9237142ef87e50d121b8470e40098312053c0048dcd1b86009c04b824d10fe030c8ea40098046002435a40c3877a21fc48f885f10f2180c0f7876500122f745f08ded1b9a370c1f584fd022e091c3a4800b01860b342ef8dd906363f1c4568271046220ea004c881066a21fc42f86b11cb6045c00481988953387c22c8f1e88e7) (ReplayFast.packedGroup 6 0x376c16443f399ba05bc2f98e928687116c87d4329803e00845f44167815e1924114815117660b3422b90bb17b618ec5e98555230902be16686190c9208a40a887bb0ae60e2c2b4837f0ac20e140578bb3178630cc31e832f17b62f4c1898555068649f459c82cd0c3a0b0c38d84a721362f3c16e8ba7023e059c1948906868715a430c85610f7615cc1c58c330f5902be1668649045205443da834307e6113c6688d61008e09742a7872f0e3a12dc6ac80af17f9113e1f981510c9208a41a186190f7615cc1c585690ac230cc227854f0e361eb2227ccdd0bb602b21f9c151059a1874237816f1d4642e21a1c2cd0dba153c1a18cd11ac2011c2f986df1aca18ec1f98d6c86870b3430c87bb0ae60e2c2b48561186618f41a18db30dbe02b21a1c2cd0c7a0d0c6ce8ce10be6011c1f9c46f10c90d0e30c84090dbe1b942a88d7921c2236c4468c09066a007c0e7c46f0d7905465dd81511a320b340e78d1d0c6e18f41148d251a5a12f416686371a4a0d0c484833508de32ca1a1c2cd0c7a34b431b8d250c3a19542368d2108be047c69441cf82a2346416681cf0cb634920e7c1511a320b345dd8cc9008e192422d8229230a18743db86dd0a9e34a436f86ed1a5a348485c89010dae073c0fb415182a234741a18d2502fe2eea1a1cbbb02a234742278cc904361834678808d0c6646d469641518f761ee40a88d250c1a2f520a8ccc9003a2eec02381511a6218bc324846704520d0c31e8d2d07e643dc25ec6dd0dbe153c69443f3808e242419a816b09990d0e2fb862f1776009402387bb0f721edc2f786130c2e34a469785590e62240c48088fd1f021b5c33788e703ee34b469082710e261b4a0a8c7bb0ae61ee41c585690ac21edc806852b0c8230cc223878f0be2198c185826f1a490076292821b003a2eec6648d25190a011c31281511a620d0c1f98d1922fa242419a815b09990fce5dd821b1a4a0d0c02387bb0ae60e2c2b485610c3230cc68e91af0ad215843dd8573071618646198d1d1776086c69283430c4a249469783f304ba42e469443f38ad215843dd8573071618646198d1d2136316401086d88687119c22d8d191a3a19041664151803a2eec6648047190a149410d8d252132223436b83351202054423786291a5e426c62c802124790546292821b003a34946648c8521321b5c480862517760b0c12e8d2902a2116c68e80a3023e34b20a8c5f31992321484c86d712021d9431285030c9e028c36f8d2c80a7007c2f98ad4803b149410d801d097a014c66c8c93008e18bc8708159111a0cd42df8d41004a01ac2238231125a0b740a8834324ee07b46c885e307e6246a0a8c00f0072319c74e81508b7f086c66c90e1111a0cd40ac8343094e0b74496434384363364023825b0bb23012029c525003a12f402983430a9e17ec66e85f30dbe11bc2df45fb8686153c31084bd008e438444686d7066a240408f8c9702b224b416e85fb099a35122fdc54f094e096c60485d9803e01921a1c621097a1b7416183430caa1934236846708b617642f985510626438444588c10ee21f642ef8d3d0e4635522efc4a705ba17760b7892c8aa333546668cd108be33721a1c901120e242436b88b7066a438463f8045062a05641a184cd05ba129c6664053803a188429284bd0eca086c02985510586177463f8ce1008a056438987110e0e335466e846d0be6193c3d3890921360cd4628802100d5177602985db808e11bc7ab455180a6153c2ed85f3192e154466e45db8c42193448086d70b7e43842ee8ce08b7f188432685bf008e21922dfc909066a240487f8c7f062a056428e909e80a7188436e854f0b7e337463f8ce10be6177432889011fea014c2ed45dd88b6176e0518cd08b7f1b742a78621008e437c36b89010aa2326c64b90b908b6028c646454f8f761ed42a74551808e154486f40a38f761edc05144bd84362f2c5d98bab097a16fc2aa8bd30c7a2f0c22b88f08b7f426436b89011116230418986250c9a17648d345558f761ed436e86df179e153e12e8afe897b426436b89010c4a1eec3dc87b7059a2efc2fb864d0dba17bc3098bcf0dbe1b445e9401d8a4a086c00e84bd17962ecc5d58bdb0c4a462c32086d7059a24047f28bbe897b1eec2b9838b0ad2158425e8cd918fe33a402281590c8230cc1668617199a33942a784cc897b12f43208d95193e462c2a8c159111a0cd4237806c899b119c92244bd808e1eec3dc82cd0bde17c430b84bd0aa21894023804f0ca2322464e84cd1205154625e8c931a8236440ac802500d6153e42384cd9f02073225ec46f032b11946a0401d8a4a086c1c2837f065a007416684cd097a15440ca8bcb176647045df41958aa2153c0ca45518f721edc6498c9f191a3224139878f0a2e10dc85781168a9f0c440ac854f11d2462c6ae454f8f721edc445888d20fe0cd484f806b0a2e00943c78d50832b336463f8cd1199a05642fb8194803b149410d861d003a33645d98c7f19a2116c91f815908b601b200ec5250436007431d8d9517b6327c6b6845b23160564442401d8c3a12f4292821b070a0dfc1968647003a0c445d58c93191a116c8d78550803b15a42b7852f0c3a07e436b8901111622dc2f1821b0f761ed42aa85510a9e09c415b82bd0d5200742df8bcb17a62f3c08fc5f3023d007630e801d1796)) (q (ReplayFast.packedGroup 6 0x364064863b1fea07e418581510009059e135835d094d05463a585170c4a4534261905d193e31d462280571ff503267fa8619187e303446d80751aca43c48a68057193501be02390ab059a18640038005043a1eec2b9838b0ad21584037863b1866359449287951b5d01be057804721560b34064863d00dd0326166864708be3672057c6ef0d7d01be16680d704e21edc1268646809b0bdc253401d8f760e241bf87b70c7a0c3414c86da800f001410e8cd9179608641ae8007192601340378d41094e007422c8d5c80df11945e5404d86ba08745e58047043234043dd87b9009a35040128069108e21147c086d72156363436c8d5d0c7a17bc2f8861721ba13e46c8404d808e340416684a7003a09046ae88f100de3652003c00506a20d741b3821d19b22f2c10c8d01009a3504012800708ca124c5e580470f761ee442388451f021b5c8558d8d0c7a17bc18d85f103d6319c86e80cb23a5001e5e58d4119b2357411880070c62009402387b70926211436b8ff503ee1d2c1388517216641746ca400799b2011c680838906fe0a6c6c690ab000e223461b833500ae03648288c04809b33640238d01059a129c120804d00df1e6431d8d991b1a1ba453e404d99b200746ae8d95009a301400f86a4809b00746ae8619007a011c02690f30962111c92684f302d61a5a026cd011aea11547af8c3700ae01d400d80cb18ce0084352401d84820b340238d010c7a363400e8c0504c636243708a7c803b0b3431e8d8d0482011c680838906ee02041358a7d08be1bac6ba400586fe0e1400e8151009a02bc037822919b200141978d95019235740f3803d03d2073c0b38c6683d33654870888d066a011c12d8c05003e483a0f3c0051b2a0c4c3dd85730f7215843db8d4103ce0b0c0f2825d04b60adc2f78d890982301431e849d1602363459a86b71665079e0128d9521c2223419a8047039e319c0b1846500d5073e84d87aa82cf058c489892d1b220b7493b40c982a201340378cd9015e007411480051b2a43844468335008e10bc0648d410462009487c40c980de0134057801d02a208a466c8005085e1edc16686470192059c15b80bc82cf177c6ca40c99b2a0b0c38884a70f4e0b7484d892d02c6319a002c569000a15843dd8573071630cc6ae845902ce3504166863b1b1a15a400285610f7615cc1c58c331aba03240038c3700ae0b3430e80cb1f7601d490b8c048193011c63380c922a1059e0028409004a079c0b386bd108e3e040f48d890bfa073c14a909b18cd07a63dd87b504ba1abc84d848f2326319a0b3c40902ce079e223900d0461059e6c88025039a011c0b341cf804a011c12d8c05093a10440b3c8d5109e43e2002c0470f721edc2f186130c2e07ac30c81e91b1236446a0802502ce35741188631000a07e4185878f0a2e05bc18e41679a82364402387bb0f721edc806852b088e1e3c185800503f207cc31582711b1a1b4c3898480800b0094443888d1f020cd4017800500d6319c279814d20a502e66ae845900d102be0268bcb00df183432d808c80a71eec3dc8bd4809b054400e837f070a1924114806f00a62ecc5df86250bee415c5e180af000201345d18f8d065e2f6c18980b9018219342238555061a2f4a05ccbdb0bee18943dc87b5120624047c086d7124207d413880b90a2e1dd4398846312162f5c2098ba70c2e0bd205cc05f0bee0ddc2b0874720a2068c05c844724fa004400c8777082605f42798ae8815f415c5e186250f721edc46189010dae437c0fc8bdb06161122029c06f0c9208a40a880530092197c22d8623015e059c32a40af88b64332029c06f0c9208a40a8801d00a6333402380af21c21b5c480846f0c4a3d5c0b3d0b90dba153c6a240af9a721ee43db8d51015e14ac320900d0be21e3c223917a80a7054400e85f708ce014c0e781671f02240c32880c104e63e34674416782a2014c23385f703ce0cd448480c102cd079e0a8805302ce011c0b484cc839f119c2fb86210ca2240c4808f810dae43840b3c1cd19c9014e23385f7004a1eec3dc87b50c2e059c3108651120624044848f810dae0cd486e841121c213cc247876303ce078417e86af18a233740b1805300d62fc4021904d1849059e30b84670bee1eec2b987b9071615a42b087b5039e17bc619861d0ca2240c4848f81066a43740b382f589e60bf43b141cf88ce17dc0128cd10182242419a81ce82cf33a463a804702c61332057c7bb0ae60e2c2b485611aa230cc69c406f82a2192411480af02ce0fcc037845b06520d0c00f842d0be617d46d082f50d7910b600f816f1d250fce037850908590d0e324822906860b343da85f30bea30446d0825b096e1cba1a1c1510c9208a4057816700de0ca422d90588653116c02482cd0652007c5f8825b094e426c67285f5124a24047fa905d19d218ec67088a10d3e309466a84b115dd0ca60b783f31d2609742fa909b19c901be22d804900de3144010915107e60bd619a883d0a9d01be0b7845b009210bc1668649068611fc86d845b00420ca463182f5217631ac63a85f30c7601bc637434382de116c166803d06860084194825b096242ec8268c75183a18ec0038c6e885b116c024842f059a187430c803d0c921ee43da842d1f9e1d8c23f84d705ba078417e84b1095e0ca41f9816f00d63ccc4258271116e) (q (ReplayFast.packedGroup 6 0xbe2178049003e00141088d41004a00bc4228ff5108e3e043dd87b9039a41746c88d950c2e190c2f7402f800a084405c4021891e1aba00fc005041a1eec3dc862308b6007c30c901b00421eec3da90b90caa1b74017803d1fa235f40068d9c807b1eec3da8d05001a33f2017c6f90dca3422010c45b0c46012481d401f88b60124002820f003e346408b80252349007e024865f02de116c31190d5152a145c002851b1912001c82e8d50800f1ee43db864306561e3a002c0050432001c0178cc71766007c666802102fe3342010c4670f7615cc1c585690ac200846748c330c26185c66e8ce50dde46a40e6402188ce17dc01287b90f6a1884551890b120631447c082f702aa42a42798c6919c9007e0178bb3000a0864663800707120ddc30c801f19a2008466a845f11b6059a010c46d059a18f4670884d1fa1007e01e802f1766001410c8cc7000e08742178049003e11fc66a86f922b9007e0178005000e08645d9845b059a18741c4856906fe013400f802117e2314425880bf19ca24944808ff5152a41748a6851719d231fc31d832302e20a6c0918144809b00bc00280070432331c5d9845b00920b34352806919d20cd431d89091fa23382017c007005e028c5e18457005e013448086d7000a08645db80a3178601548558bd30aea09c4057863b17b63fd485f40af8f761edc36d40a3805e001c02689010dae18943dd87b9015e028c31e81f3059a17bc1388bbf0c2e07dc7d284f917ad028e0038625005e001410c8bb7009a240436b80a306161ee43db8bd3215601445d580b508922f6a05ac02f17a602d45f1800504322edc02689010dae42ac0008275000e1b9c1c4837f053602bc4888625043a1edc3b287d90f4a057c59080c9179e1cac22f8bbe816b001410c802f176e013448086d72156000413a80070dce0d740578905113e240c7c0879f17ae42a45df80b5094d02be01780050432001c1ae844707120ddc2318469177e2f1c30c88db1352129a051c1f520e209c413a8bc303e62f4a036c7bb0f6a1b7437c86ef178e00345e7404d805e01345df8619000a08645db80070c4a1eec3da806d217219545e786dd0df21a9c2578bc680db00bc0268bbf000a08645db80070c4a111c036864d0be62f3c15a806f88d22f1a036c6f90dde2f1c15a8bce809b001410c802f176e001c31285f7022e19443268bc3088e1b9c00e8bd2805f001c0028219005e221c36b8f81120201b4051800700da069c003802f0dae2404394804c80db001c026845b005e1b5c480888d066a001410c806d00de450c686406f800a0864003802f111a0cd436b8901009a116c036804701b202bc4928c1103d206446d0406d8c321ee43da806e809b00bc36b8901111a0cd44438f81000e189400282190f721ed402681cf0c3201b4037c2f90ec601bc284879f08de130c49f8c7880db0b3406b85f500da3434236916e809b01340e7c0a3034e1262051c7b90f6a0be430b876309e61e7c0aa80a319e905562fb846721b9028e6aa846f127d0136262804d00da01bc3cf80a308de1952026c625009a01bc3cf80a30c99013631281cf009a05542388cf8839f280415a4155809a111c23880af1ac1013630c838906ee15842b78fcf21e6143c135804c81af035c236864f0df20faa06bccfd1ab218f46be86e70c9900be003846f005d028e36e86f708e6028c6b8406d8be617d46d08d8108be35a2017c007000a0864036802f02aa1e7c0e780d7127e35520e7c02501910556003806d02aa242419a81cf01af011c0028219000e01b40178909066a036448090ab220a035c1388d49185a2fe403a81e72132322402b81f321e234e20f9c7bb0f6e0fba0f3cd490f761edc1748d50839f00942494155834e0302017c625008e33d401285f70192343432885f7120624247c0833521ba00bc26684f318aa053401c82f7021e032c0aa8c82819317dc3dc87b505f2185c3b184f308263dcc060406d800e001410e82190f7615cc1c585690ac21864166806d109a032431e8c331a1234443148d0d0f3e3f2468a40c9909a0b3406b827119f2450c686806f0f2a073c323406f8c321ee43da82f90ec614242618c5480db011c0038625000a0874855806f019235f437c806d05f20bdc6d78c6f0bea008432781519eb6124a036c0472156441461f86190c4a07e43dd8573071615a42b081e71b6630cc6b291df01b201b460681911b3a1afc4808ff50e96046464d805702a1079e02390ab220a30fc16687652132191c64d805b02a249446064151808e064403a8d9d1f761afc065890918de0cd48a840c980de001c88282cd01ae09c4312804703f2001431d80c9039e03640f38151015e18a40f481f3032245bc60041f3a2de35e20f4c6190f761ed417c81e11b42304425b86ae82a3001c0028625008e07e4882806f059a18ec06480d704e2073c18589011fea05420f3c04701b20c2c6228d83182a1be4034806d0042053463a82f7032202b435f89011fea1d2c28b8119193e015c7de41cf8f6e0cd4484824c81930b3431d863d220a30c46b68d5921321be464691df00ae011c06c806917fa008403a87e318bd01be02390ab000e441416680d704e21894037890112120cd406c80c90c7a18ec0e78c311ada2ff484c80750f1632320e7c2cd000e18948828047215601bc4808909066a) (ReplayFast.packedGroup 6 0x30e2378be281471eec3dc840c809f280c0278d990c821eec3dc85ef17c6182c2328d54809f2f8c8068ca302b60004661802308de01140358335121217e406090a719d901060008cc31a6a2f8c02081cd018636642fc811b02c635c48068ca308de0114051804f066a33b448490430ca208ac30f82891b6d058e00081691985046e0008cc3018636642fc81cd008234d45f18dc10c4208148538d7108b6046c839814d02b2058c4808ca318f23fd40658e871529081606181e38002089a061c0c30f52030c6e08be31a6a05bc0008cc300461eec3dc86090bde014c31c8d710f7e33b20e6c1cd040a099c6b884b306fe0e140f1900d0f59073610282671ae2008469a800119862f8c01186090c1636f46aa86b51102234c0e64267840a34d40008cc30f760e243dc8377070a09f46cc86390bde18243058607195e08546de85291b56345413382e704922b4213ec00119862f8c69a816982d2046a102c30b1a6a00046618be306fe0e14676832f065a403413e40419a6a00046618be306fe0e14020830b040a33b4196805f04fb35c483884131119081610080419a6a2f8c3dd87b90ad215bc020806100ba35c4651815904fa370429b83150a3e2cbc102852908b617bc3058d9884fb01846b88be30002330c3dd87b90c8617bc331811b1b3101060208d350f7615cc1c585690ac233b42088dc104fa35c402f8c331946198c3d78615062236643348d5484fb10446e08ced1a6a1eec3db8631085a22342ba906904e2328c02b8c4904fa0ba46db442d9a6a00046618be308270cd4358441199da010469a90df111a237c209805f082235c2209cd350002330c5f1802319da010486f888d066a328c0ac8064882341745f1440d8c1617ba1fec63b0f721edc3c78517086e115c0018d9887e735546d5800119860e242b983770ac2306413684c1049e2b921f7c4e70a150fae1d1808712710d8652a8b6116d214f452c4343868629b40e38a3e868706f40e08a3a849b1e24126432b8b621fa2194c2c117e50c762d2862c86370e9c7b543138fee155a17ec2bb04b50be61ac8b1285ef20ac33287ac85eb0f344a442cd86c2447a15ac6810d850a5634186c2852320ac61442759b56092468a427392662b5a131cc73244908c624a823084bb2084735425b87520ff2126c35124d9069e0d380a484230f5c40a91ec841f20144cb420d87c60a82105c69b22e507e63ac8821096907d634e927883d3167c1db9173122a07a20f9c3b50d3a1f3a0f5c3b51e3107a634e846083cf209434e9240834b0edc0d241e58df619fc49b88e3093d07561ce88350ac5073e1ea91fc834f1e5c3a941918ec61eba0bfc3d52295059e7638e85049e38b20afc5b302ab164c2e641238f22029208bc3df251903962ad8f3481c7116423784651ddd03662da857681af112c22b8df68193118c70040b98ce219d414f40b58bc617a435540af8c0600c46a580e481470114011815900d501b61d491c680d30e84340857d0f8d01360188412800b1eec3db863d00090076853801c807b45d4854402f8e261eec3db8289152100ae6a880ad093a305200fcc9512c227e40e2897c803b1eec3db863d003a001638986d08003001400f8447214e007c000800504222f0c2378d5c803f0004002820f0422007c0178d1d1aba00ac000802f000a083467c82111aba1eec3db86dd0dce2c6c6b2402f800a00843098645003e083c1068211005e34046788d0500561eec3db86dd0dbe1b44684402f800a0844107801f0042184c30b802f0c8a1eec3db804d007a1b7437786e70da23672026c0251a4a36440b7849b215100f6012802b1a5e46a4854402f805e007c0008005041e08341088d391a32350467a80210c263514377802a805f007c0008005041e083410887bb0f72186480d80211aca34746ae8cf90dce00ae866865480431eec3dc8cd2803f0004002820f041a08443dd87b917962f0c32282cd0bde17c4309861703ca07ac5e78bbb17ae2edc3778655120e22dc4818f81177e0184322829109f242a45e3840d0056123c5cf802117a6187c00f40218f761edc47c86d10e1e10e200fcbb70d6619bc47e873117b6007c1058fc7061647345d5401f87120dfc826829e800300141068211003e2f2c5db8623005e00844808ff500022efc166864317b614642184001807a001400f802f04222f2c311820d176e083c01089011fea45345d5805d085e15842b784090002242c23e8ba7007201343098617179e2f5c28584f916fa01b43d7404d803e00141088bcb0c46083c4858ba7007200045e3842f081211f42fb803d005e08345db802112023fd48a68bab00ba240c7c087bb0f721edc034804d179e01b45c1901b0bde2f4c10186430cde2cc43b48bda80db2f2c3118bb7004224047fa914d1756242c5d380cb178e17dc3878bd3114223fc5d1904b173d013638c804c80d31eec3dc8a7b0bdd01363dd87b515fe1a9c131848f173e00ac268403d803e00141088bcb041a2edc3dd87b70dba1b9c58d8bd2804341cc08b86550be201b45df4001800a084400f8bcb0bee00bc311820d176e1be433b81d5120624045cf8f811fea038c0008613179d000631187bb0f6a45640718001179e13441318020805f001410885c1003f11640028211003e083c692802f11c2213c7d5402f805e0b3430e80490869)))) (q (q (ReplayFast.packedGroup 6 0xf762c78f90812f0f7404b44cd90a206da067c4a3019e3f0a265c69d101645ca261c6ff122e489209cc5b3027206ca25ec4af193112ce1c98cfa89570edc658449f8cfa1fcc8b9449d8766068a24dc2cb22b50e061bc83808657204c19542eb85d626840ee405180a2433a24cc3cd1e810a061178280892b0e842ab86871cfd0e0e2d7838289271664078894688e71ffc51c446d8b361f52230c82915e1117e40f918e88b7027c56b40e581ca06ca22ac5970eae207462e86950d161f443d283710cae40cc2f7444f8cc62de2001c7a900061eba224c75724fd10de1db8cbc886b004c007814684df204446883530f061b143638b450f51014e404826f0eae014a0b7c3d302dd0fae2c483ea839f0e940e740d788b2035a219c33d17d910c62c6912c863b1fec18e42679016099a217c70118e10bfe1a982fe85d3165c17441698b6e05a2118c3e104610fbe2c683ee835716b40d54079902601e2022c4ab0089093e0008bae80d320040344245849e0912104c3d9041110b61cc8b9c882716a4673441187462e621b4c3691735066e408819a881b20245fa43fd87ae205415043fb913a49c204bc80d012d0fce19d82cb18850fb63fb83fe870720a41c140df8596037a107c57d041d06962cf81a486871fd431643378afa1fdc67142f585960bd219ac16102d605b46e4432d82c205ac0ab8dc683cb102c0f24323822a2312190c58d22d90c66409820c85db1d04176431586a220fa188c4d50b910bfe09b851485fb207c79842e98eae251a144c5b5181d09f626a85d084eb0b2c18c426f8efe1de43b08c5c84cf1a2c13387ef0ab6159c7c183730cf5099e1b7837b1f06157c33d42318d961fc210bca030996287a090c121135626cc33f89b4840b035c6f941f787be42da0f7c77f0d9e33ba0f1c3df0235077e1538ff883b7204c08941cd8b5e207c2e641638752164c43b81631e69065679e83ad086505be1b182fc82d313bc09d853082c7002402684fe82b30d7c0bb41518b62206c1eb87ec823f143c57c850a823716cc85b88830365025e2d885910fda025c3f741138b26488a062c5b10179030e3e8855b03a21fb2060c3b515a6248c7c180a38d2617ba04bc63b1f0619c408940798f060fb2035c05b087d01967f485010ec5014e5fa8c5d06e20dbc7ec87eb009f1b1c3b040498b5e3ed2022c67300f21232020c4410bd2123201ec5b50f021fa2006c2bb162d002e501800b001a11bc22b90a7178500360058649001a078a018c4af12b1008e2318a02803b182c029400b80161ee43dd865b2235002e000800d0062089c5018bcb003a01040ca80211a4a324c0ac8045000232dc01186150016364200ecbcb003a40340108a0308ca350430a87aa803b000465b8bcb004634946ae8049008200740a6806b108e21147d68ff50d6a36443c890bf1b2900760208bcb007a0072020cd5d08b22f2a01ec001196e34941bb8385007a48741808d9105ce05bc527403d800232dc6928377070a0bfc0ef8c66803b08c4501400d806200f4027800d1796000465b87b50f6e008c0208d0107f61c8c418879f0f3216f46c88d9502d6180c04b8d5d003a3634313821319b2011c0328847108a3eb436b81db018207da04bc04908b2455a020c0410f3236548538d5d000232dc01186a480ab0d0c5248a82801b003402a803d0081015601880010f32429c0378baf17b62f0c2fc862100aa41cc48085191fea10c2037c46f1405015622b8bc2801b00f4018800d00de331c5db879900aa34442378aa312023fd482e90a719f101be00081ef04490036018804f00de01543cf87990146280c237862500621c8c3dd87b517ae2f6c398845708c62f0c5df801d17a6025c7d68903023e2f3c308800c812f189404b8ba7007619b45e7866f1e6e047a060c2711f7d028e501846f04262eca037ca03000211bc5d740558f3e0152027ca03007a013c6ba846b1795015600085f90bea32fa027c46f00dd013603a8033110501061528001044900f63d18031806235c401e845917c500f601e8d99006235c4020804d0f3614646e0404d807a36640188d7100820004661821719da2f8c3a5802311c2213c249403d806235c40008cc30bf2115c01e8dc10a323f0201ec03d1b6e00c46b8804108ae188c0008cc30bf21e543288dbd120624047d68ff5012e45344508c79194631240b880cb0646015c0a38517152a2f8a01ec0311ae2115c31180410f721edc01e8ced0c7e013419087950f1e2f8c6de8517152a42bc492404d8f721eec0188d71007a33b480d863f08ae192402083390ad21ed42b78dc10a5a14645c087a50eba1d045a28615164e2dec6aa84f709f6401c1658351165d00f622b8001198617e402a803d1b822a8c85790be807b01540008cc308ae188c2fc80c104de24041858ff507f900c60278dc10ad20dfc1c2856f014635540188ca30a6214742598ced066e0c5c597846517c500c6051804f1b8200c49168d98806300046618d550c0a00c402087b90f6a1884231803d12163f946de8c7912060bec06581711f020314026803309e6314c1f940a3814618dc6cc80c3009e028c322863719da05445f140a3809e37040518d990002330c2fc811b1546240c7d6804117c6008c7e6815119da0084109861104e905460008cc31b8236642fc8aa30046054208dc0a31b32) (ReplayFast.packedGroup 6 0x13422d46fb9426285c35b89c08daf287c4e186b71445122e35b8b58847b283434389ac834b0b4c3ae85ee8073122c11e403583da00e401a81a4872b0e5436b8ace8df3129c23e46518f3214c206cc65101b11bde31689ee85731cec15c46478f0a191a379ca370992285a376c2e71a8503663db80d88dd71b9429846e782fa02fc23e46e5a45a14b22b8c5710ca1064687681908dc71e5c23e46df8aba1a7475b852c8ca315bc39e838c80ff006c31a807e846b08d432846d9944220144fa46d7873a0e6c54740db8596036c61142238cce0d9c111446388de118c6fa46d58b9e17ec2f746d393ea201c50f46cf8d9e201c3ff8805172d1b464028b8c8d9f1b3c3fb87fb16e11b3e5b9880116e913362db813109991b062da92668d7f139c296805f21491af61e183bd15611ad6298852d026a23e2358c7c30d1f1e143474509826216dc28445f58ec61e921dac3b50eaa17d2357c62f062e44e43b94307860e25ec4af80db13ad1a9650f84c914190c363a9830d032504ae09a812b0d491aae113924d08f91a9631a8f6e8d37167c3c2869b01811a8e50f86b713851a8666f90a705fd1a7e4fb89fd0ac6273a34ec55d23c5087e27184bb043e12fa330c7a505f61eb232cc6590cc217ba34dc77b0f22028a266c3df09991a6627685308d2f01042bb4693873a1f12347c4e7168a17f420f8d228d1310dc35186930bfa1a242f740a3814610da344c4ed0e7d190e09a86428c6b023c31a467b96a22d3c2b18b228cef0dec1d6902a827716dc1ef8f3d036604ec42846739262158c5a9404d809a19cc085c1bd12f1040609a8fd6809b0134080810b02de321a080c10b06360402339c04d132519c600d80e70f32095a331c1c313e9190e095801a8abf266c0e089628953261c0e08950821701340858993093b07044ae42f192b607044c8410b82020d9416281010c3a0134085808f04ad0b1609580e902ed042e30e810b093a03a42af8257046a12a215cd02b071909964108f6884af49a400d4101809a27d4045c1c3132501360c385b72526190c1d9809901160f7c1198f3d036602c40269299012604040ce849d00721584132826d071a0ae4493885a8117190c1d986630bb60f5416287f30802022c17882570cdf19a451c8801146d19a63fb87fb14690b1616283fd14450b162ed8a210cd216dc1ea8099032a0b14337835904b60a944e18a0d079a287c35b86068cdf151c4e28a0f13ae289c1ce8c77063919b64f180df13a519a6248895c85e316dc1ea81b302760eb40c38101205622747bd810b0ac20bc2331c63f0cbf27d432ac1cb12b91946047807f0abe127206fc33d01bd193e3278473900a11ca327c9ff0fee2d6a0b4c327036204c4299816920f2016c2ae801b00ea1272326c9790c93071c4ae464397de325431fc131140916ee0e489f4808b01142dd463b83fe089231cc017001e043a05ac59f01690d26410834884cf202c365826724ce156c0eb877f0ef218e43b08bd883a3248c0e8463983a233ba27dc44909f518d6049801a880f167c07b875906be332c65c81a4816b18e41f083b7030a1ed43718809080e12d48b9874d0eaa02d4399823b1f96041c16d809f0349101e1db8809096a1a84203874d0c6918e6404892301822b4c31ac7330efe33ba051c6a3014511ee23d86cb07c2199c40887150fd61de434746338c861e3a0fec1fd183d18c61ef823307660c9c07285c110a2236453f8f3c81cb049c07480e48c570e9492546298b1e171426a853680f701ec5d0857686530e9c194462786de2272193c3b3064d188e83a89288bc33d8c2b14485890a1782111c2c3044517b62f585ed0daa1d4a30ec0f50126042a0f1c59303c5004e009842a8c33494c7ef909282730ebc09c461390a22c42148c2bf052118364728a9318260b6a304c3d7102a47f2303c5a5100248422bac8150ae918162c8881f08f104e62c988771e6a00cc09c46018d02225209cc3db027201d485b404da4c201347b741e78b3e079a009c01309e10ec6414847885af20b473541498c820522157c615084905262228f8d00b6064a061c78315c2159406181491f961b1c362876117b217ba061c2d71595021616982af0eb20d7c3b087850f51013e04282af07621d642ae855b0d2a1a2c06181d106f21cfc02787e88bff199c3d7445588aa1a5434585fd8f0a1bca2fdc6c504cd17d635187d4851304c414445d987aa16dc2ec817e826704cc04a41b78b6e4a640db45f38cca1eb461a872c89d7159427580fd0bd3214479e40958122025400d44f983420dbc946413f8b3204fc94c80f109f1177e19d81d48bb716dc0bf83d51ede49842ecc04d03650b1641582c51851056609880f702b103be277813b01de453a2e7c6c700790e1e07c81a1033e49c41b88091070e236400d836f11ee06ba2e0c3df10a206ba2dfc0f1212106561d483d50329166e41581ce8aeb073c12b4567a4be41022acc82d02a9054e18b81528aab173c406925e8aa316bc852454f9f1e006c210850c8a6f002c2bb41f1903e07c2295c43d087e178c00784288a5310a41f74113902e044a0f1c3b310de023c79a809303c514962138425001e478228ac4df206d142683c852f0f0a0c22281c425193218543e644fb9ede027c13944f9883a4a5a27bc8270b2211e2268c4db10461742188c58f0621)) (q (ReplayFast.packedGroup 6 0xc4e4fa8357153e0ca41ab859b07aa175c189435786ae03dc0be4251812619244fa85fb13ea0f541ac825112ce0f3451e859b04b60a944b289630d6e0c74303894112b624c404c8069129d13062608565113909461d2820d12f2144c1288a1b0a7a28621f6c251003d0c4e4bf898112d6176c18e42d192fe2604034896a84a316748b285d9034508fe2b9823e841f083452841598b4a1adc341920c8127024c32a89d524c6451a049c9c30caa05644ea81c906be024c4bc415993aa19541f3835f02b2451c8df92131ea232a42ad889d242602048df837907c6170c51c89b71956285c3a082d082b319541af81c90e56056450d914701ee484c7a880810ab62e541078f510ab62e5450d8a2113ca26b41898f6307d9083e6408a15191e26ac4f1822f07da25047bf893104a2235c107415982b225e2395c1c9237e25e2049c0f72426024c04788d902e51ca60e58952848b0e641e582448e4f0b2c1e28c2b236d1af640886cb0e55153e0be909b0f5d118e2ca854e84870f3c2d681830f621f741318941048620ea198d0d30bc63db2170c1290661091611786810f62094c16f82450a0d094e3d8889305c22c2412940d386e2034a18acb450629117622e84630d79117622e846908d637da38dce0908ae37fa38cc03b08511c362a688570ec510d621a9076820f041c8d542d585aa03b480146958d161a543b085fd09d91c1e1a990e2873f0e7c91545078552141a380c4e7023d1bfe7c687aa8a1320243a68fd8806b0edc2cf91d10069127e28481b084ab0fcc11782a71152229444b88c904aa127c0ef436b912222c4837427f8b5a0f3408e876d024a2ffc4a2836b04fd1bf61e188ca8df70b2c19d8c4c8de71adc1558ed881d703ac0be40fb8102484a075c0eb01f6006a2acc5af0ab116fe06a8e4a88c33d8c1a141b58b261182078c4e70b1a16cc0da81f7016204ec07888fb0b7d155e34385570e1a24da364c5b70e011b1e2d98b928d870f640fd83510de2300a1b9c3730472203a360c2ad129d1af677b84651c11081607182048cdb204c93946698f020caa32fc5870e0d149e1b1852685d7180c17545fb9042073a2edcf6300d1152e4c187fb12fd07ce1d28e6a83d70aac51a41d18bf6202c0f581f30ab6248c0e8874d0fd21b1c2f744fb8b720f8c431918088b720441b6877c861f0ea44158e6b13c9083600f8541143505fe1d5825c80ab208459f401f803e1fcc0bf8055061e116c10684fb100e1fec52e44fb94d61ffc52d445b803e015418783fd14c61fec533430f8b7a05fc00f8055061e13ec3f9845b192913ee3f9820d0d790c3e0bf8055003e0ff418785db14461fec0e3897e861f015400f83fd0cdd093615e872680ab007c3f980550d820934533824d061e007c3ff8a52861f093400f8055061e1fcc360871b14cd0936026801f0fe60154360824d192a13ec32743938ffe27d2126c01f0fe60154360817f057e30a40e3830f0e51007e4ae801f07fa072c4fa401f8396007a09fc3930722268a00fc17f00aa071c00f86a513ea0a444bc401f82fe015409d81c7009a16f400f84e112f24a7435681211e4a05bc418401f82fe015409d801107be16dc0d9801f0522152c65a813f13e1007e2de801f057e3c0a0a0c1410499151e2708f2482ff151c0bf8a428a8f070c0bf8a5300aa05fc0b78ada89db13b456544a9933e1fec4cd4499857a1b2457d4355934e1ffc4db41e183f6089a0cac969010e26120bfc1cb03822ad402a816f038e070453840558cbe0ff402a819502fe27020cac055142d05fe02a865f05e229840bf80a7252616dc2d281c712ee1c242ed8195045e285450787f70cda166c50986fb0552126202ac0550cbe12a452685b70e5e06542a389c480ab1cb432f805503c205fc0538a67009a258c18e894511320a044a741e180aa299c02a872d0e32169402a872d009a253c1aa855e80ab197c02a872d03c2176c337865f0e5a01540f086690bb6013451c8a370de626dc36b86fe8cd3176c33483cd0b4a16dc0ca92930bb60f540268121143e132435b86c30dfa037c1528f3883c307840e08ac283c31cb40f087fb0abd07862d281c10e5a01342af835513090156396865f00aa299c32f872d00aa078438cc7fb12c507862d2804d129e0d544b14055838e070402a81e102fe029c026897f12d6260c35b87fb045e0aa42d2849886ab132414a41e18a8e312c5394055838e01549498971009a25fc4b5898313020f1435b82a90c0d01560e081c70b7a29d453c8a77099219fc3fd85a5079a0c7435b87110c0e1bfc4a0838f0e320a9402a89311e7207841aa87c106f21d42397c1c712d91cb65d6865e8e53260c3fb898081bf26d44d289a301be26ba391c1c113251c761178b848e371fdc532471987460e7453747158cfe1a0c55347139306021c4db47118fea31ea03fd02b00fd18a63f986288e0f200c38346d590161b5206dc39b01b5074640481d0816b099c05a46cf86ce05f20fec2bd03f9021640e808485030aa414046bd8d9e1f4a304c3c10d79013e404804e8b9f20442e740c39016030a269c3a50c11019630a8064848b1ec412244499006134a0c4c58d031109ce22482728e1f0efc1e189cc8e1301344d547078cfe310222ac45518b91c0694c81b283bf0e4c0ef46ff87420aa448c445b9ede0edc2cf8b3f17ea) (q (ReplayFast.packedGroup 6 0x155c2de8353154a114c32582c901ca1d5c0d94069882e165437a84eb0a150036185855701d603fc1b28aa5001a01d493b8069082e01ee33582271f1211f2034c07501fe0f54006886100ce16f42ab8365154a175c05c857f0616165407584e3042e01a403d916302ee419c65d407b86ca2a9493b84e30a42002c3ad839b07aa175c28b8187024e23643a3873701c6020403d81971e5a0b943c88ee50a323b7a071c595030e03ec25d81ad0a0101ee1cd808100ee065c1c682e507f23b9a03ac0ff06ca05ec006806701fe0f5443085bd0aae0d9455285d70172165446c807b17e60ddc03a84170a16159444e80e3181506be7c686e280eb0e6c2bf8595030e03ac2de84e3042e31942908069035e06b403a821f0dda39740c78e3880f7155c07f8365154a23641ea800d10c2019c2eb80b90b2a01ec20b80e30982142a03dc39b07aa15fc1858595030e03ac2de800b09c6085c6328d1f07f201a40d781ad00f506be79e85652256348c06a841f032e020407d406990ce21c479d893b07fe26b451b88cd147100362de855701fe0d9455283d50bae0c2c28b80eb08a6049c46c8851036e3cf4040856500d21d3c93b82bb1e5a1e7400640698aae02e42bf912b1a46035420b82bb17e60e3c0cb886710e23cec49d83ff146e26b429f8069141103fe05c85570b7a03fc47981af0c960b2414041af8aae0f7c10281af016602c47c785fa840b03ac2ab80ff0eae0ee418585db040903fe07f80b900ce07240c0849d13f6269c21689bc8367145c2de8861036606bc2b290671a46302c20b84af042e01ac736851b1d850a0605e8ed90392127424589bc81ff155c2cd85bd0bb203fc4188ba506ce000c65340ff8aae166c1ef80b90afe049c46c8851036e3cf404085652256348c06a84b717220e3c0cb88671e760ffc24e40b98aae0d5c05c8a8705020f542eb836510c22a7c55283ff12822514498889901fe0acc8b187410b822362159c33705661a4c5424337866e2a7207fc0a701fd17062ca85bd1e7a159428585e9083e03ee60580fb221d0a063258a8d07220a0424e44538b8203b40bb40b98b7a155c2e18365154a0f7c2eb83570616165428b80eb02f605f4096812711b221440db84891e7a15942f4874f24ee114c05c84b909c619ac00640b9857602e22f4c1150596145c0758d23094e105c25882170e8e14842f482e7118a260a2f4ce0d1e1a11644ba45c38aae0c2c07585c30eae0ee42f482050bb117ee1b38176840b0f7c0c3812711b2214439b82048bd3155c2edc0fd0d9d170e2ab859b0b8617662e080ed02e9170e2ab859b07be0d5c1658115024e214479e85651a46105c2e188c50939170e19d853f1515166e07e84210a21127e273849e8afb0e441404557943218fc1e540e5817a192c16488310dae3b62069c19f01a6049c30988d881a70f7c2e081b301d203942b280d28a830fcc581448f902a2f921b0c49114350d5e0758a8885030cec37e427781d6275207fca9b05022a02077c95f03822652075c48f01d603bc106895c81df325428982dd010a321c2de80ef14360d840e5827681d703fc1ab8f510ab60d7c16e806707be03ac79e44fb82423c9207fc48f05ba324403384fb0ebe210407f44fb891e0b74648806707be4a3450d853913ee07244bd449d930607244ff448f891e0d5c1d2849d07da133e50d854112b91276326848f874a0b741ab8f6b00cd11ce51183ff13c90d5e1ab8992880f09ec510435783820d5c4ae401f803e0f2e29c8a1a86af042c189c0f70d9d0b3e4089266856715f42bf8a84853b015c14e40eb816202cc07542059e7a08e4823400d8456089c006829481ff0f7c07f82b30bd1038e335817b0dfe212206bc2cf0625032610280e301ae0322169ce7b0a363c3a14ac6330f5902e605c8b0c836f08e488740ef87be03bc3298851162206da042c08500ce150404d851304ef14e44af41598bce178c3c740fb8cea1aa2042ca1b010a270c03380fb04ee0a540de83cb091e007c02683fd02b203dc24786cf003d05662a5897f12d605644c14295809a0ff4254899b0992336c4c28295133d09de24790e5003d03ee04289c304ee0b4c87281bd06ae25dc93180fa86af46fc08540fb942628544bb870901f60942169c49d04ef019c4c94251845e0aa43118068810b286c13b82511386019c00f8085034a27d423989f505a6070c00f808519220134909899d130a02042ab42d3969a070c55c427780ce09da0d2c2d310221e042e7803d0d8a06942f7865d0f490c4e3688b58859f20044038b5a84a309440338abd03862d52128c06704a22d640e18abe84a3270c03389f504ee070c12882cf055616f402682c909c21ab40908eca84a30aac12881c914e10b3e2648ab884a3007c1af875904a202f42de84070592138435286d71d990ae665787aa84ef321c8df8c9084a3202413b4237937a1ffc4e6406780ce270a0a3c3ff1375024e0c38327076603945ca83ad154219dc15c819d071a1d4c42d85e703361532044c7b7030e022411b860c80cf2754049814700ce0d5a0a3c14709a6024a0a3c0930b720f8c0c39181217a0eb427d8c1304a2051c16783af1929094600f84cf1929056615481588127024c128831306ae288c19483d5245e1fcc2cd827b143e0c744a08931135a233451043cd8a7228621abc09313e9) (ReplayFast.packedGroup 6 0x296269807780a6275203ac65b01ad014e029807514461fec50f407580a61fcc0e88bb900ea0064327407583a205c494f81f50fe6082c255849903a205c40fa805317720d5494f86571ede49843f981e900ee45cc34584b50eaa082c25583b70f6a061411b81d7251e029403a89f483af1fcc06b83e516d5006600c81e883a3014c5dc819b872612720c8c5a30b4a29a20acc19102b21eb20b8c0531772193a00cc01904e5035e1a986f10f5902964f787ff13bd014e06b80530fe6029440381c30392266c419897e814b02944fa40d7814a014c06b40ff970e302a052c0a51002149c51040a580a6287a036c72f12a1014e5dc89f500da02943f981711436014c41981c9043d0296036826703a2030c4e181c301fe262c6488075a4fe1d04106406d80da116c643806d8b7a1fcc16e806d042e066c5d482e3014a216485e91810eca1acc1118115014e081c4fa406d86ce199c118847b03ae1b2c0f7824d03fa0af43bc868d088a01d403684dc84631e043d642178cc6085a083c3e5020d05c62e782a106f20dbc0b8869518b61b5210fc5391531085e55a88051581083619d83911ede498404080d504a9081e40283e907ea2c74579836b1675038e0719270807b1e0435a803c840b19fc19d90e8836f1ff437941b38b06126a097c391025d065e1d483ec8327179c36141718ef613b2042c2dd0109042e0a6820c819f12b406740ed8ab61b7a03dc7f5224d00b601682ea801b06dc0de800d01da0bcc4bc406d8df208aa034cf43003500364d68a1900d206cc0b880ed01d60d94563882b0cca064430a8617001a0ea403684f500f500360b8806901da2b1c0d9882b01d60d9433281910c1e17942f1800d021614e450d83fd032615e41d08ac70e821f144978f3b06ca0bdc3b28197040a10640de8982840b25a48d9899083270ff4332882b09ae17cc39282bf0db5042e00681b3035901a6034810b02e2081c076821106ca09dc2b1892f1e76064c51b84190eca14e450d82c5040a19ac0b786cf0e0e1eac05f909b00f5064e13b8563125e3cec1d087b101da08442d38539143605bc38381930686270a0c9c183139a064c4f7420783662882101c08104a2261a034c1b3021601a4006820301d908160cf8f7d0122095a101c211133a266c66d899f0ac624bc79d862d02de261a085c10b036f00344c941b382e203b4075803510420d941d585d704ba0f4c7ba866b02fa153c1138c7d208500d64108365075600d47b791ed22e609741e9878700f506b64ce81bd1301069e16d823a832f26240de896e83270f1c38e41718a8a280a0a4c643140904be1de8cf282470d3c0f040ff934e070c4c240fd8962143202cc36f00b103b64fa800d0115034609482d481672904436839e80eb199c35e4069801a03ac557403786a6081c1ec82e1003500360068557006e01a41b2812e80d3003401b806904f616f427086a50d5a205427d4037801a0f8c2dc8557006e0fec03a4037801a155c05980f919fe49c401b80d0816700341b68557001a0a2403485bd09c203f42ab80eb01da0ee40068a1b01fe02cc0588f8f07c61edc0c3817d2522297c20e841b0526006c16c873281a314440688b7f0ea503fe29f8ca681db155c00680690b7a23b427086a501d903f68c0800c81db0f8c1448757081a202450d8371014a0b8c5e885090e660524308844f05a605c42884069801a01a42ab85bd030e1edc2dc83e3075a42f409380ed09d215b41b280fd102a123c2278497113a302a034c557001a16e41f180ff051201a207fd27101a6227207ec19b10220d9c22740d196fe048a034c00d0aae03ac07f83b901fa01a40d381ad01a2064c6098196835b155c00680ff01fa01a41b681a7898a085c20b8481034e1e4c217870280d303f407f800d05c620442ab800d00d21d4c26283e3042e0cc4430876e80d31d4c1f185b904622dfc0348216832f0f8c3db818704de19e41a3412f8336204422740d1801a0f8c3db818701d6034207ec12f001a03f407580ff077242f41f187b7030e0346068888e825f003407e814901fe16e416780eb077200341f185b90f6e155c2de90bd0b2a061c096812701a203b457b838d0ada08e47c788d9084214443c98b0d17ce12e207ec0ff001a286c2ab80eb0b7a0b8c0cb88110ea60ee41f187b7030e0cc4164864b0a9a06b4097819301fa304c45f82db20ce0d4c1998c0b0406121c18a412f825e2dda0d6c38d047e467c6054197801a1d4c2ab8b7f0b3633fa07fc00d0d22155a07ec30d09c63b0c768851f1cd903b62ca85770912118a006c00d06c203fc2ab800d143613e4076857b01d60e542db8131214a1d9451185a5251a0eec51087db128224c411e87c681db155c0068a1b09ce04c42db80ff01d616f42cb84550eae0ba427086a50a1603f407684a7099a148403382c90c963b4c767865105ce3ae207fc557001a286c2ca81870b6e04c4273852f214a1ac43dd84872049003600680e50aad03ee165833b0645039607c86ce81c703e42cc8f4f0a1a1d6c66740b98392273a006c00d21ca01d2006c0b90aae0bcc2de91611062003450f855722c2048435685bd141a13242a340b9801a1a942de84e100ea0f542eb86ad014204845258e3680eb16ec4bc400d8aae0e1c0068075069604bc0bd400d801a279203ac00d12f207244ef83db025e))))) (q (q (q (ReplayFast.packedGroup 6 0xe744cf899b130a16a4300404580960114555407390061fe45624045803e0064025804f03b6267c4ca8073008a266a027c00d1331012e025804d009e20a482f81550ba2159426c80e2809f007c00c804d03b6013c40187f9146d013e025801f0032013408183e70592192c07c909303b61ef428b807b009e288c2be89e4809f03e4027909280f71ab4090809f11722c6472281a91cde052c03ac35302f9013e1a9804e8097006400f805300e6012c4e140738ff2288a025c04b00a62864039905f0a76280a039c01f0ac624bc79d8019078216ac1f380730c96075450f81830c5a09144db40738ac624d4453892f1e761d142c983c10b560ecc1be83271e6a005400b80d507e601cc19c80690dee2ce2039c563126a229c3a283f3073a075417782a50556074c93a89ea809700340298019078216ac0c1801f073a1ec451289c7146613942c187f90ac624bc49b893b1e7622f444b88430686489420c83ff145e1ae435d876713d2012c4d8822f054e077c45d82df06d2125412980730d0a1212025c3530b561ec42c1818309ca158c49788bd09063cec20c8873064e0b0c025807500fe029c28e81aa80eb03a4094817280a700340ed8a1c806b3d0c04a4019803e1ef416e8517006a00644fa83a905e648e441784f5216241041b2872102b1006601a8bad0031013e068813302ed012e1008c1e806b00d400f804b131a261c4cd82f3247226544cf85a906861fd42f0404b806a007c02589c9137a0ea41799239138a27343fa8563105a24bc27a8f3b028d012e2d58183006a007c1ce89f50752237491c8081216220b482082a509ea13140258a230dae26b4117841313d61fd4300404ba47202645118a0d00f6287a022c5630b52118201ac00d003e0e744fc89c7133228bc17985ab0422289451987450b060d0c3fa8de0803f00340228035003e0f9c16e89c70096272a022ca21008a00d400f83e705ba012e0ed88231ede49848b98259009501160068b8b001a00d400f89990306011451987b324fe49e440e929f03ea1d5434589b100ea27a408e876d06761c9a022c00d0996202c4d884b50e82030c10689e8806b28844e1801f009a0edc43b83e7006a207c8b9826102aa03140db8a1e806b49841db88770f6a0f9c0c28035103e12d48b981db020d00d61db80971445007e4fa801f185e288200fc9f5006a007c0278a20803f00344fa8035003e28c42ce916501d23df417987d70a2e20843da8185096a45cc022873509e100d600f89f5009a00d41d4899d146a272c0c1882d09ea27b42168f3f136900d616e882705e600d2026c00d1439012e41191730d1612d430783b70f6a061494f874d0cae035c42d8cd6803f007c0258211171e0134027c8270acd012e006804b003e27fc2aa8018803f007c029801f185e013a01ac2650069013e132804e80a708445c7404f85e60b74108804d104e00d601a8f22809b0034519404b96da076c5ba401f96ba076c00ccb57001b00340e5895d001a0724029400d8032192400f804f001a3d144fa401f809e0034042801f014a024a00fc04f003200340268a1b003e14e42d183a30afe063402585bd093a26f44fd89f7063a1c4429f894113e6329c4348931082e162c7a5867d0e8203fc2df86f4812700640de8992803f006400f81c712ca063464a8bcd0135021618d89f4803f00644fa8407031a06b4027800d05820b3200cc979003205bc4fa401993ea00640298bad003e02e4267401f8abe007c08581c101323df41018984803f157c04287bd0096254400f804d0132064417880930e220e744a9406795be2d8c15a8b0a80a725e4027800d009a286c08183cc8033070c0298019153a070c0298019009e019c67b88250216252c79f800c80cf070c02989730033006407580ef052203bc05c8a1b009e019c08c817112c903be027899d0382259400682f3009a0f2c51440eb96b60066027801913e9014e0e18979144227d41a4819b0abe03bc50d804d02fe05bc02780eb24c203547b780810b4a014c4c48987129a262c4c2831d067a0b2c1cc8895128219f445282ed086d014e02780eb0b4a060c0e0805312a625444aa839905e903be0cd8539189603ba00cc1e7104a003400c41c3809628e44c189ff0336259c0e08349133d066e02782650019065e6258a2082e310cc1874119809e3d1400640b98922065a052c04f06520032049c10b0096259a044c3b30c6a3d72025c0eb0112012c02780a5012602e400687290112012c4e740b98112019c04c8631041d024e044804b0125029605c896e8127273c0e18988811727b432f89e2811302248a380928113024c04580890ca9022e0458093809627d2044c3e30b720b743db804f001a18c40494077944e0ab44d7406d8d82258a025c0a50096205462b4053809e00344a7404b8a4e029403385b900ee0534042805307ae20541fe8575137e012c5b78a1b00da1d940e38971078a046413a88ad12620b441d38088814b1c8c03b40898b72022203bcc07009e00344ae401f809e00344b2894f0abe09440408f7d18da007c07740539032309a027c17100ee013c05280531266066a03bc04f00ed05c605286d280ef02943274053814a014c4e787ff13b9013e0528077009e1b62052c171014a01dc5dc87f3039e12a20b8c077177205c40fc80a5037a152a0b8cbb90cde) (ReplayFast.packedGroup 6 0x40400d80bb0469005e0018a1b01320c9c00c85af0b2641ec1be85cd002a005c41480728033000c50d80350c620ecc0d080190eca1e0434d800d13b227e45188a33133228943fc85e1083100661b38003143600d40228019064e00dc1d981a100ea023c0ce80d5001a27644fc89e90676018200cc037025649847b78533251203a431a8039003101160018a1b006a00dc3188233064e0ecc05a85b507c220dc2b886b50a62039c3218045046900de19383b30f1204dc01b869d011e068a01ac3670006286c03480990d361e24027804b006a30e4946837b0362304c1d992690c6a0b0c13540758c8605ea039c67109bd01a60018a1b02d2013e05d804e80c300344ec89f9146228cc4f48a250ff206ca027c3270006286c11a8148808b08cc1d98003143606141f0847b106e40048178f9d0d9a1d0c14b808918420bfc353859d01b100e609a805b0a6500d600689d9138e27e40278a308033167c1da80170876018406080350702006434440358b3e03041da81f50f6a0ecc0c28f650146069c3cf879d051608a200cc74d0f961c142f74003801a000c9328a1c80072754026801924aa01340ed80190a2e000c4148035057a0d9c333822921da0a5201ac00300320d4c15e81fb1835000e02681db0b26000c01a847902aa17442b280450132497c034803900fa01d43fc807280eb01fc03a40698b2603e407e927080732d745ad8b2b00d200e2022c0e5009a000c01a8f230032145c02240698fea2d62022c36700d100d60268035008a49c42c980f9010a1e7c0be4085a25614442b284b10b95011602680350132207c3f9800303b601f402280738032034c4f282cb067631344c94045809a076c00187f3103e00d404c807d16b62cac01cc3ff0ce6250201ac367009a207c3f980030a2e00d40398515012e022c01c8075010a03540224085810a424a022c045067615f40d98076808b279c29d89e0807300e4022892f1e760ffc594853b1659025e07c9271010b2c64042408b809a00d440f800303b601f603e89fe810b424c0bb809f029501f602b8a3880e7013400c80030a2e0394034c6cf0cd603d4074817b00d2052c42881f680d3017402f86aa80af27bc51b8a2b136e0cec1de874508910116022867a806b01341be817b00ba015c08a8103006a164c4378081003208cc40f87f30006076c15b8299053a0eec359806900e613142e585a100fa288a039c0730b5201f63ee8941128624c44578beb01162ce203ac9ed0df62672039c3911416285c51c8a3703ca28aa034c04d0206207c3f981db16ba16a43ee894112621a7a022c56317ee2d8a01ccb490a762d9201ac04d06fa05ec00c805d056e2ed2001c0e500720134022827d0ba2497c0cf809906a600641ec81db119e07ec7a18035003621dc11c8371065e01a403981230f2601f400180750ff201fe3fe8a348007280c0018a39100628da03ec07500fa2d6c3fa8b630a762d1a03ecb4b0a762d9a03ac003140501ce10d854e80d301cc14d4045809a00e41a980191e4601a41a981fb145a19ac2a7403981ca013400c85170072067c04c83530b2606144678f43006a006c43b848906e201d201cc04d008a1864033881f0fe60d4c00c83d91d4a076c2c9851703f63d0c1be843f0d5a0dcc042809700fa1f8405b828d06e200e4197819304121e443cb861a80fb16a415186b300fa0f0c3ee894112620e44090807f144101f603e8b5b073a2ad413185830b0e2d3a04bc21b0127032450140858b260dcc0fd83d906060a6c6308073927a07b41104045809a0d4c00c8069008a21dc1b8807280ff158c3e38587141d0116026859300320d4c03483731d4a145c58c902f008901f603e807f0ac624bc79d9225156e1c54559407d96e22b8c3418b5080d30df44378327011e005c034407587b207ec19787970e72089c3148c6480e70d4c1ec81fb145a103c19784a7035d00d6467803480cf01340ed8a22808b0d4c1ec81fb0cd60a8c8c486aa803f0d9c2ff4019809a49944ea8019009a3a940b18593008a007c23c81db0762012c3f9864b00ea03e45858b1f0afa2c1200fc045009a164c00c81631d4a007c3a2847903b61fcc2b1892f126a3cec453807501aa150457e83ff161d011602685930032058c7528517008a01cc033807d08f20ec43f9864b00ea03e45c4857d166d01fe57a86810cfe2baa03ec06700e6145c00c801f009a01142c981631d4a11e41d887f30c96158c627892f16723cec3b58b3c80cf01cc28b8019003e0134022859302c611e41d887f3206e131403e807501f22d9c2d4806680fb01342c98019076201cc28b801f008a058c2d98add0a7601f41ee8b4280fb02f432582c90f7a1ab45a686870dae3b5203dc36f0fc101d62c985b32126189c79a40738032012c026404582260112027c00d077e0e745178a1113d2200c15585870409012e1be812d1409011685e812707c646043db85930b66061444e878d24e201f42bb87390bda13c200fc00d0032007c4e58605138d007e00c804d0b260ec400f804d0b260064752860508f2076c4f681eb0fe615f451c401f803201340b1860513f900660258019003e20a482f85d109b205542b280e3132a14ec4c7401f8096013a00cc04b0032007c02280f9009e076c0818073191601ec556857d00ea2aa203dc0f9212602040ed80730206)) (q (ReplayFast.packedGroup 6 0x2ce4ae804d0a7a0bf450d40a783720392043c1b913110026506804d1fba134c0438009014e26744c491b3180e2612053c4f3007a286c02680a70a7a2572053c4a11fba20b482090b106ca123c16384df0e1a10e2004c08709a6013425086b307ae3f740c080b30f62072c4eb8abb09fe029c004895d2162492c24782c7074e271450f80c9135d0026043804d03962aec41685b10616128427f83d7075a002401e814d0eee46f42e941cb86420132059c04d14521b1c4ce4087809a3f740598087064228a2043c14909a6063402787b101660f1c1eb804d0b62060450690b106ca492c8658b93074e287c4eb89af00ca0b2c043850700e502ce269804d07ae283405981b912ba492c1d389ad23662752059c4d307ae01347ee8a0d13b606e44ae90b106ca492c86583a7143e26d405980728337499401a4105942a260404389b4817f021c4d640978e161c5c77f407b8bf2076202bd265002d015602b8055074a01ec08480bf198a025c80e862b009901ee02b804d00f602fc4168d1680f7015c3af830480af0134926858d2462016c17c90cb152e02f436b895d00ae066c04d4057809a015c926405b80f6013202ac04d2472288c026926512ba0e9402d8559105a39ac02a89e480b701346d3810500b62aec2ac81c98a7a286a0e3c1bf13e9046e2c9837f06ee046c79a41c3894600ec8358a56838307040bc81331de9070670381271bf905663178158837b1ba45af41b7a04a22aa0dac7f30b8e14da0d7c1bf1575067638c906b002b178c0ce8015088106b640f8bd0835713f472c41a79de605e46fd41a5834a04ac0378e02834b38440bc8f10834306846fc80231c210686099806f1df9067e0cf8e03024e37e20cfc13302f23bc20cec5e5083e1232079c55b0aba03ca0cdc1450eee0f542d9878c832b163c23c4193894641aa07ec17901f9064626d804c83132e941b387ad02f63e34373406d80da255a0c1c003143505de2c2886b082105ce2a8804c82e31e8c3d08189009905a60b5895c822b04544c941678ba201320b1c3dd009905762d78aec82b3014418b90d6829306e44ae40c985960e640644147874e13d209fc69d15e1046608c8994827b16bc297915f0aba173209bc58d17f50036223800c82671194501412d8a86280a095c457140504a62288a02824f112c501412588d2280a04bc0cb012d019633e806480fb200c03e40c38f6e030a044c03d011100d61f3803482470d9c516407180e20132040c60b0e3100f6026866d0cd2204c01e878123ee2bc484b80810d3a017c47c8fa90f4a0bf482f870c807b00f402640ed8eba0ae2071d0a509ce1b9201ec5b50f02204c03c83190246198433581250b92038c01e80ec824b1e0440981230cc206943358d3709bd048e1ae8108823b1524501411992f606ec4fb411593ea044e0dd8978821f1dec34c410b8b1e09a40cc84be814b19ac052810b08fa028c26a80be821720b40658f8d00be1eb41b2834d06b2042c0a186c70219029641687af06ca0d341ac80a50217016c2ac80850289029608684350b1a1c02040c5af0149015646e80810b26369c50d8113021e041402a8e19054a042c35b8875024a14f413f8941145209e47bf8929058226ba085c82d0215043e4ea811304e2286c0a6810e822720b41d491c90226286c0a689b9021f043c219411380e63862087c05b061605144ae87f32472309c1b180bd0dae026a085cc27143d04260be833512b9041e0b581571bad040e32c822a8203117429a40ff80023ebc7e784a315d9009601285f708ce097a07ec16701fa38941248e3281fb091c1258e94814711fc05140f78e6200b207ac40b140503ce37587ac813b027408440ef905a0132018c0310be903ae10d8d1681c71574693403181c601340188591039a03a650d80e7940614ec50c40e5832a2642071c4d100990366196895c81af164402640d388be0132018c81f0eae2f440c48d0f00621742068c4fd00590336214815d084d028e0518a02819308bc154832481871ed4060800a816f02dc29440c1943e02d605a88030ffa28e205cc9f7038a25ea05bc3ef0076341a05acd4713f9029674485cc8147028c235846908a23802051c71b08de1164784409b82da055c7384097817e03340798cac812b0dbc48e40918b5a1c42045c35f0221022621e88ab0c7a0caa042c3a905ad01fe27384ef021d01f634083a1077a0ab419f90e880f720b40f94075905a073a039c2bb138501a62f1813c80cb0484263804c80c30cf416587450f91016e0b1804c80b30e5c874400d801a154a02bc5af1725013e1d1839d12dd00de00b800306b603dc50d9213064e023c3218172806b013c0018a1b009a16bc2c985cd0fe606d40ed8017027e275401a8045006e0f74350860900ae279402d833b0596266c51381d50366160c152864b04860354359909300b23cd201ac04d0b26000c50d907b03b606d400b804b13aa013c2d785cd0fe600e426f80350e0e182450f805b855a28642ef89e4809f2884025c00d0006286c2cf81cd143900de0018a1b0b5e16742e681b102624a3408b8c1306de00dc43b404581f2006201cc003143606c403d928c806f025402d915f24d100d600b80031436061446381a124e2175420e83771fb6019200cc19f02ea45040488642802f000c50d801706ca0b1418d861d0922) (q (ReplayFast.packedGroup 6 0x295c012837520d507360d381331c0906e690e817c836b006c21241ad8556261a0d1c00912f1066e00d807b033303bc01541138226264a0cbc037009a0cec4d24195862600dc4d1804d139d04665d68118826f01c409b804f00221a5a0c5c01b03163d320c8c1a50dde1b840c7cf1302f2384a0c6c07b0a0101360cd804c831306d4026417fa31e01320bbc1ad009904f609e804c827f04fc0264137826e01320aec15d009905ae0ca804c814b0294026410b821601320b4c38300990586188804c819b033402640b7816e01320afd09700990226044804c810b0214026415783e2013209cc1390099055617e804c81e303c4026415183c601320a6c15500990526218804c80f301e4026414782a20132024c04900990316062804c828709f4026412383ee0132090c15f0099046e6d3804c820b066402641039a1e0132076c4ff0099039692b804c81c741ec02640e190ee013206ecaf1009902fe8fb804c8167274402640af9d4a0132055d0b100990286892804c813f424c026409da0fa0132047cb250099023682f804c80ff4104026407b8b5e0132038c58d009901762d8804c80b720a402640578b660132021c4d9009900ce40f804c805f204c026402b8b9a0132014c5cb009900962e2804c8043164c026401b8b1e0132006c06f0046379a003c04d0b5e10c43cb80e2800b006c36492991949000e8b6804c800301342b485610b9a15cc1c5856f0c5206d40c8800d000e3cd40d1803300061f8458c809f000220b43db80bd0592192c36b8d08800301341bf90b70ae60e2c2b785690ac217340da819100021eec1c487b90f6e0084109812305461e641ae835112ba001403f8143143605ac055402185320a7c49e901a801b001c043804d0ac2001c79a81a30066023c08d8573071615bc2b485cd036a015c0018191009a15a42b085cd0f322574019835d06a200348298f930d7e0512006c7b7017a1b5c0834003809a001c2b4838b0ae615bc2b085cd036a0644314837f0f6a1edc001825b05820aec35680bd0dae04846ce4003809a1ee43dd85690ac217342b9838b0ade06d400386591e6a068c000800300ae257411380710196017431a4003809a00843da85690ac217341c585730ade06d40c8837f0f721eec31480070cb2068c00087e10d5a0b2458c809f216e089c0f0802f03fe02342f88025029a000c0908d891b3a003430f8fa1140100964ae814300e1008602685690ac217341c585730ade06d43dc87bb0002040a003c02906ce01340148569071615cc2b785610b9a06d431480210f721eec32c80010ac215bc091817b004a142c3d5841b0bfa001a012c6e70c8a2d12010c04d005215a41c585730ade15842e681b5032218a400087bb0f720e1432c817b02fa032c02d847100be3e343d5802501da008409140258f721eec32c800107120dfc3da811118a61d8c019826d0bc611149468c61141a04840158bcf1b12351461d86210086009202dc17d02f6032c04886e700760c040884029809a027416e85690ac217344ae8161016605a402d815705f62eac5eb80290f462f2a014c04d049e180c2b4838b0ae615bc0da8629015e2ecc3128a0112063eb403d81dd048200a40508b9e815f01341278569071615cc2b781b500ba0c7c3cc8ffb17b614b43988471015e2efa04ec04d0ae60e2c2b785690ac21734314895d036a064404e83350f3e02cc2878306816705ac5d3409d92ba00041c4838b0ad215843da856f013a0434681826d024205ac5e740ab9756146c5e1407f809a16bc7c9807e814f01c44ae407f80fe14c2049c04d00ae2572043c04d00ae25743ef81e3010d024623e809280e305b4038408793ea01d60df899280e305ac69d4065801e45a2030c06f1d89016e0b68bba80ab31f4220404f809e35cc0378bc4809f02a40928bc8801300244f2804d00aa20b41908c4b009e287c0c68a0d1cd60e9c05080650d5a016c51187f5017e38fa02dc19700ab00244f28055009e287c026882d00f2016c92b80ab028e49ec032806100e227740708a2a80e306340508a21031e1fd471f406180b60f44026924b06e2105450d804f105a051c1c7925701561d048588079143e283407285a914421c44039405b80aa013c0c6810d060e013403c8a1f105a2834735817f074e028403286ad1c42399438987f50209015602d8071009a01d40278a1f001220b450689ed13160e8c0a4804d24ba48bc4f783d3012226ea027c04d0012432c1a689e480132eb4026882d009e3c8c0048061143e312c8fb8a1b00aa021c064895c810f06e44cf899d13121fd42194055809a2e4c2b2858d06b201548cc404f809e2862030c04f009a1b1c50c404f809a20b402780b312b9013e026808700ea13dc5d68a21143e063406e8a0d0b12013c33f806113a9021e0bb895d010e01c41ac83a5001201344168e19219610041e982c100ca1ab40c680a1017a1b5c0538e3a82ef021c1ac80db809a20b486580db1e4503964db83eb1471036e026882d0191021e043804d105a02ce05980c98cd60622059c365009a432c79540ab86ca0134865882d0f5e1ea40be817b014a02048068f3f00ca1ab40cf408780122574059808701561d140dc899c81570cf4165839b141a06340c080db0372228c453899f133a24d43d983c902ee2b6445d80e5143e08b41d382c70155) (ReplayFast.packedGroup 6 0xd741b3803b09be1e643cf87f30016020c086836300f602040078b15001a062409d84a5007e08640868307004601b408e80b8800f02041b18367004a00cc1ae803b09be1e643cf87f30016020c0468069021a001a034c03b097a01a41848b1502460032003c03b06ce0cb404b8006811b0d9c1ae803b09be00943cc879f0fe6002c041808d00be18e406c408d804a1fcc005803b09be0d9c1ae87990f3e020c1a8803b09be0264019844100d2001c3f9808d012f298c5328681148d023650f80df0d022882041c01b00f6139c0b986bf0316124c08f40239ca2008c729408186ce00b43d18167004b0094020407780ee2d8a03cc01b005601ce03d802c80c700244ae405b830a12c4070809f075e064c067405580a22572009c7b5097a140c0bf84a31fd218542bb85010025013e02a812b009d01565e481791ab5013e0378bc0805b00b450d4031825a286a016c12d12b9009600d80dc803f006c0cc401d8036038a004c36501de0074004805b006100761b28054801301cc004814701de0d9405587a902fa05ec052921d05760d9402d80ab00fe007c28286d7009d0026055801f001200741a580e502fa05ec0778079014a00940e0401d8012016c0c180ef06ca1e4c081817d02f6032c03182bb18fa044400e814a8013016c03f860b08ee03bc016805d143603bc02d8183001225e2039c07308ea01fa039c63700b6110c7eb406381de03aa02dc3650336036a027c0ef01b6050c88e804e80ab05f4052817a801300ec50f81811446145c05580090286006c02a89d500b61fd451080e502ae27944d6842d00e5016e004816b132601fc2628143054a00ec15d8a1f017a1a8c05d8e4d098606a40958e810e8e3c7202ac02b0aca0ac40734051818e25e2020c4df007700ec020805b0241011e61e86470bdd00ee00f8bad00762572000c3770001010e916921b0141010600f895d13262eb40e3401582020054051401f811a199c00f805b06ce00c63d687af115606e4048401f80f6016c059805b02d2023401882af003d00c602d808d01ba00c4020817a8063199c048805b011a04d4220900d0bd6178c079835f006101061af807b029a02cc09e813f02ea1e1402a403b93ea009e0e28978803b22fc076400d8592192c006400f801e01bc0998d3e801f2f240118bbc800f00740bc801d000e003c0548f0a803b001c0078e030252382a007c007034a001c0cf8007004e003c3cb803b0f2605fc3cd860b005a007402e804302f2030420282bb018a1b5c78a403b82f23c6a016c0b3036a00aa012ca2314421fd450f400f804e001c04181791ac200ec016921d043a003c01287a8805b009c00380ad005a012450d812d02e205f44ae403b800e009c0bc8e95015a00b40248a1b025a05dc6b080830cce00ec90e800f00ba009478d87a906c6030201dc4f31cb200ec07b8f16807739643d0875f1dc20b940be8952805b422c0bc860b084a3f3c52b84a31d2a00ec72c8165005a3c5c3d0879d1dc23c6c17285dd1d5e085476380fd02160fc44a780ab134d00b672c81ab01ed009e0038e03033e069401387a10f36385c056802d0e623f3c52b8ddd007603446e5402d815a01248ca40279bde05b44ae8007033e069400e8043004e38545e7808302fa074400780f900ba015c0128115080a0aec36b40279bde05b400381a5033e2f3c041870b003a006c00180bd04e225740be800f039e009470d80c100e602aa00ec0810211003e0e18080800f001c20481a1001e4474916802d0f46029a007d11d00f618dc184922d000e028405f81670056008400d8a0d09be03d408c40078082009c00e8007008e003c8538eb50036020c0548f21094604dc05680510e8e286c28e8e7c80a318bc041851700f615dc2918e7d062e0144445907f118243d42268e61243a3ca2007c0470082009c00e8083223a3e9c0078a5702ba128c04e4047804e3bf431b922d1cea447428b8007214e3aa402380410036007404180630086056c04b9025015a0c5c02886af02b2222c39888b71e021e843ce8edb06663c141a287fd1671025e03d810f090e446a031c097000d0106013801d000e020c85380411dfa3aa47d38063012f02a477c4063808e137c36e8721012e1c7c75f8f05113606f412083f116323b6c718821d048e3a3a020c52b00f605240668011001e110402085e3084a140405b401d9b1200746a2402d82f61e6c3d1813e800f009c6fc8e110c1618dc00380630851001e3058bcf010644747d3800f085605742518006804f020c0378df9179e049470580271c2e48746e5802d0036128c09b90a7015a378c0a7851700f615dc29181531ba900b630a82af08520044007852b00820632013c1251c162f3c041802d015a009c09b864111560524220800f019904de00d84a3036d00b60928e0b179e020c398802d0036128c8538de3029e145c03d85770a4604dc6ea414f94361d1c28e8dd4805b2f3c0418faf1bba1494279802d1b9614ac03d8149833a3f7a09bc73102b1049e0c8806080cb08940a7822a80c301940bc806080cb37a40958dea809f073409381a6801b003475e81331bd5005600a80651f4d00560e9852b02921fcc00584e700f601c40278577002a10a438c800f026d074e7ea8425084e178c03180a283a3295c01d817c839f12bc25180d70f6a487401d87cd08da)))) (q (q (ReplayFast.packedGroup 5 0x1640df899f067e0d0400589ee801b0f9c1de80110e1e27bc0a081c8801704e44ee4005822e270a000c01d144600ec00f8013002a287c3fe802300020014016895d015e127c54b817b13ca286c07d89d4800b00ec003801b005200ac00a83e701860064005895d000a02443cb804900610016003803b0032026400d802900860014078800c8047001c0478012803f00540898013004a257400cc0450305004e01d8015143e004c51187fd004600fc023804f003e257400a83e7009600d400c81950e0e26d44d780d5032e06cc4d2404f802a0f9c0498114808f00fc01180470126008c00fc993003e25e2023c015008e26144a781bb06262a02023c113009a257201fc023004b01d400a4023804600540099293004a00b404c803d8076287c50c8a2113ca26b42c1807c805b009c00a402582aa004a011c013000e058c0008f7712b9007e0dd80148027004c074401d8036000a00ac00913e9004e0038162802300441e783c113fd00464c683c3133d0026004800701de058400380ef029a068a004c03b0012137c03f4009803e001e003803b0012015c02e80110dae05bc02a401180f6001c0318057002600240a2803b00220d8c04d4013800e002402b808500a90046003805700c6014400380c507a601747b2856b0ad2046c1d480ef010a47f4201885b0509001e03d80070306015c08a400f82860322003c95d13ea015c03a400580d6048c0034001810200140518367005a00ec0008005010200f405e86d7031e04ac0378e04800300ec26f800101de002403c400186ce01040088005010202440008123001e2c52008c03b09be02040028367002200b40308091096212bc027803b00f630f407f863b044a0194134828f242a049c03685ef023a107c03b401186a20d9c0028081012212bc0d2801b050e0a3414182b7242a005400986150846034c0088a1b003a4004566813c803b01ec0588851253220e2009c04f012210ac6308057008e286c0088033002500560bb801114361a3c0244011807604b404b400f80e6016a005c05700b5001e01d80890e8e420436b810712b900161b3895d006200140408015003a00161ae836706c600ec26f80250fe61e643cf800b0106023408680070022003c2b68489094a4a2402f8b15148a0012007c08106c60d9c01287990fe6002c1ae803b09be1e7c041808d000e0044086807b001e062429180d8802300ec26f807b095e12c425181050216025415b8011075a2c52008c07b0882178c21580110f1a2c52003c08d06ce0d7401d84df004a1e643cf87f30016020c00d835100f6001c02f85230882178c01184a3085615dc0c390868047) (ReplayFast.packedGroup 3 0x44c1898017009a26b2005c1c5001a002c0df8968801700ec0058a21072e287c4018001141a197c49d8843001a06bc01d807107ce287c0df80030a262624008834109660fdc4c28087035900360058a19001a144c013400d93aa288400681c500ce072c4c1400d80760d0450f8001141a197c49d884310060e5c1e184b307ee0aac01389c302a226b2005c02700a601d401d800b07ce287c05a8a2100760f0c2798001141a287c1cb865f1276210c00689e5007a0cfc0a883f70556270a006d2930391002e01d8001141a16041f38a1f016a28e4006800b055a0aac4db89cd02a206fc4cf400b807600045068a1f0cfe)) (q (ReplayFast.packedGroup 2 0x287c0008a0d0cbe24bc79d88030016257400680af08e5000e01d8a1f0002283432f892f1e76200c005895d001a02bc002800306be3ddc2398a1a800b001c015802f0076287c0008a0d0cbe24ec421892f1e76200c005895d001a02bc4f289d514460ffc0978a1b05560012008c021006e00e2006c00b12ba) (q (ReplayFast.packedGroup 1 0xcc01540019442002c4ae800d000601c400280010022045c0d881311eee304c45f808b0bf5001650d800100162574002802f02be003c02040058076) (ReplayFast.packedGroup 0 0x1227d4003800101ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34962 : (runProg 6 (evenMask 217) (s34962,get4 s34962 0) p34962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h68 h72 h80 h84 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s34962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z970 84),(R (R Z4859 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1655 u80 80),Z6072,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6850 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3495,Z247,Z247⟩,⟨Z1172,(R (R Z5094 u39 39) u103 103),Z1172,Z1172⟩,⟨(R (R Z1870 u68 68) u108 108),Z6246,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2749,Z7394,Z2749,Z2749⟩⟩,⟨⟨Z502,Z3793,Z502,Z502⟩,⟨Z1355,Z5523,Z1355,Z1355⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨Z2867,Z7760,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4766 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5777,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6620,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3303 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1756,Z6114,Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6912,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3550,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1199,Z5208,Z1199,Z1199⟩,⟨Z1950,Z6290,Z1950,Z1950⟩,⟨Z2777,Z7544,Z2777,Z2777⟩⟩,⟨⟨Z535,Z3850,Z535,Z535⟩,⟨Z1395,Z5583,Z1395,Z1395⟩,⟨Z2229,Z6504,Z2229,Z2229⟩,⟨Z2885,Z7803,Z2885,Z2885⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4799 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5958 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨Z88,Z3337,Z88,Z88⟩,⟨Z1095,Z4925,Z1095,Z1095⟩,⟨(R (R Z1814 u97 97) u103 103),Z6158,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z7035,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z3594,Z406,Z406⟩,⟨(R u84 Z1238 84),(R (R Z5290 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1975,Z6398,Z1975,Z1975⟩,⟨(R Z2811 u39 39),Z7651,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,⟨Z1425,Z5697,Z1425,Z1425⟩,⟨(R u44 Z2249 44),Z6548,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z2946⟩,⟨⟨(R u16 Z784 16),(R (R Z4817 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1556 29),(R Z5994 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6712,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3422,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R (R Z5021 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1831,Z6202,Z1831,Z1831⟩,⟨(R u124 Z2668 124),Z7278,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,Z3651,Z478,Z478⟩,⟨Z1311,Z5460,Z1311,Z1311⟩,⟨(R (R Z2080 u72 72) u103 103),Z6436,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2844,Z7700,Z2844,Z2844⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4746 u8 8) u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u84 Z1456 84),Z5733,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2990⟩,⟨⟨(R u84 Z920 84),(R (R Z4839 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),(R Z6027 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6809 u68 68),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3291 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R (R Z4866 u8 8) u72 72),Z980,Z980⟩,⟨Z1712,Z6084,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6857 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3501,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1181,(R (R Z5119 u39 39) u103 103),Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z6256,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z7514,Z2757,Z2757⟩⟩,⟨⟨Z506,Z3799,Z506,Z506⟩,⟨Z1359,Z5528,Z1359,Z1359⟩,⟨Z2182,Z6480,Z2182,Z2182⟩,⟨Z2871,Z7770,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4771 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6656,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3307 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z4887 u8 8) u72 72),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R Z1761 u97 97),Z6126,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2587 49),Z6958,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z314,Z3568,Z314,Z314⟩,⟨Z1205,Z5223,Z1205,Z1205⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨Z2782,Z7592,Z2782,Z2782⟩⟩,⟨⟨Z541,Z3861,Z541,Z541⟩,⟨Z1403,Z5653,Z1403,Z1403⟩,⟨Z2234,Z6516,Z2234,Z2234⟩,⟨Z2889,Z7834,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4803 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1529 93),(R Z5966 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6684,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3353,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z4961,Z1108,Z1108⟩,⟨Z1819,Z6168,Z1819,Z1819⟩,⟨Z2628,Z7136,Z2628,Z2628⟩⟩,⟨⟨Z429,Z3615,Z429,Z429⟩,⟨(R Z1251 u72 72),Z5421,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2044,Z6408,Z2044,Z2044⟩,⟨Z2820,Z7659,Z2820,Z2820⟩⟩,⟨⟨Z563,Z3886,Z563,Z563⟩,⟨(R u84 Z1444 84),Z5715,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2257 44),Z6556,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z793 16),(R (R Z4822 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1566 29),(R Z6006 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u108 108),(R Z6753 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3183⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3452,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1144,Z5046,Z1144,Z1144⟩,⟨(R u44 Z1835 44),Z6214,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2673 84),Z7312,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z486,Z3691,Z486,Z486⟩,⟨Z1323,Z5466,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6444,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2849,Z7725,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4751 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1469 29),Z5738,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3012⟩,⟨⟨(R u84 Z924 84),(R (R Z4844 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1616 16),Z6036,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2511 113),(R Z6820 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3295 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),(R (R Z4871 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1735 u33 33),Z6092,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2554 113),(R Z6869 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z3517,Z282,Z282⟩,⟨Z1187,Z5148,Z1187,Z1187⟩,⟨Z1928,Z6270,Z1928,Z1928⟩,⟨Z2768,Z7530,Z2768,Z2768⟩⟩,⟨⟨Z510,Z3818,Z510,Z510⟩,⟨Z1368,Z5542,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6488,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2875,Z7782,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4775 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1501 29),Z5864,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6664,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3314,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1065 u17 17),(R (R Z4896 u8 8) u72 72),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6136,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),Z6996,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3577,Z340,Z340⟩,⟨(R (R Z1224 u8 8) u20 20),Z5257,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨Z2786,Z7604,Z2786,Z2786⟩⟩,⟨⟨Z545,Z3874,Z545,Z545⟩,⟨Z1409,Z5668,Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6528,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u49 Z2895 49),Z7848,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4808 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5978 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z6694,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1116,(R (R Z4983 u39 39) u103 103),Z1116,Z1116⟩,⟨(R u44 Z1823 44),Z6184,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7228,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3635,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5433,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6416,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2834 u103 103),Z7665,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z568,(R (R Z4737 u8 8) u72 72),Z568,Z568⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5723,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6564,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4828 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1580 93),(R Z6014 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6768 u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3458,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5065 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1845,Z6222,Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z7349,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,Z3733,Z492,Z492⟩,⟨Z1336,(R (R Z5484 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z2133 u97 97),Z6452,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2855,Z7736,Z2855,Z2855⟩⟩,⟨⟨Z594,(R (R Z4756 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1485 93),Z5748,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6600,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3021 u60 60)⟩,⟨⟨Z954,(R (R Z4849 u8 8) u72 72),Z954,Z954⟩,⟨Z1624,Z6052,Z1624,Z1624⟩,⟨Z2522,(R Z6838 u68 68),Z2522,Z2522⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3299,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1026 84),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1751,Z6100,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6876 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3540,Z293,Z293⟩,⟨Z1195,(R (R Z5165 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1939,Z6278,Z1939,Z1939⟩,⟨Z2773,Z7540,Z2773,Z2773⟩⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,⟨Z1383,(R (R Z5560 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u44 Z2197 44),Z6496,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2880,Z7789,Z2880,Z2880⟩⟩,⟨⟨Z714,(R (R Z4779 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1505 29),Z5935,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6672,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z6150,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7013,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3586,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1231,(R (R Z5277 u39 39) u103 103),Z1231,Z1231⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨Z2802,Z7635,Z2802,Z2802⟩⟩,⟨⟨Z550,Z3878,Z550,Z550⟩,⟨Z1413,(R (R Z5683 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u44 Z2243 44),Z6536,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z778 16),(R (R Z4813 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1552,(R Z5986 u68 68),Z1552,Z1552⟩,⟨(R u109 Z2424 109),Z6702,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,Z5007,Z1131,Z1131⟩,⟨(R u44 Z1827 44),Z6192,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 Z2662 124),Z7260,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z466,Z3644,Z466,Z466⟩,⟨(R u93 Z1299 93),Z5441,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z6428,Z2070,Z2070⟩,⟨(R Z2838 u103 103),Z7684,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z573,(R (R Z4741 u8 8) u72 72),Z573,Z573⟩,⟨(R u124 Z1452 124),(R (R Z5728 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2312 45),Z6572,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z2985 124)⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z4833 u8 8) u72 72),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1590 93),(R Z6022 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),(R Z6778 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3488,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z5072,Z1160,Z1160⟩,⟨(R (R Z1866 u68 68) u108 108),Z6232,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),Z7369,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z498,Z3763,Z498,Z498⟩,⟨Z1348,Z5505,Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z6460,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2859,Z7743,Z2859,Z2859⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6612,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z4854 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1647,Z6064,Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R Z6843 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3279,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z971 84),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1656 u80 80),Z6078,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),(R Z6851 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z3496,Z255,Z255⟩,⟨Z1177,Z5097,Z1177,Z1177⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨Z2750,Z7493,Z2750,Z2750⟩⟩,⟨⟨Z503,Z3794,Z503,Z503⟩,⟨Z1356,(R (R Z5524 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2171,Z6474,Z2171,Z2171⟩,⟨Z2868,Z7761,Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4767 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5785,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6624,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1037 84),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1757,Z6118,Z1757,Z1757⟩,⟨(R u49 Z2578 49),Z6931,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z3563,Z298,Z298⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨Z1951,Z6292,Z1951,Z1951⟩,⟨Z2778,Z7545,Z2778,Z2778⟩⟩,⟨⟨Z536,Z3854,Z536,Z536⟩,⟨Z1396,Z5599,Z1396,Z1396⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨Z2886,Z7810,Z2886,Z2886⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4800 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5960 u68 68),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,(R (R Z4929 u39 39) u103 103),Z1099,Z1099⟩,⟨(R Z1815 u97 97),Z6162,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),Z7087,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3595,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1240 84),(R (R Z5291 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1976,Z6400,Z1976,Z1976⟩,⟨(R Z2812 u39 39),Z7652,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5709 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2251 44),Z6550,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z2952⟩,⟨⟨(R u16 Z787 16),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1557 29),(R Z5996 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6730 u68 68),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3180⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3427,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1140,(R (R Z5032 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u44 Z1832 44),Z6204,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7285,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z482,Z3668,Z482,Z482⟩,⟨Z1315,Z5462,Z1315,Z1315⟩,⟨(R (R Z2081 u72 72) u103 103),Z6438,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2845,Z7704,Z2845,Z2845⟩⟩,⟨⟨Z579,(R (R Z4747 u8 8) u72 72),Z579,Z579⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5734,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2997⟩,⟨⟨(R u84 Z921 84),(R (R Z4840 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1595 93),(R Z6028 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),(R Z6813 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3292,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z988 u81 81),(R (R Z4867 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1723,Z6086,Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z6858 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3503,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1183,Z5138,Z1183,Z1183⟩,⟨(R u109 Z1917 109),Z6258,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,Z7521,Z2762,Z2762⟩⟩,⟨⟨Z507,Z3800,Z507,Z507⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z6482,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2872,Z7771,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4772 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5830 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6658,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3308 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R (R Z4888 u8 8) u72 72),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1762 u97 97),Z6130,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),Z6970,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3569,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1210,(R (R Z5227 u39 39) u103 103),Z1210,Z1210⟩,⟨Z1960,Z6362,Z1960,Z1960⟩,⟨Z2783,Z7596,Z2783,Z2783⟩⟩,⟨⟨Z542,Z3866,Z542,Z542⟩,⟨Z1406,(R (R Z5655 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2235,Z6518,Z2235,Z2235⟩,⟨Z2891,Z7835,Z2891,Z2891⟩⟩,⟨⟨Z750,(R (R Z4804 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1530 93),(R Z5968 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6688,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3355,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z4962,Z1111,Z1111⟩,⟨(R u44 Z1820 44),Z6170,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2649 u60 60),Z7165,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5422,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6410,Z2047,Z2047⟩,⟨Z2822,Z7662,Z2822,Z2822⟩⟩,⟨⟨Z564,(R (R Z4733 u8 8) u72 72),Z564,Z564⟩,⟨Z1445,Z5716,Z1445,Z1445⟩,⟨(R u44 Z2260 44),Z6558,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z2971⟩,⟨⟨(R u16 Z796 16),(R (R Z4824 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1567 29),(R Z6008 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6759 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3195⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3454,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1145,Z5053,Z1145,Z1145⟩,⟨(R u44 Z1836 44),Z6216,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7323,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z488,Z3725,Z488,Z488⟩,⟨Z1327,Z5474,Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6446,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2850,Z7726,Z2850,Z2850⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4753 u8 8) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1477 29),Z5743,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3017⟩,⟨⟨(R u84 Z925 84),(R (R Z4845 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1617,Z6038,Z1617,Z1617⟩,⟨(R u113 Z2512 113),(R Z6823 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3296 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1020 84),(R (R Z4872 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1736 u33 33),Z6094,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2555 113),(R Z6870 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3527,Z290,Z290⟩,⟨Z1190,Z5150,Z1190,Z1190⟩,⟨Z1931,Z6272,Z1931,Z1931⟩,⟨Z2769,Z7531,Z2769,Z2769⟩⟩,⟨⟨Z511,Z3823,Z511,Z511⟩,⟨Z1369,(R (R Z5543 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2187,Z6490,Z2187,Z2187⟩,⟨Z2876,Z7783,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z686 16),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1502 29),Z5865,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6666,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6138,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z7004,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3581,Z343,Z343⟩,⟨(R (R Z1226 u8 8) u20 20),Z5259,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1966,Z6372,Z1966,Z1966⟩,⟨Z2787,Z7611,Z2787,Z2787⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨Z1410,Z5676,Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6530,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z773 u80 80),(R (R Z4809 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5980 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6696,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R (R Z5004 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1824,Z6186,Z1824,Z1824⟩,⟨(R (R Z2653 u20 20) u60 60),Z7232,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z455,Z3639,Z455,Z455⟩,⟨(R u93 Z1287 93),Z5434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2056 u8 8),Z6418,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,Z7666,Z2835,Z2835⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4738 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1449 124),(R (R Z5725 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6566,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z2979⟩,⟨⟨Z883,(R (R Z4829 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z6016 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6770 u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3460,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,Z5066,Z1154,Z1154⟩,⟨Z1847,Z6226,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z7352,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,Z3739,Z495,Z495⟩,⟨Z1343,(R (R Z5486 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2136,Z6454,Z2136,Z2136⟩,⟨Z2856,Z7737,Z2856,Z2856⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4757 u8 8) u72 72),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1486 93),Z5749,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3022 u60 60)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z4850 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u16 Z1625 16),Z6054,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2523 49),(R Z6839 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3300,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1028 84),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1752,Z6102,Z1752,Z1752⟩,⟨Z2574,(R Z6877 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u72 72),Z3545,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1196,(R (R Z5168 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1940,Z6280,Z1940,Z1940⟩,⟨Z2774,Z7541,Z2774,Z2774⟩⟩,⟨⟨Z524,Z3830,Z524,Z524⟩,⟨Z1386,(R (R Z5562 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u44 Z2198 44),Z6498,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2881,Z7790,Z2881,Z2881⟩⟩,⟨⟨Z715,(R (R Z4780 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1506 29),Z5939,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6674,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z4906,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z6152,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z7027,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3589,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),(R (R Z5285 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨Z2805,Z7642,Z2805,Z2805⟩⟩,⟨⟨Z551,Z3879,Z551,Z551⟩,⟨Z1414,(R (R Z5685 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u44 Z2244 44),Z6538,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z780 16),(R (R Z4814 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1553,(R Z5988 u68 68),Z1553,Z1553⟩,⟨(R Z2433 u103 103),Z6706,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3405,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z5008,Z1133,Z1133⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7264,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z471,Z3645,Z471,Z471⟩,⟨(R Z1304 u81 81),Z5442,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2073,Z6430,Z2073,Z2073⟩,⟨(R Z2839 u103 103),Z7692,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4742 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1453 84),(R (R Z5730 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4836 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),(R Z6024 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),(R Z6798 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3489,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1165,Z5088,Z1165,Z1165⟩,⟨(R Z1867 u68 68),Z6238,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2731,Z7376,Z2731,Z2731⟩⟩,⟨⟨Z499,Z3765,Z499,Z499⟩,⟨Z1349,Z5514,Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z6462,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2860,Z7747,Z2860,Z2860⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4761 u8 8) u72 72),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5768,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6614,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u84 Z967 84),(R (R Z4855 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1650,Z6066,Z1650,Z1650⟩,⟨(R u49 Z2527 49),(R Z6844 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z972 84),(R (R Z4863 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1657 u80 80),Z6080,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6852 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,Z3498,Z256,Z256⟩,⟨Z1178,Z5100,Z1178,Z1178⟩,⟨(R (R Z1894 u33 33) u39 39),Z6252,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2752,Z7503,Z2752,Z2752⟩⟩,⟨⟨Z504,Z3795,Z504,Z504⟩,⟨Z1357,Z5525,Z1357,Z1357⟩,⟨Z2179,Z6476,Z2179,Z2179⟩,⟨Z2869,Z7762,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4769 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6626,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3305,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R (R Z4884 u8 8) u72 72),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1759 u97 97),Z6120,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2579 49),Z6950,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3564,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1201,Z5217,Z1201,Z1201⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨Z2780,Z7559,Z2780,Z2780⟩⟩,⟨⟨Z537,Z3855,Z537,Z537⟩,⟨Z1400,Z5606,Z1400,Z1400⟩,⟨Z2232,Z6512,Z2232,Z2232⟩,⟨Z2887,Z7811,Z2887,Z2887⟩⟩,⟨⟨Z722,(R (R Z4801 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1527 93),(R Z5962 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6682,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,Z4957,Z1101,Z1101⟩,⟨(R (R Z1817 u97 97) u103 103),Z6164,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z7113,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3596,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1242,Z5309,Z1242,Z1242⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨Z2815,Z7654,Z2815,Z2815⟩⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,⟨(R (R Z1438 u20 20) u60 60),Z5712,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2253 44),Z6552,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z2965⟩,⟨⟨(R u16 Z789 16),(R (R Z4819 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1564 29),(R Z5998 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R Z6747 u68 68),Z2469,Z2469⟩,Z3181⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3430,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1142,(R (R Z5034 u39 39) u103 103),Z1142,Z1142⟩,⟨(R u44 Z1833 44),Z6210,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2671 124),Z7286,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z483,Z3675,Z483,Z483⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6440,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z7710,Z2846,Z2846⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4749 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1458 124),Z5736,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2999⟩,⟨⟨(R u84 Z922 84),(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1604,Z6030,Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R Z6817 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3293,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1016 84),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1733 u33 33),Z6088,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2552 113),(R Z6860 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3505,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1184,(R (R Z5140 u39 39) u103 103),Z1184,Z1184⟩,⟨(R (R Z1920 u97 97) u103 103),Z6260,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2763,Z7523,Z2763,Z2763⟩⟩,⟨⟨Z508,Z3813,Z508,Z508⟩,⟨Z1362,Z5538,Z1362,Z1362⟩,⟨(R Z2184 u108 108),Z6484,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2873,Z7773,Z2873,Z2873⟩⟩,⟨⟨Z671,(R (R Z4773 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1499 93),(R (R Z5833 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6660,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3309 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z4890 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1763 u97 97),Z6132,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2589 49),Z6973,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3574,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1216,Z5234,Z1216,Z1216⟩,⟨Z1961,Z6366,Z1961,Z1961⟩,⟨Z2784,Z7599,Z2784,Z2784⟩⟩,⟨⟨Z543,Z3868,Z543,Z543⟩,⟨Z1407,Z5656,Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6520,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2892,Z7844,Z2892,Z2892⟩⟩,⟨⟨Z768,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),Z768,Z768⟩,⟨(R u93 Z1531 93),(R Z5974 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z6690,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1112,(R (R Z4971 u39 39) u103 103),Z1112,Z1112⟩,⟨Z1821,Z6178,Z1821,Z1821⟩,⟨(R (R Z2650 u20 20) u60 60),Z7169,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1266 29),Z5424,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6412,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2828,Z7663,Z2828,Z2828⟩⟩,⟨⟨Z565,(R (R Z4734 u8 8) u72 72),Z565,Z565⟩,⟨(R u124 Z1446 124),(R (R Z5717 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2264 44),Z6560,(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4825 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1568 29),(R Z6010 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6763 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3205⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3455,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1146,Z5058,Z1146,Z1146⟩,⟨Z1837,Z6218,Z1837,Z1837⟩,⟨Z2681,Z7335,Z2681,Z2681⟩⟩,⟨⟨Z489,Z3729,Z489,Z489⟩,⟨Z1330,Z5477,Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6448,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z7731,Z2852,Z2852⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4754 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1483 29),Z5745,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3018⟩,⟨⟨(R Z934 u81 81),(R (R Z4847 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u16 Z1618 16),Z6046,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2515 113),(R Z6828 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3297 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1022 84),(R (R Z4874 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1737 u33 33),Z6096,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),(R Z6874 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3528,Z291,Z291⟩,⟨Z1192,Z5156,Z1192,Z1192⟩,⟨Z1936,Z6274,Z1936,Z1936⟩,⟨Z2771,Z7534,Z2771,Z2771⟩⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,⟨Z1370,Z5555,Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6492,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2877,Z7787,Z2877,Z2877⟩⟩,⟨⟨Z688,(R (R Z4777 u8 8) u72 72),Z688,Z688⟩,⟨(R u29 Z1503 29),Z5868,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6668,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6146,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z7008,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3582,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5260 u39 39) u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1967,Z6378,Z1967,Z1967⟩,⟨Z2792,Z7618,Z2792,Z2792⟩⟩,⟨⟨Z547,Z3876,Z547,Z547⟩,⟨Z1411,Z5679,Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6532,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z774 u80 80),(R (R Z4811 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5982 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z6698,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,Z5005,Z1119,Z1119⟩,⟨Z1825,Z6188,Z1825,Z1825⟩,⟨(R (R Z2654 u20 20) u60 60),Z7240,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨(R u93 Z1292 93),Z5436,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6420,Z2067,Z2067⟩,⟨(R Z2836 u103 103),Z7678,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4739 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1450 84),(R (R Z5726 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6568,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R u124 Z2983 124)⟩,⟨⟨Z901,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),Z901,Z901⟩,⟨(R u93 Z1582 93),(R Z6018 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R Z6774 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3465,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5069,Z1155,Z1155⟩,⟨Z1850,Z6228,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7357,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z3741,Z496,Z496⟩,⟨Z1345,Z5490,Z1345,Z1345⟩,⟨(R u44 Z2138 44),Z6456,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2857,Z7740,Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4758 u8 8) u72 72),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5752,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u16 Z1626 16),Z6058,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2524 49),(R Z6840 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3266⟩⟩⟩,⟨⟨⟨⟨Z35,(R u124 Z3301 124),Z35,Z35⟩,⟨(R u84 Z1030 84),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1753,Z6104,Z1753,Z1753⟩,⟨Z2575,(R Z6880 u68 68),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u72 72),Z3546,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1197,(R (R Z5170 u39 39) u103 103),Z1197,Z1197⟩,⟨Z1943,Z6284,Z1943,Z1943⟩,⟨Z2775,Z7542,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3843,Z531,Z531⟩,⟨Z1391,(R (R Z5564 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u44 Z2199 44),Z6500,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2882,Z7793,Z2882,Z2882⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4782 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5954 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6676,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R (R Z4913 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6154,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7029,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3591,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1234 84),(R (R Z5286 u39 39) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,⟨Z2809,Z7646,Z2809,Z2809⟩⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,⟨Z1416,(R (R Z5686 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u44 Z2246 44),Z6540,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u16 Z781 16),(R (R Z4815 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1554 29),(R Z5990 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6708,Z2435,Z2435⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨(R u44 Z1829 44),Z6198,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2665 124),Z7269,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z472,Z3647,Z472,Z472⟩,⟨Z1307,(R (R Z5456 u39 39) u103 103),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z6432,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2840,Z7696,Z2840,Z2840⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5731 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4837 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1592 93),(R Z6025 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),(R Z6801 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3491,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5089,Z1167,Z1167⟩,⟨(R (R Z1868 u68 68) u108 108),Z6242,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2734,Z7383,Z2734,Z2734⟩⟩,⟨⟨Z500,Z3767,Z500,Z500⟩,⟨Z1353,Z5521,Z1353,Z1353⟩,⟨(R u44 Z2152 44),Z6464,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2864,Z7754,Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4763 u8 8) u72 72),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5770,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6616,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u84 Z968 84),(R (R Z4857 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1653 u80 80),Z6068,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6847 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3284,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R Z4864 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1658 u80 80),Z6082,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6855 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3500,Z267,Z267⟩,⟨Z1180,(R (R Z5107 u39 39) u103 103),Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z6254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7504,Z2754,Z2754⟩⟩,⟨⟨Z505,Z3797,Z505,Z505⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨Z2180,Z6478,Z2180,Z2180⟩,⟨Z2870,Z7767,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4770 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5798,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z4885 u8 8) u72 72),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1760 u97 97),Z6122,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2586 49),Z6951,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3566,Z300,Z300⟩,⟨Z1203,Z5220,Z1203,Z1203⟩,⟨Z1956,Z6354,Z1956,Z1956⟩,⟨Z2781,Z7587,Z2781,Z2781⟩⟩,⟨⟨Z539,Z3857,Z539,Z539⟩,⟨Z1402,Z5611,Z1402,Z1402⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨Z2888,Z7816,Z2888,Z2888⟩⟩,⟨⟨Z724,(R (R Z4802 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1528 93),(R Z5964 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6683,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z4958 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1818,Z6166,Z1818,Z1818⟩,⟨Z2626,Z7127,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z420 1),Z3613,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1245 84),Z5418,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2042,Z6404,Z2042,Z2042⟩,⟨Z2818,Z7655,Z2818,Z2818⟩⟩,⟨⟨Z562,Z3885,Z562,Z562⟩,⟨(R (R Z1439 u20 20) u60 60),Z5713,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2255 44),Z6554,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R Z2967 u60 60)⟩,⟨⟨(R u16 Z790 16),(R (R Z4821 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1565 29),(R Z6000 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,(R Z6748 u68 68),Z2475,Z2475⟩,Z3182⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3451,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1143,(R (R Z5035 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7291,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z485,Z3689,Z485,Z485⟩,⟨Z1322,(R (R Z5465 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6442,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2847,Z7711,Z2847,Z2847⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4750 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5737,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2319 109),Z6590,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3011⟩,⟨⟨(R u84 Z923 84),(R (R Z4842 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,Z6034,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6819 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1734 u33 33),Z6090,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2553 113),(R Z6862 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3506,Z281,Z281⟩,⟨Z1186,Z5146,Z1186,Z1186⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨Z2764,Z7526,Z2764,Z2764⟩⟩,⟨⟨Z509,Z3816,Z509,Z509⟩,⟨Z1365,Z5541,Z1365,Z1365⟩,⟨(R Z2185 u108 108),Z6486,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2874,Z7775,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4774 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,(R (R Z5837 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6662,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3310,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6991,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3575,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5239 u39 39) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1962,Z6368,Z1962,Z1962⟩,⟨Z2785,Z7600,Z2785,Z2785⟩⟩,⟨⟨Z544,Z3873,Z544,Z544⟩,⟨Z1408,Z5666,Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6524,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2893,Z7846,Z2893,Z2893⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4806 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5976 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6692,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z4981,Z1114,Z1114⟩,⟨Z1822,Z6182,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z7207,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),Z3633,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6414,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,Z7664,Z2831,Z2831⟩⟩,⟨⟨Z567,(R (R Z4736 u8 8) u72 72),Z567,Z567⟩,⟨(R u84 Z1447 84),Z5718,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6562,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4827 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1569 29),(R Z6012 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2485 u80 80),(R Z6766 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3206⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3456,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1147,Z5060,Z1147,Z1147⟩,⟨(R u44 Z1838 44),Z6220,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z7338,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z3732,Z491,Z491⟩,⟨Z1333,Z5479,Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z6450,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,Z7735,Z2853,Z2853⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4755 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1484 93),Z5746,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6598,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z936,(R (R Z4848 u8 8) u72 72),Z936,Z936⟩,⟨(R u16 Z1623 16),Z6050,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6834 u68 68),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3298,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),(R (R Z4875 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1749,Z6098,Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R Z6875 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3531,Z292,Z292⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨Z1937,Z6276,Z1937,Z1937⟩,⟨Z2772,Z7538,Z2772,Z2772⟩⟩,⟨⟨Z519,Z3826,Z519,Z519⟩,⟨Z1380,(R (R Z5559 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨Z2878,Z7788,Z2878,Z2878⟩⟩,⟨⟨Z696,(R (R Z4778 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1504 29),Z5871,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6670,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1789 u33 33),Z6148,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2604 113),Z7011,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3585,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u84 Z1228 84),Z5264,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨Z2796,Z7625,Z2796,Z2796⟩⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,⟨Z1412,(R (R Z5680 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,(R u113 Z2928 113)⟩,⟨⟨Z776,(R (R Z4812 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1536 93),(R Z5984 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6700,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨(R u44 Z1826 44),Z6190,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2659 124),Z7247,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,⟨(R u93 Z1293 93),Z5439,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z6426,Z2068,Z2068⟩,⟨(R Z2837 u103 103),Z7680,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4740 u8 8) u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1451,(R (R Z5727 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6570,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z2984 124)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4831 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1583 93),(R Z6020 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2491 49),(R Z6775 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3471,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,Z5071,Z1158,Z1158⟩,⟨Z1856,Z6230,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z7361,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z497,Z3756,Z497,Z497⟩,⟨Z1347,Z5504,Z1347,Z1347⟩,⟨(R u44 Z2147 44),Z6458,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2858,Z7742,Z2858,Z2858⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4759 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6610,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3024 u60 60)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4852 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1628,Z6062,Z1628,Z1628⟩,⟨(R u49 Z2525 49),(R Z6842 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u124 Z3302 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1033 84),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1755,Z6106,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6882 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3547,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1198,(R (R Z5171 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1947,Z6288,Z1947,Z1947⟩,⟨Z2776,Z7543,Z2776,Z2776⟩⟩,⟨⟨Z534,Z3847,Z534,Z534⟩,⟨Z1394,Z5571,Z1394,Z1394⟩,⟨Z2209,Z6502,Z2209,Z2209⟩,⟨Z2883,Z7795,Z2883,Z2883⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4783 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5956 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6678,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3328,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1091 u81 81),Z4922,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6156,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7030,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3593,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1236,(R (R Z5288 u39 39) u103 103),Z1236,Z1236⟩,⟨Z1974,Z6392,Z1974,Z1974⟩,⟨(R Z2810 u39 39),Z7647,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,⟨Z1419,Z5694,Z1419,Z1419⟩,⟨(R u44 Z2247 44),Z6546,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z2942⟩,⟨⟨(R u16 Z783 16),(R (R Z4816 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1555 29),(R Z5992 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2452 44),Z6710,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,Z5015,Z1135,Z1135⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨(R u84 Z2667 84),Z7271,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z475,Z3649,Z475,Z475⟩,⟨Z1309,Z5457,Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),Z6434,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2841,Z7697,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4744 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1455 124),Z5732,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z908 u17 17),(R (R Z4838 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1593 93),(R Z6026 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),(R Z6805 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3237⟩⟩,⟨⟨⟨Z244,Z3493,Z244,Z244⟩,⟨Z1170,Z5093,Z1170,Z1170⟩,⟨(R (R Z1869 u68 68) u108 108),Z6244,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2748,Z7390,Z2748,Z2748⟩⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,⟨Z1354,Z5522,Z1354,Z1354⟩,⟨Z2156,Z6470,Z2156,Z2156⟩,⟨Z2865,Z7759,Z2865,Z2865⟩⟩,⟨⟨Z618,(R (R Z4764 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1492 93),Z5774,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6618,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u84 Z969 84),(R (R Z4858 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,Z6070,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z6848 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34962 ok34962)
