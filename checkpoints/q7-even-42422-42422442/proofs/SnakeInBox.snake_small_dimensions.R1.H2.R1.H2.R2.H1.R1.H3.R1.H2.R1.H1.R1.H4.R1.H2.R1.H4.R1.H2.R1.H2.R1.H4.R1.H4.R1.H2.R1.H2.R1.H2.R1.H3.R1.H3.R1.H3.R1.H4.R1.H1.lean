import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s37938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884494345342271550) (lf 1153059506470518852) (lf 57349)) (node (lf 3154468875) (lf 900805692213452828) (lf 9076861016248450646038) (lf 3154468875)) (node (lf 1630403) (lf 1008911876090232856) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 8855355988668131672116) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3375401) (lf 675621317093015572) (lf 13624254603)) (node (lf 62125695688745) (lf 131948911853603) (lf 8781713125362212110384) (lf 62125695688745)) (node (lf 1663115) (lf 7527082315773431414812) (lf 1663115) (lf 1663115)) (node (lf 16040911047) (lf 137998642511892) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670533) (lf 3490133) (lf 1153022668804456504) (lf 117108525670533)) (node (lf 65424633258007) (lf 1008911876090257472) (lf 65424633258007) (lf 65424633258007)) (node (lf 12396716473473078755400) (lf 8855256897381701435422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 1130500273023090702) (lf 16040911023) (lf 16040911023))) (node (node (lf 4362330137) (lf 3441021) (lf 8560226075896518934540) (lf 4362330137)) (node (lf 1466523) (lf 783713199668314136) (lf 1466523) (lf 1466523)) (node (lf 1843401) (lf 1008911876090232872) (lf 1843401) (lf 1843401)) (node (lf 13724904574675183108148) (lf 1153059504323035172) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335435) (lf 8657838145) (lf 1098992668690514000) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1144021518205829148) (lf 9445525689442251440164) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 1080980466318344216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 8265096208204882935862) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 3473717) (lf 828744803935518742) (lf 774704907278172292)) (node (lf 132504104607917) (lf 1008900885470511148) (lf 8707800052675719594040) (lf 132504104607917)) (node (lf 130306155323595) (lf 9371810766343270563868) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 138001997955142) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488019) (lf 3440993) (lf 1044949471886901328) (lf 100615985488019)) (node (lf 100617327796375) (lf 1080973874818842696) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 7896125284738862252062) (lf 16309215443) (lf 16309215443)) (node (lf 70926084186161) (lf 1130493676355878932) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 319523) (lf 89620801110040) (lf 8707601871202370748430) (lf 319523)) (node (lf 12953559197) (lf 109955994943512) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1144037459110920232) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 1130538757541249062) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 1108015261108060268) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 918841536971112478) (lf 9076861023945032040484) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 7822131141761518780444) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 8265105220901695832128) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3506491) (lf 1044925282631090212) (lf 783713206178758790)) (node (lf 31339638579221) (lf 1144009973803499566) (lf 8707800060372300988486) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 9371954881531346681884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1130481581190922252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 237595) (lf 3195245) (lf 1153055654153289844) (lf 237595)) (node (lf 31339772715033) (lf 1144030862041055299) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832803989) (lf 864785690750451752) (lf 14832803989) (lf 14832803989)) (node (lf 132507192074417) (lf 1130494776001740822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810742502000967812) (lf 109962102112280) (lf 9445471637450629873684) (lf 810742502000967812)) (node (lf 12953575583) (lf 1144008871808172056) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 8265060173910305767468) (lf 6241755165) (lf 6241755165)) (node (lf 2023657) (lf 1130534360165761072) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 882782501905924108) (lf 13355786375)) (node (lf 97318524510351) (lf 107213926793256) (lf 9445777892120896274470) (lf 97318524510351)) (node (lf 128106595147913) (lf 6420241642551826022428) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 9371954907919625748556) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3342663) (lf 882802293115224112) (lf 14161191059)) (node (lf 101716973625493) (lf 918834384642531382) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159878) (lf 8855211861385427648542) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826572574767) (lf 1044920335097200652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8117414155484147122316) (lf 3228021) (lf 7231871351402665394188) (lf 8117414155484147122316)) (node (lf 516147) (lf 711654505045000216) (lf 516147) (lf 516147)) (node (lf 14967038151) (lf 864790088797028392) (lf 14967038151) (lf 14967038151)) (node (lf 8892402629997261095088) (lf 1130504672546062372) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1035923583015338118) (lf 139646432993304) (lf 9445471638550141501462) (lf 1035923583015338118)) (node (lf 141300197744817) (lf 963869282075574296) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321375) (lf 8265060175009817395246) (lf 15101321375) (lf 15101321375)) (node (lf 2056427) (lf 1130538758749208632) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 286731) (lf 9445881521099734106302) (lf 1130531063107223622) (lf 286731)) (node (lf 15772000427) (lf 954852741669879836) (lf 7674593222366639472676) (lf 15772000427)) (node (lf 46734412161093) (lf 954873077803057176) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 8855446060660679245876) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3440941) (lf 828743704423890964) (lf 1155085)) (node (lf 35737416605737) (lf 139648916504616) (lf 9445804919216218685488) (lf 35737416605737)) (node (lf 59928820162629) (lf 7084369465202851627036) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 137999716253732) (lf 15503777959) (lf 15503777959))) (node (node (lf 954848892909928580) (lf 3424599) (lf 1062957273326649412) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1144019869408149568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 7822284265248361283614) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 1130512367651176462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092319) (lf 3359103) (lf 8707908114877520871436) (lf 6510092319)) (node (lf 2056347) (lf 900806791724777496) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 954873077803057192) (lf 761931) (lf 761931)) (node (lf 16443547829) (lf 882796796832153638) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7158066364012550996100) (lf 17249067201) (lf 1062977065811017832) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 878296495940796446) (lf 9445561718239270469668) (lf 130304007577771)) (node (lf 47833655336967) (lf 1144031961552699416) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925315) (lf 9371954895824997842998) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3408183) (lf 1044917586049695766) (lf 7527046286980775231620)) (node (lf 131954281685166) (lf 1080971124496269356) (lf 9076861034940148318264) (lf 131954281685166)) (node (lf 130306155323589) (lf 7822338307344378200092) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 138004279656552) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782210711) (lf 3162467) (lf 1107999866670202960) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 963882476215304259) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 7896161313535881281566) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1130504671472320532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368227) (lf 13086556184) (lf 6789149494732342476814) (lf 1368227)) (node (lf 1564735) (lf 131948911853592) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 8264925065921484406828) (lf 1728667) (lf 1728667)) (node (lf 16577781943) (lf 1130504673351368752) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 1130538762373087342) (lf 13221798021)) (node (lf 61026184060971) (lf 963857187447791646) (lf 7674638259462424887334) (lf 61026184060971)) (node (lf 12101532530700077023300) (lf 9371657643955939688476) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6778560549) (lf 9371954901322555981888) (lf 6778560549) (lf 6778560549))) (node (node (lf 401423) (lf 3408193) (lf 1153011673688178724) (lf 401423)) (node (lf 64325255864357) (lf 954862087988478004) (lf 9445777915210640457808) (lf 64325255864357)) (node (lf 14027415695) (lf 864777994169024542) (lf 14027415695) (lf 14027415695)) (node (lf 132507057873069) (lf 738675560435449868) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269907) (lf 3342701) (lf 7674485122781442850828) (lf 1269907)) (node (lf 35737953443865) (lf 1080981565829988419) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510330671253) (lf 1008900880973791272) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1130517865746268182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8412526040113556504708) (lf 112163272884248) (lf 7231952420594004721684) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 900815587817930776) (lf 17114325175) (lf 17114325175)) (node (lf 15101304989) (lf 8855446056262632734764) (lf 15101304989) (lf 15101304989)) (node (lf 2105589) (lf 1130538758212337712) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 1098955284020101132) (lf 11208417415)) (node (lf 131403384971407) (lf 100066497314856) (lf 9445831935316424818726) (lf 131403384971407)) (node (lf 15638012101) (lf 7379472334386467536924) (lf 15638012101) (lf 15638012101)) (node (lf 7047274535) (lf 9372026969911710318676) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 1062946278210371632) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1080963977066709046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 8264925058224903012382) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194347) (lf 1071941932861472780) (lf 16175194347) (lf 16175194347))) (node (node (lf 105014031999119) (lf 3211639) (lf 7674638245168773726220) (lf 105014031999119)) (node (lf 417819) (lf 810733698323546136) (lf 417819) (lf 417819)) (node (lf 16577650839) (lf 1008905279020367912) (lf 16577650839) (lf 16577650839)) (node (lf 7986913395) (lf 1130512369127571492) (lf 7986913395) (lf 7986913395))) (node (node (lf 31338833174565) (lf 878288799225069596) (lf 7231916392896497319958) (lf 31338833174565)) (node (lf 141300197695665) (lf 864791188308672536) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 8855446057362144362542) (lf 2089183) (lf 2089183)) (node (lf 1711438234930479196) (lf 936856485035114564) (lf 1711438234930479196) (lf 1711438234930479196))))) (node (node (node (node (lf 1204357) (lf 2105473) (lf 1107994367903711259) (lf 1204357)) (node (lf 1417261) (lf 1008895937198424092) (lf 7231916400593078714404) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 1144024264971190296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 7527136373262611120182) (lf 942147) (lf 942147))) (node (node (lf 42334217805837) (lf 3359023) (lf 1044916486538067988) (lf 42334217805837)) (node (lf 7583703085) (lf 810742501865848876) (lf 7674728341350577111096) (lf 7583703085)) (node (lf 59928551661581) (lf 8264961085922410414108) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 138000521560112) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248516) (lf 3359067) (lf 1153029265874223172) (lf 954862087519248516)) (node (lf 101717107957911) (lf 918844288233209928) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579145) (lf 9371810767442782191646) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202601) (lf 1130531059349127182) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 532509) (lf 3473791) (lf 6051207674188580175886) (lf 532509)) (node (lf 4094074925) (lf 1008893184392282136) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955020955674) (lf 1144024264971190312) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 69826975260759) (lf 1130517866820010022) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2483200005) (lf 17248952545) (lf 1130537662458789992) (lf 2483200005)) (node (lf 97318390243469) (lf 810734798842003486) (lf 8560181053094384680996) (lf 97318390243469)) (node (lf 14430052551) (lf 711654505716105244) (lf 14430052551) (lf 14430052551)) (node (lf 1597603) (lf 9371846814931498893376) (lf 1597603) (lf 1597603))) (node (node (lf 9961448981879698046982) (lf 3522871) (lf 1107967980832997398) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 819750800632234030) (lf 7674737355146901635140) (lf 12148170899)) (node (lf 130306960629957) (lf 7896161312436369653788) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 138004682309742) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870385950048390) (lf 3342691) (lf 1099005861554978920) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 1080976071694614604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879316) (lf 8265105202209998159902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111225898279995991730552880) (lf 1130531059751780372) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 29140078370853) (lf 107214061027352) (lf 7674638246268285353998) (lf 29140078370853)) (node (lf 4228309039) (lf 819749693805658136) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 7527091331768779194412) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1130512369932877872) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617368583) (lf 3490065) (lf 1153059509825962102) (lf 2617368583)) (node (lf 61026049810471) (lf 1080953531370700830) (lf 9076590809066900946982) (lf 61026049810471)) (node (lf 114912455614661) (lf 864776894657396764) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 8855392028460266979400) (lf 15638241445) (lf 15638241445))) (node (node (lf 663565) (lf 3195205) (lf 891803994811842598) (lf 663565)) (node (lf 93091568025198314593337380) (lf 1008905283517022260) (lf 9076861061328427384936) (lf 93091568025198314593337380)) (node (lf 16040845521) (lf 1008893184392364062) (lf 16040845521) (lf 16040845521)) (node (lf 130307497500845) (lf 1130500272888872972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85837127663780156267462668) (lf 3285391) (lf 7674512144379207122956) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 1080987066810892384) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 819750793317302312) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347121) (lf 1107970730551590934) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88859811120685952419553314) (lf 117653516083224) (lf 9076626827968315326484) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 1008901980485435416) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 7084369475098456277038) (lf 1826911) (lf 1826911)) (node (lf 2007225) (lf 1130511270958104632) (lf 2007225) (lf 2007225)))) (node (node (node (lf 109960357789828) (lf 3195173) (lf 747675612596191246) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 112155286634531) (lf 7674728336952530599984) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 8264916049926136627228) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 16845439003) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190542357) (lf 3490125) (lf 882806691161735224) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 900825489529700416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 7822230222052832739358) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 1107970729880502284) (lf 17114734831) (lf 17114734831))) (node (node (lf 999903581552459926) (lf 3309943) (lf 9445525676248111906828) (lf 999903581552459926)) (node (lf 1548459) (lf 918820090991050776) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 900819985864507432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 1130531060825522212) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728185999399) (lf 774704902311346204) (lf 7674674279463350894614) (lf 57728185999399)) (node (lf 1153027620231151792) (lf 963870381587218456) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8657838161) (lf 9371765743541136310324) (lf 8657838161) (lf 8657838161)) (node (lf 1711431637323710524) (lf 1062957274601717828) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204359) (lf 70927023743073) (lf 1130531063778312272) (lf 1204359)) (node (lf 59926403915789) (lf 1080949679992627228) (lf 8707655926492527198244) (lf 59926403915789)) (node (lf 117111747289221) (lf 1080976068271767576) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9371810780636921724982) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3506479) (lf 1107966881321369620) (lf 95118293049477)) (node (lf 91882494649641645491191848) (lf 878307491996762156) (lf 7674737348549831868472) (lf 91882494649641645491191848)) (node (lf 100344827939109294114947084) (lf 7822284264148849655836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960348811304) (lf 107762542510148) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447000599) (lf 3490139) (lf 1071965572093034566) (lf 47832447000599)) (node (lf 135802505339063) (lf 1008916274136809539) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 8265042151815214858270) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 1130534357884059662) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 794649) (lf 131954482479139) (lf 7231862345302922264590) (lf 794649)) (node (lf 499757) (lf 95660598951960) (lf 499757) (lf 499757)) (node (lf 2056413) (lf 1144026463994478632) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 1130533259983028262) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10000343173) (lf 1157564758318907584) (lf 1071986461069115419) (lf 10000343173)) (node (lf 130303739076749) (lf 864777994370547742) (lf 9002947946860493013028) (lf 130303739076749)) (node (lf 15503909063) (lf 6715326497336932417564) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 9371864829330008408128) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3359035) (lf 828752500516913188) (lf 96217938911367)) (node (lf 16308920467) (lf 918829992434565166) (lf 8707908145663846449220) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 8265105201110486532124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 138005219180662) (lf 7315742797) (lf 7315742797))) (node (node (lf 31337759301653) (lf 3260777) (lf 1099008060578234476) (lf 31337759301653)) (node (lf 31339772813353) (lf 1144026463994478659) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295916741) (lf 9371954882630858309662) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107217) (lf 1107970730417373204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99517413499013) (lf 100060054863896) (lf 9445795893325266255886) (lf 99517413499013)) (node (lf 8523341871) (lf 954857684640038936) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 8265006130714777223212) (lf 6241820749) (lf 6241820749)) (node (lf 2023669) (lf 1130531061630828592) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 738667313829806092) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 1144001175226966046) (lf 9445561719338782097446) (lf 91277957880799342247591950)) (node (lf 14027399367) (lf 963856087935942684) (lf 14027399367) (lf 14027399367)) (node (lf 16443547845) (lf 9372026963314640552008) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3162439) (lf 1071947979906990118) (lf 1204243)) (node (lf 101716973740181) (lf 1144013272338382900) (lf 9445840980998586548332) (lf 101716973740181)) (node (lf 13624729743) (lf 7379472335485979164702) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218401956012) (lf 891797947766325260) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 846763051944411276) (lf 3457393) (lf 7231862344203410636812) (lf 846763051944411276)) (node (lf 105565532897460) (lf 1144037463741677664) (lf 105565532897460) (lf 105565532897460)) (node (lf 12618104419007622332438) (lf 1008901980485435432) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132506789224625) (lf 747687708499165220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100617059360903) (lf 131952334995480) (lf 9003074038853966594068) (lf 100617059360903)) (node (lf 8657575985) (lf 864790088797028376) (lf 8657575985) (lf 8657575985)) (node (lf 6376054815) (lf 8265006131814288850990) (lf 6376054815) (lf 6376054815)) (node (lf 1908921) (lf 1130533261190987832) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13422895236) (lf 3162407) (lf 891790800672309262) (lf 13422895236)) (node (lf 35737416622125) (lf 117653516083240) (lf 8707800048277673082928) (lf 35737416622125)) (node (lf 1679563) (lf 7895990175650529263644) (lf 1679563) (lf 1679563)) (node (lf 16577798375) (lf 137998105640972) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 3375445) (lf 1062950676256882744) (lf 99516339626131)) (node (lf 65424767508519) (lf 954868685058244672) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965261) (lf 7379517371482252951582) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 738675560569667598) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253981) (lf 3219847) (lf 8560172032700990390284) (lf 253981)) (node (lf 1564843) (lf 1080949679992307736) (lf 1564843) (lf 1564843)) (node (lf 1843415) (lf 1144014369366392872) (lf 1843415) (lf 1843415)) (node (lf 7852679253) (lf 1130534359360454692) (lf 7852679253) (lf 7852679253))) (node (node (lf 57728186064937) (lf 810737553593761820) (lf 7674737329858134196246) (lf 57728186064937)) (node (lf 581699) (lf 900825483422728216) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 7822320306140008218676) (lf 15101305041) (lf 15101305041)) (node (lf 69826975227967) (lf 1130537660042870852) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 936857584546742342) (lf 286725)) (node (lf 7181033515) (lf 900827138327379996) (lf 9445795897723312766998) (lf 7181033515)) (node (lf 1663171) (lf 1080969471201902616) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 8265096207105371308084) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3424553) (lf 738671711876317204) (lf 11476787339)) (node (lf 4362477615) (lf 131952334995496) (lf 9076861030542101807152) (lf 4362477615)) (node (lf 1679437) (lf 7896017197248293535772) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 85222218596374) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136348821) (lf 3539285) (lf 891820487486259268) (lf 117110136348821)) (node (lf 65424633159703) (lf 1008913531800387648) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9371765731446508404766) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 1130504671069667342) (lf 17114718383) (lf 17114718383))) (node (node (lf 6509813785) (lf 3473789) (lf 8707800028486463782924) (lf 6509813785)) (node (lf 2056371) (lf 810734797835190296) (lf 2056371) (lf 2056371)) (node (lf 123159665344712) (lf 1080969471201902632) (lf 123159665344712) (lf 123159665344712)) (node (lf 16443662549) (lf 792724804284579878) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 14167680482237615964224) (lf 1130537660848177232) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 89620801191966) (lf 7674674287159932289060) (lf 90673421238059478307602444)) (node (lf 8412670170696942895236) (lf 1144030862041055256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 8265105215404137693238) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 3506485) (lf 882787999464062998) (lf 918820095354028164)) (node (lf 105564995961004) (lf 1008900880973979692) (lf 8781587028970692018232) (lf 105564995961004)) (node (lf 114912724082829) (lf 7822320292945868685340) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145189) (lf 114359612276816) (lf 16175145189) (lf 16175145189))) (node (node (lf 118208171532435) (lf 3473761) (lf 1062963870396416080) (lf 118208171532435)) (node (lf 135801968418967) (lf 1144024264971190339) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134419) (lf 8265060166213724373022) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 792718756500865044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 352291) (lf 86865915133976) (lf 9076536752677232869390) (lf 352291)) (node (lf 12685058221) (lf 112155286634520) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 1144046255204073512) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 1153012772662198299) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 1130538762238869612) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 954852741804097566) (lf 9445795905419894161444) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 7895918118056491204636) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 8855401031261475225664) (lf 7315693605) (lf 7315693605))) (node (node (lf 122893) (lf 3522875) (lf 1062939681140604964) (lf 122893)) (node (lf 64324987412517) (lf 1144021519413788718) (lf 9445669823322025230406) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 774706000279437342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 698139315498287116) (lf 7315497005) (lf 7315497005))) (node (node (lf 253979) (lf 3244397) (lf 1153056753664917622) (lf 253979)) (node (lf 35737953542185) (lf 1008923970718318659) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443416773) (lf 900814488306286632) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363537) (lf 792718756635082774) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1026919682631049378) (lf 109964249595928) (lf 6494001592850987663380) (lf 1026919682631049378)) (node (lf 17114341567) (lf 810743593928343576) (lf 17114341567) (lf 17114341567)) (node (lf 761885) (lf 9371864818334892130348) (lf 761885) (lf 761885)) (node (lf 16577798329) (lf 1098975076504469552) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 936825697434468364) (lf 10134610055)) (node (lf 97318524477583) (lf 95668450738216) (lf 9076861025044543668262) (lf 97318524477583)) (node (lf 14027399365) (lf 6641602571436743295004) (lf 14027399365) (lf 14027399365)) (node (lf 7449944167) (lf 9372026965513663807564) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3408201) (lf 891809492369981488) (lf 12013723795)) (node (lf 134702591025317) (lf 954863182198366262) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480043151502) (lf 7379481342685233922078) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13503584177088541573222) (lf 1130531059214909452) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302559) (lf 3277173) (lf 7674593209172499939340) (lf 1302559)) (node (lf 516139) (lf 85764591550488) (lf 516139) (lf 516139)) (node (lf 14967038103) (lf 900818886352863272) (lf 14967038103) (lf 14967038103)) (node (lf 9445818464107209818288) (lf 882795697320525860) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1035927981061849222) (lf 139651063988248) (lf 6494001593950499291158) (lf 1035927981061849222)) (node (lf 106115557171377) (lf 1008905279020367896) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827031) (lf 8855355985369596788782) (lf 1827031) (lf 1827031)) (node (lf 8658002029) (lf 891820483057057819) (lf 8658002029) (lf 8658002029))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 1062958374113345606) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 954848888547205148) (lf 8560036937906308562980) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 963880277192015896) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942183) (lf 9371954894725486215220) (lf 942183) (lf 942183))) (node (node (lf 3020136461) (lf 3457325) (lf 882786899952435220) (lf 3020136461)) (node (lf 3288703017) (lf 139651063988264) (lf 9445831940813982957616) (lf 3288703017)) (node (lf 44535388872717) (lf 7527091322972686172188) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 91269868093478) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087519248530) (lf 3473751) (lf 1071964472581406788) (lf 954862087519248530)) (node (lf 93696104703966975552176150) (lf 1144019866924638272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948553) (lf 7896071241543333707806) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202605) (lf 936833944174329870) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 237593) (lf 3383707) (lf 8781713105571002810380) (lf 237593)) (node (lf 9224227824150015983770) (lf 918821190502694936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 963880277192015912) (lf 778315) (lf 778315)) (node (lf 16443416757) (lf 1130511269750145062) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1089541) (lf 141304358904033) (lf 1130533264412213352) (lf 1089541)) (node (lf 95119232770189) (lf 783715955963707422) (lf 7674728330355460833316) (lf 95119232770189)) (node (lf 12027736542807803314182) (lf 1080987063388209176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 7527172407557188288576) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 3424567) (lf 1062931984559210518) (lf 918828892453707908)) (node (lf 131954281685164) (lf 1144008874291871788) (lf 9445795916415010439224) (lf 131954281685164)) (node (lf 114912724033677) (lf 7896125283639350624284) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 129752775065708) (lf 16040960235) (lf 16040960235))) (node (node (lf 819742003734659206) (lf 3195235) (lf 1153035862943989840) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 1008918477656555596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 8265096195010743402526) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926083956785) (lf 1130511268542185492) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1400995) (lf 94568939094040) (lf 8560036925811680657422) (lf 1400995)) (node (lf 4362592311) (lf 139646432772120) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 7084360466799689891884) (lf 2056395) (lf 2056395)) (node (lf 16577650871) (lf 882802294390292528) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 1130538762775740532) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 1008895937332641822) (lf 8560081975002093977638) (lf 26941189316623)) (node (lf 1477224663142154308) (lf 774704900767809564) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906709733) (lf 9372026958916594040896) (lf 15906709733) (lf 15906709733))) (node (node (lf 663567) (lf 3522881) (lf 792724803009511462) (lf 663567)) (node (lf 64325255864341) (lf 954862082686738484) (lf 9003074071839315427408) (lf 64325255864341)) (node (lf 14966988999) (lf 900806791724859422) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823949) (lf 1130493675819008012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3162479) (lf 8707502790911056789516) (lf 1269899)) (node (lf 11511025036863824265240) (lf 1080981571400237142) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134704470204565) (lf 1080958476085461032) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 1130531059885998102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30239724216359) (lf 116559171977240) (lf 7305739396888977145876) (lf 30239724216359)) (node (lf 12819226783) (lf 918829986595848216) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 9371954890327439704108) (lf 14832804045) (lf 14832804045)) (node (lf 17248985273) (lf 1153018270220419099) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 1107962483274858508) (lf 13355901063)) (node (lf 131403384938639) (lf 105564055535656) (lf 8560118009296671146032) (lf 131403384938639)) (node (lf 13490495625) (lf 7527046286976412385308) (lf 13490495625) (lf 13490495625)) (node (lf 7986864231) (lf 8855446079352376918102) (lf 7986864231) (lf 7986864231))) (node (node (lf 1220629) (lf 3391821) (lf 1071953477465129008) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1080963973643788342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 7084360459103108497438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 1130534357749841932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122606218043535) (lf 3228023) (lf 8560081960708442816524) (lf 122606218043535)) (node (lf 11584834534455200006170) (lf 819740897712504856) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 118211661586583) (lf 1080962874132037672) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 936838892849070116) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727112241189) (lf 89620666974236) (lf 8707655918795945803798) (lf 57727112241189)) (node (lf 869299194305118384) (lf 900819985864507416) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 9371954891426951331886) (lf 1826975) (lf 1826975)) (node (lf 1711438234930479164) (lf 1130517868833275972) (lf 1711438234930479164) (lf 1711438234930479164))))) (node (node (node (node (lf 1335429) (lf 8658083953) (lf 1130538759688732742) (lf 1335429)) (node (lf 26941055082509) (lf 1008892084880957468) (lf 7305703376888051138596) (lf 26941055082509)) (node (lf 117111747322053) (lf 954875276826345496) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7822284278442500816950) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3408175) (lf 1062930885047582740) (lf 95118293049483)) (node (lf 4362477609) (lf 819749701120606252) (lf 8560172056890246201400) (lf 4362477609)) (node (lf 100344827939109294114947140) (lf 8855256896282189807644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 101165472743480) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1237015) (lf 3391835) (lf 936857583271673926) (lf 1237015)) (node (lf 135802102669491) (lf 954873083104755784) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353741) (lf 7527172388865490616350) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1062934733740933134) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 794653) (lf 3506559) (lf 6125057700878335901710) (lf 794653)) (node (lf 4094074909) (lf 1080950779503951896) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 954875276826345512) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 1044926383417786406) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630683653) (lf 17248952513) (lf 1130538761970434152) (lf 4630683653)) (node (lf 130304007577765) (lf 819744752982736926) (lf 8560226089090658467876) (lf 130304007577765)) (node (lf 15503794375) (lf 6346391615862070296604) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 3178809) (lf 1153003977106784278) (lf 96217938911371)) (node (lf 16308936883) (lf 864786796906020910) (lf 8560226106682844512324) (lf 16308936883)) (node (lf 121509793800333) (lf 8265096193911231774748) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 134150821576820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870386419851398) (lf 3178857) (lf 1108013060809736296) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 1080976068271767619) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308434414017740820) (lf 8855401012569777553438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111225898279994892218925104) (lf 1130533258775068692) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 88255274378863047984037892) (lf 98966985670680) (lf 8560081961807954444302) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 864785690750451736) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 8264961094718503436332) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 936845489918836784) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 639588122027474956) (lf 4764852231)) (node (lf 61026049777679) (lf 1080950779504255006) (lf 9445525690541763067942) (lf 61026049777679)) (node (lf 13490512069) (lf 900805692213231644) (lf 13490512069) (lf 13490512069)) (node (lf 16443613413) (lf 8855401035659521736776) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219405) (lf 3227973) (lf 936839991085629478) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 1008905279020490804) (lf 9076870070726705397868) (lf 93091568025198314593337364)) (node (lf 14966988943) (lf 1080950779504033822) (lf 14966988943) (lf 14966988943)) (node (lf 1080994218402152652) (lf 1130504670935449612) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 103914386137229) (lf 3342703) (lf 9002677717688710758412) (lf 103914386137229)) (node (lf 12416639157) (lf 1080987068958376032) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 864786790262095912) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507057660081) (lf 1130538756467507222) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88859811084653856798556166) (lf 123156241842200) (lf 7305793440084505690132) (lf 88859811084653856798556166)) (node (lf 4362543153) (lf 1080959575597105176) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 8264961095818015064110) (lf 6510338135) (lf 6510338135)) (node (lf 2105577) (lf 936849887965347896) (lf 2105577) (lf 2105577)))) (node (node (node (lf 109960357789828) (lf 3227941) (lf 792711608869978126) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 112161125400616) (lf 7674737344151785357360) (lf 8781505959233624260750)) (node (lf 15638012041) (lf 8855211860285916020764) (lf 15638012041) (lf 15638012041)) (node (lf 7986798631) (lf 138002668584987) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 3539277) (lf 891813890416492600) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 900827140743299136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 8264952079822667284510) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 1153006726154289164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459918) (lf 3342711) (lf 8707691942095406694412) (lf 999903581552459918)) (node (lf 1548443) (lf 954848888546885656) (lf 1548443) (lf 1548443)) (node (lf 15101255893) (lf 918834384642424872) (lf 15101255893) (lf 15101255893)) (node (lf 16309182643) (lf 1062939682415673380) (lf 16309182643) (lf 16309182643))) (node (node (lf 31339370061861) (lf 878296495806578716) (lf 7674728322658879438870) (lf 31339370061861)) (node (lf 1153027620231119024) (lf 1008906378532012056) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12987084341976450695248) (lf 7822284277342989189172) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2089087) (lf 1130533261996294212) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 70927023743041) (lf 1062963871671484496) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 1080971123422527516) (lf 8781442902787499622436) (lf 90671650296583557193433100)) (node (lf 125907840311429) (lf 1144026463994478616) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 7896107283534492270646) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3244337) (lf 1153002877595156500) (lf 112710479093893)) (node (lf 106114751783085) (lf 900827139401121836) (lf 8560181064089500958776) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 7896071240443822080028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960214593576) (lf 138001863737412) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 47832447049751) (lf 3318163) (lf 1098987169857306694) (lf 47832447049751)) (node (lf 101717107859607) (lf 1008916280780783688) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 8855337962174994251806) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 1130538755930636302) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6510092313) (lf 89620666875928) (lf 7305649321597894688782) (lf 6510092313)) (node (lf 499741) (lf 98959536488472) (lf 499741) (lf 499741)) (node (lf 1810587) (lf 1008922871206674472) (lf 1810587) (lf 1810587)) (node (lf 13798700558169410289718) (lf 1071947981182058534) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1071986464089030764) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 878307491057238046) (lf 9076734923155465437220) (lf 6936768500368374268044)) (node (lf 14430036103) (lf 7084261378811794538524) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 8265096213702441074752) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3391803) (lf 882795696045457444) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 1008901984982138926) (lf 9076861041537218084932) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 8855401011470265925660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 140747891343488) (lf 7315742765) (lf 7315742765))) (node (node (lf 3825410071) (lf 3309929) (lf 1108015259832991852) (lf 3825410071)) (node (lf 31339772813337) (lf 963886874261880899) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443416787) (lf 9372026940224896368670) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107185) (lf 1153006726691160084) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 125906229502117) (lf 105564055535640) (lf 9445804900524521013262) (lf 125906229502117)) (node (lf 8523341855) (lf 963864884028997656) (lf 8523341855) (lf 8523341855)) (node (lf 761941) (lf 8855301941074556616748) (lf 761941) (lf 761941)) (node (lf 16577896633) (lf 1062946279485440048) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 747674513084563468) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1144021518340046878) (lf 7674728331454972461094) (lf 91277957943850287122169870)) (node (lf 114912455614601) (lf 1008892084880736284) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 8265096220299510841420) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3211591) (lf 1098969577671262246) (lf 1543675923)) (node (lf 99517816152213) (lf 864791194952532022) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681615) (lf 7527046288075924013086) (lf 16040681615) (lf 16040681615)) (node (lf 1067481769849749676) (lf 1130512367516958732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 990878240020267148) (lf 3482023) (lf 7674584201973245181964) (lf 990878240020267148)) (node (lf 516157) (lf 1144046255204073507) (lf 516157) (lf 516157)) (node (lf 14430134471) (lf 1080959575597105192) (lf 14430134471) (lf 14430134471)) (node (lf 141303419117745) (lf 1130494776941264932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 127005875364007) (lf 131948912074776) (lf 9076861015148939018260) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 900818886352863256) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8523603999) (lf 8855301942174068244526) (lf 8523603999) (lf 8523603999)) (node (lf 1153056760913526968) (lf 1071957876786708536) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1006739467) (lf 3211559) (lf 936826796946096142) (lf 1006739467)) (node (lf 3288719405) (lf 123151745089571) (lf 9445669811227397324848) (lf 3288719405)) (node (lf 15772262603) (lf 8264925057125391384604) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 85221681725454) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 3391829) (lf 1071957875511640120) (lf 117108525670547)) (node (lf 65424767508503) (lf 954868679756505152) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 7527091324072197799966) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 747682759824424974) (lf 16040943791) (lf 16040943791))) (node (node (lf 4362330141) (lf 3375485) (lf 8707745985290935238668) (lf 4362330141)) (node (lf 1564827) (lf 1144000075715018776) (lf 1564827) (lf 1564827)) (node (lf 1761481) (lf 900825483422728232) (lf 1761481) (lf 1761481)) (node (lf 7852679221) (lf 1130537657895387172) (lf 7852679221) (lf 7852679221))) (node (node (lf 10920724719606218145828) (lf 864780749122306076) (lf 9445624760937472376854) (lf 10920724719606218145828)) (node (lf 614467) (lf 918839882200645656) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 8855337974269622157364) (lf 17248821469) (lf 17248821469)) (node (lf 14093889002893308969022) (lf 1107993268392067099) (lf 14093889002893308969022) (lf 14093889002893308969022)))))) (node (node (node (node (node (lf 286727) (lf 141304358887615) (lf 1130517868967493702) (lf 286727)) (node (lf 11745468587) (lf 918820090991370268) (lf 6494001601647080685604) (lf 11745468587)) (node (lf 1728707) (lf 1144019866924613656) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 9371900851529957670964) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3375405) (lf 747678911131074580) (lf 13624270987)) (node (lf 62126769446959) (lf 131954482479144) (lf 9445795912016963928112) (lf 62126769446959)) (node (lf 44535388921869) (lf 8264952078723155656732) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 137998776729622) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283269) (lf 3359063) (lf 936856483760046148) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 1080969474624847936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 7379562407478526738462) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017710) (lf 882790748645785614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 532511) (lf 3506557) (lf 8781587004781436207116) (lf 532511)) (node (lf 1400987) (lf 819741997224149016) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1144019866924613672) (lf 778333) (lf 778333)) (node (lf 16443662517) (lf 1130500274633703462) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 17249067249) (lf 1130538760359821392) (lf 1335443)) (node (lf 97318390292645) (lf 107212987236382) (lf 8560118002699601379364) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 1008923970718318616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 9371909859828724056118) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 3522869) (lf 891795198718820374) (lf 918828891447050372)) (node (lf 131953275027628) (lf 1008913530458210348) (lf 9002947957855609290808) (lf 131953275027628)) (node (lf 130305886871749) (lf 7896107269240841109532) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 138002669043792) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985488007) (lf 3490145) (lf 1071971069651173456) (lf 100615985488007)) (node (lf 105015642742935) (lf 1144024269602144328) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309182611) (lf 8855355976573503766558) (lf 16309182611) (lf 16309182611)) (node (lf 70926084153425) (lf 1130500273425743892) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 417827) (lf 107212987154456) (lf 9445471634152094990350) (lf 417827)) (node (lf 12685058205) (lf 117653515862040) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 7084333445201925619756) (lf 1728715) (lf 1728715)) (node (lf 17114783959) (lf 1153059504457252902) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 1153059509154873452) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 954849988058832926) (lf 9445831934216913190948) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 8264852999531353325596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9371909865326282195008) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288457229) (lf 3350935) (lf 1098968478159634468) (lf 3288457229)) (node (lf 64324987412501) (lf 819754099167117364) (lf 9076861042636729712710) (lf 64324987412501)) (node (lf 14027415751) (lf 783713199668396062) (lf 14027415751) (lf 14027415751)) (node (lf 110016382146554406048989228) (lf 1130484879725854732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1286299) (lf 3260781) (lf 6051171644292049518604) (lf 1286299)) (node (lf 35737953542169) (lf 1008923977362178134) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295802005) (lf 918828887084204072) (lf 14295802005) (lf 14295802005)) (node (lf 141303419363505) (lf 1130504671606538262) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1026915284114751620) (lf 112161125400600) (lf 9002803822876323872788) (lf 1026915284114751620)) (node (lf 12819292335) (lf 819750793317302296) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 8265096202707324796972) (lf 15101305045) (lf 15101305045)) (node (lf 2023609) (lf 1130537658700693552) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 1044912088491556876) (lf 11208351879)) (node (lf 131403519221927) (lf 107214061027368) (lf 9445795906519405789222) (lf 131403519221927)) (node (lf 128107132035269) (lf 6715389547731715719196) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 8855446078252865290324) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161207443) (lf 3424585) (lf 936845488643768368) (lf 14161207443)) (node (lf 103915996881045) (lf 1008906383028650038) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074081079438) (lf 7822203200455068467230) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 110621361578709332567834670) (lf 1062934733606715404) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2080563215) (lf 3309941) (lf 8707610877302113878028) (lf 2080563215)) (node (lf 516123) (lf 774704900767711256) (lf 516123) (lf 516123)) (node (lf 16577650887) (lf 918833285130780712) (lf 16577650887) (lf 16577650887)) (node (lf 9445818464106941382832) (lf 1130511269615927332) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8486322024707295297670) (lf 734173611149213724) (lf 8707610882799672016918) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 1080962874132037656) (lf 141300197728441) (lf 141300197728441)) (node (lf 17114587351) (lf 8265096203806836424750) (lf 17114587351) (lf 17114587351)) (node (lf 7852630109) (lf 891820488761327684) (lf 7852630109) (lf 7852630109))))) (node (node (node (node (lf 1106053) (lf 9445881521099197104318) (lf 1130533262130511942) (lf 1106053)) (node (lf 15772016811) (lf 954870333855924252) (lf 9445480653445977653284) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 1008916274136809496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 9372026952319524274228) (lf 942187) (lf 942187))) (node (node (lf 5167620109) (lf 3506477) (lf 891794099207192596) (lf 5167620109)) (node (lf 62125695672361) (lf 783720904101576748) (lf 9445840948013237714992) (lf 62125695672361)) (node (lf 59928820162573) (lf 7822239228152575868956) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 137999850471462) (lf 1908841) (lf 1908841))) (node (node (lf 954862087049461892) (lf 3490135) (lf 1098986070345678916) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 1144021520621748288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16175079633) (lf 8265006123018195828766) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 1130517865209397262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4362313753) (lf 3408255) (lf 9076861010750892507148) (lf 4362313753)) (node (lf 4362575917) (lf 954849988058529816) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 1008916274136809512) (lf 778267) (lf 778267)) (node (lf 1103514964915290292) (lf 1130512369261789222) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483134469) (lf 141304358904001) (lf 1071984265065775208) (lf 2483134469)) (node (lf 130303739125901) (lf 878297595452440606) (lf 8707745998485074772004) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 1144037459110920216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 8265042170506912530496) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3473719) (lf 1071939183813967894) (lf 1171471)) (node (lf 3691421747) (lf 1144021519279570988) (lf 9445804923614265196600) (lf 3691421747)) (node (lf 130306960662733) (lf 8265060165114212745244) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 138004548092012) (lf 15906726091) (lf 15906726091))) (node (node (lf 963857191810515078) (lf 3228003) (lf 1062977064535949416) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 1008918473160097859) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 8855392005370522796062) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111225898279995991999184944) (lf 936833944576983060) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1466531) (lf 94562496643096) (lf 9445480641351349747726) (lf 1466531)) (node (lf 4362592303) (lf 783720896249823256) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 7822230229749414133804) (lf 1663131) (lf 1663131)) (node (lf 140204310421687) (lf 1130511270421233712) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3326223) (lf 1153055655428358260) (lf 1105927)) (node (lf 61026184060967) (lf 1008893184392585246) (lf 8707655927592038826022) (lf 61026184060967)) (node (lf 1477237857281687620) (lf 810733698323644444) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16443580645) (lf 8855355999663247949896) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219407) (lf 3547567) (lf 828753600028540966) (lf 5436219407)) (node (lf 64324987297813) (lf 954870335466537012) (lf 9076861048134287851600) (lf 64324987297813)) (node (lf 16040730823) (lf 954849988058611742) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 747682759690207244) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286173) (lf 3211631) (lf 6124985642184786214924) (lf 1286173)) (node (lf 11511056563710617518104) (lf 1144031961552699459) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002017000365523092) (lf 1144008871808172072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 1130533258909286422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30239724199943) (lf 116553870237720) (lf 7674674278363839266836) (lf 30239724199943)) (node (lf 17114325167) (lf 954858784151683096) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 9372026947921477763116) (lf 14832803997) (lf 14832803997)) (node (lf 2007273) (lf 1153018272033013808) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 666610819303374862) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 107215269134376) (lf 9076626843361478115376) (lf 7010555477762724118670)) (node (lf 15638077641) (lf 7822194192156302082076) (lf 15638077641) (lf 15638077641)) (node (lf 7449927751) (lf 9371954913417183887446) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465171) (lf 3440973) (lf 1098975075229401136) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 1144014371850010678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 7379508364282998194206) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1098963530625744908) (lf 16175194343) (lf 16175194343))) (node (node (lf 855771350710796430) (lf 3252619) (lf 8707655913298387664908) (lf 855771350710796430)) (node (lf 1564861) (lf 864776894657298456) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 1144013269854748712) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 1130517866685792292) (lf 16443662547) (lf 16443662547))) (node (node (lf 31339370061863) (lf 107212853018652) (lf 9076590800270807924758) (lf 31339370061863)) (node (lf 9445602264933595545776) (lf 918834384642424856) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587295) (lf 7084369478396991160372) (lf 17114587295) (lf 17114587295)) (node (lf 1711438234930348092) (lf 1044942876092203076) (lf 1711438234930348092) (lf 1711438234930348092))))) (node (node (node (node (lf 1597573) (lf 8658083937) (lf 1153059506604736582) (lf 1597573)) (node (lf 59926672416805) (lf 1008913529384468508) (lf 7674638258362913259556) (lf 59926672416805)) (node (lf 112713432342661) (lf 963882476215304216) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 8265006136212335362102) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3440943) (lf 1071938084302340116) (lf 112710479093899)) (node (lf 7583703081) (lf 864785697394393132) (lf 9076680890955053170744) (lf 7583703081)) (node (lf 100344237589254090412032012) (lf 7379562406379015110684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 138001058431032) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 30238650343447) (lf 3440987) (lf 1044943974328762438) (lf 30238650343447)) (node (lf 105015777091751) (lf 954873077803057219) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 7822320294045380313118) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 1130533258372415502) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6510092317) (lf 3539327) (lf 6493992582353198022670) (lf 6510092317)) (node (lf 499765) (lf 1144001175226662936) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 1008918473160097832) (lf 1810643) (lf 1810643)) (node (lf 65428660084791) (lf 1130531060959739942) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4630814725) (lf 17248821441) (lf 1153049058358591592) (lf 4630814725)) (node (lf 103915728511117) (lf 819741998096760862) (lf 8707800041680603316260) (lf 103915728511117)) (node (lf 13490512007) (lf 6420178592157042720796) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 8265060184905422045248) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3211577) (lf 747687707224096804) (lf 10671480971)) (node (lf 12282388627) (lf 878307492130979886) (lf 8707800059272789360708) (lf 12282388627)) (node (lf 130305886822541) (lf 8855392004271011168284) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 138005084962932) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551422750854) (lf 3211625) (lf 1153049057083523176) (lf 7896026205551422750854)) (node (lf 1515577) (lf 1080976073842098252) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 9371909846634584522782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1071941933398343700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414891845003001860) (lf 98960543219736) (lf 8707655914397899292686) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 900814488306286616) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 7379562415175108132908) (lf 6510321741) (lf 6510321741)) (node (lf 17249001717) (lf 1130517867491098672) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617434119) (lf 3326231) (lf 666609719791747084) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 1080971123556745246) (lf 7674674288259443916838) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 918820090991149084) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 8855446071655795523656) (lf 15906676933) (lf 15906676933))) (node (node (lf 663601) (lf 3293509) (lf 1044926382142717990) (lf 663601)) (node (lf 93091568025196665124454420) (lf 1008913530995081268) (lf 9445804952201567518828) (lf 93091568025196665124454420)) (node (lf 16040730767) (lf 1144001175226744862) (lf 16040730767) (lf 16040730767)) (node (lf 1080994218402152620) (lf 882790748511567884) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 121506572181645) (lf 3375473) (lf 6493992581253686394892) (lf 121506572181645)) (node (lf 12953526455) (lf 1144037461594194016) (lf 12953526455) (lf 12953526455)) (node (lf 12617996332616565440534) (lf 900815587817930792) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419314385) (lf 1153059503383511062) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88859811120682653817520134) (lf 123151745310744) (lf 9076680871163843870740) (lf 88859811120682653817520134)) (node (lf 70922862534705) (lf 1144009971319816216) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523620447) (lf 7379562416274619760686) (lf 8523620447) (lf 8523620447)) (node (lf 17248886969) (lf 1130517868027969592) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 109960357789828) (lf 3309861) (lf 828740405889007630) (lf 109960357789828)) (node (lf 1450033) (lf 112163272884264) (lf 9445624775231123537968) (lf 1450033)) (node (lf 8560226109437932765320) (lf 9371720694350722990108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 138004279394331) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465157) (lf 3178833) (lf 936849886690279480) (lf 29139004465157)) (node (lf 1499191) (lf 918839888039215168) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 8855247890182446678046) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 1153059502712422412) (lf 16175194287) (lf 16175194287))) (node (node (lf 8191210140077751713934) (lf 3449251) (lf 8781478918390379118604) (lf 8191210140077751713934)) (node (lf 2056381) (lf 963856087935844376) (lf 2056381) (lf 2056381)) (node (lf 14430150857) (lf 963870381587218472) (lf 14430150857) (lf 14430150857)) (node (lf 9224480056519836713138) (lf 1130533259848810532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727649128485) (lf 783715955829489692) (lf 8707745990788493377558) (lf 57727649128485)) (node (lf 1153027620096901296) (lf 1080963973643681816) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321425) (lf 8265006135112823734324) (lf 15101321425) (lf 15101321425)) (node (lf 70927023792239) (lf 1071964473856475204) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1597575) (lf 8657969249) (lf 1130533262801600592) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 1144003926019784732) (lf 9002803831672416895012) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 963886874261880856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 7896125297933001785398) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3375413) (lf 738672811387944982) (lf 112711552835717)) (node (lf 132503030849709) (lf 918828892922937388) (lf 9445624779629170049080) (lf 132503030849709)) (node (lf 100344827939109294114897932) (lf 8265006121918684200988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 108860778528795) (lf 16175145191) (lf 16175145191))) (node (node (lf 84022336846697872777953286) (lf 3375457) (lf 1107994369112064070) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 1080973869248479267) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 9371846796239801221150) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 1153006726288506894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 794689) (lf 85766403489816) (lf 7674584203072756809742) (lf 794689)) (node (lf 12953559221) (lf 100059182333976) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1008923970718318632) (lf 1827027) (lf 1827027)) (node (lf 17114783987) (lf 1130534359494672422) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 1130534364192292972) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 918823944785068062) (lf 9445669804630327558180) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 7379409283991684235292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 8855392024062220468288) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222791) (lf 3440955) (lf 891802895300214820) (lf 11745222791)) (node (lf 1482805) (lf 1008913530592428078) (lf 9445795923012080205892) (lf 1482805)) (node (lf 8707800064226900869260) (lf 9371909845535072895004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 140754333794432) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410069) (lf 3342697) (lf 1153051256106778732) (lf 3825410069)) (node (lf 35737953558569) (lf 1008922871206674499) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295916693) (lf 783720896249823272) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363561) (lf 1153059503249293332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 125905692565637) (lf 105557613084696) (lf 6493992585651732906004) (lf 125905692565637)) (node (lf 12953575607) (lf 1008900880973791256) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 8855337969871575646252) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 1130533260654116912) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 792710509358350348) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 94560953106467) (lf 8707745999584586399782) (lf 91277957943850287122137102)) (node (lf 15638012103) (lf 1080949679992406044) (lf 15638012103) (lf 15638012103)) (node (lf 15369543845) (lf 8265105227498765598796) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3260743) (lf 1153012773199806502) (lf 10134659219)) (node (lf 103916265447589) (lf 864791188510081078) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907023) (lf 7822194193255813709854) (lf 14966907023) (lf 14966907023)) (node (lf 1080994217999302828) (lf 936833944040112140) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 990895282651873428) (lf 3178869) (lf 8707601870102859120652) (lf 990895282651873428)) (node (lf 499755) (lf 1144046257687216240) (lf 499755) (lf 499755)) (node (lf 16577650899) (lf 1144009971319816232) (lf 16577650899) (lf 16577650899)) (node (lf 9445818464107210014928) (lf 792723704772952100) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 819750800901554310) (lf 131954482479128) (lf 6493992586751244533782) (lf 819750800901554310)) (node (lf 106115691389105) (lf 918833285130780696) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 8855337970971087274030) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 1130534360702631992) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597722763) (lf 3309863) (lf 1044913188003184654) (lf 9597722763)) (node (lf 62125695688749) (lf 123156241842216) (lf 8707908134668730171440) (lf 62125695688749)) (node (lf 13758980235) (lf 7084360458003596869660) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 137998239858702) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3424597) (lf 1098979473275912248) (lf 117110136283283)) (node (lf 30239992635415) (lf 963875879145463872) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965257) (lf 7822239229252087496734) (lf 7583965257) (lf 7583965257)) (node (lf 17114718439) (lf 1130494775464869902) (lf 17114718439) (lf 17114718439))) (node (node (lf 6509813789) (lf 3391869) (lf 7674737324360576057356) (lf 6509813789)) (node (lf 2056383) (lf 86864103194648) (lf 2056383) (lf 2056383)) (node (lf 1843413) (lf 918839882200645672) (lf 1843413) (lf 1843413)) (node (lf 7852564533) (lf 1130538757407031332) (lf 7852564533) (lf 7852564533))) (node (node (lf 1400875) (lf 864776894858919964) (lf 8560226081394077073430) (lf 1400875)) (node (lf 680003) (lf 954868679756480536) (lf 680003) (lf 680003)) (node (lf 17248821457) (lf 7822338320538517733428) (lf 17248821457) (lf 17248821457)) (node (lf 14093889002893308837950) (lf 1130538759554515012) (lf 14093889002893308837950) (lf 14093889002893308837950)))))) (node (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 1044943975603830854) (lf 548871)) (node (lf 11611234443) (lf 918841536836894748) (lf 6789149506826970382372) (lf 11611234443)) (node (lf 1613893) (lf 918844280247222296) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 8265105214304626065460) (lf 827459) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 792714907404861460) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 139646432772131) (lf 9003083061446384140336) (lf 7583703087)) (node (lf 59928551710789) (lf 8855247889082935050268) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 90170356465700) (lf 16577781927) (lf 16577781927))) (node (node (lf 810733704834072708) (lf 3408215) (lf 1044942874817134660) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 1080969471201927232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 7527136360068471586846) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 1130511268139532302) (lf 1974385) (lf 1974385))) (node (node (lf 794655) (lf 3539325) (lf 9445669791436188024844) (lf 794655)) (node (lf 2056363) (lf 864777994168942616) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 918844280247222312) (lf 761939) (lf 761939)) (node (lf 16443547861) (lf 1130504672680280102) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597587) (lf 17249067233) (lf 1153059507275825232) (lf 1597587)) (node (lf 97318390292621) (lf 774708756708950046) (lf 8707691955289546227748) (lf 97318390292621)) (node (lf 1630279) (lf 1080981565829988376) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8855446061760190873654) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 3359031) (lf 936831194992607254) (lf 918828892453707914)) (node (lf 1080969475564880044) (lf 1080958479508570156) (lf 9445777902016500924472) (lf 1080969475564880044)) (node (lf 112713566560397) (lf 8265042150715703230492) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 127553751810152) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171532423) (lf 3514795) (lf 1098992667415445584) (lf 118208171532423)) (node (lf 135801968320663) (lf 954875276826345507) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 9371864810638310735902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084153393) (lf 828747553519894548) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1351843) (lf 10939072536) (lf 6494001589552452780046) (lf 1351843)) (node (lf 12684992669) (lf 123151745089560) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 7527055302971760164908) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 828759098861748272) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1130537662861443182) (lf 13221666949)) (node (lf 1433647) (lf 954870333990141982) (lf 6789194543922755797030) (lf 1433647)) (node (lf 57729796874309) (lf 8855148809891132719132) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 8855446067257749012544) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435940877) (lf 3375425) (lf 1107975677414391844) (lf 5435940877)) (node (lf 31339638464533) (lf 864790088998453300) (lf 8707908152260916215888) (lf 31339638464533)) (node (lf 16040730827) (lf 819741997224230942) (lf 16040730827) (lf 16040730827)) (node (lf 132507057873101) (lf 698140415009931276) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1302683) (lf 3309933) (lf 6493893502061884063756) (lf 1302683)) (node (lf 31339638497305) (lf 1080981569252753494) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443416725) (lf 963864884028997672) (lf 16443416725) (lf 16443416725)) (node (lf 132507191877809) (lf 1130511268676403222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1026919682161262724) (lf 112155286855704) (lf 9445525680646158417940) (lf 1026919682161262724)) (node (lf 12819292319) (lf 864786790262095896) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 8265105209906579554348) (lf 15101305037) (lf 15101305037)) (node (lf 17248985321) (lf 1107982275759226928) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 1062926487001071628) (lf 13355835527)) (node (lf 131403519221903) (lf 98966985670696) (lf 9445804913718660546598) (lf 131403519221903)) (node (lf 114912455598217) (lf 7084324429206577840156) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 9371954912317672259668) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 3457353) (lf 1044931879700856880) (lf 14161436819)) (node (lf 134702322458773) (lf 1008913531129298998) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 7895990176750040891422) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 1130533258238197772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86441664369572064459407374) (lf 3162487) (lf 7231916387398939181068) (lf 86441664369572064459407374)) (node (lf 417835) (lf 783712100156669976) (lf 417835) (lf 417835)) (node (lf 14430036119) (lf 954862082686615592) (lf 14430036119) (lf 14430036119)) (node (lf 9445818463007429755056) (lf 891802896575283236) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 26940786663461) (lf 711654507528044572) (lf 6789194535126662774806) (lf 26940786663461)) (node (lf 141300197728433) (lf 1144013269854748696) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 8265105211006091182126) (lf 14967038111) (lf 14967038111)) (node (lf 7852630077) (lf 1130512371275055172) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 1130534361642156102) (lf 1138821)) (node (lf 8633859947400709554314) (lf 963856087936163868) (lf 6789194542823244169252) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 1080973869248479256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876611) (lf 7379562420672666271798) (lf 876611) (lf 876611))) (node (node (lf 5167751181) (lf 3522861) (lf 936830095480979476) (lf 5167751181)) (node (lf 4362477613) (lf 878297596391964716) (lf 7305793459875714990136) (lf 4362477613)) (node (lf 59929625468997) (lf 7896026204447548293148) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129453998121) (lf 96767426232368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230220957683957892) (lf 3539287) (lf 1107993269600436292) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 918844280247222339) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556937) (lf 8855301933377975222302) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 1044920335231418382) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6509797401) (lf 3441023) (lf 9445795892225754628108) (lf 6509797401)) (node (lf 532541) (lf 963857187447488536) (lf 532541) (lf 532541)) (node (lf 680011) (lf 1080973869248479272) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 936839992360697894) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 141304358772929) (lf 1130534363923857512) (lf 4630618117)) (node (lf 103915728511141) (lf 810737553727979550) (lf 7674737337554715590692) (lf 103915728511141)) (node (lf 12027736550504384708614) (lf 1144046255204073496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 8855337980866691924032) (lf 1990819) (lf 1990819))) (node (node (lf 3154370575) (lf 3506487) (lf 1098960781578240022) (lf 3154370575)) (node (lf 12282405043) (lf 810743601377476654) (lf 9445840952411284226104) (lf 12282405043)) (node (lf 130306155323533) (lf 8855355975473992138780) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 130852286693486) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870386419851410) (lf 3309923) (lf 1071984263790706792) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 1008918479804039244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 9371900839435329765406) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 111225898279995991998988336) (lf 1130517865612050452) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1351717) (lf 95668450738200) (lf 6789194530728616263694) (lf 1351717)) (node (lf 8523358271) (lf 810742494416699416) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 8264952087519248678956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 891809493645049904) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543626759) (lf 3457297) (lf 1153059509691744372) (lf 1543626759)) (node (lf 61026184060943) (lf 1008913529518686238) (lf 9002803832771928522790) (lf 61026184060943)) (node (lf 1477237857751474244) (lf 819740897712603164) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 15638241477) (lf 9371864833728054919240) (lf 15638241477) (lf 15638241477))) (node (node (lf 401421) (lf 3178821) (lf 882796795557085222) (lf 401421)) (node (lf 93089501971846011145191444) (lf 963869282075697204) (lf 9445795929609149972560) (lf 93089501971846011145191444)) (node (lf 14027382927) (lf 963857187447570462) (lf 14027382927) (lf 14027382927)) (node (lf 132507057627309) (lf 792718755963994124) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946329101) (lf 3244399) (lf 6493920523659648335884) (lf 1946329101)) (node (lf 11511056563710483300376) (lf 1080987063388209187) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1761367) (lf 810743593928343592) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 1130534358420930582) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 56628540203047) (lf 116561319460888) (lf 8560117993903508357140) (lf 56628540203047)) (node (lf 17114325151) (lf 963865983540641816) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 8264952088618760306734) (lf 14832738461) (lf 14832738461)) (node (lf 16443580601) (lf 1153059505128341552) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 9195012228) (lf 3178789) (lf 738668413341433870) (lf 9195012228)) (node (lf 8781505959783715651750) (lf 109964249595944) (lf 9445561724836340236336) (lf 8781505959783715651750)) (node (lf 14027399305) (lf 7895981168451274506268) (lf 14027399305) (lf 14027399305)) (node (lf 7449927719) (lf 9372026976508780085344) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004497941) (lf 3457357) (lf 1153018270757945392) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 1144014369366499382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 7527082316872943042590) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 1130537656284774412) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999886538786652302) (lf 3277175) (lf 9002803818478277361676) (lf 999886538786652302)) (node (lf 1548467) (lf 900805692213133336) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 864791188308672552) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1044925283906158628) (lf 16577880275) (lf 16577880275))) (node (node (lf 57727649128487) (lf 774708756574732316) (lf 9445525681745670045718) (lf 57727649128487)) (node (lf 1153027620231151800) (lf 954863182198259736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 8264961099116549947444) (lf 1843297) (lf 1843297)) (node (lf 1711438234393477180) (lf 1130531062973005892) (lf 1711438234393477180) (lf 1711438234393477180))))) (node (node (node (node (lf 1138823) (lf 8658083905) (lf 1044949473161969744) (lf 1138823)) (node (lf 59926672416781) (lf 1080953531236483100) (lf 8560081973902582349860) (lf 59926672416781)) (node (lf 125908377247941) (lf 1008918473160097816) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 8855301946572114755638) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3457327) (lf 1098959682066612244) (lf 112711552835723)) (node (lf 7583834161) (lf 864785690951942188) (lf 9445615772429915291704) (lf 7583834161)) (node (lf 100344827885064449117683724) (lf 7527136358968959959068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 107761266884635) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836387863) (lf 3473755) (lf 1062958372838277190) (lf 47830836387863)) (node (lf 105015777091735) (lf 963880277192015939) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080987069898653896) (lf 7896107270340352737310) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202545) (lf 1071941932995690510) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 532505) (lf 3244417) (lf 6789140487533087719438) (lf 532505)) (node (lf 4094009373) (lf 94560953106456) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1080976068271767592) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 1062940781927301158) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9463472261) (lf 141303419248833) (lf 1153059508886437992) (lf 9463472261)) (node (lf 130304007577741) (lf 864780749256523806) (lf 8781587017975575740452) (lf 130304007577741)) (node (lf 127008023060679) (lf 6641539521041959993372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 8855355995265201438784) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3277113) (lf 792723703497883684) (lf 11745222795)) (node (lf 16308953267) (lf 900827139535339566) (lf 9445669822222513602628) (lf 16308953267)) (node (lf 130306960629901) (lf 9371900838335818137628) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194667) (lf 135250333204598) (lf 7584194667) (lf 7584194667))) (node (node (lf 1677910037) (lf 3228009) (lf 1071986462813962348) (lf 1677910037)) (node (lf 35737953558581) (lf 1144026466477916236) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509764628) (lf 8855446048566051340318) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419363565) (lf 1130537656821645332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88255274414894044026257412) (lf 100066497314840) (lf 9076861011850404134926) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 918828887084204056) (lf 4228243487) (lf 4228243487)) (node (lf 794717) (lf 7896071249239915102252) (lf 794717) (lf 794717)) (node (lf 16577896681) (lf 1044931880975925296) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 675616919046504460) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 1144003926154002462) (lf 8560118003799113007142) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 954848888546983964) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 9371954905720602493000) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023082331226124) (lf 3342661) (lf 1062940780652232742) (lf 1225023082331226124)) (node (lf 101716973740197) (lf 1080962877555081268) (lf 9076897092324469669996) (lf 101716973740197)) (node (lf 16040681671) (lf 6420241643651337650206) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 1130511268005314572) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 121508719730829) (lf 3408241) (lf 6789140486433576091660) (lf 121508719730829)) (node (lf 12953526453) (lf 1144037459110920259) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 963865983540641832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314353) (lf 747687700647411739) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88859811120685952352403462) (lf 123158389325848) (lf 9445624759837960749076) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 819754091852234776) (lf 8657575993) (lf 8657575993)) (node (lf 8523604055) (lf 7896071250339426730030) (lf 8523604055) (lf 8523604055)) (node (lf 2105529) (lf 1130531062167699512) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13422895238) (lf 3326245) (lf 882783601417551886) (lf 13422895238)) (node (lf 26941189365801) (lf 116561319460904) (lf 8560226095687728234544) (lf 26941189365801)) (node (lf 1663051) (lf 7084333436405832597532) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 85221547507724) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 3211601) (lf 1044936277747367992) (lf 46732801187861)) (node (lf 31339772698647) (lf 918841539252813888) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 7084369466302363254814) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 1130485979371716622) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080612377) (lf 3187075) (lf 7674728317161321299980) (lf 2080612377)) (node (lf 1564851) (lf 1008892084880637976) (lf 1564851) (lf 1564851)) (node (lf 1761493) (lf 1008906378532012072) (lf 1761493) (lf 1761493)) (node (lf 2007157) (lf 1071946881670430756) (lf 2007157) (lf 2007157))) (node (node (lf 57728185999397) (lf 878297595318222876) (lf 9445615753738217619478) (lf 57728185999397)) (node (lf 565315) (lf 1144014369366392856) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 8855301945472603127860) (lf 17248821471) (lf 17248821471)) (node (lf 69826975227999) (lf 1130534361507938372) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1204363) (lf 8657969217) (lf 1130534362313244752) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 1144000075715338268) (lf 9076590807967389319204) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 1008922871206674456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 8265060179407863906358) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3424565) (lf 747680010642702358) (lf 112711552966797)) (node (lf 132504104607919) (lf 918841537910636588) (lf 8560226100085774745656) (lf 132504104607919)) (node (lf 114912724082885) (lf 8855301932278463594524) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 108862054137926) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546404981246148614) (lf 3408225) (lf 1153030365385850950) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 1080973869248479299) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 7822338308443889827870) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186193) (lf 698140415546802196) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 303139) (lf 107212852920344) (lf 8560027918612425900046) (lf 303139)) (node (lf 12953559213) (lf 105557411561496) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1080987063388209192) (lf 1827019) (lf 1827019)) (node (lf 16577880279) (lf 1130537658029604902) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 1130537662727225452) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 918821190502998046) (lf 9445777891021384646692) (lf 8707655931444491223180)) (node (lf 1646665) (lf 7526983236581629083676) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 9371900858127027437632) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745353871) (lf 3473723) (lf 936838891574001700) (lf 11745353871)) (node (lf 31339638579237) (lf 1080959579020197934) (lf 8560226107782356140102) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 8855446047466539712540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 698136016963354636) (lf 7584194605) (lf 7584194605))) (node (node (lf 1261038683667218452) (lf 3178861) (lf 1153052355618406510) (lf 1261038683667218452)) (node (lf 35737953558553) (lf 1008922877850550356) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112149942421) (lf 819749693805658152) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 747680004065943574) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125906229436549) (lf 107215269134360) (lf 7674584206371291693076) (lf 125906229436549)) (node (lf 12953575599) (lf 1080958476085461016) (lf 12953575599) (lf 12953575599)) (node (lf 761933) (lf 9371846803936382615596) (lf 761933) (lf 761933)) (node (lf 17249001657) (lf 1071953478740197424) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 828739306377379852) (lf 11208302727)) (node (lf 97318524510375) (lf 94568939094056) (lf 9445669805729839185958) (lf 97318524510375)) (node (lf 13490512009) (lf 1144000075715117084) (lf 13490512009) (lf 13490512009)) (node (lf 9003074085041038983332) (lf 8855446073854818779212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 3293511) (lf 828759097586679856) (lf 12013707411)) (node (lf 103916265447573) (lf 900827140072210486) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040648847) (lf 8264916051025648255006) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1130517865075179532) (lf 1957999) (lf 1957999))) (node (node (lf 990895282651873420) (lf 3195253) (lf 6494001588452941152268) (lf 990895282651873420)) (node (lf 499739) (lf 1144046259834699888) (lf 499739) (lf 499739)) (node (lf 14430134423) (lf 819754091852234792) (lf 14430134423) (lf 14430134423)) (node (lf 9445818464107210014896) (lf 1130500274499485732) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1035927981531652258) (lf 139648916504600) (lf 7674584207470803320854) (lf 1035927981531652258)) (node (lf 141300197744825) (lf 954862082686615576) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114603743) (lf 9371846805035894243374) (lf 17114603743) (lf 17114603743)) (node (lf 2056435) (lf 1130537659237564472) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11476770955) (lf 3326247) (lf 1062927586512699406) (lf 11476770955)) (node (lf 3288719401) (lf 123158389325864) (lf 9445777897618454413360) (lf 3288719401)) (node (lf 1925323) (lf 7379508363183486566428) (lf 1925323) (lf 1925323)) (node (lf 16577847527) (lf 85222084378644) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626117) (lf 3473749) (lf 1107986672530669624) (lf 99516339626117)) (node (lf 65424633258023) (lf 1008911880586788928) (lf 65424633258023) (lf 65424633258023)) (node (lf 7584096337) (lf 8264961087021922041886) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452463) (lf 792718756098211854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253977) (lf 3416479) (lf 8707754992490189996044) (lf 253977)) (node (lf 1466539) (lf 774706000279355416) (lf 1466539) (lf 1466539)) (node (lf 1745097) (lf 954868679756480552) (lf 1745097) (lf 1745097)) (node (lf 7852433461) (lf 1153011673150554139) (lf 7852433461) (lf 7852433461))) (node (node (lf 3154485291) (lf 878307490923020316) (lf 9445777883324803252246) (lf 3154485291)) (node (lf 1614019) (lf 963875879145439256) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 8265060178308352278580) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093889002892771967038) (lf 1153029267149291588) (lf 14093889002892771967038) (lf 14093889002892771967038)))))))
set_option maxRecDepth 524288 in
private def p37938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf2a20c821102e3682099c03700de005c052412f82660064097543f8cca18e43b48691126625dc4b38798a87b069c02081c0a8770d1c19c834317d11b7623c84e28db3007c04a93008c2f1b7430b86d8a87311bc2ff54378b7e023c9cb86c3044250d64c1888b92b6222a447c8cd111d50ce3338696a86319740e4453f8a7e16baa17c07d014105ce1b9836d0bc205caa16c0b50051509ea138c03030a2e4aa15c6bf25d550a6a1489bb030a2682a14c17f032e28daa13c17f032e343aa12c0dd0259508e30a86170e095086a10817f033233a2a10cbd1282f061c5c053fb8b42138a97ad2f504b5221ea0b8886a3631a5c41d89328367067c01682190365452606e810ca28f451c9fd9149019e46c2a0fc07d018150762f185aea83701f40525419977a05fc66f541792fe263298bc147262e16ba07dc0fb280d5056a0a8c2b030e2e4aa0ac17f033234da9c9d39303162de40bc8b92a827164c2cb84e0a82306644dd41718bd605c2a05d38f2815503e4ca88c386d62334461540d8612263c455c9751155502ea048b7702f22e42a04c17f03163112a03c5cd02b95016a019405033a061c5c35405a8062e440c28c00a80705fc0cc81971a194cfe1e5933e82bf05140af4805900a50061df8704822304449ffc19d0332064c5b653fda7fa065c0c2819116c14ff69fe8b6d02f22e1a9fec17f031630ea9fdc0c9018645a29fcc07d01454fde0a5814501454fd64bc895ea7e7136c2d751478196034406a9146a7e306ac1038028a7df0be40ea48d9877e0faa41dc83b11b24fa29f6c01b0c654fae33a93e987f210aa9f3c3f900b210b24b1c95112c54f960238108a7c706a43418632a7c303942af8526a7bf177427153dd8d06017c0f053db90762364215489b92da226a9ecc69503a64f5e97c893291eb4eec47a53d5888a3a829e9c20504d94f467ef82c71e6d4f3e02d84e2a79b14b49e5c98111fb25d447e53c98e06030427153c787fe11ac9e2c03d08454f0e31987df0ede16ba9e0c3ad07b51fa62db87e8a77f0fdc20653bd90de4eee4bb88d8a77305f45c053b7833e06ca9dac1910316300a9d9c05d00e14ec602d806109c54ebe74181371cfd4eb603684e2a74f1f7c9d353ab87ee18ec223840ca75311e425d53a78eda16ba9d2c2c70c7a00c40da53a3869621e44bb88b2a743037408440ab8bda0f3c40640a7814e003c055539f8b96104c25d47b18fba17943d8880aa73b1a942888766a7370f0c3ee879d1052202a9cbc3990d861fba2c4c14702e112762ef9396892f125c2c4849ca73316fc35e92eaa72f1f744179395878620329c9cb7902fe311a9c8c199032620745bc538f8332064c0c38b60a71b4e3472488131c8d4e3640f88171cdd04460888b7703223002088c18b032e3272085c10b002204425cbc1a70076196c17181c687eb2e5c5b183a702b10fce1fa836d07e501e603c800d00ed4e2e02e8076a713011c20f40818102128c05253878fba1e74405859d0ee94e16972891ca6470a6c991485792ea215a9c1c3cd26cd4e06327841ca6ff1944353537d8e2a198c34c537b8c7a06ca9bcc1a903c14dd60d49374a6a310049a8537783521a240f053758636078a9b9c56508794dc60d4867d03c14dbe15b838aa6db0abc195536b808e043245ac87111694d3e0a2934ea6d3037409853678fba203a9b2c951116d4d8e0d481dca6c30ffc0d3804900514d7e28d85aea6bb1954258841ca6b3172c2d74965a6b21a5a4a5c933107f25dc4a5456b907e2592265c4c5099615ac2d7535b9e323c5c2d7535990e224d29abc65d009210829aac91b11a921c64bc8870a6a70cdc5cd53518ace116421e487781be0e2a421c84310ed021e0a58086a69f16bc1ba8160a69b171c23c850509754d2e26784cd04e14d2634381e283cb06a40f252dd8b924b729a3c0bf04e14d1608080fb00514d0e7d984cf1f5d4d0605f820504e14cfe2f58147017e05ca999c14526654cf63ee85e90e06203299dc1a90d120792998c1452661250e4b68942914b171c25d484b909622924cbc96d132d4ce64bc88d0a66f1a240f15335928625b4469490593162412486c97f110d2426493890c908b211448448af921a249c45753338b9e4cc61d0815ea65f235448d8874a5bf173c96f52e18c264b8446748098fba2022003c007000218ec2068697265b23444bc8934a6571aac36a495992b21cba994c89f12ea2602993c20504dd2626430898492b326244c58954908f211c4ac530b872e4c2a992d2e512f54c8e1cf83eaa6430ccc1bf8272a63f026c0af531d835606b41c5531b840a090242dc97f10b5214646483da909321244285319817205ca98bc0e502e14c5620184050b5d4c4e28c8530a62314642ab530f813a06e412152e9a5d21cca986c6bf04414c2e2e193098d7e1fba983c2af260b08141d1838a919325f44645303832e06445b7530182be056c1d2810ca5ff170c3f652fd8cb2108a97dc86f25f325dc43c52f7932a0f6c465c84b119524a641d89290c254bd63ff92f39322225e4ad8896a5e3096c4aa889193162242977c0dd00514bb60a38172a5d71cbc3f792e992ae25f64bf897c90cb262c43252e7932621b6493886ca5cb262c4c452e3873a0faa970c97712514b7e0a2809f25bb0e9c0af4861909221820aec14502b94b6e35983850b5d) (ReplayFast.packedGroup 6 0x48bc03b811f03c710fc22194b4823f04748df922f217e017ca3f923b035201dc33383f912e6477c06d855128b6237c46e891b12a224ec429811f05ea078c34188d1246d25ce85f805f035201dc33383f90636078c341923710aa153c21688df123624ec468c7d1247218e4a5e869090ab42fc098801100dd0d3602f806e823b0d3408e45638ed20bec2a8842b823e1e6c4b98854869b46fc91190bf00ee48bc221922b28be48e416582ef069a48240f88b9a869b01dc85f922f088648ac01e843f28c104769118077245e199c1a6922b0c76047490481f1236110360f893ef27ae1a5a08ed1bf023a477c1a6922b00ee18ec9179349085610348ce442ba17e017443e81a9237e01dc91786671eda3dac131806f03c2077400780370d060c94060915b246e504c2f5814f02b64fa44078b6711be2dec3708562881b00cc03b863b217e017433383f91eda3dac21588db11be25e448d88d112761034348848328960c9419094630186456aa31c2350265512e38381a9217e017403b81e30c2a187c34192370da61c2491a5349869a48ac9118077242a07e41e98ba1173e15fc1f987c9294921f60d48327269110ae0d49489290e07843419236869b42fca2f846b2935047691191bf245e42fc06d842b247621f4904805f023a0d3243ec07703e221f208ed22f0d0e0472215c3f9289504760d481e303c20bd41319489233a23740b2895110a604721a6d1bf01b6488c85f8077242a07e443e920903522e84235922b28c648ec343842b03c6254417a834ca747519c34a487d80ee21f49d1923b0f7248e2a31c2fb28c510ae03b866707f2237421554c78b4a15c2a62c2fb0aa2386aa61c1a9063a1a1c0ef54c18bd652fe23c84e08db3173c36c547f835251faa5ec71129771f5c91e48fb92fe23ea2a4d3a70b5e0394293453f8a9214faa5cc1a104a6074aa5bc3f7081d52763e2923a83ab068433481d4a8eb0684a43825328e952261329488a66f199c9f448b783524cda05bc0b700510d3645b834ca8cb0684a32533786364cdaa40c63b0cc61c5434a547f8d0e5202a3dd32d2865514e35586d2a7071c0c9c152338e3a1a5203bd2330fb201da4afc06b28a514f629e85ae89bb13742d7456f880201ac2b7843c885f1f8c91e4077a44610bc9048077246619eca4e843f080242fc030843d28fe153c9b9923b0ce61f3491c87690f3625a44bc895f2966527c91591bf059625b2217c077246619eca4e843f080201b421e922328a61f342bb91df247242fca59949f245646fc17782cb027214ac5ef4077a46651ec03b90bf00be482402e91df05ee48bc33a804d07f248cc3e087cd247648e42a887690f3610bc4b7494192f22502274c4790b5d01de03b90be89cb13942cf84e8a96b48aca59c03d00e925b6322852b0f0101dea4e843f00ed10be4a888dd085d253e4b6894ea963085c320849125c151de3279476a91b0164a46482b905652be2ef85fea8ef1514a3b48b9931622e41b554ad860625c2a53c3c3105a0fc22a3c547278e48aaa4ed233293a1f64a5354ab813e0422a53d0bf00ba017c904922323be0bdc23987c1294d512e2a882fb289552968df922324720bbc165852b1acd527685f9233294a1f64a29949ca95306a499b549da4461184a4e91dea94f0cbc09d8beaa94b42fc91987d908e648bc91183f90f821f3491d92390ed201d4015803d007248ac8df8645059614ac207856b0f01528e01c806ea9430e7c11d549da93a04e48df949f807201caa4ec07500721f34a4dd1bf244648e417782cb17b5108e1ff8422a93304f48df548da8f24fbc17a948d2475523e2e6815aa90723444bc80592905075617b81d4a90b0ffc021948e8c0f181c30286010aa2516c17d897191be25c43cd45478a8a151ca42922a85bf0b7c16c838aa92f11e427353ef83424fbaa3fc2f905ee51fc91d52e18d521b1218cc6a925c10c4e189831904691b8e3fa86e282e305c4a0f54538cf6100422e9452a92b098c9b854938c461894014549186220e2a43ec3f90606516ca3c887d11bd523e25a8420896712cc25385aea91b15a40985373880219e422e9372a91719b43735489a46e521e33693e8a90b191491c479d8f3a18ca22ac4550d4d25ce4628972925725e4495861292e3246c4b848d58352078a2b5c56b11a9259e4bb8966a907236c9f553ef8ce64fbaa40c31d03c50d361e9834ca8ef0ffca3b547f8ade477aa3ec20d071551ee3ec9222a8ef011ca3b5479834219d40ea547788d2108aa3ac8df10fa074aa39c46b00f151761e785ed0b115136a2e887ea7470bdc16593a3289951c6006801d0cb2150c211546f8a8a042211ac235044e0e2aa36d33911b521f648d887ca8d3237c2b1d4690d21157e2b1855f0b5d51aea338696a8d3246c49d5467a77624caa32c24d03a54f1620084572789518e1fb805708861544a25d45b2896047aa30c05f00e9517e32c8543278d4bf61ff92fca8bb231449e8692a897512c46e545b8ce2154421643318d0a018421e432f865e0ddc1985459806e506a9d2c19f274951360d0944ca8af04c40088070a8ab18b431094538ace10f2a28c011001a04aaa27c00d02595136334805503a9512e4a88852a89311cc03c42f38f4a1e9c09742ef85e60dbc177533780da4cdaa23c50d288b17742ff54438bd21bc4403533d879a)) (q (ReplayFast.packedGroup 6 0x195408e454b8a964bf2a43c061260d52162f6817488fb11f40434f679ece3da42d75321878a4c82a3cc5eb02dd51d632587350d4d519e27a8d8ea8c74cb4a25545ba7ae512aa2bd44b0c7600cc49a9339296d5156028824b0cd2074aa25c63b0d29510e340843ca86f122c9d553e180a64f829c1d383245550c631c869aa813037499d459d8b3a169427153eb906a0fca9f0d22b0cea092c9c153dd906e0fca9edc5e125d94e9617a87b2a72b17240ad5389819603448a2538391c210bc0e9520ba706485c0f6920aa70707c40fc9204a70313949bfc26526f71a0c9bc537590660fca9aec5dd0db94d5e3e99220a6a317ac1e792eca67704b409883c7264717ac976531f8f8e0fca98cc68908794c3606580d523294c1e33d843c8a934c542a440db80d2036a980c06328ad4b6e0a2930090ff19a443f41d58c6e0752206c6690819262e336947492ff11a4a59460780ae181a4bac399286d25be3f092da92b70e6498641dd87fe07724a8c03700dd24c602d806e925f1c3ca58492d87f2516a493c19f26f524960cc94089237173c98f41b7833e06da0dac19f036905460a0815088170fdc205441187ee10420b3c14302cd075e0d081d6885b0fe421641d38342074a0e8c1a103a123361e59318916323344584863919a218a460c92711812406493892491e3249c48048c5924e23c2420c8c510812136462884c8017246c00548df9236237a477c95b11dd239e4ad88e6909f256c42748e592ea239244fc975113d220e4ba8882917f25fc45f483d92fe20f2475c97f11d524464c58910914f262c453491992a225ba309c9310c25245e4978612922b24b43094591922a1642489c9170b2124464888590918324642c848bf922616421b5c8c106d522f645e836a917722fc1b5483d91760daa005c83d00152106420800aa5ff189c36a52dd828a523a91ec053290d48ee0359454a4730164a3c5237834e50c291ac1a927b906ce32181b2a46710149f0522f8fba510a915c05927d5488e0fb93a4a42b0ffc9c45209877e4c8a8efc7dd272946fe1ff935ca3630ffc9c0519d80d24dd28adc06b26a142fe33e937e9edb051496e40e9829203a23bac7df0ee9083e0d5820e900f1f74403480b8fba202a406c7dd1019077e0d481de82b305140ac415b828a056a0b0c14502c107260d381c8838f069c0e341c3834e070a0e2c1a70389107e1ff841e884b0ffc21246b38fc21aca21ec40108790aee0d682ba8a4f101429341c1834e07020b7c14702dd05d60a3817482db051c0b64f6b87364bfa210c3ff084110761ff841c91bb17a49c1456f8d0a15ba43ec06529291ec61e487b081571f74055487980da4cea407c3ff26ad0fd6029805923250776255842082d70dfc1bc832a80ef01dc85f88790af64e2a06dc1a903ba04a40604077a36248bc06d8059241242fc43c805d07ea21f491d8053233a01dc7b58f6d271601bc0088039006e04c409691bf22b60c6c192816b244607e409e814f242a09141318683246e504c407815b16f62d9c2c087f50dc2044491e883316f10786014862303c10fd646e857b217e2374235922b087e46c491780db00b2482403b8667217e21e402e8f6b00de004401c8037026246fc8ad831b029e488c09e8007011e0fd28d8c8dd08be42fa122c05f0352098c0f0423f847e0dc412249798b2e139a4bbc6f50ec121e685f8879217e477c02b8853245d24f6384869090ab16441b588551231180e301869291bb01e485f48b3803e028243fc1ef12f121e606d885388be01e2198c45f0802159419845638b26165c27140dba17e036c207c43f00f1078e32a948481b7036c2b18077245e199c1fc90bf10a646fc0f191df11a248ac01987d1081e48e2429c0db217e00e48d881e381b6078c46e922e88570f1498340db81b6488c215843f293242fc91193ef10f110ae0f1922301b648bc429949883c701dc91790bf2412017c0f1842a90ab249c460442ba412215485f842b237d21e609d91de90ab482403b922f0cce21e442a88df123624ec90480770ac61a44a5d81a9217e01dc3938711242a48dc13293dc90ab42fc2a3923b00be01dc917866707f210b4a2d854f23be0c6c42a487981b604f49114563a17e01dc31c863b2472517c915454780be51fa217c8c510fd07560fc9232823f07c40ea40db81b648bc85f854700ee110c9158545278e195491a945f2472047c91187d7085d047e03b86670a8e10fc221922b0a8a42fca2f9239278e19549ed920927de477c91a811f007207c417b81d510fe21e44628977127a22cc349834b0e320af491e810d0f7a03642b1923aa7df00e49d953dba17e4f6601c9460a69311f425f4547a17e00e42a3920910a6488c46e91b1a3be017406e93b30af615fc9b483530219214e08f90bf00ee199c0f88697126625dc43c81d523be017406e948c8a8f42fc215c05f2945047e85f80770c6a18ec2a3411d88f212fa06dd0bf00ee48bc42984432456517c91c811d023e48248df866711a2477c06d949d0ed21544181842a92f30684126871527b125ce9eb869490a7047408f9209245e214c8ef88dd80ee199c1fc87c50fa248ec91c87690aa252b4a2d4853a45e46fc85f80770cce0fe442992390c7223449158033081f14ac20748d1807a11ac9d948538fa20472207c40f27b6233a08fd0bf00be) (q (ReplayFast.packedGroup 6 0x6140cb8b88aadb50d410e48bb855a072c45d956b912e095aab4c3bd06aa0fbaab3c3b90776338aab2d32905a5558e178956186fe08f2aafc379047955761e1882f07e1556e081815caab30efc1f855578b92526aaaac7970ff9554e9688492aaa30e442dc80912a9f03dc0a8554d82a223bc42f49099212264aaa5c8c51309317662e8ba902ee334aaa4c6270da54b8e1de835125c5551e02281c0aa8b19440e155438b924cc2aa0c5c902bd54fe328953d80760712a43c461290d54ee44b825aa5df018c97748558a322152a9cc0df05754dee032937aaa6f0ec4a9ac25b112e22eaa99c6690c7a1ca434a552189f25482a98c5df1015532629594c8a61b0194986552f8cd21a5aa96c8b9110a0882a95c73f0d4d54a602081c4aa4f196c0e1552587c20e2aa91c6770d4d11563278454aa43520c9df55038cba540a962c0452589547e2f392ecaa3b4de421588d4aa37011432d82e7038d54664838552aa2f010c20f54bb88a652eaa8ac65d00921092358c6b1041d544e2d7951181c2149aa80c63d0cc61c54a689500aa1f198c34b550b84c60a92a82c0dd05c20432a81c049084515862b0855b0b5d5196115838aa8c3151490a53a38cba118c0ee44d389a616ba96bc6632745152e023854a83bb010c0ee52d191de244a26ec4d909b94b363379464a58b194495dc2e1038d4a0e32493be88cb1194353447b88f61aca931c67b0d4d46de157832ca31b15dc983513b8eb20aaa08fc11f2275238623686a6823f047c941918d006e238403c847325a207bc1a6926291c346348db92c500c223828dbd18d006e46dc333867525a2498c2399460a36f46dca2492d0a36f047c94192d72576017c02d9263236e515497c89332a1a542a95dd18d006e01d496b811f250610fc237846b259a4aeca8695032a0a24caa86c729088a1a528c6d18d2a174b34a84c46f00f1463608f928301a64632a83d3bf265a1a52a82d4d324c5540e223811f25061ca4357918d006e0d32a80c02d04264eda96bc63b0c724aeca2f92d6a9ff196c0e3546d806a110ca3681b4a9fb017ca7dc03b00dd53e615783c5065953de1d1931aa9b719440e254d190e224d434a546d90e224d4a19545b8a365072911c8d7108606d245ad4d50d290d3e1639223116a0d3a9c0c8d526f2071c21581c4a48319740e3424586f2090208fc11f231a091406191b6823f047c931805f006e01cc2379240a5a719740e25241a482091408f938124c5490608f926300be49048c688e1806e2382920d24108b601e2920c245236e031c96651db8462071208fc40f023e476c03c846b08be11bc23992bb258a4b3496880332456236c99c8871275650dc241918d02660844118924103d6249a954c03b0381047e01c811f258a480603088e188be01d208fc039069a498c03c846b257611cc968846f259a09148db80530cce10fc9f488db267250dc8c688e1085e00e4a51805d2402047c95494d103d6490411882e10381410e02e806e862b01842308072848b016ca6d805b00de0914931807925a600ec92081eb08e64b42122c2452552016c131936306360c54037800f018241062f58588848b01e421f92d300b6410c82094f7248200eca2492d125b2516c0f8918d24c6091413186150d124d8c0e281c7258a0abc117822507160c941de92010552015c28593e928da4b32a7bc1f703d24b4443e9262a5a7016c96994dba57600f42358072a5a724c403c843f08be11cc23792c525a24b3433392d2a8b71984334824524c54b6602d8950a5a700ec01c80372482476c8c694370d5e235c38987250e52210c96992d92506488c13394db2551130e334945a897b12f42cb84c2a9eb19d402c824d270553ce3678760a8f718eca3d9436a8c7164c270537b84d61a0c0f2530d84d64dea8cdc02902420302357d463286d15061e3832c8a7b150429e43f580f2482c1fa845f23350fd61fa8077084e139434c930c80ff08b4357807ea9e3222c45d54ef81ba4daaa76c7290e26486aa75c2af05d153a63439378a9cf24d434854e5a8d24fa2a71c5a30b5a138aa70c24f0dcd514e3259452a703017c9c054d98c3e1b4a8cfc6b100ff01fc1075199a65a1a421fad20b232601dc03c83f508be466c21f919508e6467c394846b233219d40f794d5289548c61e083f0a34b4cfc5e851a387824c8a8d0c4892755451612382a487eb01e4239807900ee214c9059193233e466c91883f508d6466421f9144a3230f241c551458c76520ca1b9145234224cc97c93bb085a254402e9191023e15448cb87c523454686a6b869128664684383872503e208dc8d294d9232d537e11b873b0549537612387070549536e1f48745055153661f482aaa9af18dc38d869086230c44098545ba8aa1ca4a2d53a3a7d21c4c9d154d59266534e9dd922aa9a3014ca35c66727d218eca3554cf8c761a5aa66c5c7097151b6a369436a99718e434b5437805e50daa64c645296d386ea648d17022a386aa64c119022e33e2a5ed32d081552ee2a28422a96b18ec43f54b18496074aa56c59f0bfd48c633486752461529609d82fb170952760308074a9370e840ae5499878205b2a4ac3c702d948d615880e8a44b00dc039520b819601da903d20b244a481c0f7920e8d37173c0ad469984ca48d2300c69b0c021a62a47c5e102dd52364998690a913) (ReplayFast.packedGroup 6 0x110c43f4a8f8292052c5478a8d005157c60a4814b035200a41ff8ed52bea57c4afcc2151d9157d60a58149035257d401495f78c360712afac03b1ced57ce2678ed8abe3100476c84430a162a6aaf0c19d2bc157be17181c28d8f1b1c3658632abdb06ac0d4826cabd71734042807d0b5e0dd40af55e98246049c01455e787fe100c25c55e5878e179c0948588abc70f1c092816c8447026c0b0421f84460d7410f54c78bc6531c27554978a0e525aaf0c193030e30eaaccc19313f555be23c84c085b3110487942d5aade0b64acc82d4a79716ec3bf87f127964c4a2aec55d0b5d577e3709280abbb1e9c1e495d58bd2202a13cc38d04f25752aedc6530daa189c3c655d98bc610ec27555d78f4a17944055397904a1e9491745b58b6a55ec9cb55d583fe0882ae8c6f32ba1574e08980ad02cd57461e6880cab9f263c3fe55cd910a224412a55cb8d0e077aae3c1ff04f625d2ae1c77f05a5570644888849e7f176c1dd87971e7d56f60329362ab6315bc98c832a922f245c4c055a58776176c3ff42d1913e0b42ac3c6bd09ea2562ac2c657038955461cb95510efe218c4c395b681bf037c08655678b7e1fbaa9dc0e1295f1dbc293540784fa55fa973c7712a713cfe08d880125ce059a70dc82f295d0b6616a82d9106a05fcac34d1d9172221410e42d985aa05fc16c4ce386ae0fba66cc5e923bd2fae034936285b3338c66c82d505b22facac34d15872234525f5c3a10b92550c0ae808901d62e845da8c0f0d7e55a45f5828d073234545ed83571a330fcc1f783bf05493456156833903620b3cad882229a2748849428cf98cae070a671c2d502fe561266cc2d5030e20cc16a817f02f2303445d8b6e9997072c12a4b89906655a216ac2d5171130f699482d085ab0b5468d956f1a0a066468c8837031630f445dc5c9288d22862e294469057144c2e3882a85ab0b6466c956f1a0a0b5445d83bf19c6569419a86bf07320d5467c8ccb17120ab414681b11a260b3c450889f11162604a9d82229a2703ac07780f3187a34541d0940699db20a499e4ce39022204c40e8d1d1a32177c3e2880a917733641cc8ce303fe09f4ab38d1d0786344c408881d1a320d541ab85df093a33e46768ccb1712202c36f83b10396530c3d282f31176386c79f4d1399b2559c68e87dd0d7e0e64ade87ef261616c42db85bb0b7e30f468c8d151a2605141d0882f0bbe550c48d815d0bfe020429e55bd99c61afc1cc8ccb03fe09f44c1888b043a06c4ad2c35719d9559e671827d0d7e0e6440995670dc256944c687ff0b0a1fbcae28ccaab4b1afc1cc890d12fa56e4a9dc7ef261602242db8c3d2a86346216ac2d919b255bc68282d507e62044ad295bd07d60efc1e1953b1a395696ab78d0505aa0fcc40882d919b20db41ce8ced19960a34ae142d585b2336435f83992ade341466595c11a3a0f0cae395a5102220741f78d1907420e742ef8c3d19da202c2be81b10f4e345467c877f01ee0ab416a87f0ab4b55bc68295c11a3a0f0c665827505b23364ad283ef073a570c67655a5aade3414ae095a4ab8f0f0c2db85c32b8d57261d083eeab8f30f468c83a1105e0fbaae2c1ff12f6260c448888b108e095c10e81eb0e595706ab78d050e0e0b6415283bf19b209d466588132b8633b41ce83ef17120664ae055c38d7e0e640d895af187a0e841f795c31306222c1118089011e4ccc68955c38fde16dcae0c8351a3156be35f83992616022cad755bf911a21840a8553b85b2336467181ff0d7e0e6437095672a7616143f792eb12f6032c448825aaa771b843ff89591322032ca9d55bd84ea09f41f583bf19c556ee1df829f07e156e60ff827d044156de36185bf0fe156d62df93968627172418955b388f212e2ad8c89f111156bea1a8222ab5b0ab43bf959485b355bc16c491791fa14c2005c00b122d1b2636686c90c650c4e418944685b30c4c16c8c3d03162e2216cc3131a0a2e2416c85c903323462abcc8332af156ae02d8074ab530e543bf87ec85b30c4c5c481991a3220d4a2382d91a3a20d4aac956719c60e7c5c48d1b0dc255a42be857919f2345470d8d170bae14643cb88012b4f24242ab557392b21cbc2c5957312ad56964148d1cab471b849cc54a78542529aad0c6e10ffd567e15782ec8b3f167c25f559d92f621940b3559b8caa108a425c2d31096240a189c185062656660bf8bf8ab2f552c2495595872a55943f65593915621a2ac8c68303bd563e2e4815cab1b4b943ff558b8dea09baaaec86312050b661cf955d028a550c2e482d902b955d627c9574aab30e7c14d955885ab260444f82d4ab13072c183558380ca00a2abfc6e112b1552630c9548a37313e49cc4313873e05fcabf8c0f2b060a6c5e48179030e02bc5b78c0d028a4b7caa185c902ba08dc16c8c110dc220d46078c0709f21af440992cf25aa13548dc42d9873e1f741e185df105e08d440583ef0ee2037c16c83130575560e0bf95832b0f061c606558382fe55fcac1558582f22dbaac1c39f181e20d4aae8c1107e20fcc1df83bd17922fac37080af050e0cd41dd83570af22f6c5d08c0b055a072c08d87970616560612e88ad912e22b2abfc17f02f2061c5b78c0d2afb1724ab8557b930a24042f9557986ae0fcaabbc7c507dd55d635e895992b21ffaab9c8eb093155c641b9446aadf)))) (q (q (ReplayFast.packedGroup 6 0xf474748758e121a4a321c1b31d9e3eec232864304323d7401d8e8e90e7196caf746438b3616b420384c103663b3c7dd849108ca0dcc1c282411d1e05146358039029e3c8a208c14705a906ce0d980cf1dc906ce1b98385048211940d980cf005639dc01e803b00723b548058ec90c863b843e68ec31d923b541b9859b070216a477682f10a9a1042321c6410e3a07d4493887510e24d5449a91a11dba133476c84430cce1a520dbc94726aa4efa0d9c643070a0dec0d9826f0b36168c2d685a912de11940098015070206dc4398407153a07d40f98ea71d2619f4327947f0c661f3c3ba4873836e39dc1b98385048211940d988730e1e1aa41238e99125e24fc41f948b1b4d06de232803d06e60e14120864310e606dc54e81f528923fb20dbc38506f606cc232803b2016166c2d6803d098200e438786a90c8609bc123802b06e609042d185a9036e3b24497893f107e034c37380770cda4d2c7b341b78e1e07d40f981b70922512477044118a560b346d641b78c821aa40a28c6b0d8a24fc4a38949107e4d5442186e7082206dc330866b01ee2354793831d1e7121ce2d681450b363ba47578217007a00e42608ff51e6a12448164643836611940158cd7153a085432193b710de21cc41f894326b63abc01e8ff4a6b72a743218215048e0e141bd86a90e1e1b9c362866d1b4e00f4afb934b1fc9369e1c2837b1cee3a7c069934b1d45335e1b983850482091c1bd82710b5a166c20384c119ae369c354870f26b639dc069892f1d4624fc9a5883f29163a7a9adc03b019e3b226d3ceaf00763dda66bc641005608549db886f10e620fc4a18cd726b63ba266bc641080e1aa438786e7125e1b1433695f32bed2a7654e8049007a3a1a54ece9900763d8a547c31b28a106ce54781b30296051c06280c11cf52a3e73b81b386e60e141208465151e2a7480581b3028a051c41d8ebf049e31840bc8cd68367166c2d68465007a13041b9838504822a3c54e900b0296051c6d39371036621cc4a1892f018a03047825371807a4d6c7b14da7807a4dc47b184911b4d4dc601e81f503ce369c2488fed26e23e226d3c27f1b4d2a7680585ad0b363ba47bb8eaf007a13047fa84911a8a07d40f38a9ca6b712446a2502d829e31aa54ecf9b26e240b2547c59b0b5a052c0a493610982119401d8373070a090473b82171d3212446d3827f1a89119e2b2832c88cb0dcc1c282412bf611941b98385048205242d1837b0296119c9ad900b153a2a3c13781a900520ffca6895f72bf23ba43878aa92be23b843aa8ef3101a2ab43fa87e31de21edc77655f9828a02344f954d1a01605144f9808d1dc92a3e8058a8e83c306a40f04a8f951e20ec2d681490b46052c77d81a9005252c620084eaa017402cafc8ee4a6b7119c2328373070a09042d6814906f6166c0a584c107fe00a40d4826f10763bec547900b2bfa3b92805c213042e3dca77dcefb049e092c7cd4efb8b5a168c2cd85a91df609349ad483b8296051c060446788ca0dcc1c282410b5a05241bd859b0296051c7dd8ecf1f7e3d74233821909820ffc01481a904de3e0c547825301823bfa232c373070a09042d681490b36052c41d8fbb1d9e402c7ae821908ce12fc26083ff005206a47c186250c3a297c0f58fb70e7e1192233cf5d043205240a58a9d091a12447d98fab07fe00a430e842108ce3a3a805c373070a0904afd483b86e60e1412095fb06f60dcc1c2824129a220ec136900b0b5a05242cd814b2bfa085ca588a8f00520ffc2608a9d09223e241258f04abfb3b3475f8ec90496085454754b1a016085c1b983850482402c41d837b29a209b452f94d10b5a05242cd814b2bfe085c54782812bf652c4b008029154e1cfc25f95fcac0316b42d1840115521cfc27155fb8292052cafd483ba0160dcc1c2824129a216b42cd84d5097e20ecafe95ff9d9a079c0f78ec929b63b82afec1490296085c54e95f7091a4d847c781e700ed20ee26f84d50292052cafe8217153a57dc24683ff26c23e3c801802900ee19d402c861d03661084437843f107557f626a8149029657f47648215153a57dc1ff8a5f005157f626a81490296069c9b080292bee29d2afdc1c5034e186c0144a9d8292052c54e8a9f005157deafb848d09123b52afbcedd09223fa2aface8703ce3a2aa58d4b103ea07bc7ac54b19ede079c7c9500b86e60e1412094d10292052c7728f97201600a40d38f730426079c52f500b86e60e1412094d11f2e3b942d6859b07fe10042608ff1201600bc33a80592bee3dcc109864903ce2a7c9db848b10de406c97c94b109aa3c4aa68c5ad0292166c0a581a900520ffc30d84c129a23b94afa81c51ee557d61ff8ff10c361a0c1098a9f0916406cafa90290e7e1a9c2388eaaabeb07d453054d18b3616b41ff84c1080257d410a8643153e57ec76a8ed9006a57f4770871d0cce110c0fa94d1124d57f62cd85ad07fe130410a8a9f2bf63b5424495fd1db957ee10a83ff005a12442468fe92bf63fb4afec73f0d7a2aa2afdc21508020ffc7f286430e3a199c0fa892710e224d434955f58c360ffcafd8217153e12440e28f62abe30dcc1c282411dca1a3476787612be257d2afdc1c51d9157d67748ee50c6e0dcc1c282411d9e05241bd814b1d9a09bc1268a8f042a3b240d3936100523b542008ed900b2) (ReplayFast.packedGroup 6 0x406c9b08078a4c71d343259262a6c3003401b86430b5a168c22f846f1ee6138a9adc147028a502a9aac10905e1214e0a4814b10a54b160a4814b0c5218ac014501baa12406c037503b80b6538a80dc5ad0b464ec2755c5ad0b464ec4321496f846656120d9c1b3203625bc2378eaa9077098c41d50298fb20bb266bc65919ad3eee02184ab27ed3b961c28373028a052c05180a7008208f24b7c0791d5506ce2d685a309da25bc2718fbb03663b940218eab08ae52727e6c149029606a403680289f7713b42cd85ad097206cc7dd8ee49f2f4dfc273496f83663b9427685ad0b363e5c4b784b91f774fdc01b8eaa9e473c8c9db4f9789da4d547dd92c51ee716b42d1814b028e030413384e092df06cc772804307fe13b49aa8fbb20163f347b981490296051c03380c1005225bc1338263053a40ec7cb8455205207ac3898a82a6ab3f340d98ee509da0e141b98275268708f4805c5ad028a166c0a580a70142010c25c4fcd83663b9427685ad0292166c0a580411f9a4d848054fcd9f9a13b42d685a309c64b1602d8eaaa01712e49fb4ff1815a138a7e6c0611d553e3e2d1930d09c106ce0d98eaa9e27098c032937f1f9906ce0638f1309da16b42cd8089097e168c02d900b0366099c131903b1f2e138420092c51fe23e3c7b99343289240a29a1c66f0e26111c0f586ae9f1f05240a58f8ea58b018401e934308ae1874210502180d20c6c9b1500b8296051c02d80c09feb1a1421e4fcd8b5a168c76c84e09edf1a4499694369ea305140a393fc9e17117c2704ee18b860e6c3f74edd82361e5c7a84ed980da4dda76ac149028a51ba767c5ad0b46139a764c74b09c13b1e7768ea69d7f22e448e4c4b8c961a9a512c643144a3b3c0618e8f00b63bfa512c0cf019239dc02d8ebe91c304540458ec690a7186c30e80288c87214ca848a2518963b744708643261a03147854ec3888a111c7f24c4b8c86034c3218a2511c24c3480548e19db216b42cd8853144a06a49a184bb0c860e140a48373028a052c7648ec31dba405c4708401005200ec11d807703ea312c0468d449d87214c51281a90b5a05242d1814b1d8600ec7b74ec38c86214c5128ed903524d0c7e6802b007223840698ee11daa111c7614fcd8b5a05242d1814b1edf00a4796c40109c13b261088ff5204206a49a18f2d1d92111c77082131edd3b260d493431e5a05240a58fcd26aa1004014802b0072034c761c1451d923b847748ec30c9207d4394866328ae520449a887108be06d407b8c529db316b442985a31db21382810cedd042601da796d0211da93b6623080789d9b03cc9e54a25a58a3b3451286431e5a034c76c4fc7828a051c7e353558b5a168c2cd85a91db2084c7b352c5944a190c06992c4a68705240a583ff007a00a2962ca250c86402e0668ebe9d9b0dcc1c2900b0476289432181b301a63b327f6c4411fd93f1e4d389eb02ee288a766c4270b5a168c7668ec9258a3b847e384e0a58b079c22294d52a6540b631586daa043084c7b1500ba9f6214a7e9c9d7142a05dc5274f8f834e00ec0144f2d870a0dec0a581470182137c1374a259f1e3b744298643029205142cd85a9029628940f781e703da405c03b8fd3034e4d8401d92c5172e00a47f48f2d20421534295814f141928964298149028a052c0a3900b034e00ec01489ed144a05dc4d4500b9dba214c321838506e608ec03b8213201605240a58a5f14c200a2805c14500723cb40a78c4a9feb00ecafd4fcd884e23827e3c64b0d561cd436a4fc386f60e049b9895f06593e9e3ec8e929eb31cd43694f438292051402282e1020d335e2318cd69e7309bc41d4f358c9653643534f2786a60bb2791d2fb03a53bb674f84431d31381675184471d31335e2a1841c951f09ac7ac48e18b5a168c27048538c86033c73b484380b221fa321c6431f6e3b3c0a388e11086214c7d786671d1e00f401d8fab1eba110c0fb81eb19ae3e9c7c18fb30a8e50dc5478fc7119e3d0c9dd80570aa210b2429c8531d1d210e3218fb711c23b3c4218e8f007a3eac22184472686030c77f48d78292051c2b3812c9087190c7db88e11c0a00ac76785ad028a166c747803d007600e466b8fab1eba3c8c7d984bb286e122c46b8843036a2e8c0778c549c0b18ec31e8fab00923d726d3c6650d2d238647086431f6e06cc4a48fab029605246d3802908023ebc2218cd71d1d369e3218ecf070a0dcc0d3823b1f6e069c7ae81a91f0607ac0a28a9c99af051c23782d49293195423184a9084123867d980d11d9d190e76785ad0292166c0a5864319ae00a41ff84011f563ebc4708fb30976122c220894916212386321896f03661d2c32588e099af06cc325838506e6069c315823b19ae0dcc1c281a7047618ac32181b30c963b3c2d685a306f6166c7d98da71f5612ec24586d70e921cd47e68fbf101a2cdc3fa8fc726e613826d3c1a71eba0dcc0a2838128ee11a479184230a863f0c17882cd029e27e266bc74b0da92a7652f808b13d525be0a4814b2925251e3fa8e4e927f19f43534643927e251c33b8e8f0072190a4a3c94700723a3a4a3c1b3128e51d44a4c4731d1d251e49f86439f7e3c8c7d583730b460dec2cd83810b521f343e987c10fb23f0c2a68fcd101a3f1c7d382ed0a561fd41658e0488cb0be46af41b388ca06cc3218fab127f)) (q (ReplayFast.packedGroup 6 0x12c625884e68a7f011c29f959a94cb0f3c16a498b8dee18ca3cec507023912c6a0f806709c112963d1879c86c30f3ca42430d894a12c42d7430b861a0d8418546e58d521b924b9c45b244924f631b893c92cb172c23c945a924f41c40f3906e91af05240a5944890ff0b340da487b80b24b5a41dd3391f2d1dae03588d68e7325cc0e9472b8a061b72236c0630269104621f86a68473192449340558472015439c920080ab08e420081c3036605145128e8f082210fc22c845d08a63a8c7538e990e5218ec02a8fcd005600fc0208e7f1d0e21ec759865308da24d4a4086951d5e199435593e30ed63ada236d33910e24eac9de8d5080ab114c74c845d1d4e18ec74784591d461ca421f8e8b0cd2130ca258e7b12664be426f80671d1619a421f8e8f0292051c757887f049a01540e884311d060bd409a4411882228940d981e31d1e08e42368ea71c0a133c0648e7a88db2894325867b08da54cc353446d944a003401f804126e63adc7438e7f12be3a0c1b983810fb23a4c7e182e902720bec1638bd6847306cc0a3823908da1cac51281e310751cae23682390366051c39589650c86078c16a8ec32006110c7f44965a0761cae39c93ac88db11b40d98ea70e7253542368ea7047206cc2d685a3279e051c32181e31fda0b5211cc46d038616b42d1843f0e5611ac237873904723edc80389651f26138c2d68f8e92cb25940a5814700b24f8478794930181259602f805b1f264f847874739801a00dc32142398e7206cc0a2814b1d5608e405047399d5610fc0e185ad0b461ce49e781450296028c24180a1042216b42d1859b0b52051c4b2863b124e3d9c03b86672a1a24cc77c941f29a62a3c27049658b5a168c0a38fe51fd23d8c33387290c7a1a544998eff29a6507c7c4826b09c124fe02c9382924f00d499747399eba3eac01a949c8e571cac23681c3028a051c7478e9f1d4e1ce4751872918b91ce63338a25087e118c39c8e9890f7532416692228e7318ec0d984af038605149bb80a70082084474389651aa11cae21f846d03661cac43d8a251d1e3a7c7538e8b00b2249c7dd87391d3252d4757492790f611b451281b308ea195402184b50afe109243dca2510f606ca395c1b30e56017c321887b806e54ca395c707087e11b40e181b3028a289474f8ea70cce1cac7dd84af2a663a64053804128960844743893510e23542395cea71d3e199c0d4843f038606cc0a48145029611d41ff8655008612d40148425015201342a28211047239fc7438031124d11b60d985ad0b4621ec236872b0e6a1382395c87b08e63a3c51281b303863e9c3ec84731d263a1c2368ea306e60e043e987cd1d760bac759872b059235aa43dc1b30c963b2449f8ec90366192ca918ec90366070c1c285a306f60e042d4826f198a262c006804d10f6016c02e8efb189619e43ec9367065615c45324eff9fd203347824ef980ee033477c487b838606cc0a2814b144a3abc74581e3259a3a64af7887b095e21c4054821104723a1c6a8c0350c924eda4c5c1c30366331432181e3131600dc79a95ee931706cc32181e31d92192c0e192c50da612bc4c54cc58b5a168c747948b0b5a168c02d84ea94cb051c6628d5d1aae3b746a8498b9e7229947d78fb31f7e3e0c7d58eff00b211044c54a659e720e141bd826f0c8657bc77d80370292052c5318a6500513b260d987350b5a168c76455ef9d3e3a8c7578e991d161104a7a5533828a052c05094e38d9e028aa6ad377144953463a586d2a75b4eb451253ed803a4fb2a4ec1c3036605140a580a30142120c10882391eba1924997d3bf265e4edaa49c247270719d49c14f35801a190c3a584af08da3cd2a45c4eb1e730e141bd8f38a8eb1d2c6255449834e010401453bd8422120c05353ada6ee06ca493c927277a4fa280dc4831f2f18ec9df445188a212a440741c38366070c7cb901b144a3a3c7538fa703ea3a1a80bc353025d3e5e7cb8a251f4f0104a244f97a0363a3c743901b03e63e9a789d5f51d1d3b3e024896e8387070c0d9483b9dda0b520e1d01b06e60e0441d8ecf202e195c4b78233008a070c17687cd24c63c4c7cb52639d4e3a2c0f88e929f2f16b441d901712de00342d18f96a02f3b3c41d901b0b5a168c7a18f131d26405c753946f08ba138a7a1ce871d1607a47494ecf9076406c76787d91e853b3e2d6859b0296051c4b782330082003402484bb0c2e1cec7a8829f01823b3a7a1c5ad0b4625b47898f970b4616b49d6896c9dab011c76a496da9163a9a2b5c56b12d920ee931846308da1d4c80d8149028a166c2d481471d4e3a6441d8e8b03e207ac7498e870cae25bc1198f432bde010400681c3055639fc2a68eb31cee0d440a7852b02564ebc5b9483ba4c6406c41d800d00ca4ddc73d80c31ced20ee22c85ad0b4620ec9bf84eaa4c7498ca3a548b9d1607ac7435263828e0b54931901b1d4e1a3c3a98145028e4e4aa3ac14705aa51d43a9901b1d261f6476384a90caa10742be8516a8eb1d4c80d837306f60cd4a3a896f0466012415583ef0fa63b1aa3ad01b202e3a9ca378e8703d23a2a80bc1f71d0d3fb67f69016a8df1d3433e8c4aa8a3098c27554498cae08e40e253cb828a051c9d8d3b1147606444f453b182f206144ff5377895e4fda9b8c145028e4d86508817914953fb67f69006a037) (q (ReplayFast.packedGroup 6 0x50d47e156958bd6525ab49c3b1077238a2925c1f724955a4686690b503ee4352ab9c82d2bd54e1e27c828707721b84ab95283a506360414a8e468f470de40d593870f455a3ea5484eaad1b5a3487347018e0223541365377a6ee360413f8dd8ad1b42dc0f590caad171094a8a8043047558b61d181b92c595a261e083eead0f1a0c3825685802e4d8ab41c27f052a37a2b40c093010d59fe0349478acfb50b4a3c443388661392b3dc5070ec559e6290879f0f0a5352b3bc6c90d671acc31956758f2e0464858567381561efc96656718b323eeab37c443222559b61578328a6e701749b9566b89f21262b34c27f0396432ab33d0ed21de1f8c87456658bd6598aa71d4e30475598e2c4806325d959861d180ff01320562b2fc06f12a200e40ac4171828e05c40b6565da85a05b2b2dce911d2a07e475456598b26165c27540c7a0e6417406390e4acaf07dc7c95655850e09fc6cf5653886259462f184e0ac3f587c86e5075a0de41d40fb907cac9f016c037964d801e03024c5c5270b5d1e8e2f487a313162032b25c6e12c231af427c895927321cbc2e8835d12aa4bb44489610ac930b6c1c5564786824962b22c3a3037203fc174564383960d048665641855e1e9c195563f80ba04c2b1ec8ab06155606ac0958890135644ae58808ac770044098563983b609bab1bc05f11a958d69b195bd00d205b2997c341265e44027d7c649006a3ebab19c7a71cf558c62eb8f82ac5f0a749a3c205268d4c161e593048ddf1b34377534787964d1ab16c09904750c1e44888a704ae1fd4183562b8f5604a419656298de23edab13c1130b114b162e692c4ac435644b10548d92525232a63c069298d58960069362ac47027c2e7811cac4321e4ade84e4ac3f43240f59134ac0f4edc616442b855e57d421587df2c0d587608c87970615586e453889125da1624056811304aa0d9c1825619903e52d2b0ad6150261585eb0b8349067e35dab0bcbf3067a2e9ab0ac2b101ba0ba2b09c2b105d55846056825aac1f1bc49b353478dea4d1ab06c78f1d3d57ce44684f32be5582e1bb82b12c1350b49765607855e10ac1e287e11fc94cbe9979258841b0834359560586f2090aaf5c6f12bd5580e3ad9258ac0313cc2048496abff1bd42838764abfb17ac37a80bf292d57ee0d69492abf31bcc055459f8b26167aafbc7e104120e2aafac3a303761e2417555f38812231424b55f18bc6525a17fc2ff04ad575640887a72ba91ebe04f87aeabdf0a8c3b1542d817650b2af5c5e9101902de05e80b6ab6f05241589304861f09541b3830eaa4302e4a90422381fe088a8d7d1af2b7a491aa0fd41f001a506aad4c7690ad54cd699a86c4ab4303e407f80288827172c20955838a56515aab3d5e90b11558614182971bd152ae01f94aaaab71a0caaac06926f154ce612811b1721548e1bf837105d554860598028a963100ca58550d8b124c5c098550197e6388c08b8cfea9ab0acc3ba456b8ad63ce2a64c2eb05da01140e254bb95422a9431954b596a22d4c319549d8d7e37029c3c2b30f0a4e1aa4ac5bf0b8632b2359c47f0d65524e1588028a91704c40358474a9131e243ed54859e4e38eaa3dc6a50eb91ebe2e781608f5b1ebc3d6546d81f200a2a35c293051e3522032c26f00ca09c2805c59b0b5a402c25f53e182ba4f840af545585060a3c6d454498082536aa03c041285d019603288d4a7c300fc05253bd82be057401f941aa76f209470253ad85660e2a7e6cfcd05e13cb62018f2ca5af0e8c96b53ab92664eec91e539f808610929c1c01f02614dde14982831ab14dce02d8360a65f017c9b15319a0861622209c41309714ba614b828f1b914b5e11e92d385ae0e2a966c5ed079e4d9a962c10302c11bfe37f8632a5070a4c14b8d9e8f5b1eb431952378a161d82755c5cd1d553f0e3618fc2a447140c9cf51db874e027c120503b878e0e2a803c04123b53c9e1d28f26a0071af427c92e91fd13fb62d284b89fd31af4ab34fe58c661ea40ed832a9f9b0dfc12147798ef224aa3d4c7a10f5218ca7e1c08f04413efe37486ed0c65150615785409f770e940ae4fb78a161d92377c3a3053a06ec102823c8dd71bac37786329f670ee4a034faf89fa548243dc44510f53eae0a295ea9f271924a364f8f888a51ea357c4470d5d130e22384c29f13110ca3546d9801e1b62751c78b1d453e0e1dc95a09d0711e47414da78ba64c4249ec663127921fe31c8da68c8f191c43f4ecd872a3b327b3c1f52a010c4607183109d3f176c74f4e99876a3a62745c5dd1d151e8e2f487a2951f171c547497380c225ca7b1c03525053d762dd95a888ab19ec22a4f398066532279ac3992b6d3c9e2e6955a9e1f011ca5d4f0583de5152496c05712593bfe1e093da9df71c3c336824f0d521b9a48dc145123523360a388cc9df317ac7434ec980924b4a761c06d26313ace02492369d5f203c0f1823a9d5705740af807d26893a9e08081609d470abc0818f269d3f0eec3fe4e998bae5552747c5df0792202a745c4790a0a139a743c3cb017e05d2741d48909751fee3d3832c8b1b04a4a4a42ffa5ca1ffc3fd858d05fe22e2662c2d5079e331273fc5e1106e17fa73dc5ed079e202a702c6f10155331697682d498bb09bc138807d2b05312e1d1956105d51e8e37e87a3100d2a3e23c8505097d) (ReplayFast.packedGroup 6 0x17acb13425d81be0b041cf83ef077a0f041d483f304ea556412e52f3a5e60962956c8131ba65a0c70f425d90265dc4bbd940b2dae1b840e592df04ba0d045c88c170bb655d212ec81304ba564492c4d13a86a087a06fc2c11a26502c1d094190732204cbb98291066a0d54b6b97752ee20efc06f92ad06ae2f8a956c17f06ae33ca06fd4190d7e204c14883b52ef60e64a058145057a0ab40d892ad28b62e440a18d1d03fa0e2cb698c252efa173c48d896501be0572bbec617182e490c047943d231d5b4e08d95b0a8b70ab40a2817f2e525cdc6988d2b0b9a516c4b296d2aef72e9c0bf8cd0aee7204c1cc940b07420fbc1f983bd077e09d4b6b97752ee333a40bf8bd0adaf33fc0bf8bf29a270b04bb983c11a265ddc1ce977107e1344ebbc976b10265b5c15e97711a255de65d3818b18b55dde5f1818b19095dd637086bf03fe073c44289552b720344397576b977a062c638559398f6062c5e84de99922062c5f94311855a0ce42ed83b90f2e046cac4959302cd0b061609559073e505461583c103160fc41f78cbf06220d5c7044311866a0f046f49655073e367c1ca83551c4e072c156976b113a0c440af81590b9a03acae18e6486232d4c5a8809901265b4418895678bce559a188cde91b3e389c0e581470bd6162497696632b7a0c44746823485835054615818b2ee632fa15fc141057e0b040a847af874e1ebabb9d2312ee34cfc1524ea78b9a0e9c04c8ea6aedf0f04820576d83d64482b6dc3b52db55cce0779732aed70ee42f5961aadf7549c67c943d1d66551cb7d4d1383621afc68957698f5604b2b96c3bd2e595d9e1c791b8aecb0e3c3f757638086506aab2d5650fd55d8629085aeaebf1734a2d575d8a4603a41c185aea7871a149e1575b81e64c4abacc1ff072220f2918c3a12461476e36791daaeaf11bca4f47eb872a1fc2161c00f003e043210ec97d0fd6243441e82c304395bae6dc8e47271a39246ec82a72d695276b7586bd29395baeb758dc8aeab17ac0a2931d0b9e246c23c93172d995d4e26a811caea31354406574f89aa4d42ba6c6570da55d2e010801b01815d263d39366abab0f24aea574786760c22ba2c8292ad15c7e2e585af094e1532167d71f059d5d0e2f486330f5a1bf49b35741856e0caa4bcc59312f15cfe22d80708a4b14943ba540d876a5b6c3cb811928195cf63de87c90ee957b61e580bf2bd95cee00f801101455ce600f80a2ae6f1dfc2dd80f32b295b6e2eb96daae6b1d9c26a875eae6703cc6595731872a3fa2b97c4d502d95586ab082871c8d5cb61aa83ecae571af49c35729823256c245ec2b506590b4616888bcae4f02ac1339350ae4b19ec319572386de0cb2a78c5eb058f0db497642c1858e0b04a78821a857f0e4415f5721875a0ee4724571f913e22f2b8ed6931ba60ed46f5485f87921e9c358c82910150d9e0a387dd079e17b49a880ab2bae1624b31813101c60e2c134c2690d610afe42c885f1172222c1b382bf043556c61da8797281a3a62420c0ed01ea2102416c82d1c09097e11e80410ca2071a0b5c25f02d54ab68228cf91f01097640986e12559096612e836304b11e1e09295b08f0703dcae146f98f0e1e0c37c571b8dea59eab8cc039020d5c5eae5959126cd49060249240ae2b0a7c1df83ecae275c4c6f783431c295c4e19c833d1be95c461df829b07d95c3e008801900dd5a0e27c95a2a9ff0104a7f5655acaa5a0c6ac570d8042004c051570b808200fc17446ff88721a2a37cc6f90dfd58eeb80963b01495c261c68220ae0f00340845705a7425b7ab81c2ed008a0baab80c017001a0292b7fc023002a0282b7cd35107965be41f856fd9d323092b7dc5cb098216942a656f984ce02aab7bc03d09795bd6b6f803b05d15ae624b954b2b69585eb0b8e152d723002b47d68f04e55bce37a9496ade33af438c8eacaddf07c486e56ed9d6a1f8c75656eb8d86397ab74c20b012a11f2974d2e91b720a4472356e78232045469846538ca61b52b72c28b1b015b8e57f881716a95b860d581a904dd54a62f29366a58b0e9496281032a515b7e17496bf03895b7632b86d4adb71e5c4004fe5855e1e243c28fe4a8fb1f84a3e56d9824a04840144701817e3be4380806904d94eb63ef93acadaf5b5c6a482911b3d5b5e14582951b911c063808270a6bf172c9af56d58b2e5b4e24093e08d63020c35856d1a08201744a85373a6e601c2111c5cf074a088ab67c5230b5d5b362f593152c1151b679383a5028a173c48d86d928da3eeab65c1a7035a0baab64c06b0db958ae1e3962aad8f175c3cb8e990a320464ad356c5828a4c542e78b2eaa535afca9482e8ad8702b436f95f0ad8356d4a1a96aead7f0ba432d82ecad7b0f1c195560b8bd6582ab5dc3a501fe0bbc0208158ad730d046c056b58dc25ad4a119288ad6f01ac09856b58d7e1b84942932b25115aae1cc8221286a1fc281dc2af20755156a2a96ab1bb15ace175838b035e07f410e56b18b7e1af43f8436b90da0daab57c08f0d86087ab56c1ff1e695aae141827b1b715a662e0808d270d0bfeb4c87ee839f0ee444882fe839b073c0e6800aad53018c09556a781fa0bb2ab9c3c32ae55a960ff821aad4720a4b1956a1808650bab4fc2a507d55a761e092ecad37172c25c56998b0a1ffab4bc7890f0a3efa79ac3991e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x88cbb8c7c92dd55dae41987d72aea54de40880bf016a02ec3e493ff2d765bac0ce95368d671a7435187c70e9253240d6837f0d655c8635a8054ae27029ca9a558989f65622b6bc80f083a485432c82ee8c9b193432882eaad1706640c98b62a9e75c4c20f54ab8c9e108a71ccca1011a38e232ac50b2dae504c41986a50fae1f2423a9721074619543a8829d1f9a53cc23c84bf09c208c42f582ef278252aaa79c3ff2a2a1094175861d056250b4aba4fcd80923f3232ac3a30ec253cc32a968b2a2a548ab90d6d70a161a9423a87c90fae20cc76482ef008e5dacb9082a2aed71d8432a842508f213842f59574aecf417c86f80d321e95c9e52f828f14d55c8605f9574ae3b06640c38b7cae270e9407f804302b154d6a9a80d101aa4172b7cd6f903de07e486656f9a1aa07b487b56d790665b5a4c5c2b113155b5eb6b93fe93170e0c159898aadaf019c20096d710661f5c3e496eb016a55d2b75c3a52bf60bb417581a72b415b9e2e784b8adaf1f5cb69c7c92d755b4640782eead8b0234619502d8c3a40b2a9ec6572a79003e007800d01815ad60ce819318a15a46b48829304fe3752b48cd55050635eab41c5e9259a0f3c2b78588aac70e8cab156558caa10729cfc655273d59367728642ac970184b1fc03b00e558d6047808b187d4b4e01d95aa85bb0b7496951918fba0abc8c8561bac36589c85c81eb2d21589eb0d81f12d21586e86090f703d25a427e6c3a30086011c7e6560986fe0dc417855c3a196439c0f890de9b4b10f431085269a7b34f46d255b9874a0514a49d31d29260e2a6d2cda504fe09ec6a04da59b4a0a2c6a955b18d9e141cb115593833a061c664558989ee361aac0c3b12b1155d62f79404aac30a0c1498b989a7b0a3c14182931a79553e2e98552a707005c9c15537956a2a64ae38af6aa0306644df53258bb2046c0b34887ab72221c7c152e786da202a8f2c27723c94ab64098f82a3cb07fc12b51df9d9233e4a1e84bc912b225462d4e5b9b3e0d1c615489599a205dc5d3480986aa0fca11ac235246109a67c193251fd108a699287ee81bf09a4a02889501be0e841e18ce304510bcea1e954702b108a606f83c3112a0e841f880df07864cf495687dd112a0e842f4880b23be0a9496f822901be202413495d705e61e8cbbd96d72ee2505472d81cb0d7a4792114c14529be08a40ac92e707151e8e3d19500aa6711e428184b8a71b5d2c9c68632a5ef016cb268070a5073acc0e48657097111b69e0846c8f475b9ca994367ae2635dc6b483371b0109a606f83cf2bae58cc3ee88950bda02ac36f826924624a0ca9b85892cc605143b8940d01c6037497b83a506ce0e2c0ac87a304561e2417852f7ac2e0d6486f426984d24bdaa9bd6c516a62c0cbb38b53103e2c0a3b8c3cf2c660c8eaeb8130863f0c8c3b8426981be22541d0968906ae08d673d83a12d120f3c2f68589063e598c9a880ab028a1f743b8838b04d208d40ac95d726d1225644a8110aa6b418c06790e4a8b743d4068905ea5ef4bdc06f4de99422064457f4895912a037c1e1839f07de55641f882751bd150663bf80f7212d37a619a835506ae5ddc6f4959328165de415683b1039639ec05593510f1e1b7c0569580a81b5c3cb1f53c1803e0064060538da7da008c06052f7ae4e0aa2974c1ad004a006c09683328ee3038c3b852adabba037a3b8c77105753a9e1568393028207fca9b48958222502c06f83c31cf602ac2f693512cc61624bb58ea705225de498688952df25c9c1ce83f3063e575c3e1813100220704037968c912b3a9cbb580df078617b42c4811326a202b4ac982a5112a0fc41ce9776912b0a441cc80ab0dbe39ec3c781ff2c6637a415683b12a6a096c0a0889516ee22acba34ea7997e062c61540df81be3a9c724819718593a9e06f8e6f1d4e4ab4aac8deb050e0e84616817f1a7248c4b448da1066a0f0473792df1cc21af46f583a106aa0d5c714971d1c16072c1ca82ad25d2057c0ac85930b9a03acb0d8e67113a570a974c2372da258d486b52ad81be30b40bf8d39267e3a9c15292309d4f037c660818b18592cae1c98b2a9a1b06c46c04b2b8b7a553a464c8c90322061462248c9993a05e468642c1a5ee3a6206fc0df280a0b0475388c9050e4cfc97448c981be044446492df165650149c6933f0d7a16fc27c92e92e3a1b849564ea78582037c08888c925be2caca02938d078e4cfca0292e92ac23a9a974cdd9032e2f42753d7212c952cae71a8197182d232606f9405267e037c974938d2dd60a9c0cb8bbd2d6a2f42160c0df1c8e065c615425d871e0cdc7ae88c92781037e12e80df2ab20b045958ea72e3a502c96f88132ee2396c370828709f216fc35e92ada70e46e439780c306ba4bc2753c81306a25dc4a0596550dc20ee496f8e5b09f21af48dc8959072a176c6794e5b9a4605fc60b4b2b8582097406f9559073e0f041f8827506aa503496f971d07820cd41cf8b2b1cb60d5c6e74e5b8782204cb2583571bfd2cae96f8813072a4ab41568b2b17a22af455d97372e5237946f38ea701f6179cb044b2b855a4b7c409964b182e2cac59797371cb617ac75380fb2c115036b8e881307820cd46f495932ef21b840e5940d055a0d5cbbb540da81a179c2c492ed022602b418288ad04b15036a0c818b281a32e2a0ccc252b62) (ReplayFast.packedGroup 6 0x4eae1189448925f19d49f341b7892200bc0db892e97530cf419f8ba8a73f434c0f490f4988f064c62353479c1a1dfc7344e5b9cb63822992d0c321f207a486b52c5ab5613aa955d68905a9466e955924303d24992897c0192e0d44661ce977707dd43ae1e09566a0fb0ef41aa83eaa0f317240b05077855a5ca2839c1ff281e3e0a48bcf5d0efe245a77dc3bb02cd3a8e1a99640898707bc26146d9828a1b6262ec3b326491bee1d096888c8f16dca4a4525874a3a8a018c0310c8d0ae615c8524841b1bec1064c4b870a015435a837304810a0614095c494db5b8462e49e980c6466a491c14505c259c416e484d874a5684afd82f08f0f1e1c4f4818f13491e1e0be8183133d1a263448b7d031e30c239ec56705651bfe30d86290db51a260be818316c518fe175854b05d116961cc87ec8b3b0db419644358a860bb2219c0c7018a033483142db8b4216ac27342c781a6414a159c06b0879066e00b800d014103f63448632801300244199574816312d49cf4009833617ac16383a300121cdc3a186f50dda1ba43a2956301fa0acc3eb87c90f7a15dc62580b10376167427194d5080618ca159c0fd00121d1416383a30e6e558c3a1873d0bd6066c2f787d705661b742ce84e32dae100c3e487bd2cee53547df42b38e8a0e8c39b956308025a5c62581bb1f7e59e42c140fd8afe00243a287430e7a1cdc16385eb03361f5c3e487bd01fa1b74bb840fd989606e40dd83a32ac6100421a80fd1f7e0b6c292810900524fc4049824081fb0e8cab18c4b05da06eca9b4009858e0e8c2f5819b0bde52c4a4b87c90fa61f5c3de96cb00121d443ad84e709ca1694a6a80fd056615dcac996b485673f342c196772da903f6272843308a659dc9624009858e0e8c3e487d72d9617ac0cd94b10bde4d1c15980090e9e1b3427296d50162160a004c19b0bd60b1c159934707461f243eb96cb0f7a1f4ca4b94b1189606ec0048577016213ac2d296b529aa03f4962967f0d1502c653695930f0e0bb41bb82b12da100260cd85eb292e0b1c15987c90fae312c40781bb0fa61d84276934707465b2c3de88332962058c41288110e0e17bc2db971309d61694a6a92c50cc202c431f800929161bfc2ea85f31246239c42691092216112c83b86371df6252e4a58692909b18ec2218693222e446483c89330d5220fca70463f833a35ea058d073001202c40fc948a816343c422190f28013439c8999131225e41f4883912d222a093c3b4863f0d520fdc0298efb129a254c495884d001202c2839d69120e6439c87590e921c64eac49e571387465b2c2f594b12daa160a159c3a30f921f5cb6587d32962142c21984e70ec21b242d282b32e795b56b3c8439258959de3c496769f9b3f3420f56778376197a962c633041259da8adc19d03322e7a3c3c2af078e1e1cb3646ff9aba0a0c6c242c78bd6066c16386ff258a1d0c3a2878b0fae5b5436e85630b3a456c0819712adab15dc2f5944300d605ba962c6ff058e17ac0cd949710661e2c2bb87d30fae4b1427584e52d6a1d6c08180fd28f201a4bbf52c58fae1f4c16385770f1620cc0cd85eb292e1bfc76195932d6a139c3ad977f074a4b14751976b06ee5b46b5b816cad6b16942cb915aab2703f40359478a917438422190e2a2b75b442a649778c2a10f237fc57f058d03f607e933b28f10b1e2f5819b058e1d3c39b84e7292e11fc3eb87c90db6195cbc042c7833617ac163969d0d674cfc15142c7aef20b1c28585070eaa1d0c0cd85ef0f7a160c99f858d0d6621e4a6393628d670e942f586ff28f25b548ad84ea858f20cc3eb819b29160b1c3b089770dda564cbbf42c78bd60b1c359548ba9161f5c2f5819b0bde0e943e492ed28f25aec1bb97772992069c2c1861b2bd2159c24084e28d671a8c3e3873d299252c415986b2a91720cc3eb819b0d4a1d844bb86ed2b26570ca4596b4af034bb4bbbc37706da0baaa45c6a50fae17ac0cd83a50f9215ec97694792d760ddc1e396df05d603e4764948aab275644af19378aa6f0acc7df4a6d90f216347614655803e0044052419b9066066a16bc0e10211066e32a87450e7a0b5c98695c32d6a19543a282d70e7a54dc98695c30e6e0e8cab1819b2d2e564c05a80bb14d95dc623a87c92a2a312aab1c1a72eed0b5ea9b86550e8a1ba437687370f7e1f2c9ff957507460b5c1bc823d034e06ec1708fbb0b2a53543199501833a540216bd661028a0e8c16b823d047e558c1c381ab01f20554b665537906655d441987d70caa1d1426d87430e7a1cdc05a80bb2a6e5dc4986977fab865ad2bb8c2232dce0ffcbb8553790661f5ca9b577d88025c2e2d085ab09c123661ce88d8ad4f5c2ca17410587465a9c17582ef035a0414b0556a7874602ec05a81a7037250b4afd96a68cab1954793977990664ffabb5c011056203f4b6f503b828e40ea32ac8332aea19543ad977894db5984b7549a9aa0608c425e4655906655d441993ff2ed61f5cbbc87550caa02ec05a80bf106617bcb3085830f925794b7595bd0337570c4d4819b14d95de605d80b50bd61f5c419976b1e5a4ffcb309770ae1b1f241765465ae1a08ea16bc3a305ae0b847dd81590b325192b7cd5a102b9570eb7c95c2aeef06ac11e57758086028abb9c6570db55dae41995752ed6141c41985eb016a02ec79687d727fe)) (q (ReplayFast.packedGroup 6 0x1aa44cc8b5f16961e44a46470b8fea1c2c5af475f94de1a7431946a18ebe194435089530e965ad42818e910ca2040c1c3837d0fba258485f8eb11d1a09bc1268d551bbe37740f688131d2a1f5475e46a18d421d7e32884270b561684238896125a613aa350c7cd0fa65e0a207c6a10c65074e3fa8eb0820710fc20781030ca21d7c40781d311921f4c75e89531d5a1f8c3e68eb492a71f84a6848c99d4a110474d41d3881e074c750475f82061d7c920843f2a0651dc464475f887e040c328894d12c22574207838706fa1d7c28985fd217e1f6475e8e8d04de254a3afc1030fa60df41ba895d07e21d7a4b0c6772a5525764a685ab0b325ad49d584c092a73ac47488e950e2e07b4228494d8b56166425d8fa7097123261ba83830f1640a2081c103081e3aa2081c1d3081e041421f880f2a0615f408141059d42110c74d410383a6103c38985ab06ea0df42cc875f02064b7ca05810507de0fc4119823109820d5c92041058b420df4976843f119225341ff92412a060d5c3c58104929b16ac1ba837d0b3213043eb8945ad6a0faa464c37506fa08c4a5241038ebe074c20787130b5616841be85991d92040c46484c1280e2456976940a91931f841ba837d2d6a5b74420c74f07e1040e20781d30ebe1c4c21f83750b420df42cc85a7034e05740af891b012a0bcc1708103038a03e41f583ef0b06186c014875b0f7a43ac2b880691d1a2104b8e81f11d292106a0a868f2ef51d7e1ba85a106fa16640d3811102ba4b7c0af891b012a0bcc0e280f90c3600a4b3194048e274f547524613885e203a308d0091fde110480c41d3887e592c0e9460f870e0dd40e081c70cae0902228c24d1ab510be2d585991d9e4f9c25f41dd8d521c2436241d79fe65ad47d641d383a65c4c21f8ea91d364904a8181d70c721e2c75a41d783a63a6c9be86811d62069c32e80fd1d1a10fca818529101e120c3309241057a3b2410897131d52184c307861103ae3a9438985431d6a1e044b093f5128624d4362842e83af184c30881d31d364df43408eb1034e197407e8e8d087e540c294866124820af476497131d520e1c1ba845103ba075c120894512825b2c4b189350d2607c43c08e9505c63ad2309c1a703a63a6c32e80fd1d1a06849be86811d62168420085990fc216ac1c493c31d72198421f95032e263aa43098ea508a2075c75689430d5224543b485431d69184e0d0843f2a0614a49be866124820af438985431d6a1da43c0895d27ea24a449a86a9085f1a4c75681ef1d9e3a420ebd37d0d023ac440784831d92084432e97131d520e1c1ba845103ba090475696cb25c1074e0d387df0fc210040eb86330d0219842d085990b560e249e180fd2f02111c31d83f7087e592c7528e8d1d723ac42678e7d04a601440e98e910e2a07bca268f0483a70684b6596b51d5a1aa4373894d12a624ac217876903a63ad40f887d11d29075ebc08447087e013cb258ea4809f196c32b863b07ee0df41c184cf009e0134035806d00c23a147468ead1d6a39f433484cd1d621aa412981d71d721f14194969083af06843b483030c2610bc0eb404f8c2a133c32d86570c760fdc20385ab06ea16642d3843d099a1d7c01d8045008206fc7568eb51cfa3ac4740854d02c239e4260873d0aca198c354852b092201ec7428eb9195237f4593804f0ed22104309475f899a133c32b964b1d5a39f475887090ebe030c73c475f8c2a133c21e964b1cfa1cf4742837d0b4205d426683752f0a141c28681650ebe029c46482312a6e52963eb83ea8ebf185421e85650e7a195c1ba859902ba3ae4742971306fa0e0c3af8e95065a52923afc2e1038208c43eb875eaf0b15e4a0a5783adda3af2bc0d713087e592c7545713834e1944b8956918fbe1f74342969088cf52a42338ec2aeff4cb479c55839fae3f447ef8f290e36560aac9d0311fde40cc79887692b255de620080dd005216841be8567284a02d497640fd8fc21f7c20080fcae7b00bc7cb45698ad25cf2bb8c057266d5dae35c8003125510d6a81854508695cf63ef87dd0d0e0c9c3d95505808a5412b94c4431e714e8e024838706ea4e8ab92c63b0fbe0b8c32d878d0a5252dcb8ad32d2a5d4e8e9d1894904815c4e3f087df08025c92b83c0410462506ab5ac7532d695b563f087dd0e0a091c49f56d189224efab5ac7e12d695b2e3f087070e123ab4b5ac2332db95a5e2668eb0ad2315943d948758c6e21d2b44c2f906063d12b3fc2f71ea5578680984431ff92326af088c8acef59dc22284471fcd59de80284431fd5533e7c880592009532e22f856726014df63f087df034e0ffc32e86329f3f1f841c3837d0fba3e7c7c38fd10cd25204a258fdd0e0e1ca4340870526963f527cfc4010fc21f7c0d38f9f0c66198434094cf26fa3fdaa18d03d29023fca7cfc6570cb6532c3348f991f3e1c74a1854cb83aa532c81f5671ace23c2477e88431e3159c69dd92f91e0a3e7491e8f8ca5f718ec31c8ff89aa34bec6a8564183de016439c563f80be58faafdc83306ae5c52a19c63b088650caae2c3a102b1564e165856a8e7319a439c55678b8e511aa9bc39f05420fc2a7fc58905a91ac61e186b0a9c317841e08588a6b311e49ac54d588de4892a4ac0410462071430a9554a9170b8ca7f544987020dec194540f83d2494a9f3c2311d91) (q (ReplayFast.packedGroup 6 0x74e46d965b0eb61d1c0e98ebc8e173d1442b8e9480af040c3ee80570a16364202bc1030ce21c1ca258933277624b446d870b0fea3af433887070206512c49993bb125a1c2c3fb87f511b613b41fc874f0bfa015a46dc1030b420df43f2c46f0e41015e081944b126a18ec3ee8e711d5a015c3e48eb48e171c2c3f2874311b51f967aa88571d791c2e081837506fa2044385881707de35ea385c81106ea0df43ee851508de51044ae83ed0e8e3ac2303c0050d42040c1ba837d1fde3f4430390010fca1c2c3fa8ff70e8e0fb47d683d51af614544aec8151b011c2e7f78fd10fca040c38547e583e23a6c7c5846f2c7d1c2e3ee8d910d2f11bc74d46078d423fbc002867102061d3c3ad8ff31f5a07540ebc933277624b47a388571d35015e35487691256068c0d28a8714f61fe43f240058ce2040c00281d70c0e015c7fb87c90fae4bec7e8870b12c64c347d681f90d2d015e0eb87d70c0e015c0eb800502060dd41be87dd12ba3ac42fe883907d6258c74a863b085a3a324aec1030b420df4390c85729fd181e02b81d70f1e1a8421381030b420df41c185a70fae3f5c75488571e9615c419694c480af1a842378ea903ae1f5c23780050d42181c02b8e9a8d2f1a5c49993bb164d015e7588963261a596c02b8f888c0f075c3e492fb0fae11bc08186068e173e2c2168fd08c0f3a3474a842d80b210320ebc0050d4210b40eb8fef205e181c3908fb90e1640ac4ae81030b5616643ee88130d7e1af46df8e4f046213024aec10306ea0df43ee8e59102e1f8c71790310fa20fba390c6a11fde181c81581030fc21f7c390895d1f2a1c2c59093e30fc6196c818495d8e421a84081895d0e16363a4aec1ed1fae1f443f190308c0f040c3f08fa70cae1b4c7718483005e181c4cc93be8c0f040c32290310fa23f5c303895c9333040c46793bb125a25767a5872790ae3aa20ebc42d000a19c408187e103ae3fdc31d8999207a3e9c32b96b50da63bac7e08483005e1c9c4ae49998c7619c408187190d2224cc9dd892d11b73d3c42b8eb083af19c408184d5164e236c46f9339127626640eb87270d2218dc54541d789aa2c9c46f893b0ce2040c0eb86910e3254244a9499982061f847d386572d6a1b4c4cc84830e4e3b44b9e8fac80af015c58e4b27820624b499b8b1d80a639f442b8ef695173c547f980530c7653924ccc1030fc21f747d386570da64d342818e59102a39524b1c7e10fba0994b4349539d5a5ad474841d78c7618dc0eb4857807611bc9d9442daa123af209fd0431d79001631a8005027e1c5438487111f9e5ad4822413f8d4204fc30a8635000a19c43c781030b321f742d3842d25f61f6c348893526721a2c2a688570fea39647348581185e39bc4108e4b06ae38349a380f31e6d215e82790012e523cf2345c045257510b621386a1027e185431a80050f1e1b7c345867102061f84a8d87d1085a400479e863b00661a4449a893326724eec9df892d09063d543698069208a124477a94d51d7910b6081837506fa1f743fa8e590b0239bc41083ef1c95001640886350f1e1b7c3508427027e1a2c33884ed020616ac2d0837d0b321f742fe87c910721f5c97d8857085a25143488933277624b491e80051caa39642db87f70be624744328efb1a365a742c482630a2e5254260400588de3ab4354867125f61a4449983f91d6a1da40028928928b0dd41be83ea885b1c2421646358d4218d242bc37506fa2512385c46f1d5104fe35081030fc21f7c3ee81a7027e18cc9f688570fa2254c3e490370fea1c2c5928a8b205611bcb5a965a92a719c41fc81030fba258c31b895292c71f44350896312d300543c84857834e1f7c3f08633002a071c9f686710d420fe408187dd10ae4bec4a989690f22258e75696b512c525a63ee810307f219c497d8953057a0b844b48b2116be11bc3fa87d71d7925a6081842d0e2a5ad47928fad2b523f124a9c70912a615ec5904963acb62a1438a8e9090af0054754879188de01d209fc6a10cae04fc21687090c6b5424754442d8d4240ac38a8fbd2a125b2a09fc6a10cb6195c30d86350ce2040c1ba8599034e04fc8158ff3207e1a4449a893326724eecb94892d247a3ccc7a68f15008a0374031802900fa3b9c01794b70a5206fe0af93a0827f1a8432d86350ce20fe408186a9027e3fbc7fc86910ed224d4499892b2776068458e8a81125a48f47c5846f1e8e3c1c8ce955504c6596a09fc6a90d42196c30d86350ce21e3c276842707f2040c1ba85a10fba0e0c2d381a70f22153c2b8813f102217f43eb857b0aee2c7472c8e511caa1fdc2dd85f3123e25f47ae8dfb037e06ecb5f97051b7a1b0c2d28e4d0ef21b6446d95a1009a10b209fc1130f1e1f742bd85770af21f6c72c8e511caa303c19a87f70fea16ec2f9904f124214ac42b813e8f231aa432d861b0c6a19c43c786a109da0fe408181a70f2239d4818876912c61fdc3fc87f5206e17f43eb8fd72b2601144b488db1256068c0d28b4f0fcb1f943f38ebf0be525a63c7837d070624b491e8f4b1e22018c06e9425026254849bc832a92c71da43ee8b5b1b4624ac3f18c2f12d240dc3cc87d706823f5a3c8c6a90ce20fe43ee869112660014494876913321e444b18e589333394c4b1c46f1d690016338869112664eec002933692bb46649df49538e12) (ReplayFast.packedGroup 6 0x69c372804d0e1a1c8c7fb8fad0cee258cb6a8f8a809b1a94542840e806700144a681030fc21f7c0d381d300661944026848910ae361a026c03303a600143e68843204500ce0e9804d006603ac002894d020616642d3842d0cb6153435b86670e16408c2958d930d7a515a385d1a1265a2a1a35bd019206212242958d92885b074c320804d006600144a683f902061f843ef87dd034e1c2c2169019091229d45388d99277e365c35b8633119e1c3433092f9205e24a49f1867f1f2a40cc3c99238885b1c2c0e98005129a10b4244871b1b2d10b60e98641000a040c21690071dbe2a2c390442d8cce1c2c0e9804d000a040c1ba837d0fba3ed438e8d8f28ae14ac81187d10f9216041f6842d204d1c2e0e986410d6a0134019800502061c1c39286670d2a1c2ca2b8935200e14ac99c876723421f2481147258e0e074c320804d006600144a6842702061f7c0d390190912361c53a93bf08ea234c01d8943038a08449708fbf205d1c2e32086670d2a24d499c91a10e423b7a0e9c04d000a253408187e106ea0df43ee81a703a6407432b86db0da608cc3838fb50dca406433394570a56408c3e887c90e4e3f521eac3d5204d1b963f087df0d3a1a94537863283a70134002894d0206074c3928b1d164e29ec2958d8914ee2d2c81586e50e152d2e3f087df034e3e9c32b8ee30c661a7c3694b2781d60dd42cc8089091605846c98c5501e22e8a58ec04d000a253439281031f1e50ccbbf8a7a8e4b040c1ba837d0fba196c3e887c90f9a2c747c78b271fb23b9c82290070e4a3ef2593c1030fc20dd41be87dd1f4e1b6c7698ef504661c947684b1d82061f841ba837d0fba40ac7eb90370db608cc3928fb883a701340758005129a040c2cc85a70a9a074c2d085ab084e13840d387df0206196c2bf857d14de36347df946695174ce449a9432950f199c38d944a94f740fc7d38eee83ab19140ea41d38afe361a026c005009a074c752485794ea103a421c7e30fa6409a0eac005129a109c08190070462194423a8d870d86350a0e9c04d03a600144a688431f6a075476f8645846204ca0eac04d000a25340e981d5203a546c8118645020612443908d87267224d423994332031210e002804500de016c3afc0c91e191c8601796d083ab546c8118645008a040c3f0837506fa1f740d3865712de1b4c3458fb51faa075480c8721203e1cdc393d0270e4b0fb41ea47218206210ca7e8f9087ab0f5421685811af507563f087df06ea0df43ee8749204e0fb421685810ebd01360e98005129a109c3f081d50912122c02686510e161b9436987352e151b9632881030fc21f7c0d38ee7200e3ef437286330cfa19dc7cc94f520791b962398a6e809b122c244804d0dca1c2e73c8fa71d591b9608185a106fa4fbca7f404d800a2534213847509161224022806f009a016c3728fa7026608c478a80c91f791b967c48ee283ab074c002894d14ea040c6c38045084e1f843ef81a70d42075423a46a18b5616849e7806e8c6b109cb8541d58ca2103a0e9c005129a3cbc31a81d503a6364c0818d870fba1f4479b877f1aca1f5c2c08357085a3cf20eac0051e5e25342cc85a70a52153432d87cd0fa23cc40ea8f288c6b12242458f331f4e3b120eac7e10cce075476286af0e0e1c6c3698f3283ab18ec0818fa7200e3ccc7928489297a07520e9c005129a3cbc0e98f2906ea0df431a87c90f9a3cf479887251f1e3b147d390071e4a0fb43b383d51b0518d61ba838305da071c01d8e8083a70dd42cc83830b4e195c32d96bf1e663cdc2a684891b261dfc6b24005800a074c23787270c6a18e433387770e161a8408187db0dca3af4b2d96b51d5a1c64348893327763a540f88e8d0ad25dc474246e583a61604002846f0e160dd41be87dd1d7a0fbc216d441085900160e9846f000a1a5e3de8eb883a700140e987bd0d2d074e38587270eee1a843ed81d32d6a01e4b768a7a83a70df41ba870b07de1a8408185a114f6074c3908e9483a7040c372856910ae570c0e98e9094f7040c2d0837d0e423af23f2c8db1d511c9e08185a106fa1c9c3f28eb493334eec3f087df14de18cc343922b1f151c9e00288db0f723ae2385c0050f8a1a5e46d8eb88ce34bec333946883af36243bf8d6280af5c3c086400583ae015c00287070ce21a841fc81030fa211bc34b8ea91d6a18ec348893512664ce49dd9729125a3a04742868b2a0a14a44cc41d780ae001438386710d42040c3e8870b1fde4bec0eb86908e171f4438588570e4e14a4a828eb50a563a02393c7270c761c1c38588570fa219c41fc810313321a2c75a8e8123323ce24ccc1030cae3ad44aec63b0ed21a4449a9339296e102cbb58eac8e4f1a84393870b82061b962d0837d29fd181ea34892c885b25746c241d387aa35ea02bc0570d4200140e987271fae1e3c21385a106fa0e0c2d38f4b0ae20cb42a882fb1ae9074e350842d0eb61d1c0e9902e885b040c2d0837d0fca596a0e9c6a1206e1fd43938fd70f1e109c2d0837d0fba0e0c2d38f4b0ae20cb42a882fb1c49015e30380050e0e19c435081030c76015c0e9842d0d2224cc9dd892d0e1510b638386710d42040c2d5837506fa16643ee842d03f21a4449993bb107e24b446d965b1d0a3a344a996b50eb61d1c75e8eb10dca091ca4a84c102be39e41f783d71c71)))) (q (q (ReplayFast.packedGroup 6 0x2154a5b4319800a40141a6902300663fac18c81bd24023a9218cd713203219a40d0863b07ee100408187e10b561f7c1c485a10b32069c9e1868b0c66409479786810ed23ce418c901e869b001480297132032100408187e10b560e242d08599034e196c07e93c30fa240947c8837d07063f5419581f105f235c40eac45f1d4900ce00290052e2640644a6810306ea0e0c0198edf07aa40740ea90232a3621cca9396f51d4907567f5863b0e424ce449a83f7069a3f5449e901f03aa10b60fc81f11f6a3a9434c8f9087ab1f84bb9434d8fc61f5c8134033800a4014b8990191fd6040c7d38041287a40740e282bd0cb6408c1a682e11e5e15ac01987690e3240943df9026869b00148029713203201040e2865b20463e9c80e8feb0c760fdc4a681030a9a07563f1902703aa1ef481241d590fe1da4332893300a7014c6a28a5d0d7224a2029c6bb0d8629c4494404d9f6a0dd43ee96910f7a5cb41ea40338c763ce42b593390c16539a002c103084e00144a6803303aa014c21690190cce18ec24690230a8e40741a6804d1dbe50f42a682e11e5e5ca499c89350c0e3ed438e86908c0f109c2d585a10e5115367ea81f91d4a19147da454782063e9c32b834b1f6a07e40f78ea51faa3e4401d85470d16183c81286351e5d0d3610881d5000a014c21690190c76040c80e854d203e1aa4384834d1dbe124499a8720869b014c002842d203200cc02082311f6a07bc752834d1f2115360298005203a00cc0ea842d203218ec3338103009a3b7c1188fb503f207bc38e8ea51faa3e442a38683204a46743038f48809b014c0028ea5009a030c786448d8c76040c2d585a10cb615347da834b200e407476f84910e42234c4a186710422077480f86b71f2207c424646718cb6071401d8ea48a9b07e4246cea5172e3f52216c005084e5c2c02980050ca21f843ef81a70cee18cc00a87e10fbe19dc9f6806f1d49014e0ea8005129a109c08187e10b561f7c2d087dd034e153402986510cee4fb4319801529b6075c216870509c6099c05f848d00de3ab2246c489166a290438f872309fe06147e78b2f106a2bda216c38706ea1d04120842d09121a52216c9511d59075e3f08f5880a707540eb84890916014c8158fa71dc5014e3ca854d03aa075c244848b085a1c1c002894d02060d2c8158ee7200e5c1c32d8f150ce2014a216c005129a109c2d585a10cfe40ac773872911bd075e2a681d5000a253421381030e4a19fc246902b085a075c7dc87231c9a013423a442d8cfe40ac320810312c63e5421697070f263b8a246c725000a253421381031086393423a803b12621232421c725000a253433f84270b56168438d8ead009a138a3cac00510f61532392c54d000a253439287951f4e0d2c771884310ae3b023cac54d0f2a1d144918fb9019a3c440268ea8924715343ca874511bf001443dc4270b5616842718857a61a215c0268e8c90af00cc0f7804d1d211e56392854d006600144a684270b5616843b386b70f2a210c42b9707009a39e242bc38706fa3bf476081f104623c0ca1e8923014d210e21385ab0b423fc23cac4270b5616847718729808208c4a0d84e28e4b1c1c2a681d5000a109c08185ab0b421ca435b872520563e543208793a9061c82392c1d502061c92394c1d50e0e00144a6810306961c94393c0d31f711c96333863b1edd1c2e7888f0103de3bf2372c5ab0b421ada34ac6a5162119fe3f0974c8c6b0af4ad445698cee1c1413384e283ab07542a6c427000a5c2a0eac1d51fde19443ef87e10cee4fb4a7d8e9a891b0014216c42703af16ac9fd41d5800a3fac019894d0206199c0ea8f0700a6237c49d81d71f5a0d2ca6b8ff286971f8432b82330db5075e08181f90e523f4474d8b9725f61a420eace9b009b00ec4984033800a00cc7f5804d01aa3eb2029c053266d0136019804d1dae3e9c7f98005129a0752026c033009a3fbc0eb8f2b2a363fe402280051fd62534213834b1f5a25bc7f9848d0e36365c3f190010e8a5c2a1a5c033000a034c7f5404d806600144a681030fc2069c328804d1fe61b9436941d7800a00cc7f5894d0fc2075c7f98fa70cae1b6c76b823301a63eb20ebc0eb000a00cc7f5894d02061f843ef87dd034e1ad40268fef0cce18dc38d869512660d2c5378d871b1e1b0c2468d431dae08c43b081d713324f8c7fe867f1f15075e08185990b4e196c0dd854d03ae3fe21a5c033009a3fbc31b8667020600147f5871b0d2a24cc97c80eb084e1f7c3ee8475085a185432d86351ffa0d2c7c592390af64e921a5cff91fde18dc38d869512724d9407585470ad258dcac18f4705ea0b2c09c834a8c6b00cc0268fef0c6e199c08180051fd61c6c34a8933129a109c2d585a10fba19fc31a8f8b0d6f4c34271442d809a00142138475007600cc7f786370cce040c7f5871b0d2a24cc9dd86b5129a1f843ef83750fba0e0c0e3842d1ffa24b47a386350cfe3e2c34c93e30d062a148ce970d0ecd19fe9dd92f907f2068491c892f0f2a1e5c49486b91b3110b6019804d1fde18dc0028feb0fc21f7c0d3842d0c661a1c33f8f8b10f63fda216c005009a00cc7f78feb0e361ad44a68a75150a123476b9007081f1ef43b3404d800a040c0d38651009a109c3f087df14de18cc0e9c6772e150136328800500663fac08187e10fbe) (q (ReplayFast.packedGroup 6 0xac026802f1d523a4438d8637009e3a8427086831d1a07bc45a404f9d223aa41c3837d01fa1a0474687611d6209bc0f78450805f13b4017800300921a82026c00309da4df4019d71303a500ae00184ed000f10bca8a857f0c25001638d870d205d000e00384ed129a001408181a700061944b898fe7005600cc80684892e161f843ef86770c661a5459a4033800a5c4c7f38651000e13b44a681030fc21f7c3ee81a71f4e19fc0eb8edb0e92403c24590150d2a18cc33c869f128e404a015c00500065c4c0158fb1000e13b44a687070e4619fc806402b80060014b898ea12a7e08447f38651000e13b44a681030fc216ac2d087dd034e0d2c803900d1db61904244872111a6250c01587070e1a15a4807402b8fc21f7c970900f0cee1d0459a86328007001c00280031d4200ac0688eda805700ac00384ed129a1912015c007000a3f9c804803b1f6200ac7c684c3009900ae00384ed2e16001c27686e48007001c276894d034e000c015802f1d5a3a6c7d38657069619fc0278e7901fa3a44383866300663a32027c401000e13b44a687e10fbe069c7d38657069619fc07e86330e0e19843408eeb1f823e74019c1ef0d5d00be01d81030b420df422f93b329fd00ae001800709da25348158fa706961c9c7714003805600bc35a8401000e13b44a681030fc21f7c0d38ea91d623a6c31b871b0d020fdc24486330cb63ad40198e79009e535c49a89332672468479c840b00063a043bc860d00da3a340628e91046250f41708e9503e2014a062c4c309be39f2036c06d26fe4c3474880cd1cf9013e75486690cca3a3475c806d26fe51fcb2d840f1b2d00ce244871b0c6e50dc4699339128624d434886090cd21b14746821700da4dfc748402f800e040c0158ea91d36198c0198e91009e39e40179436809f001c36f84ed129a5c1c16d4033800e00ac74d848907ee3aa433186370e1a1b7c35a840109da2534081838706fa0e0c2d38275034606dc3b08de31cf2365c019826f0082596c03388b728fe29b43e880e91d723ad4170895d0efe3802019cd9704ea1b7c1c3837d04e23b646f1824f0e1500be99c893529ad00ae22f964a800f0014003802b005e00cc804402f8ca25c4c750847112c20694807402b8056001c002802f11b63a82017c02f2d2d00ae00380c5037a3a4400381d5037a198c0158709005618dc08194e71d3600ac31b810326721c8473c804f200d07560de80051d4106f6017846f034b00ec36f85ab0b424b12062c007018a00bc74d8007018a198c01587090c6e040c0db81a51cf2522c75a919902063ce4740804f0d15069608182750d1a596ca408933107e001c062866300561c2435486e70347091c1268ed91d19031601586df0c6e00140818fe7036e3b6c062948112663a8401586370206535402d805f2ce10316002802b020618dc7f381b71db607bc7c68ea100be5352015c005005640347d38edb2d6a3ec4750803b018a01364988f0880575c4c0158033805e3aa2015c4cd00565ad40178eac80570e1c1be802b034a00cc0178952806707bc746802f88b6592a015c033005e068c7de804d265a00aa0d1c1a3207a54f475841a38206520449a93390056068c0e2804f88b2013a0d1c03b1d5900ae081958507aa00ac80d403382060e1c1be81a71fe63fdc7d6865701fa3e2c137824d1aaa116c74d402f8802040c3f085ab071216842cc81a700660134a1894811f4e195c77580fd278600bc7ce8f9f20925c9443f9046809b18ec081950f1f8100ce20081030fc216ac1c485a10b321f740d38935267200cc7e08fbd1f4e195c76893c3005e3f247cb84830cfe1d3c0268fce806724cc97c81a7006640f432b80fd1f3a3c142678f188067040c38a803308b2363a019c401070e1f7c1ba81a700661a1436481a280671c5449b889b04220e1c1be87dd037a09bc0198fa1023e09343a78d5d0532205c82841bd870e0df40d2d34b1db100ce1c3837506fa09bc019874f034709044b98eac8067040c3ee80331f4a01363fa84591b2100ce3ee824d1aba35543fa845b1d79001e00281030fc20e1c2d587df071216841be85990fba069c4a690051fd61004b8990190066001c80e86570da60d2c36480fd27863ed433086811f2209bc812901f03de0934a408d5d1aaa24cc21b92f91aae1e5c0e8400780663fac00290052e26406431d83f70802040c3f085ab071216842cc81a70d6a0d3481181a31faa001c80f86a90e12198c49e893512664ce43908edf04623ed43b081f9150224a43b4877b204a35ac0dd93c2800f068c7ea8005200a5c4c80c80331fd618ec08187e10fba1a0421680070e0e1c743828fb50462099476f8f912e2a1c82003c033034e1f7c3f08005200a10043408633037a5c4c80c81a31faa10b41a68feb0c76040c300893512664ce43908edf04623ed400386691f224c343af4007a0463fac99c8f391e5e3f540268fd52032408c7f5863b07ee40943b481a529523e440d0840d12521ae400341a586fa0e0c195832d00da5de20d1c005200a5c4c80c834d204600cc1088feb0c7639cc08183191f2252a403682f5063a40943b486650346407c9bf8fb50e3a1a4449989670f36153c0ea9442834719943b4863b07ee1aa4384893d287e24d449987f90fee250499c892b12ce07740d18003034a1e6c243848f0fce) (ReplayFast.packedGroup 6 0x134631186290e0a134435c85090a0a17e42fe86230c3610041ff834d0d764c5407e86a70d411aee314861b0da606cc9e5955906311ae606686230c521c14357d33f0cb91a860828ea88d3f000c1c38375053608f234cc40307fe173c04f84ba8d2b100420185eb017e138a348c18714b51a1e14d82da8d0b1b54b7346838c52186c1ff96ff0daa12f233fc4ff09ee2cd233cc3a107d519c60668661804e007432e85ed079e5404414854c8cbb061c0cc89a48cb717a4200801d0806008c9e484e08c8b02ac3de92cc8c1f0ffc307912108864412278c82509e1183e20083ff256259bc95f460788060ffc39f87352dcd13c62f484f08a9b1dc42c444f1aba2100400e840300461bc42758e050181116e1e795d683a7491494581e724d107260a285cf2629034e1e096cc819b033406f801d0c46196c581854d142a0e8406695690c1e19140f28abd15ce034c56a861b002a0a8455281c914fe01bc0e581b12169033630780d315aa196c581854d142a0e8431486230c36009c00a862d102220cc1f08b53072a1f24066815d021a15fc22d81d30d7e4b7ca5d445b9636196c581854d142a0e840af8b5313ae05143188027003a00542788b2f08b612bc038817f1d5a181a278c2751fd213c44c188470e661a3c53f40cd95aa153450a80cd0c52186c01380150b9e173436981d3167e04343bf91d88c1f034c56a89d70cb62c0c2a68a15074241f457382ad0676183c408882916b25cdc83b8b3f0aee2d12307c65b1606153450a89d724621972069c0d30cb62c0c2a68a1513ae0e840bf8a4f0f92123a069c65b1606153450a8f27167e16ec1ab89d707421984408883310522d4c5ac817f149e0f041f5827501a64b7c2e78aa508b60e6435f84ed25d61b8430740d393ae196c581854d142a19844088357074205fc52783c1002a20cc0e986290c361b4c4148b59028a1ef408f867115ce1e5c5a282e30af62c6c28b95ab01a519c6311861b003a0054157936d05d6000c9c046618cb62c0c2a68a150742123c32ec17f149d196e0cb89d68ca3381406f4645853e037a31bc1b1051a56ba307d33f15790336066854d1429033607589d70c1e2cfc0798ad51f76173c2cc83a502b20514066868d0c46186c00e8015004602940cb817f1606293c1ab83c107d629fc037951d200e586a066c01d019a005403746358fb243e2066c9d70a9a285406680f3167e183e2e6860e8c271f343e890f68c1f275c075819702ba0e8458140cd8a9a28544eb8ad5074a04f40cb817f1606293c1ab80cd091d15ae1ce856a8c173fa435e898311de125a304c2af07921fea303d6cd149d18061ca88511eb915ae157835105d915a61578351077a0ca2246c569091a267a2b4c1930a9b062c4eb448f8782338a246c1991429118e2319315028a051c118857d07fe3ffc0a28147004e00540848f3b0a56291c5068177139d118e1ff900100060dd41c18027002a123c294852b08c63cf4086848d05d5130ea1c8ebc891b000c7c08401202a0ffc8008623003a0d4c3ec903711aa12347c9448f803a0054247857f0985151e00e8015098701c475e448f80063e041ba83830c4600742318acd05d60d4c3ec903714ee2354246c1eb1f49118e0018f81004e005415e82cd021a3cf2202c403080a413482785ae88b718a430d840307fe12e425d82370da911661e48ea288a31ff421bd3850be510d60c88a20869b2c4459086290c36100c20286d30d7a06cc02985af069a2c92217c17f032e28ea216c9a5030a26fa207c01d002a4fdc321440da1d2033c833440b8186419a1eac1450b92014a1c4d2df0da90d3640990448697000c7ba902b207a3b9c7b38fbc863b29540bc8a1a86330c6459a86c315510c6635e86bf153d0b8e1e0951e85b70efc9e942998f6a02aa118c7871fa507e6331887483bb0e7ca5341d793c620644ee41d58bd21ac20dec6290c46186c31681bd296a204c5ac41d38c52188c30d862d296a1af459741bd903a20545af41b78b8e579a0d2c6a92669068e2ee8f2c820717742d740fd803a005403a40d388020ffc07e91052256444c22180d281fb100407e8441088e447c3e9911481fb10041ff9111220611143e9910681a71f4c89040cd8fa643da062c29d29ed01b61ce95fa80a71f742ef9314809f53049c6404d8d4a01ca024c0f301de315a019cd67189a03c45cd402f874256ea015c3990d7e16dc3f74007806a52da001c00324820dd41c180070056118c21a402b805600cc0179022806700ac001945f1d4900be003802b0006490432e837507061ddc17685450091001e015800326fa1984920865d07fe040c3f087df05c6001c9f1802f0066408c80f8639009a24f4348901d0e2a3b3c7da404d806600ac001924105c6408c017937d000e1a1c81286390ed2197415e893527ea1e042948049a78e3a92019c00324820b8c02489490fae236cbc1402f80064df4003867d005d001e015800326fa3b2400393a3009a00cc80c404d8f8a00ac0018ec9000e4e8c812924105c6408c3b48f911f6a0af4081863903de54bc49a893327ea1e04294950308a6534c8024007800649041718275000e118c3eb80791d7a254c3f18eb4800f001c001402f80561f9480c402b800651cc001802b1d5a3e9c7678e7901a63a42015c4ed00064df4330865d020616ac2d081a70d6a))) (q (ReplayFast.packedGroup 6 0xe261ff834b063a10043508a9b0d7e141c590434b87120c7407e86290c36100400a83ff0db6183c316834b07da142cad586a10c0f2c443618a9a87db0dd41be83ec86970dd41be834b07db1d543ac87d907d90d2e1ff8ff3080240343ee80fd019a0244815844306961d6c822850b0c0d18b600a80230149183e314861b0db6000c3ee840107fe06f418c900d1eea3fcc82287d30fae1f248158fd9207e143e16496568713168404894b0869b01cc350431d81225df207ec0910802100c07e85f70bfa1382135c3870d8903f60488401080603f42fc9462841f111488140fd81fa14340d141b791923a8207ec027003a15e40d185f501fa051ca70931502620dd4ab440fd834617d4135858101fa15e410781b701221274013801d025a0b5418e834d262a4ebc40989e2869b10041ff837d06ea1a843ec83ee84d7068c2be85810c3618b42fa80fd080a1f343e8878d04d60e74955426b88020ffc35093151dda40d20d1c0910345083e0db8027002a15f408441b78c52186ca2381b707121b4a0dbd4472a860514048849d0802007400a83ff0046083c1df95592b9202943e881b70fb21e442fa850f262a10143508b2110262c92107d447074205740a280910802007420183ff0046068c2ee84eb0a0a142498a80c1069a527c37d87d90d41024610780cd012217240a2860f262a09aca23820f019a02442e4837502be000c1c3826b002a008c3a187450e6e08f40db80a48d7720c42ff460f841e177406644638b7614640798916881f0f1c2c4440588c61012048c20f019a02442e3826b0a2606dc39b944681231a0c2078091140e062c4e4440f84d6083c06688370bf217d43a3840f262a0df41ba83f0812309ac10780cd0d0620dc00e802301225564a9b83c101821c6a054c1e703ea4352048c20f019a183c39185c504d61a0c314861b003a00541ff802301521b6c390874126fe071404680910d76122437886988123005430d81c50c521b6c01180a907fe460c37380908e4309ac10780cd106e1c843b3472384d6083c06695710d05183e135820f019a1a0c00e80150a1a1604501872100e213cc30747218e821f649f544d189a227fa38dc40108064f7a385d24703d649aa378d17922c207ac8ac46e78dce1bc40f5922d09164572378d2b909164622373d25d09164592048c015004602a430d81c508020ffc53a89ed14ee2984aa88091231245ec8ae8f9322fd1aee00a861b038a01dc1ff86990d76086454f849124b607ac95946bba2c607ac8c0469994ea1b0c53042798b020332107d50104f209ac00a80230cba0f0410786990149083e208862904d61aec32e83c1028e009c00a80232b8a4cc42cc85cd021a1b9ca9b86fb041e0b7a373c3c10bd6162482180088dcb0f040a3861b002a1a7c102823d25ae071a35dc6f504d51ae6419802e8d3320cca9b469589ee13ec588469187e20f0432e465ba44248fc0f7920c8bf755ec7ae44f1851606c48aa427984d6141c13584f10cb609e440a85fa8c47448c3f191268c0f2054592427984d613c432d854d102209e420183ff0c0e5b9c39d83a12e5a00bc00e862303ca100400a83ff00de183c23a8a6f15be59a455b465b84f2120c13587070802100c1ff84110c0e173c32d96e709761cdc39d92b7258649ec96486bb0cce18ec7d380768d0b01cc3074671838a01da31dc63b006a07d4a83465b8a0e09aa13cc40307fe13b413c96e7082117ee0c98a208823064c0cc899e84f317c413c826b0d9e1ad42788691082226344be85b70fde0e640c38a288823175413586df2b4a1ffc1dc86f5145908a611495a484f3064c135873b0e6e1b3c35a84f1082248c413c854d902a2084586427984d61ad4367819308221cdc39d923104f216dc2a687ee84f313b41ff840304d61ad436781930822173c25d80890e6e1cec91884f112f6260c972888b0bf62ab458682792bfa2b0a2fdc26b0dbe17543ff83af07721bd455a454d871e0e6454c441184d613c436f8a2113e6175440a85b707321bd43f789f712f60ee4ac643d5904e17fa135c26b0cb6104433883d52761104613583cf0bda1044013801d0a991046342841104d6200c34a85fb0ce11a563ee931503660c6420183ff097217f43384685882218a430d86d48cb71a54342841104d618a430d86d52dfe1f7420183ff0cc203342ef86990cb64c5426083190365196e2fc865a8d33009c00e877129c11a56414826a8d0b1a14135441184d61044342c3d50ce1104613584110d0620bc2f483c310160e7cabb46838d0627fc0cb899e8d070644268c18b137d1046066866104d709ac20884d10c52186c20183ff0d0a1a0a135c6230c521c14268869504d6104434c831c84d7104431186290e0a1344123861b0802100c35c85dd0b8e06dc27186b504d6099c02a93150daa084437280d5000610041ff8fb11ebe3eb47d78f848dcb000c20083ff1f22533c7f590051f6a01dc33a81e7006a192479146b98822188c314870509a21a5436f80cd0d2213fc40c85d50f0e061c1ff84030b9e12ec04496e70d6a1a6435c8a2912ae0a44486895906c60d6c11046b988060ffcb7386990d6a28a4148872e8823188c314870509a21a5435c8411003a00542c0807105aa183c27984fd16691046311861b0822160416a46c5800608f235dc40107fe4adc96184432591) (q (ReplayFast.packedGroup 6 0xdf41f581b504f21f2410b805f006a0656a4f8402806b085c02f8007036a0ffc200868d06fa0e0c01a831911a2123201ac2790f92000c1c18375036a0bac001838706ea09e43ee88390e9e08f402f8599293e53540ae80351b56318c0ca8dae842f001c13c81b507fe1004346800306ea0e0cb2d87130d4217f43e482eb128a14fc10b8d3d0809001e0da84010b561684003826528a1001e13c81b507fe100434683750b420df43ee83eb00f2596c2168839000e4c343a192ed0e260b52216c00307060dd40da82790f920bac1ff85fd0af215f43898ba11b1636242318d62869714640dfc5bb122d001e1ff82790f7a134434681b52cb60df41ba83eb0f920d2c001838305d61c1c3498935037e04146b18d7b080a10bc21680071d1106fe13c883107fe1a340da965b06fa0dd41f5800307061f2417587bd070e166429f84030a8a011c90a84232b3618543b08065095606fc196453f9ac206746b445118a8a4dac2c180dd0ae1143e01e841e89a319943319048891b53a4196936288cf0bdc6af44658006119c2328f6088cf000c0fb81f11eb511960fb81eb1f0d10d617d8f4088233ae40018e891d2a0df41c18e8d065607a423243ff88220ffa217c3d31fbd10b61e98fd088231f4c13c440580063ea47af82c91f89100e00184031ec23dec1658f2088074f4416482cd1e5100d600180351ebe3b4410c8fbc88030df41c18ec30ace119a1ffc0791d510fb617b813b17ad0dfe00181f503de3d6a1b8cea5088e3a6a1a5c0030c7a18e47bd4319acee1842109c1f503ce3e5201ac003042600d47ba4213842a084c773421780060e1c1ba823b03c609aa0dac7d704f100d610b8eca800f00d499c8871000e1dfc0da427980f23af20cfc0150b92177405a819f06fa0dd42c4891b25de05720cfc0150a0a11e42e481450bba16bc0cf809b285a06de070931703470db40ae419f8b92051425f84bb0a7e4e520bdc37f06e20ba2066c1b1043d01268448137214100ce024803281232df45cf817b16c5014e00a88d70c85009e008944e8047008c619818f16fd008e0be818316c9002e0cf8649006a002a00ec8fd11d90056011801d002a0334330854c802b007440880230802009c00a83ff2796068c2fc85f50632014c98a838306ea000c2c0857d01221a843e687d905d604340ae81b7102e10d20dbc0232796068c2fc85f5262a0dd400a8027003a2044029857d08020c641ff858101221a843e6838300061f64175810d02ba1342048c023164a205c579401d812203341a585c9028a008c13c89bf085e178498a858101220334011801d002a01c40db8af284f30244066834b0b920514011801d002a065c21685e1262a09e403889c3036f06dc2fe854684f3024413c434b80461a0a048c0232a01014e048805306f620320ebc5df100d06de20083ff036d06962cc85a10bfd03f621b8f82804703f4066865d034a008c07e80cd0822066496f86610cfe075c4f180fd019a17544e481a513ba008c1cf86290c361b4c35e8389069626c21c4c287077255fa1a5c29b0dca4822060c3bd01810c761a8936c83c317547c141c9877e0a6c99341bd878254da0d2c023054220cc011839f01fa1a440664023804603f424640d3902a56d2060c351236d008e0d280c1106603f406680d3002a008c052865d0742009c00a848f021a5712060c0c1034b06f407e80d3034a072428185e30b05030607e80cd01821abc15240c18742078406983a1004e007400a80230c5a5714086835711b20fac1e080c081a717340a280fd019a19740d28631004e00540694319803a25a2118d207046207cc0fa81e724ad08c638581e9249507860488401004659649f041c5877241ca0dec1bd01fa03340488401298219720dec0fd019a06f434a81bd003a00540e286ff00e6448a0e2c1c5037a007400a86850c0d071635a8091038a0c644198762838b0c6400a861b038a01dc00e802700460a7c0f081bd00e61a643ec939e837b186c00a82310ce20ffc200834b0c52186c18e86d7046203f418c81bd25824ad496387d70f924a8428792ca837b18a430d86d703790d363608fb286971f4c314861b063a1b5c11880fd037b033418c92cf0cc206f218ec0910c52186c36d883328f508c607e80cd0122100420183ff09c2504c27285eb04624cc4a2c847506961a9418e434b88020ffc04884e5282608c4998945908ea1a9407e80cd0306272427a89dc84631004048840309c217ac07e8230863b290427a8a54834b16842cc87dd01fa0c740d287d307da06f43e68404834b0c741ba837d0c52186c1c481a510821b520d2c3890696120c18e85990802007400a840307fe130433681a5087e0d320d2c483000602441ff81a51fee3eb47b28fef0e120854554851115350696001809108020694362900f1ed23ec438486630c7506963208003205e3dc47dc870f1ec608540d246c5803a199c36294d51d211b16001871d0c765354744466d8006024420083ff1f7a403481e8f751fe640ac38a81f50cda00d4324860f8886541a1c4c34b063a166420183ff07121b14260860f2dfd1b16314861b0ea61b52307c3750b3203f40668401003a0ffc0ae949f0d4206644e1438987120c741a586290c36144423786d51d590e2618e834b0a06100c1ff834b0b321ad426096ff06ea00741c4949f02b9) (ReplayFast.packedGroup 6 0x33c06a87f70daa40b438384830a0e451ca9a87e70e6a46043fc82470c7610fcad5463b8352458c33481a700ee18f4312861d0c7659048bb803522f91fe6009974b0bd64c623f3c0d50352033c8b181ab04de1f9c8c247f7819203540679183229613540d480cf22ca06ac137918b0fcf093455d819313e91f9641b95668ec306ac0d6839f2ac65c841c5471d83ce436a164c61d002600943178761106a15f43c6810d0f7e16043f2955705921f9c38e42c98ec2004c012857d021a555c41a861d0f7e16043f2842315922c4c50480ef0b020b223f3c0f30fcd0b26312801b034e15e421e82c88fcf1dfc84b47e58c3a004c211862f0f1a26cc4e589c10efe1a644e2840922191a662e386988f7f004c00d806e8f5b012409d87a9827a42023cdc17f14a11e561cf80130356069c01082a129c6558a3c9c1a9003600940d6812d2d7a04c23c8c6c31d991e2e4c189871116232cb84836307b51e1e1ba815c8ec31d840d480130036069c3eb85810fa601c4b0d8781934e065c535477995ea065c4e247618e6617742e48579028a004c012862f0afa17fc08692db0a4e05741ba83a7010216ba399c75f0e6626ea3afc197031627ea399c19113351c5638a8733146d1d56582881316111d26315861d25be0e9c36995628e8b1b8435f92808e7f023c8b9473383222792395c72702f21ca635f8a268e4f1afc4f7440b881641fa392caa72b6a2cc2391c82708b510ce3cb84328e43205c40f8b5c859342348459083088642443ec87cd21120b2484b471d831627e238dd08d211611048474715830a05e44fd4713802600940d681a705d60ba43c581088e1f1afc56b470b952226ac07789ee88670ab4ba342c788224d42063c0c708660b1c83d46ff80c601ac2b146fda14e423c09c90f48df309c4b7084108def08c452f43ff80060e1c135823b0e6e0ffa378c017001a028a375c5e308621caa373c5bb117d1b9624a858f0a5d1b261e593da8d8f0f2c34146afae9e191234ac6951c2e065c5fa43d58bbe0f5234ac6950d5e3402362c4ed28891abe0bf8bf48d33177428285fe8d2b2ba434886951c4d1a461d085c92a821a440ae46978bd61006976966308011a560cc8bf48d27007c00c861a8d2353843318efe8d0b177c41783c310151a0e2f093db002a162233fc6fd0dee0412338c813103e3612336cd83102e368a17bc2fb05ee494217cd1ed05f2478a332c4450a0223d499b466380fa00fc00a4661a5da0db40af465d8f4e3a3a320c6ab0d02041231cc7dd079e4c5a20ac415013612ea0cfc505028a11e42ee85c70b0215e4003819f0b5e4f6c36e947901ca0f1cb5b46338a32174c2aa463187060dd400182e90f1918b6496855112e1005600a92ee8c530054b7c461b802a5baa308c0151099181e00a94928a9b0054adc4547802a568229fc0152db1144600a974289a30054b3e44a5802a3f92246c0150df1119e00a946c886b00547df442f802a5972216c0152c1502de00a80b688570054a164411802a5482202c0150855100e00a87ac8803005475543ff802a29b21f6c01509490d9e00a86c884f300543754265802a1ea2129c0152bd1085e00a86c683cb00549a241b5802a27a20cac01527e1041600a8632805300540144035807a018422b843d278a2594210400784f206d41ff800708ca00d40f287bd0f92085c08286971fc25784129833100c23d4c7d082f7032904160da80791d2a085c01a83ff036a001c13c81e500f20414132837d0bfa1684267891484cb06d41ff800704f200d40f285fd042e01e408284cd07060df43c7832b00060dd41758465070e16ac2d0826507d61d6c28b84cf2d1e4b7c1524265a2b60d9a10bc3ed00060e0c1ba81b505d609e41ff8007006a07942fe846506fa234419482650f7a3d4c7f08fa1042e119a1f6c00307060dd40da82eb04f20ffc003803503ca17f4232837d0b321ef41958eb904ca0c640ae8403189a064c6b443198a8a53ba132c5a106fa16241329689086a3e1a129c00307060dd4175838706fa13342b790491f42085c2678f1b04e6094c6a741e5800616ac1ba85a106fa0e0c0f283190ade1cf419586150d02139ca6583711e1e0ba43e4840308210c663e481e506fa0e0c194969108ca0c647c38fa11e820bec746806103290c660f2837d07060ca4b48846506320dc403081952d1259fc7f0419580060e0c1ba82eb06fa0ca40ca8d5e8633000c1c1837505d60df419496910b42162418c96891abe100c02385451e1e043430a8019087a15e4132431980060e0c1ba82eb1fc23d4c10b83ec84cb35dc0c38cc6842f000c7f08f7d0592412a0f2c0790e25017e9818bf90316325201ac1b507fe001c2328279006a36340cc8ba0806b2e840cb88351af5001e0da8007006a09e43e4800307060dd417484030b32057463f818b17b5001e13c81b500060dd41c193d9000e1f24175400784f206d41ff800700be1f2420080031d12079474a82c91d69079674a81f71d423e4c74d405f86fa0e0c0238545084618549b5801901ba07943de832c806b001c13c81b507fe1004346800306ea16843ee83830b4e00d402f87130d421f242fe875b05d620e43de83d10a22000c7448e951d0207dc09e834e80bf0df41c1805f2716123201ac21700be09e40da83ff08021a3401a85fd29660c6201ac375036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1784982800707fe130a18ac31528222bfa34fd5630d9e06ac0d39464896b0efc1ff87268393093438782750e9212d40e48abf052a298a0e4c749039112d616d95ed0e290b6e1f28ab2849b1c3c126828305b5093613a839f2ac612d406a827f049a0f0431eca2302fe269a126c1a904ea1d841f887370e9e407c1268f90896b0a1c13f8a82890706ac0d687dd07860e2a16dc27f14d5072612381a9002606ac0d381c90e4e0e7c16d869f000e08ec9fc843f090612d426f863d0352069c3cd893f1eb608e47c5479b9ed208e47f347938f26004c00d8a6b00de1e323c9c1a90026006c0d38a6b03da07cc03790b48e1f09d4016870e8eab2afc4098ac08e4318ac31283c328011c2e390875483eb1c2c4d74035835200d40fa925303d649fa0fac1e703ea49823c6c1a9034e42e40f390cc8ec31d8401647458dc2072c933471d8c922c1427f83cb079e1c7239ccde9033a5662137c1a9035609ba392c72526c11c9e1df829b0ec11c960c9818713c91c765848ab3160a1c4e2ea83888e1f5c9c149828b15291c2e515811515611bde1e881970ef2277c4d789cb0b724e1c4ec46f38f36276233ac5392465196e5828ab30dc22c22324c649146e06745254649830e061457f43cd93ea285c3708a1c84df0f34137463d85360efcaac92090ec21f54109463b902a3a622f8cab9015e28f22d2c8270bbe169497385f08c1f209caf545a5802600940d3857d021216922f8c713002600940d681a70afa1f449aa45a58f8a1ee417743e583220ea21efc1a906a61e4c19743a9832e266a18ac19706290dfe1569736862b06744e940d3828e034a181c1130aa909be379826e85f317543ff42f783fe1b840e742158f8a39ea069c7dd079e4c72027c1a90356562a016c0d306ae0fcc10a802d06da034c0d681a706ae0bac1df81a910661f1c118804f14c609f45414215805a0f041de80d306da06b40d3835705d60bdc10a81a904921ed41f942f780360094095424984920bdc17c91e685ef0c0c17b9246849349b417b91ec842b00b406983bd14d20db40d481ad034e0d5c175931f046107160d481a72442503c93740d381a600b41df83c307820ea416483e5038a2aac5488a27151a2a8452f8395055a050c2ed85b7102a072c3f6831512f64b9445c82490ffd07161f2802d077e0f0c10a8ad915820714544421587320f9416480d3005a0efc1bf8aaf14c62aec15681b1067230f410a437f87ca0b241bf81cb038a2b4440a8277062b034c01681a924a60f7c18a924e86ff0f9401683c114460dfc533431587ca034c01683bf07860f041d4862b0c4a06a40d388330f8e1c14118831514450f9616480d3005a0efc1de83c30352069c5498aed158a2ac45348ae504ee06c440a9221243a0f7c3e38230862b18ac30e86d50592050c2ed831507ca2b5c38795de87cb0ab41f24315809e2a9c18a86e125121f1c94343e5872a18ac312861d0c5e07fcbac88c3131a261c10a92ad29690dfe0698143072a00b41d482ad03fe230c4c3821505920dfa10ac5b7102a16920e2c1a9034e09dc0e581b12409034e2f8860f07ca16dc01683bf077a0f0c1e083a90352069c5138a2f14ae28cc51583990efe175440a82ad03fe290c0e2863b12f6034c3f78a3d0d6a18f43ff898d2eb23dfc10a8fca8c7b1b7cb3d463ba5ca22e43ff8fcb049a3e8a0e2ca2b14ae289c31586250c3a1b543828a51038a1b8435f90388c1f00b41df83c3078218ac312861d1066201436a85f1144e294452b8a2b04fa1d122f8c18707c90716156839907520df41bd81ff2eb2071445c898d12f63a643928965168d0f96164802d077e0ef41e083a91542292c5728abb15a20dfe15681432eb222a44e9811506760c140e58a7c805b00b41ba83f106fe0f94164802d0faa084c1f5ca7d0332269a1bfc02d06ea0faa109c1a9034e084c7dc8f5f03d63e12109c1a9034e0dfc1098f7087cb00b41ba81d2862b2a8440e8aa683a70d5c1f5402d8f7e00b2087c1930e4d041e0d481a703a5013e0d481a70ded00b601683e50be20fcc1d0839d009e0b2408381a9034e1f4418a4107821e29f2027c04f0e161f8c0d3860e809f004c01282c9020e013c0d387e3238208548e3460fa1de085486445f187e20f9601681a9035606b40d383e507163c4c7e343e587ca06a40d385f10fa608c22f8ca5f0d7e20cc541447183de430218ad0c50e3a43b2087c9eb031e269a027c9ef1542063c4d540358352069c32d402d80aa4c741d08013004202841ce81a9034e0b2431d802d081a45b490c924d01a2030c93c91b5006a043c93e4035802611c4ad5402da63a0e840098021014218ac30e81a9034e1b54816803501a2141ca9a8077249200b493885f1003625fa016c1a700ee00b400980210142451c816862b0c3a1b540278315034e01dc0d492490be349dc087c1eb1539013e0d380770c9206a492484830e0e18ac312861d0c5e49cc33a810f009e1cd493b81eb0c1d043e0d4924900b2069c03b86490e0e06ac123826f0e6a49dc0f584430e7100d628381a722aa4c741d0839d0c56189430e81a9002606ac012862f228e54d48b485f104de013c01a84d922ce12ec2e5810f0f1a453c8b7852b059a2b222f8c1a922be069c8aa87370e6a45c48b585f103d629f231dc055263a0e741d082c900260084050862b0c3a) (ReplayFast.packedGroup 6 0xe84002813f0c5e1874315829f0c4a4e3421281a9034e061c0bf80af2ad207a422a919283d3001418a862f0c3a18ac14f8625271a10940d8804d08ca21ec1ab8ad0809b06a4009801b03ee07a48d5804d20e111960d491a908ab072c4db44259446061c0bc8a7d2afa27aa09fc315000a20b421281930332266c1e083a113be205409f4425800a0c54150862b0c4a18743178425047252ea212c315078200142f58589028e004c21283a111761bec98e8a7d20860d5c56881b10f35109618a8005105a109450e818b13bd109600283150542004c01080a1053e11542128239157511561e08147263a1664a238a110316274a212c27507c60e7421282391421109604585c3084a08e4568442583fe0ee40d381cd22ae06c411c8a7c879b16dc2fd4315879a0c521f2c3a323210f361e683e5062600121e6d429084a172400285e1079a1aea212c75f13750f362868005800a0f34582819713b10f360028425079a2d42212c19913b10f3611c86f2875305141d08482847320d424782c8821f48cc2d740058472043c002862b0c3a10940c883a9074e4b7c3698855011211941e6845488cb20e4069864888ab06441d488112852034c1648f270ef21af437b44258472204408780050c5618742128ab308aa0e9c96f86d315ea215435e85bf01124e1c58480d3104e192222ac0050e65109600283cda67e50a211cc10f000a09d411c83cd0e720f944fd839b0e2a4cfc22a86df08491156055865b084b46e434c8af4879b001408782390c5618740d581a7028a0e9c96f86d304860f3406f819d01be2bd435e90450e3a4c721e6c0890c3a18ac3698145079a0b2479384250d7a1de2212d045263a50a41e580d30ded0f3657a86bd15ea187400982c91e4e2be421292bd081216045784239903a1c2c06f82c90746034ca14410f85560016315861d000a0f9c1ce83a1073e1b5422a846504724d4405584d50592037c40e84ff021e4b3a11cc39f07420e7411c82c901be18ac31287050c3a1b5408792d503260f32232d33f08ab18743158005073e1b540098021074202841ce83e707c606a40d382390e56466c54e918e8473207416480de800b1ca415287550e421c9498e80070c56189439484830e0a187410884651512298c3708005207a1b4c11b85031dd6034480f40058f8e10fc2d585a10d7a08e45398ff70a06138480f84550009119639487210e4a4c742d087550e8a120c43980070b56166431586250e0a06a443a846510e221fc3f386bd0e1a12e459b86e1157112e62d585a10b32140c27084b908aa406243fc62b0c3a06a40d386d3046e140c25d84e108aa115cb0d487587d204fa439ca2b14ae288c43a88728e4b1d140a387250386288a392c729028e05143a287210d7a28f443f83e90d321c9243fc147144628ac1f788731052295a394c7450c56187414d86d510fe051c39481b290ff1874315829b0daa1d14390875503524c7443a887f0fce1afc99f8a268fcf1f9c7cc81e91fb121fe99f8a2290eb0fa443a47458e8a061c0bf89d28e8b1d1439087550c3a18ac14d86d502c621fc98e8581000d21fe0a2872b03651d160b187210eaa18ac312861d0c5e4e343a280af030e21fc44d882f1e3a120a44dc62b0c4a1c14057817902fe226c98e8145079a3c5a44dcf190dc2277a43fc0af0c5e187431581630c4a4e349b88483263a1c145aa86e11e311d163a2818715751d163a2862b0c4a20bc382817913ea051498e85a10b56001c28484e68e8b0fbc0c3887b01bd1c863aa862f0c3a18ac1e08625077e4e341e183bd0e420f8443f889b035228cc51187451455226e44d80af0dc246ea44dc17f135d21fe0d48aed14ae2b0454480af039646b23aac62b0c4a18740d4862f1022204c40e80df10f60fbc1de83c307820efc5768a570eaa4e340578a89039646a41a089de90f70d5c16448758026006c0378ebc827f004c0a3931d0b4204fc2c448738c5618940d481a70fe61c143708871263a3f6c7cd81e91eed21c63e38fdd03d23e7242bc5e10a261aea42ac1ab034e0e9c121480790422054584478d8f1a437a192d5912b96201a190c32506420e2a298c5bd01ee14c228ec51d26b1214636196b8909b0a7498d4843802200340984841847e490425e409181222104618818d199121060bb818118a10f161a983c48b4b169416446318fbe18c231cc5ed0c7110562e78414891f0e74247483f888e59ba405c33b20ed078640c81e0900b00e48214803873e5c42349c0110d250c761de831c8ff711cc9ec460986a618223fcc5db1df51fde34a8c928cbb209c32e426b86ea09aa3f3c0031ee91f1e0018f788f37000c744478380063d8215fc0031f0100ae40e802a839b0e5c15f41a183420732183c3b5060d1d86b31950c861f0ec418744a5a70658ea1e2c3c509491d26b2a8fcc8c530e9431447278702262a119c233135114461e485108e1f0e6c3c1470187961c0234fc3991f8510161a98404896b3c9ca7942dd80060b72216c3352c4d06b60d6842c87ff0f0c41495d685b708148ed424d83524ba20e4c24d0e1e06a40d5827503920ffc1b6839f074e562c16d43ff8026009413a869f07fe130c25a9558898726bc0bf819914562aec41b923087ff0ffc5598197135d0ffe13a869f062a1724164831504ea558c35a8055002600940d694290796)) (q (ReplayFast.packedGroup 6 0x119a315c5b9092a007600e852e8c530fdc1fd808d0b821252312c4f9163d187627984fd166518461fb83fd07f616fc308442b87ee0ff41fd8141011a10aa308c6bd2aa5119e1fe83f908cd17ee9a884df2d0514ce408869889a320440034483890613442998831138e063445d8a048a671344418956689a313440cb81851345134624184d1032e271a268c4d1103e067c29944d189062ccc4ed818114a613442f8c6991022067a2c3d2152a2e41e229bc4f30a6d08c61d38f6d0126057404c82308a8f0fdc1fe8f5d0efe4f3229fc1a30b110f7e1ef95188a6f0fdc1fc844a89a3134450c44838a66065c241831313b514ce0cb81911339144620f841d001a25da268c18d13b5130e2e483a71eda12a6125815c89070e3c2df881f09051236157962a89070fdc1fd84f90d7a565c7f4446787be241c2aa4461920e115647d852e886b20dca9b442f8bc217242ff442ba5a21252208c5d902860ff41fd86e7120e100a202c98d2c19100e1fe83f9022e1552200c5330b0e14da1f6c5e92c1d0106102836f056a08f4426804100350fae1d881cb04fe09521efc3fb07fa22fa1eec50526b90f660339306878b327c4098ca0875300fcb9c810886cf1784191c1e50b110bfe2549654859317ac23c85cf026a06dc1be83750b1200540ae41b7828a06dc2d742c7a59a0f24a94802685130e9c0af41d7904e075a13cc95512ae4b944be82fe84df4cfc16a42658bba1414a5f425384a609945b780f71811099607780f31945094e63f8bdb01e237e2127c6710cd900160028696849700143314249800a190211cc0050cfd08c600286c6842f00143414213800a0b1a0fac0050801067e002819e83e700143484015800a00520f6c0050c5107a6002861083cf00142a341e5800a14fa0e4c0050a21071600284d0836b00141e241ab800a12320d4c00508cd069e0028434827f001421740b7800a02da09ac005085504ae0028410820f00142024105800a100a069c00507d901d6002836680e7001413c404f800a0992026c00504a500d60028216805b00140f24029800a06d2010c0050209006e002802880270a0c0c88b66800b069c00d80130352001411c8021006a0134037802c809b00844088072806b00140d48239034e08c43e98020805b1f54b4640258b261622010c013003601bc0028021005a0e7cab182390d6a070c241803501a6013436784550c56189430e80130c5e00949fc9231271a0efc027402580ea08e40108005005a0e7cab186b50386120c01a80d3009a5cb43ca9231000a00b43ca81a7047206a44938687073e558c012824b0985009600d8025025608e40d4810701521cd484f90d9049e07d2083c1a9034e42d2069c02110f600141f9802080eb0014010832307e500d60028021005a08440e485f0804308e40d481a7006a008403a80d303da07cc90640d3847206a40d3922903ce496203ac03500420f643c9407381a608e2010c035047201d4010807301a50086010873281a70a2c0e440218592034c1a98adb137601d401a801b004a00841e58a370256045411c81a90026006c0d3806f213e079c84e40d3806a08e414483d9039100861648239000a004c0d5801b004215343ec821280e70014137807280eb00d411c8293006a08e413f8ab2806b034c01a8239000a07141248005035208e40d38231038a00d4312861d272e07a43538509075100d601a8239000a06a4009801b034e034c0e28231020e1e3403a86a50b0207a2083c239027e17ec56d40d381a608e400281a90036069c09a81070b02527c126c7d92d19041e0698239000a06a400d81a700e607a491787c32d1a58a4a4f403587ba034c11c80050352006c01282f5049a04b41ef82c900e6494c01a81c521de47bc3e787c3293e1184083928d087e49d433987690c590f7e11c80050352069c1a983df046259b43db977687bb08e40028323038a0fac0698323047200140d481a70462004c012857d07ba04222fdc34113750c8e11c80050352069c3ec85fa849315e40394135847200143ec803481a7006c01285f1049219240f48073049a034c1b6832281a7093400d802501a64e5c09a46498492006c01282c90c920d4c2bc81308c930b2411c80050352069c118863d8f9a0bba124c2490472069c0d480050bf71efcb4642498be200140d481a70fb21f343e082ef065e09241648adb10422b922f8c239000a00d43ec81c48b4b1e9496644b987724bd2137c26f03d1119635f916c87d701cc70281e8849b0f2412642398f020fac11c863c88ab00140d581a7294200b2212d0c3225a07ac86b43dd8026006c01082c90f9a1f6430d424d8f621e9cb19824c8753177c2ff85c90b490136026862b0c4a18743178b55102652d20f4c62b0c4a187431781e92c322bfa18ad351107107a6410881d160904fe19e8349136d01ce40396e2809b207440a8b5c800b001418a8833062a01cc1d48073027e013452b817f13bd01ce09f807313ca062c4d0407382fe05e44cd404d800a0c5409f829f009a28ac0c3957d157501360028315027e0a840268a2702fe26aa026c1e9062a0e84002813f053e10940d48013003655a451981cb009a032c45d8a4b102a4374ae3925f00e6140c2f8404d862a0e840a280050c5e1874315829f0c4a4e3421281a9034e464c77e804d263a0f748d441e9862a) (q (ReplayFast.packedGroup 6 0x9144ea8525136a0e542e983fd07f60e841de85591346050c1dd88c10c92264c4c2891d2ad21ffc3f785f310661c344ed4559874200121efc5d307fa0fe4aa783df108a0d94ae74537878e4102215c42b26b1147e22985fa88070664201442b8a3e04d2201c403048a284c2158b3c8a5300b496e44959072037a215c2450856119e0bf8a4c889316fc596442b8bd60914215841187420f040fa4403848a0ff41fc84110892175c24a8a13149a100c2dd856b165a14a42c9819716020f042c481130aaa119c485855911ce14dc58c456b8b9e14a612285bb0a52153c1fb83fd07f2065c580949b01d614bc47c86490ab2160a201c4490a9e14a42b585d707ee0ff42dd84028ad709141fb83f90b21125622485290a9e09141fb83f9092a15ac2c8cfe30b06117c74b456b8a52153c1228583089212541fc855988a611ac74e455380c225dc9e244958b66175c1fb83fd0807192423388f90805120e419848e804b0f04012949a88931044122844903322932224c2450892120c249c19916ad120e12281990ca1112e2478234889309140cc8b5710520914215c1971601100e09b852e8617072c1854245885609142a98483080619042248a1f0b92550ca4d808901d619b41fb83fd07f618aa224c55308061a141e184490f8a5722224c403090610ac2a986410b020fdc1fc83fb140216ec34c9573140a286435e849311da2394225442b8856125432085bd07ee0ff422a8448892b19042bc867e889310ac2bc8403048a2d342c08b1709060fdc1fc88e3089255cc5a4868f14f110ae122842b0bb212542ac811713c1156632085bd0282119a24ac5d90c8216f40a084030d061a12215c6410b7a09142a9848308060fdc1fe83f907f610ac24a8a590d0a1e3c34c9573147e294c35e849311d224142ac811913451256122849508063bfc32083f929c2044c2f085bd0b020fdc1fe849d0d0a17ec3c78559120e23ec29784d50aa6120c32085290b020fdc1fc85ff2562171c0a7951722f910ae32082450aa6120c20185290b020fdc1fc842b1dfe15ac577849d0bf61a64ab984d515c22baca2292b10d7a02348df9517230515ae12284032d4612560c589e0885709142018a59146a177c42f4245880619041fb83fd0856175c12281410b7a192447c84950c5a0f7c297852d02261e5c07580f70eee538451a856b14611256122842b0bae19042de814102ee192447c814d07ee0ff431683df0a5e044c08d878f0d0d09162a986990856100c3208245140a07cc51f8411138d09162c8842b0bae100c32083f707fa09140a1849511d223b448288fd0ba21724a4d80eb0a5d174620183fd07f2279c18194e0892b154c241840307ee0fec24984950d7a1b0c0449543143227c40de89e6848b164421585d70aa6120c20183f707f6192430888e90926125435a86c30112550c50c89f1073e0a8412295368b23154c20186410b721a6450281f3147e05fc4e3442b8aa6100c32085790856283c33185d10b7216422e8c579080607cc52481432a8602242a9848307ee0ff41fd891311de12542c8c699165110ae2c886410b7a154c24185790d3210ac59445918af20e6c32085bd0aa6120c20185db1492123c34c8acf1652023407b954d0c51154e41a84028907100c41a84830b621b12241c403106a13b42bc858109062c5c2e88b230aa615e42c08b170bae17242c88a008ba3160424184ed0806386c2e38b0f2ae61892241c4ed090651122a9c5ff0bc21744201864107ee0ff41fc85910c3a526c1d080eb2ad214bc47c89050c92154c0a18797146918764f3899d028619ca2c8c4030c8205042c883df08ce0ef41aa95690f1e044cb91459187ee0ff41fd81410b220f7c47e87970a5e03c44dc448389061872343c4030c8226744dc80f7018226d2341c78f07bd18762e3840309e62ce4ab9861c890717242e384830af21a0c2eb84f316511a0e20186410af20fdc1fe83fb0b2223f42978683022653843438a0f13ce045c4ce46878c820ff41fb83fb0b2223f429687770a5e03ac20180f101ee1a1c1ef8797136a15ac4dc46878af22742341c6410af218b4507867f81e22742241c14109e62812201c483137a120c201818b13f919261fe83fb0bae2442201c64107ee0ff433f8403120e23ec317c5bb0a5d100e2bc848315fa192458585d707fa0fe420185551472044c08c85e10c5d192633f86410af2120c57e83f707fa0fe43248a39079e51749a8811309862a5c2dd83990a5e23e447e8905130215643c783ed1cf62c1c40893088cff1724320848301d603cc7dd8ac68c9319042bc848308222bf2320c4830c8215f43244673822e119a336c69916710f7e1fe83f907bd19264e685790b022c543248b410cda282c2e1882f093a050459d865d15c6046423385d9148a3bfca70848f0bf61a6498084d510862b2c085841f01de1c6a336c649074215f45a08685105e0f0cabb465b8bea1724a4d81450fba1274263853c8c93120c32086490cb607cc2be8a0a8cb7196c3248663106a0ff41fc866d148a279c79383a1146255a44d18a3502320ed421988af0aa919c62e494448cdb05fc2be89cc8cb715e432d46638af2175c2ed8a0f03e6292232dc57d1675192632481410af215f459d89cd0bae05dc52294e10226170c2334649890619062be8afa8c5f103c56e462d8bae) (ReplayFast.packedGroup 6 0xc1e32d83070d05117628986f504ca11743b246f9916604b2363c5130bba1b1a37bc3d90ec91bce04e80b68ddf0efc1cf820529224822373ca8f2b364d3235dc29f077e20dc102852d0a1a1bd43b280658d3a0192296c39f0a591a7e35e966a860f062c15f83070d3e1aea36ac5bb0efe1faa34fc5d10d3d1b1e37a96f30eca0f6413246bb8a1a15f435d869e8d8b07fc13d82208d7732c465588370782123ca9b85811906042c63780a7194a03cc04784f322a10c1e15f8cbb060e20444098cbd0d7632ac2e3869f093a3bfc26a83d48d77177c42f8c8f0d3e123c2be8c8319620e5419d80f3055a1dfc16993292d610c1e15f83070c220afa183ccbb19560c1c34fc17f18850c1e77f80ad0d3e32f418386af8dc20d6a34fceff015a127441786df06b64cf463c435b8d7a13e414393990e5e0d741ad92f08d2f09ec0ff869e8d231e143c481a6818b0f2c0a386cf0746081414e86ef018a4eb4135809d00e656dc37c46838cb6062c64d465b857e196c341957d057e18440bf82bf0b020afc3168d351a66204c3488d171a660efc41a95c9199e01e43ec868f22691a463169543011205fc69a8d331a42339c40985bf2e551a0e32d86828d0f545c90a93948d0705fc685465ba67e0afc189865a8cff0e94315465b857e07cc6eb8e430cb62044409842f0d5e391232dc1f31c86196c6db95c7033e38ca32dc1f30b920e9c96f828902ba38cc0448093013216fc35e8217270e0f3c72242bf8cb6309415f81971c8119ce1d380048cb70afc0cc819d17fd0b6e14e82da84e30a7410283a70796051c37793ad2c5a01cc13886f9017202cc32d95b68cbf1204b40465b8b3207b21fed33f179d0c1e99f8c78857f0afc1fe830686d30ab4ac04307857e39b432f82bf0cb60f046f383b90ce60e8418380df1cd62044370828706d2371c96f96111cb90c1e32d82bf1bce19cc1fc8dc707320c1a1b4d5c706d23972183cdc703fe09ec1d083b9090620cc70382f30df655a46ce83351c4606c415681cb03f6220445c83071efd19ce612818b19710afe15f865fa67e196a15fc65b057e112c0cc819316e919060d7865e857f196c0cc8bcf18520ee42ea8815057e309c27f86e1050e0e240c986410d7e2dd460a866da5be2eea15fc815078220cc0c98b7507420fe42418bbb174a2f84ae381b1182a0afcbaa4663acca06a232dc65b184a05fc698465b830e06645c74651878620a467146498efe3cd2320c5d5103a561a225c829089518ceade936300d25262317d6e9003518b6aab85c9028a1f742ef849d0d0a386c263865b2a7616ba315c5c92a82057401f8367878e0d9c03e93da8c5301d4020462586ae19e230ec0110a4d184641a86988bf70f2c9a045d18b8e144c73f45b38d4a4c1a2c8c827267915d6417933c8ad720dc01745598536153e1ab88d88a8f20d4ab4452d854220ccb964525871e207c1429398848b0914966451f8dd6001a122c4df06c106260c481930489082e10581e489370e7c83e449386aa4dd2122c24513aa062c0c4446788f2488a20ac43108f2140cb2844138782179c28f82e287fb20a4ab980de82eb179c026817487f7140c20943f788760fb604a809b00350da648d85eb05924bb21b2c1ff09710c2620a82c9816a0b220c4c18906d20fb41b283f703320c240c389a2861320542ea85e7033a26f41e082e30822598c2c489cd02460c244da81a9138e13dc2da849287ef06644e84365848a0da40c48b43048a275412283f707f6065c58083a106ca2a8c0bf8a4d0bce0b8c1e084110b122cf42dd846702ba57142e78089165a1b0c24d88ed11de23f44c183fd2b6a03cc408848f15a5119e2dd824507ee0fec075824b07fa4ccc47f8b2d11de1b0c047849a86cb09140cb8b0108ce09142f382e3078210442c48b3d02460d94408953701bd0d9696f8365048a151c2248ad28a4725942ba800687fb0fdc1fe862e8a3f092c2c44493935a1126b30813488073eac29443ed86d2062412283ed080611245a183ff160111262248afd105227440c1844b149111261ff81991379100e122819d032e27521fcc833054248c21f6c9e1048a124a1efc523024603e491a4369848a284c0cc899c86cb09142db844886bf0f2c095816c861316ec2a34189848a100c4ea899d0b6e09144ea85d30a9e0ff41fc83fb03121e3caa7890707be278445f814313460c244088821089626f2184c3fb07fa241c45f814313460f3c2f6836906be0d9448788b112fa15acb318309139a10442ac43098fda1ddc089878f0a8e26d43d389b92706210c18483350c350f7e12289d503121e3c1ef4189848a27540c483ed13c20f7e40a83de87db09144ea83f907fa0624aa789070ba60fdc1fd88bf028640447fd851f1345062612289d50312204440a881d13c248bc4ed41898a9e14944f08189137214b4089812f079e0fb2296c24513aa174c1fe83f90ad6155408d852c831314944f0824513aa0f241f68591134606244de83a12e891646089945d13c115ae1fe83fb120e22fc0a1852da8ba268a1f6c24513aa174c1fe83f90aaa211449085f307da13fc4ed4525848a27541fb83fd07f21e5c4dc8525139a151c4da83a506a615ac0898633120e23ec297852d01d61ddcacf456b855e09144ea832d01820f1c4de8189134514962928559937a09140ce89d48a4b)))) (q (q (ReplayFast.packedGroup 6 0x13acb2c88d29217178c976836d0f5e08d42b184e311a712049f093fe8f4b4e5c2bb88110f4921e6a0f88d28f5f10c440885ef0f5e145c9cb85770f491ebe21888790b1a08d41ac87d31a7a01e4ae1958921c91e960cc819d0f4a30122c6c2350545076e10281da856f015415b8c4a82eb56f40ba45719192178c76c94c3063615c20bac58d2d0a05d2382c80f1d5e08f232bc7af013e195a355c19316cd19de35586770e6a1c1247ac3c104bd18a68ca91b303d6469a0edc1d903b6014c1c542dd80aa289415bc6b51dc9076e15b81db0c5108ee16e823a82eb1634b12817491db03ec39c425f8bc6162409181348483097c12048e5a73e01da46fc8712201236e1ca8c8691af548c45b48d58c2a5362353c6190c421a9a43bc14910ed234e97b9534919321e4ade959126c6572ca6348c3902a2f52238c815175502a6b4680a908e242d20f7d0e521a607bc89046578476195c34548c1a782003c08646578482195c11d45ab8b56594c003465f840e197a112c003073e0894a9248bf9c2638442048e0e916f0e8c98748b58b2a3fb2459c1a708722102004c07900111d2620e86590e9122a614b829319a5226e14b82830526356a389c4ff0e2509162b28244908311e428384e0824f02744204097824e04d404b488182925b3a23ec47909c23a0c11c409788fa025c00d423f848208fc022819490ff0e9c0ae487b85060a5c5e94873a61a21ca43ac6bd050e1cba246c353091921ce157833288fb11f400d4871adde44d242ac2f10f760ba2025c07900951f263e487d705d920b600196489057448441f9104900f024c4034825904a2fdc19b8be68f27049c0918792904b0cfc1a28df088fb065423e4807813201323d2c7a517f5021e2cb80868fff14843ba473981261ce23f6c0612e7d1f9e03893b300b605ba3e3c3792cc606523e1c5e707964bb42c48123025511260e58304846b17bc11a940b046a1124aba95590f6f1f5c904476f902a3442224c23508921dbc3db87bf8bde2074a0a47b783ba06640c38781902a2e523bcc815103a34ea3b7c449046a06640c3876f17024b7c0c38199171617bc1ff8b950e16505415095788edf061c0cc8449046a2e0c0cc818725be2e2c1ff8b9509ee1e042bb8b8c889355d411ac1470bce57943b783a725be08d41e5820525da1624059804d013259840ac8289008a166411d824307160a74aa49538846b1de41e0876f0332112440895370f6e08d43d8c815103a30ba224c1990ede1de42db87b10bce0f042c4812305c61044af283ff17ee308c224813517ce0264156877f2b8a03acaca833917551ec60cc87790f621dba3dbc44905c51ec617183f908924b7c3d88bdd17ca1c2c5e147b18baa179c20892df0f6e2f343d88bca8f6f179c20892df0f6e304c3858c208f6f175496f8f5d12f64b940f08c190f6313dc1e6437f86760dfa3bcc19d03321de4408881508b630123d2cbd917fa13dc3c0c5d507991de63b792df033a06645fd8bc72bca1e04602877906b21e561ef9661038a04d40938793809a1e360ca865e8f034d443d2845b015a4b3441286df06b6300a3bcc199033a2f1c5cf827f2bca2fa40e5876f25be2fec27b83a70bce1c2c601877928f24bb409383792cbe4d8c866943b17b2598432f804c8ef357945f48bc7173e072c3bc943b17b211261ef84488ef356f405691af2c0649523b7d33f27fe579417183c107fe56f4056819303325a2c5b58b6716f6072c13f85d50ede54dc5bc84ff0dc2206493384d524bd1dbe4198b79255a1b84979475f8032003408640578072015a3aad6a12b651d1600c843c8e73026400d47338ede0394293472b86a653e2394d63d131d1c9630c92fe839f1b840ff81cf12f51c86985871da86a256a38ac6e1097103f627f85d501f91c361f693328e17205427b86bd0e2508be112822f07151b1e2c993bc8cdb1dfcb5643fd9022207406f4189857e0c1c0c483fd182a19b440b881f185220ac613468380f2586a336c2bf03120c1c1fe8c15032206145ba819f171d0ff61fe8185171d0ff61fe8811102e207c6148e05184d0ff61c7819116ea17241fe8bbb1eda0e9c1188093013205745e7821705060f3c6148581181613ccad1866c87fb571c1fe466d8626309a32dc7df26dd08c62e482308ad718742114189832e0c1a005c189001506860c481a088bb081c0f24435874e18aa183c2bf060e2ffc32d84350ad620dc14f845d0d8d15ae613933f171e1c3433692df0d7e2eea21ac65b060e2ffc15f8c150d0615ac5ba83bf00da2f842be84350e151a0e1838c150cb62ffc15f8c270d7a19b45ba8179267e2e3a336c835077e0e84aa195572b925564ab483f1011203ac1ab8ba517762fc413a8d1517c1196e1838bff057e1a0c5e7866d0ba22e3c32d870d82f22dd2336c837179e196c5ba8179171e30545e7865b16ea123c336857d17c21c2e5dd955118391a0e18382bf17fe309c3088bcf050e196c5ba8c1502f22e3c2f08eff015a1a0c40888131852127442f848f0cda1b7c5f88be11d4e2eea341c65b16ea05e45c78eff015a0d6c35786df093a30a2336c39f29c23bfc5ba8c15011a2f3c41a848f0afa55a45f08c1d02162fc49c1884301ee028c5d295bd0396453232dc1f3171e18b40578c290bb6196cabe8c268cb7204c14386e106b612e460a81ff0cd9) (q (ReplayFast.packedGroup 6 0x2df2142c82725090a0e370822884ab0d0c5f341dd850a0a0c0ee825505fb20cc0de4255850607741428c17177a258c4089573185a123c5f191a5011e0e6436185bf04f607fc34b83b91e6a22343bf88610bd6307c2088b7702820544162952c83bb0a0c1428c171722502c1d08255177a0a840ee8c2d106614b4abc955917e62f8c5e880af174e0c4461288c90af601e4b34425582861b0c0478399106655a4add8bf317a20ecc0ff80af04f61a5ca96888510ca2244ab98255185a0bf43fc4283850a305c6008111280a25a44a993b7185a0cdc14191a4866f258c5de8c0117e60eac19b8be308b63a643ca8c24866f0eac1c783370c020f6c60f88c70aee4b94b7e496998020f1c9db8c2d102e258c5de804117a217ac33992ed0b12307c05a81e52cc22f8c1418c01102e0ebc4b4860092c7571c8d2445b871e2654465961707b50d6e2f3845a850b305c142835b01be30ac4b187b717a1258e408861b105230b230dc5bf0d7a1abc061938686b7305c6158285177a037c4088291011e1b0430b83991fd2400c4c18ba711160334b578be303ee0d5c87c813322e50a164b38963182e2f4408883a7280a125406f8811180230ac14285ed079e51749a881f52cc602b460f835b0dbe59cc2d292cd0f6a1e9c05a8bf31086097430d8be292d30d0c5d3496392c6259e99f940492c72f445de8c1701be2044ae3495d978a1e5c5e746db906e06f2273c5dd0a1a1bd436d84e692b32f045f38b7b2aa2308a19ec959067a4d4a4accb9d06862f5a366c6a30d9a1d9a4abce9903112556b2a91b10ecd254e40b9606929b2d84b4c8b8092930e242c29386928f2db45fe80f717b12516143887b178d18b6047808d16c9157634285df093a1f740a285c90c5a386c263855c89b7209c05587230b92136a45ed33f062922b64398c05103e30ba439c813102e300a426c5bf10ad136e2f683cf0fba4d4426d87608f1b22b41a6475d8bda0f3ca2e96632c290f9608c811719f5082604486bf005650d406641c9839232040798ca8839303bc0788dfc820b0d4c1578147020a0f9410495f50f0a072232dc6910eb918260458db088bb0e74ab441bb855a06ea22cc119022e33da224c2772d490d8608c879726210d46457931084db1dfcbad4041853a0f1c1d38147040a010203ac3a3028e0f1c1a982af2b3e5c0c17595f72bea0b94027807484d71e9c30484592ab64b32082c14707ca0d4c082952284170d44a754207aaf65cc20ddc3b1089104163ee83a32076081c1e482af028e57dc0dd81b9020a0794966887306c106560ca903a83b7082c81d407588ba1502039d149117a0432020c0410cb61b3403a80732c7102e61a982af078e46dcb2281250242079409a878c80830a7410283c7074e0514426823d04d6024c0ed838b04da02e40204673878e19ca112c1ad0eee08941754449868211224a1ce990f2e569a060c0c1063a009c03494252dbd25063498134927f0e8483e493d87422e22066c28d019924ee1a483451ac924ae19f8d72801324ac004933f0b6924de0ce8bb29257002499f9575030e066449583ff0f0124ae1ff818703322e540c38199046a24ac5bf4935902a3012499c821180924be14580cc90331b0c670476f811e319236dc7650ec611fc35186da89df20843b7417581d6567a004c00907fe05d21a6c3b109dd05d61a6881902ea06645e54819869a066460d4175869a00242ea82350b6a0f042f396632bca0b8c0568199176e064c0ff827b16e20e842088c13102a12e43708c19090620cc5ee817505e6597c5d186fb0efe587c3e791408b6b061c0cc8b8a89df072c8f2434d869a13bc0cc8bd489df0d3427785d5046a13dc0cc8bd3175a20642da4917830e06645c0434d89de00240cc834d05c61ec4056892f046a245a497c2350d5e24b6ae38bbe869b066448e88150baa06642778235124e0d3427ac5ef28290d3627a834c89df13bc11a819911862f545d6892b8baa13dc2da492983262da2336cb6902fa2e0a277c009106608d427785e7091e066449489232462104413a881517822f9c3368c229247205449149298332002441984ef091e179c11a8929082224ac2ea89169257571c27b8baf079a2ee2494d5c7124113be11a8199123a20542ea857b05aa13bc2da8927830e2dfa491c19316f524860c98b64923b061c5ca4917ab8e2f0248ac0c102150c2e1a0830a9227023cb62490b865a0dbc1f748db8736236a476cc110812308a134c81304d1195e1d3865690f30524bae46af90261aba34fc5bf0d3d004e0cb801290af207c43c482d874e23b2122c56704891e2e0a2975e85cb0b94416451d8fbe1472389c5c710ad154e40c871288670ed421943fd8e0e0ff222bc4570aa519461ce86508477482410283bf0536312c1cf823a871b0e343c54433823210ca371c66b0dc50d3e0fb834e91a713dc5fd48798d7a5d923d7c0f11be500260ce80088f4b30845f2825d0fed116e0268588801355d40cc8009180a08d45d9881506290026af2800908b51d0e1d280ff02b1163635e8dcc862b2fecae38bc6810f4bb41bc80870cc100262bd95750b1a00243d7858d001217bc18a458d8af616343a187a5046a17bc28b88790f5f17bc41c80ad1022169436f8199033a2fec601835b178d1d0eaba87af0bc608d42f7935125da20e41b6890b0e86) (ReplayFast.packedGroup 6 0x20dca23850d2afa0d0c1c482a10b020b544aa807909e6102488243898a1a0d0c053862d0b020b54279840922ee107c20e800d001e185421e8562854f55f415386db2ae6120c4ac42a7aae60a9a083d57d003b15f400e8c190312304c08385d710260e245b88179171620d42478bdd1eba25ec4c292e510c24ab45958bcb011655645db43899832204c2eb8519074207cc5c588352ad22fb408d8942820f00746098c1b093a177c2ae8b7102f22e2c77f94e110be19444218bdd021603dc26a84df0b024dcc603841f0e3500762be8189106a007461085b90a32041c61785d7071207cc2478b7917ca236c0a0808d0efe03dc595885910ba218c48888fd130e14d424387f08713175c41a939317260e84ab48bf502361182083c01d184220d41e185df0d0a157442f865116f24e4c5f2810b011a3bfca70877f2aa203dc4218bbf27f20e7c8a987bb07dd007641a818908ee175c00e81f30782123c2df86bd1026041c1ed8269073e55645b3956907de0eb45e18bc5066a03dcad6401d831211dc2eb8835003a1af440983db2ab213e44a6838902f22d9a00ec47710261af42df8835074255a4097955701d6550c04481890bae160427c82d5071200745c68bcd17de556408d86172405007628c8409003911863cb85190b72555c075858105aa1024230855688ef20d423b81f3091e16fc35e84db18462dec2928be689b71784a70885f10861a1424e8835091e3bfc1e081f309be13543e085810f8a13e49b9841f07de20ac1cf828488ef20d40c48477054e177c42f86510d7a0d0c2dc933d0aaa2d845b38b6909b617641db80af0efe56743f545558b7205e45c18525811a1dfc3f589891655136e5b0811b16d511deaa195570aba02240758c230b7e1af428c858105aa23b400ec01d2c010f6e30b80a70c5a463a1d6c61b17990e367748ef30fea3bc21a1cb8d02f22dca188cb6302f22df2153cb7b02f22e52142cbb516de3024aa88bda84bb0e6c1cc8b64820f0e541cd8b688177077408382850af22fec18882a70b022fe4418857d17fa1024279850d1176511c5b6808d04ba02ec1a192252a2e44121a1cbfb17f22ff420484f322ee54543a49215083e107401e865900ee2f648a882cd224d097612e948e866f461ca8b92b686232fec5d9808f0d860a9c2c0857d17f22ff4b0088f3111e1a5c1c642a786264ff2142c10703ba0a140c8831316e10a162c0831327fa017c418857d054e160420493b70686205c28684f3256e107c01e912a84bb1bfc4bc94430ac5041e0ee8285020e0c4460c8bfb03222dc45fd82970b923db41188bcb074e18ac5f6815d0126026410b83cf1836206c12e80bb066d0976049882d03da0974609433797f60e9c14b8231179617240ae8f6d0126026410b83cf1836160460384fd0dc2206ca478793031258c44c888470e621a3c5d1425d84ba2f72188c1dd050a041c1888c03066e3014601933f178e22b430d433789f24d44a2e84c328ba1c8c32e8843104e15f473d80ab26a2135426f87c10b02017c9b9841f10550c460ee8285020e0c440c88b7904620e9c5e9887b0c560eb426d8bf5185e22b419b8e99184e15dc3ca87a4866f0e3c4ca88cb17520f6a188c107267e251423b8525066e0ebc40d84f903222d9c7b683a70b0202243158bc9071e16fc42b83110c1625ec2c5840925ca1ff45e6857712b91496083933f128a11dc1d68555115a161c37084f90a49161e23b834309f23db41c785bf10ae160404489870c16232c47683db1e4e20922aac4770bc20f1caf293db0b12062405684c30686206c37085d709720d741344477904e02ac36f838f103e46e219bc34304622f52153c19116e5041e1538bfb066e2e1c602942727fa0e9c7b68099011217742c082d5115a16fc35e861b178e041c5fe8f2701f620b45ec80b7072a5cc4114897b13061b7c97288ef1d3e1a7c3c784770aee13ac0c48ec300d63a649908be8820f3db404484f90d7a051420496010c1623a41ca92e517b23a7c0838be90f2e15e40c44337854e2e1c5fd93fd074e3db4a1388270cba16042be933d0af22fa409782d517fa161c4a281890236102435e91e9046e47d2153c2a7066d0c461c7869f2a963fa2153d427030a13e49fe858105aa3db4044857d071e207c305840917190a160ee8311050a3064601819116f20a9c40888ad079e54c43d384da854f24b499f8bd2850b17841428bb3054e22b445e42a797660a445fd84f90d7a185c9a883cf054e0e3699f8bc6854f2ecc12395c7054e2044ba89278850b0e3c40f8297071a2edc35f828518360ebc99f8bcb0dc209e42c0872f09fa301a142cbb70d7e0a5c40f8285267e2f2a142c617048e0a121c6c81f0b220e345e0861b267e2eb21c6c555267e207c1c78fe91306222c35e8297011e400cb57838d03ee2e622c8c6170b21180641380aa8b234cfc40f86bd052e0a1615382848aab207cae3445b8cba136a1d5c4f912910d0e0c88b7a86230774a13831117f60cde0c28b8a8623185c35e831117662e1c1488337102222b42bc865d03122fa4097811b267a0a9c8f543378522023c27c8399170e56d418a900310a225ec4c185910b02241442788ef180a0b5434f85db2c02110c2c78bfd01ae15dc0b2855503110c4635e85bf071e207c14b88571306222c0c28b7f2d5e023c801838d03ee))) (q (ReplayFast.packedGroup 6 0x2d9c5b1878d06d118eeab987628c13182431d4763a76e55d21b4c33906d1056ea1e954702b5114640e84508ebb207467a418383064ee2168c277036207fc1d882ad067234743f182d08b3b0dbc2ce4731902a2f02394c68916fe06c45be471d928e1ebc385c0ef01e6326237fc59302bd1b961f987d90ecd05f60d6868902fa2da235dc6a30ecd1a260d680b9170503063cb80c08507204c141447b8d4611ea26dc50709b5186e34488948a6b204c30d442b8bd610aa25dc4bb003914c61d08534845f000c117426d8b7609b215dc3a10a61063e0c78dce835b0af415d40e781ce06b223ec5e908f910ae0a3842a8c771dbc6454587830e311a14cc8eb11f61b920d5c29903564b3214cc1ab0531155e15283f0820f1b8408343638332061c5c6402b857a00ac15d81eda67e55d2015c2bd05764cfc01540c18e523a62015c2bd05760efc1ce81870bde161c9c7814506ae194403688d907de155ca0a827507321afc015897b13064b9444581ed031218ec17c80c1055e1ed435d96b285f306645c241ed8056260c445897b25ca4e3c00493330112256c1b182f90dbe3c9c15e82bb001207b423c80bd2bb11bae1cc942a8db74cfc05c458d8b1a370a36cc9132c6a336a304c08d0c110306157839d01810fee23c83fa83db173c36c81ec882b1bac13384148c5f098c0ec862e8d77000c175469f902a24ca10ac7d7042917ce96c96f6836b51f40da428f851e352a292c64d299110de2928c0485770aec0c780b9086e55d22a9c1e702b110de0c3865103322e541dc8781073a174c2db8437172620ccabc956905422e142c38b7d1d3226444c988971202154c06585f2886f174c27f84372c611a4640a8bf68d0b186430a87b28cf320cc22e46638f0a1a442d944e98fba17a4274462d9042207460142bb8312061c15d460bacf216cc0d386a30d961d9a303c1a70b6512c623c85070bc6210425884390b2300d43ce447b8d3a1d043a6847b00410aee15d839d031e02e42f7800906ae0ffc2c888332af255a4a05855726662054004971d0af601e42f1850708f22324258874111bd16ce3b187650d3a00d22c8c0090bde08d4a0594150b0e4ccc04485628b0f06645bf456383fe09f438e802a8aaf06645ca455383fe09dc66543158a0e56ca15dc0b92ae90a0e35f83990505063e05c89168307060c0c78c34817302e418a82bb01720d5c2ab80090332064c2a98b668aaf06642aa86aa862b06645e142bb81720674124c199178d06b63b982ba81730c5405c819d0492112c0d64451902a383218ac0b9033a06b418a8451049215562f583a112360b24b4e445183322f745f3870b17c90d0e1e08678862b067405c81ad05fa067405c81ad062a0d5412483c10bd64bb4b318589074214d49b48843026257141648654862b067405c81ad10661bec124426b902a2f9a124c199125107a685991010272426a0d6c19917b103b635a88b6817302e432880ec81fb072c1a140ed817217b41e787dd028e4ffc9a8945d2cc60e94baa80b50012079c0ac80ed04d659840d6860704561d740f488550f9639ea076c5ed094a0d4c07640b98326067405c8811091e06740c980b9033224d205cc0fd03322db460282490172300a124c70b057e2fec96f8bb281730ee42ea85b7049206242aa8bfb062a13dc5d984510f1e1e5c05c8be88aab088c0d480190bd6141c0e282c92d910926004967907be088c112c5e7049103f61ce83570332089407e85350aaa154e1e08679073a17acb4e85892cc602d40f395c52e0e53acb0a42bf8d7e154a07ec0fd09062de207ec5b701f907860f084ff086d08961ab839d0bde2dec24185b7185e13fc11282bf0ba617ca112c6fb078219e41ce8147123e25f40158bc125be598460d86bd044a1fa22aac3c10cc50afe15f8535801214c62e7949b0826057a292ce9917d1139e3f1931289b71bb423c851d034e105e01a84172d3512ee27f84f71831121e01b942e88ef1e5c74c89091b4d0fde63a8e9918c90926283813507ee525c36e86cb049103b63d380ec87ef173c2f38479026a1e741fb84e288c32fcc616879718490b3e15683b1059d080ea1e820288670e4c0ff930b03621afcab6421d872a0872191c3c706450f261e490c48803490c1f4922687b71b0c1d743c9a26207ac86d43afa1f244b40f890d683ef430c87c81f722590eb6035812c850b337c1428cf2871303749f24361869e2424b6d435185a6102445188f108010d3e2eb83608687494cae5928c866f175c219879702320d42182cd69055a35da162d0fb027642b2160cdeb1c52072c6d042a7aad62642142c1b119a1097620c84ba84073acc67c84c083bb0ebc16041a187925d22076c3c926da46dcaad936681770e6c15680ed0ef60b2c3be883d060a080c0d0401d83ba007405d4107850e12e200ec579003a20dc450801d106e097460a8c130a32041c5b8817917161b6c5db808b091e2f743bf8b2b2aba14c212ec01d2afa0a9c1a186db04ba18b405385bf106e143499f8285179a2dcc5dc83b902821b0c34b827b03fe3cd4446952d10c2123c0a882c517bd0a1636d94e1106e0f442c0848f050a042c2798409066e45448bb95152caa107c20e91b100ee460c421865923020d3c3f1835525490d0e00e88370a1a511c1a1829f0d76139c37a80bd282616cc3b24343803a) (q (ReplayFast.packedGroup 6 0x14600469f800a38d234dc0051c591a460028e468d1300146d7466d800a37fa320c00517c518ee0028e028c5b00146fa461b800a38222f7c0051c1517a60028c248bcb00145f945d5800a30b22e9c005185516de0028b768b6b001460645ab800a36ca2c8c00519bd161e0028dc08ac700146dc4561800a37222abc0051b8914c60028ba68a3f00146b4451b800a3562280c0051a9113fe0028cd089f700146c044f7800a31c227ac005193913be0028cc089b3001465344bb800a32b225cc005190911de0028cb288a300146d04437800a366a1e6c00518b50ede0028d9486d700146cf4369800a14021b1c0051bc10d2e0028c7a861f00146ec4309800a397a17cc005197d0b1e0028e64857f00147244285800a34e2135c0051cc109a60028dea84bb00146e54251800a395a127c17f17c909264089633049d08d6261945c845f107ca8b803d20c508364098d0e84131f7c3f08020840f018421e41f589b215820f6c5c91f7507860028db91c6a571c6ec41ad8956545a0cec00528d506660028db91a1a37d20c9c00528a9061e002828483070014b728db881a700146dc8e4705220ff424a8e350c2e023c7f484f9200621444c1868d080e222c46e820d03061ed432080d28307023c360821e82fb0014a42411ba91e16241b693bc81fb207c40b8d3a81bf050c1ca82ad06d6317205cc0af076e050c1ca811b055a1e5c62e8f3f10ce21ac434883d112e22ac128830e805700146ac8da91ba60a2c68a40238eda149a004c0df000b06740c980050012008c99f938e804706640be8b67035a00ac05c938f0782008c5bd85d504d620cc0de89212d1607fc13d81b10bd6141c97691df015a01dc25c84fb0dbe43245b7845f298102e69c7826b16e2571c17e89208057008c5bd85d516ce16dc13581e116f100269ff8005800a002435c933f03325c7427a802b01724b7c9998209124d00ae0158559045d02e627a85b5097608d42ea85b704d6081a004c1ed000b07d40cc80050aaa00142e7949b0742246c0d6814504d611e405c8009031102e60d680050b9e4b7c1d0891b030e09ac23c80b90a0e4a0ca4d80eb03060d2c1b180fd09f615fc16a40fd8e5201da004c5e30a460434460851f110100160c180b9074200240c480fd0782092400283cd04ba09a2002c3c1001206241d0826b09ee17ac00285891826044c23b893d17d909761e0800903120e8413583cd000a304cae383f91771092605c80fd004609ac5ea8c1b2b8e0fe45e04183830e1a2207ec235282e00240c4826b030e114415088330a5a0be407e971c817306640c18555030614c40c480b9072a0f041d084bb079a092412e8269800a2f3212ec5310312174c1e083a1000a304c1348c208493008c0028c228307066427a941703064b7c2da8535046b008c48e41f5aaea09240fa82bf033208d496f84ed09de1754135893701aa032c27d81ff09722fe436f847906125a5211ac19911a507d6124957501720afc11a8199058e1c1c13581f504ba2ff20fac4ef0baa07d211ac4ef004609ac11a818903320f345fe8673086e2fa44c7879711560da45cf42bf849255d405c839509de13fc96f8199126e0afc60144ff8baa06645fd8bc704d2300a277c19900463012238c479283910ae0a286f50bc657c405e84708833141c2f58147298210ec23843fbab660fec20c842a88e3210428385cf08f216ac44084390b5e0fb4290859081fb09fc3cb80fc8857001c215425d88f2173c2f581471806141c26d857f2d2a001c215809b04b9114613581991716571c5bf440388f2178c2d5976109610c963c58188836f0e9c39c931a80470c9436d81b700464ffa1e6c5d303eb09ac1e641b7833a008c0db85e50012173caba83cf28ba4d44b3185a502460fb434d81f50a36100a0fac2bd26d613549d441b7804617a419283cf26a2598c05a81b703ea14a41d382c70723026c16442c784d6066445e8936836f008c0c48325276e4d44a2e83cf0bd2174c0a287dd0722173c96f847909d20b240db87610a4e52bc04d82c70e4a5d4a1c8c26b033212ec1e68bfc864b008caba431f81c20432011cced004500ae135802b045f061c5c1402383320e442258023072202e415e85ed105258cc35883250f8208d40a3839f078609acb45945d07e2503418f822f2c3d02ee1d880ba8723505c011938f035a55cc13592df0b6a13d40c3828717060e5422891b88047008c22586ab072209ac2db892104fa13fc37584518dbe10ce4148cd8872355cc0c98b78830709ac0c38b7f1726158cae38089266616d2011c8292ae60f0c2f48cd92bba1ac436f878f00460e842ab402384d600ac2f7866d0046161c30d8763051a10cc0c142d182324782135c26b0c5a0e440c3826b05a21b6c27743919042204499e8391030e09ac16881ad19d509ae228826b10221dbc0c3848f0ef111460c3826b05a22044228875d01561c0c05c426b84d606b41ce88112b7509aeab982d1033209aa1c8c2d1102257e405c42d185a218ec0cc87b085a318ec16881990d3d0b463bd83a1102218ec0c381992ad200bc15e869108e2230c3c081cb07f218cc1798731072206c47ab82d08ef718ec0cc89228ee71a9437a8fb682c350f4aa38160834f02b40d395f08c771dbc31d862d833218b23b7c76f089618ec9c8476f8c761efa3b1cb6516d6) (ReplayFast.packedGroup 6 0x2a41df8267031e036c0a483730702052c0ac801a81b707cc2d68373028a168c2cd838126da4d9c0de81c30d6a036c00680e31e863b24260801d1d2639dc1a0860881b724c406d41bd828e0524b5481f326b620d40de41f386e605141c096a6837b06f41c681f3011605140a38c31189e3b7462c41f3828e330c69f8edd1a8d06f60a2814719aa2eac6a68c5f11c235e20c7c57926b505663dc970281c7528cb7a40a984c605241c08147077e02a41aa83290656018cbb440a9853e0a6c1338263029205140a380a92d524d6c2be810b0b0201e49d783108153166c0e186b5015201e402d806f007a54cc03c85ad0b46038c2848f0a8153168c2cd814701520fa49ad85ff0fb2133c2c082d512da490476340e38fd6070a029c64300a60e141b980550d6a4d0a06dcf4329b6498a054cf432a8a498a015c8290011009619d82ad0efe559200ac01507fe07cc015804510220e841e080150bce1624403815f0b32056401282bb003a1044b3182e32bca1df43ae837f0bde036cb2f8451047618ccb218268808b06f4004402b804a005417180ad057657941e081f3074200ac00483f12ae656ec13a826b0efa097413482c1076207fcae686968057005415d802503e6204401583ff04d6571c12e402b804a005417181f3017e0ffc1344025802a0b8c012825b11e900960128015057600742f384110782598c17195e503e60e8402281f700560fbc40880a901c61fac30b8195016a079c05f87a506fe063a071c29f0eae1d441b187b30c660f6c28d402b87d20024add83630ec61ecc04786c30056120c0c7402b81e600aa06dc14503ce020c16f40a9802a179c20881f3267e1d8a022c0150782179c2c481232cc60aec0f983a1100e056402292312a6a08fc3a7857b0a2d01160128015057600742f384112bca07cc14d82a10f4a1d8c004881106fe1e540c740258fe6005417180ad05760f042f3858903e6091c05a825f04b602a4012804503ee0a8400480db06d60fa407141f786861f5c91841bb84fe1402054c01507820b8c12f825b03ee07cc15d81bb0826179c20885572bca16ac05a8247003a162405480db0a021a240e580f3210906ee0f980150bce10442ab95e50b560f042c48113057600741d081590e8603ac344833b055a0e543bf82d3113a229c0dd850084b700e401b95c483ef02a40fb825b0fae0d0a12dc01503e609ec05481f703fe0e8415d82e3078202d412385e70b1210441f4830904b50ede83380d122450c2606d82a505e61d5cb0d41f784f607fc1d0801505760b8c9de8595048e179c20883c12cc657940f983f10df615c4b2f82f304b607dc18481cb0f161dbc324878c8613416c85a808f036219b20fbc009078207dc3a98759084a587c3e887e30791096e1db84370c92147a0fbc2470bce16242b387d90fa2504cb0f83c929be1f8c21240a9891e02a41ab83428153005417183c104be0fa4b69401581525dbc9c1825b03ee0e842aa85eb094a00540ac425b81520f041d0825b1086026437f858884b702a4bb793830742009406e801504b61bfa012c1f3004a57120fbc0a907820e84421891b29321b1c2c440a987824104090812526760484092870d003a07cc05495c50e7251641aa893d0fd6185c0cad0f9027a424a054c3c107420d541f788330151038e3e9961a81530e8412580e3032a07cc09081250e1a02b40a2815f0b321bbc225836b294602a400e945b068e1fc4336818f0d5e17ba0cac15f0b32049409087430329038e0f98121024a1c3412580a90c2e1fac07180d1026a00e483340e38742597c89140a9874202a449e80bf054a41f2054c24b024a04841e083a1015254dc3ad874f047d02a60c4812529465a8c0a283a10496057c2cc86ef015a0484386801d03e602d409a84d503ce011c0228009102241f41aa827506d61f4cb0d9379064223540fe81f701521fc41a385ef031e175c38a40a9a0be43c487b90fb09221c24184401587825a7400a8588804b027c04983c101320d6ca4d80250b260794b31813101c6089c11583f901510dae228836b0a361abc1db40a98242081400488290686006400487d526c65c3c054836b08a2146c29a83b681c70f041d081450ce65a742c480e3002a0e2c2cc949a8ce70f041d085930b4221dca4d425b8782599439c41bf8bd60f1c355858925da598c0898121015a04d408883a72cc219cc39c862d0eda056407985191d9a06fc13680450d6a575447c823f04860afc448890504ea07f42eb83b904b61fd4988461b878e0794820460da5be0442302d2df2815180e408800888c31fd433584610f321834302894b0dc51186335896b1232253c49c86030dc5093e30d824f19ea118464381f31bee065c5f2446183162f92002c00508c11fe60029732860b001418242c1800a0b0200ec0050039125600284948ccb001433247f1800a396a3d1c0050f451fae002949c8fd30014b0b47cb800a4dda3dfc0052d251eee0028b908f6b00145de47b3800a36a23d8c00519d11ebe0028bd08f4f001441147a5800a374a3c9c00519211e360028dee8f17001470f4781800a38523bec0051c511dee0028d2a8ef3001460f476f800a38823b6c0051c751d8e0028de48ebb00147334731800a34c2394c00519711c0e0028c448dd7001469146db800a33fa35cc00519e51ac60028d368d57))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c2f380b301cf065c08880e70039021e04383c1073a4cfc0dc835709065a7a0dcc087002a4cfc12e95e504be058c0dc81ce84bf1e4c0c585e4839f0b1c0c585308373021c02288112bca4cfc1e088c905c6097c0dc801502aa02b413f81cb06ae120c0e785d3003a16dc3708259112625f47b58ee10eee1ad446b41cf83960d04866857b00f10556277818b0ba9034e35f8813039e1fba043c5e7028e04441ef80d301fe071409a804d25da1204043837d02aa157a069c1111f7612542e7801d032e034a1a8cf270221094620d88b483570e4c0a081ff011622e442c8b2a8343205c128411d872a1dfc079835081a715ec34d967902224cfc3ca83a502fa0f7c187856301a61a7c48d822481a7023c36195f30d2d02ce05993b70d2102ceaf28781022200b42b1870700121e5431686ab102215dc1bf876c805b1c1c24a86ab0e0e00241e785ed26a25174b31802d02420a4410888110e0e06841cc818b0dbe13d48dc869f09aa173c1f68e8326560472016c3cf0bda598c35582110e0e002440887810732062c27a802d0eda0dfc31681a901a60782016c0090bda0f3c3ee8811028e173401681e108f24d7c3b0402d879e17b4b31945d26a202cc294802d0bda1f740a380d303560fb4072971e86871c1c24a432180ee5db486943098a8a0e22179c33d28762f62133c36d2c09083e133882b107e083a175c76b275d0b962b284531fe90b7e845908f088e4242169c18d187104561f281151a410b06160834906823842160c92b1af90aee3c082bf06c21db214dc53103961792133c82b220e110488a42618b2e52b211fc32117d5087e10f8d25045305fc00e421f83a638dc00a8caf043b062c00e41d3832e00720e1c24f01e632d20dac3a10a8d05ae41a8c0281f70e740e940e7acc606a2066c4c90ec1030e0c580bd89ee15f427b857918da030c63980bd01ce31d46378b651026118a061cb65032e030c63340bd82d6319c0738c7509ee205c05e8c330bc203344188c7301f626344c7897d108a213463585790afa2d946378c6d069e16ec6329765078e1ad411d92ec81f731cc0738c75102e02f461984f7267e3184b1881b4819b05ac63384f70afa31b406680fb036b15e463740fb98ca039c63a881707ee263c422834f16c9033627b80bd186615f40b58c6701ce31d46318817091a03346378c730bae03ec27b898d12fa213434c8c6a82d7318c05e8c3309ee04ce41a848e81f73e0c99f8c6081cf02f461984f701ce20bc1e780fb066a0fbc1ce8c630cba319419d8b6481f72d9427b80e7017a30cc39186510afa19746378c6318da31941ca877f055a09b4079884a81cf319c0cb8b64818713dc06185c52ae103365b280c3032e319a061cc6d09ee20dc05e8c330ba2123c635858118c631a428684f316ca042c03c80f3211d02f60bf8b64816f08fc14d82d3017a1ed405e829f04ce087c14d80b7026603ec0b580c3097205e499f86b881871afc0e1829f00120f9c40883bf04ea06c4b6080cd0186034404580770f2612ec19c87830802465c25084ad04c20e2c07384d2819b1afc0048811019a222c4c1930b0b6d05ae0048811003a19042f286bf2666022419c81b104ea345420080eb0c2e12dca4d40fb826602dc05e829f0012099c0da801507ce20441df801d0c821eec35f93331236050c04480cd1052221444585d510ca4b944c1816b0776176c3fe95a51eba1e3c36f8779058203ec31741b5826602dc05e829f001220442db86370c8105ae1dd827503fa05ac10e8404826702f414f85d2816f02f414f85d304d202f414f80091022099c10f8145002a3c9c41481b5003a17543dd87790bca0e6435f8223035216ec00c87ef045211e405b897b0dbe4b94aec8956817b4cfc1df829b053e087c133800907ce20a40bf881104ea502c14286b10b22051435f839905be06d479386db0ef60d042dd82bb0fde25ec4c192e511163a640c485e305ca022411081fd07160ac409983ed082a11e405e843b00f2138c25790f88267185c09990f885cb164435886bf2666185c39f86ea85bf1644a0582750d72061c1a396c1080242e4375965f2666016c257920b232d0b4e298818b02fe0b1e1e6801509fd0b0613995d3065d06d61df839d055e06d417542bb87061f847ec865305d509ae1cb95bf044109a699f940a84cf0a7c133421f853e087c133c3e90011087e14f829b043e50f4aa392a900120f9c179826704d2158417c824f0116415407b82c72df61faa134d5272552551c35f87eb09ee1a24b7d94190aad099e14f80090536087c1f3881105e64aa4aa28cf9035e09d413483af079a4cfc133426999f24aa4a1e82630815087e14f829b04ea4cfc134940b035e087c2c8817f0f69087e0448f27001220441cc94150d7e087c44589830fde16ec3bc817f0ef509a699f829f0012204414d83bf04ea502c0a295c526660074172817f03fa16444ba86ea84cf05e42c8808b1a263b8211fc23f04bb0d2c0c587ae847f0054a10423b8a0a171c3aa8a8e83ef1ea402441f38b1a1afc3618e62837b1afc635418f8d7a1afc66d415990323492071cc730d8632ba06dc11702323402054c5130ecd0156054814900aa0adc3798c4a80ab02a40a280550336289202ac0a900aa1ad40a281470c86014c77284cf09aa0994a0540a981520d5c05e82630536) (ReplayFast.packedGroup 6 0x82e0c5820a844b14348314223868237b2110cd6d068a36120ddc1bb06920d1c31641bb89f60d1428f40f7837616dc32080f70ef106ee3fc81bb0971084e68581771935082e5b78c5300f2082c63f834709b215f4651825302161dfc84487d1212d082e9818c9509b204cc16a4209ab66540c31f41dd803e0e940d486550aa506fea9a83e928b506de1ce820a833b451405b419387720a9c400417d8d76141c303417ba4321f8c90e40ff8f26072c1a540e7a80a04441a8817b04e20f2c07f838f032e039c2f285ed0bce17542f488170fd2077207fc3cb074a1e0401286ab02fa158c0af8fbb0b760e6404480eb01fe03e410987c306be04ac15f8307026201a415d834f2d8e1b7c4838273121a23ec0fe84e7044105ee08883a5280a05ec00e81970f0200940be815f1f7603fc07c81930e7206740d082bf00425b1c18341a1a8ba018c9a8419d82f600740cb830f102204440cb817d0f0250140108e05060e0afc3f484fb0396025a0c9c02502be4ef4b8081c5004250220bdc111280a06a411180190a0e11e40e28021059217acb5b84e282db0f3413f834a826b57f4151412180a24be40944105833a060a074c08d02da161a04bc34f115e5872047c591002a02f2042c6b9002a12e2041c16d011e0054375404d810a14f2020c5d30316065ca0a82f9002a1a42012c5930b62025c08885cd0b9e1db434f86ab280a4edc15f804d0c5a0e540798083079623342c480410f020cdc01281890d6a1b0c0918563053a06da020d5e5008206243c8856281071db431686ab01061e04af281891d9a03a4361856281d357940c481bf061d020e19b80210311013604b808310220444a0293b7057e1aac2e785cd0eda16642c98595074a4cfc18781052cc204843c0817b06ee01341ef80f901d206240898192809b164c2cc9405074a59840908781061e4edc15f86ab0b9a1db409a816f0cbe044c026818903270d3c3cb84fb121e22c41854135826a50120bdd66125da598c09a9661074a007c15880f90aa61534116822b044e05ec17887cf2e6904861e3903b0b1204843e34105861e1a7c2b181930d2e07fc01088851e6a06244828777069e1e041e3835325da5aec4a0408382221aac08282bf01060084a0140838d5617343b685cf0b32164c0c496c708c61e0431683a5280a06841e3903b2cc24bb40418588820b025c9db94048107020c0f24097820a025ca024105820a173c08841058312082431684950c0600242c98111074a50141e7945d0342598c0828131056203e43e442098c061aac231876d0b9a04420f0c57d083d045608a83e51c39070e40887da83571ffc15c812c8207171c23c810283434cfc0f0416d811e022c25d41298cde52e208ed09b026e42ca063c71d0e1631f2059c24f01de070a04ac095226e1c4489e40958e121c6489f40878af20082022c19703160f1201bc5c909864f8201ac50d2826511a010d33f006a008400e857b006e005404385cd034100d6010857b006e00d40948015010e00742bb811c806b179c01b80450a7d008604b8037002a179c0a384790b9e141cad88035102202542d780210a420e04af74095806e173c23c8097008a179c2d387df269e025404d804d10f20892010c0970dda1ba428380370b9e11e42f38147110200842d74035812e141c01b85cf08f215ec2f38147000e106444085af0dd21bb4010c521006a00841288224812f00dc00a85e7028e12543ee83cf0166169412281d308f2173c440855f09d204fcb978521013611f2022c0870aee15ec02283c706da00dc2f380c7002a05bc04b891b0591031e1e3836d05860054026891b012f047400e4045818e00fc02380390aee00dc00a857b03561f742cc8045092a08243508439012e1cf40b642098d3a1a8c10441ab8bce4bb42bd8577006e005404381ab0b9e00740d0d5e5023b06840cb862d0eda1a7c3c082ad067604720d5c0bf018e00fc01c8037002a179c0a385890512157c26482a32a6906860cb869a818f021c2bb82c306b5025e21c84cf04123a0c351921506e23aa2022c0070fba068434d4037abca011401b857708ed012e27c86e110e900de01b821c808b04441718037003a012c40880f30c8e0e5412f818b008a009405e86c30975012e1bf825e806f0b8c0888163028e00dc004881100963d744c0825f113e0ab41bf85b70e1e0ce40e7404b801220442918314806f57f4025803704b9012e043850702220f042f382a10d9e049c04b403782220f042f385890096141c08885e70246031c2b388410dba04d402180370af606ac3a0820f060b16d40c584d8835720cc37240c78ace021c283804b097a3acc09181112ae61efc1b582e30bce058c42086dd26f604d401e95350e820c543bf80c70fa2586c28082c7060a06aa18ac779031611da063d06901a2449a025c11106d60c5428383c10bce051c1c0852108e20c3425b83850862012caf8873b00f2031a025c431010e04441e085e7016a1624085804d19f2012a1c2c3810a42210439d873707e20fcc1b7879f0fa21dd218ac5e70fbe0c541c0c6cb116600d218ac5990782179c3ce8315008650bc976436b8a0e11e42f3814712ca147426d88410872105c104436381861ed2171c0870c82062c25c40978b12048c04b41bb81e218ea046c08d011e02f20dcc27b0375021e04383ff010e)) (q (ReplayFast.packedGroup 6 0x502c2e780ef030e17943dd87b50396050c05785db03fe0e641f58893113220f443681670f460c040c9967901ad061ea05817f012d03be11584fe8187023c01a93330906502a047c64102fe09e2046c1ff01a2032c10d95c107d5020e077808e806b0a8404180a7043a023401a8187016e030c0fd8337078216fc3618697110a223448288c50932125c2c5858f044a1d4c3ac91890bd60084183858906060622163d57302a907ee2bf81fa84f3062c04241fb9066061c05b8035043a020c13a848f03f65ab400e818b08ee1dfc25c41fb8542030e061801c830f0a8410e8083014e061c286808d20c6160419b41878b0201e201ac18705420874041808d014e0a7c01a8ec903f6418428690630196122482983b7001e56120fdc035030e09e441b807929f6145403082d0806b00d4150821d01060234053905903f609e614f964e83f700d41508083014e061c9c4850d00ed00d601a8083003a062c0bf8c30806b0a8410e8083011a029c0c381fb043a0a7c1508083014e02340c3883704f2145401a82c72c9e117c28a883705a309849ef42c78bba41940f5905b04c23b6435b40358a2a20dc14f82c720ca07ac82d8ed900690b1eb27845f09c909e6150821d0106023405387590e9a0894239906320ce12242349060844b01e419b906283f701e419b8224830f020c492801c8107020cabe80b681070074abe8015029a0a8414f827502fe023c49e8083058e1b6c1cc81cb068207ec04b8186843b087400e8279002a0a060bf86ea84f3062c25d421d843a20dca2385c5054255f4053850d003a05fc61f8581026601e408581c920aa034484742578d9e56ca11ccb8d00da065c684406d847234b4036877b171a204c697855d04ad08e65c682572afa1dea036c77b00da33f40da827880db1dec41a8ccd05020d5c0368cdd0ab233940e58b8d05ea4cba036c28104721afc0368d2c85030bd43bd8239106a3334678828119ba06c435f86c31a5a347c289857923be34a409782d117190a0667882390d6a0a0468f86bd1a5a55cc1b48d2e85031dec282962304f32e3412bc18b188108e63bd8835199a08e467e865d06aa06d46978c410736095c66e839f100614b4b968ce51a5a09d41dc86e104f1095e77089831116022c497845d19e108e63bd883504ae34bc2ef939b0ef615746208ee10736127436f83c30bbe0bd4666860f0aea08e46968ce52e2e0a548dc81cb07620a049328d1f0da2337212bc77b106a33341b5839d06ae01b4696825719ca156468c4257852a0ed43bd86e1039609e41ae8257112e15e44c896311a5101b61ab82f50ef620d4666806d0a1a3394b1081cb2c8e2e321b5ccf106d31dec2bc8d2910162e3213cc77b04f21cbc2c0831486b71a04159434d834e0cf414c88e2815751740558e7b26a20b8c9f94345986e1dfc620425d868a09741438d52868b09746c1433f887e4fa202fc44d00bd0cf6227805e86731a3c02f433789e6017a18ac4fd00bd0c3e223805e8617111402f43078886017a182c44100bd0be6214805e85ef172c1fd42f38a0e198a000c445000104fe157813e81a7005406941dd803207720b5c16b0081037e1d980de818f031c4a341298bc60e02029cf7300a50146028812885e31cd4a2942e38ada1cca16fc34905b30d1419f8d5e85ab0cf41798b9e857f04dc09e91f0857717249ca803925b50ae62bc802107fe5012158c64d291109ce4148272855b15f42fc85f52a250a9e00a8579036a04ba14cc5b90531063e308801c82b3063c0ac429d841e137c3b2425d85260a5413f8dda83eb097402f402389ba07d429d802284ef017c16f93070e3509ce383800880030da433288f7000220ea138c0ef01e236b2137d2ed0b121d84050824b0f0d02869c188430141097687a82d921e104fe1a9863e818313bc3c980c10e51049609283c7001a006409f420f88ea083c02f41af861e065c3d741a78812017a06bc6df0961025e0698041127a1b6c793877b0b7616441cc87b103fe0e843288357106655e414283ef0f7609d427f8379068208d40e580970e6259e40fd81af22321ddc3c496ab1e6a1ad4375847b04ba226442481a701ae13b432d425d83fe0d34b6183ea84a716441cc82bd048a010449e86db09fe061c13b8339039608d40fdc4491112220c0fd42458b220e640ff827d0e0e08d4004824507fa256c41486db110a0bdc14240d381a61ec405b83bf0c49034e2c882530db609f4793877b073216ec06986510509094ea6e92e2848b0e8412281ff04a302dc83e42458e0e002435f83fd05220e6411a83a112b6222c4c187ef0b0a41f441480b7110e0a1211ac0892666020a115c17f0a61082e8cb848722ad02fe29c88b480bf082c05f805e8417082c05f8304841720d4116820b017f0944115869b017e17c416a40bf845602fc11a82d5002a0c4c7174235845608d205fc22b017e08d6128869a817f02fc41a80bf102208ac715822b04a608ac16a85e10a6a571c7188db5046a331205fc22b048a02fc1b69541011209447158e3110261af41d5825384de375205fc0bf04a3005416a40bf848a08ac7158e3105aa4f6c05680bf0d5e3752122c5c9045615742ef8a650bfe203426a801d26a205fc68240a98d9e02a2115c2d504560f44122881100be065c0cf801c848b08ac0cb822d8d320072115c1970b69) (q (ReplayFast.packedGroup 6 0x16f4045801d0012015c05d8773273a1ebc35a81ff04f605e413587bb091e03da05dc18f0b0500a60c785e902aa0074014812f0f76176403a85b70b9e4b7c1d093310f6a02241cc86bf020a180c443825080eb05e43dd4029831e17a41e0933f0bd61ebc97680ad005204140aa8603002a16dc06787b5050e58c4370898d132225f444b8f6b04b21ddc03a4029802a16dc3d780ad0c8200a404481050c82055430180cf0f6a0e7c143801d0bae58c438a898d03fa25f47708f5d0d6a1de412185cb248255ba014c1550c0600542db87af019e1ed405a80ad050e170c1cd81410226007408285d72c621b8438a898d131e080442d897d11562cac0a88ee11ed61de407a80bb0d6a0b2c2f282f700520d5426a809d22e9033e04580ce82cf5c84805407580ea0a6a0aac041003a14cc020818f00820074a1393b5033e2de2095c7f3020b02c40158827045900ae01580b1280a1eecab98009030a20a4355402b8162007401593b7020a0024414860c8057041401593b726a2191426a801d0b9e4d4409587252b660b240219752825700742e7935109be0e4423e402b82224edc0154105a6a200742e383d509aa1802058c01d0baa02c46028105172a06443898b7b185e207c0cf41058162061460240cf83fe09f439040b1831e1752054c5310c8200743da8203013f0a340d88000810709e482e970f2e324aa48a784f1010501f61e3812b06be4bb42d081da80ef065c088802505110196017896680b3065c08880251f75004e01b933f0f9634f421a801302ce062c02c403784ea00dc0328105040a1c04a024037806e16043e540658b0200da02ccb9f04fe2f1a01bc07900ca016404f8359016202a403c8059039a01dc00e8275019e03540cb9535031608bc882807d02aa0e942bc803703c6062422c90a683c71f5c21741559932069c64b40b192ce1f2a054c57d01520d441ac40a980b2019403c809e80b301dc00e827500b2143403b82750f96041428b86f50bf6501203bc0770c1a041204fc0d521e901de28280a900ee0554102806500f209d404f870127f902ae107857d0845027e32b809f2ecd02a603c82750a26073405484df106215e437b40a98afa09d403c8513039a20c4054806501565d9c0f1829d0e6a0992055c07904ea1f6410780b12a6902a613a80a91a7a20c4b8d40a98a26171c13a86cf0156049c41880a90afa52ac12b40ab906209d405480ab032e08242bc818900f2144c0e680650416031408c8d6f04fe3742062c7d9214102ae05582932ac20b6c062831081572e7c13f8209178d01960fd83d3015601945cf829504fe0a2c6018bc71766082616d80c527f9019605581fb0fd20cd42be85790436144c41885c704ea177423c82f30e4e082469e808d0dea57fca91977700c908261d186cf0411086e13a805980ee0554102870102fe0162055c01d05820cdc13a82dd07a607ec3f4833500f215f42bc96d70312086c6b78d7f0232069c8518e9b220a04bc2fe85f90bea02ac6c280cf027a0d3c14c890684371fa40fd83350afa5b5c00e82c1066e0f4c03c82950682385c45f850d2209082e2bc871308d907ee16a81cf05260b620e7c2d5039e35bc19d8d60839f50ec1114059915201620e6c0c901aa41ea02cc0591a1d064e05e828b0799061ea9b839f06f209020bdd10f060a44720b8d11b060a449a0b3cc5104fe31da0b0c33102cd055644d825c80ef01dc1498295051636ea03bc07705220a5c6a04077851e360a02cc295199100060b0800108de42da000c1610002484c22f90b6800305c4908807702aa109c10783f500024b648aa400182aa485c2458059261a53b4000405982aa485ca1b88cf2776199c0b0920500b20cfa0b8c16108d642da0b3cec3065d058603c90b682ab058490990b708e6055403b8305242200f4ad583f482ab05540b385050039059e85b87d9241e11cc09d813d23ba4fbc8de415582ce05c40aa8507003905c63ec90b708e605849098077060a4844a2f921d28ee46f40b3920f05de0b2c3204167a16e11cc0b092130fa61f643e69221241e180c0b38077060a4844a3b88d1237a04e48ee4167a4421d2c0bd4161a16e05842bc948682c3257c8ee87d30fb21f043e69221241e487c90e860305f61da40b0921b0e6a05ea0b0c3fd0c0619ac3fa922f0f3211443be896b065e265c76c87a70e560d2412a41558c064d5a0a1d121226a1c7c89640df9026340a06bc7cd0a4902862be85812b35023e013819b0df1023676494cd1f4e229201ac0570fca00d202bc035011a173ca4d82a1011a0e8404782bd006a173c0b08015016e0a7c07580a10a621ed43dd80af01ae037c352857f00ae230483a40df802a1eec0a181b1016e07fc1ca8335059e0d542f240d7816e023400a80a10f7602bc298808f05421ed40d881ff07420af401a85cf02c20a7c03c879b20de230423c832501be24f42f240a1854202340478015016e05fc129408d9066023c1ca82bd016e00d415082752816058c0e7957302aa0ee405083630362141c05b83632816058c0e7827523be01dc06880cb011a097c06b83550415035e85c83e32ad102861a387b50b6e07fc04585c30399023e05082c7011e028400a8651018717540bf82848143023c33c80c305420a7c06b80150782066c0b880210141035e05b83b9011e00d4150829f04ea) (ReplayFast.packedGroup 6 0x4c42b982c280bb026c01b8001012601642e4815b002a018c0269763010e017403b90f106b20bd487091072176433c15182ab0ea61d1c33481eb048e442488581d127ae07e2043c0370002024c026941b0b924ef41b78169013601640ad801d002a04f42be8086813700dc000809300b2005402685790afa12947618687078e01fc04d93da812717242f0811a80bb01340008059006e005420380770126017406b95e506b22fac86f82630d91035e25283c706364f6c86f809b84c60a8a049c5c90bc2026c1f684a306ce037409181a304dd01de21787d701ed017601b801d000201642e4815b002a0174155968d0afa01f202ec50d0001013601b801500ba01dc359804c80fb01f40d3809281330c1c85e81eb21a1024e0cb8d7c810f00740898335085a15e411081891086175c195878f00fa14649888087120e069c2dc8454810f24ec6be407d832e35fa026c001272a0374026954106da0dbc02c858100fa15e43ec87c10f9a210c195867d28ea599a03ec0010b92178401b815b272a0374026954106ea198499f807c80ff4384871830721cd0136aa0837506da17842e48661272a051c10b804d25b501f62e485e101ba016400a8147020222ec264808721de16bc2a48843049252bcb4690210fb501de2fe800080bb000402c8037002a1acca9a405980b201744028951272901662f0948f0b12016c1b6965e8027437c09e90868003000401b80150026065c00e812b092a016407381250351016600a801d0b9e1ed4298815b0c8206c40494025802a009403b815e800300dc00a818300b20094000815e80b3005401b86ab030601640ab8001874a4cfc0ad81990546000202cc015006e060c2b1802d0082026402c8f2703ba00fc07395e5055e01f4151835303023a4481d858301ae467c03f92368303597c96c95e28133005401b8183033250f4049c6b3000101de00a935128ba00942544037806e4b7c00a8013032600740cf81bb00ee024c04c8197074e051c99f8025035e05742f5818100420c8c0c483590f02046474a90df2c864284113823e833f005496f801d00ee024c04c805903ce068424a861b01cd064e01b92df002a074c27d4037836e00dc7b6809301320e9c2e4815d042e00542f0819325be0074118862b032e0c4c154819f0c2a16040de88d502d506f621090e10d16071c86f8f27068222fa0dcc307214906de7b6809301320e9c2e4815d042e0f3c00a92df003a08c40cb8d7d1aa6361429a83131b0500de1d380150c5600da0cfcf6d012602641d385c902ba085c1e7862b03be005496f814d055206dc01b8f6d0bc20e9c2e4815d032618ac0cf90de836f00741a082c106921fdc70c85351ba1067e00a835905c209320c9d2d9100a05ba0c0d70f100a07120bec18b032e325a0bcc315066e087a0b8c01d057e43d48e68061293d05b626582b282d70db4aaf4129a22e0c148844107842606040c68c4281ff4244185908c81ef43d4878830f21ed03d63ec863c81db447c182911081d30c3c89340e3861e448a068c1712219033e82a813720ad030607180bd0d8206f205dd093026e42aa05ac271017902b628780ad016a545c09e81bf0173065c06340b5815a107432c850f2caa072419b8623225502b620e86590a1e59548d880f7015a44b489885fd0fc644d2056c0f70bfa17e42fa841d0c32143ca8b96550216143405980ad012a5bc475d811d098e043a056c8110e32025426a840a814f1fd471f409f8ad215bc18e403b8222027c01a80091052502c04f803504d2029c301803b0f2616dc1e680ff0682008406040a7813e00d400483e100761e4c089940b0b12179c39481190b6d027e04f8703078203ec134834b00761e4c1e6863302da03fcb3480792e1e5c648e1857f01ed027e0b1940a813b04a40be4097a53e4a44183929881174e9c3ed4083860e43ca01dc5b7124a00ec97183cd02c616dc0458097093603a40538082812f0f3414a816d032658bc020408b879a022c14a816d2bfa0102045c3cd00764b8c25c85b7068e008439483550116437c301846300f215fc23b403bad4600d405b8247054a16dc00495e50e52180c0208275079a0ef427786e12c62175c4c6899112fa225c423804b097617ac97685892cc602b405a81e5020e09640fe803b068e07c425c80ed0e5900ee01a80b7048e0a9404e83e9012e13540df8035016e091c152809d294601e401d85f308ce06dc35a84770daa12e204bd17521f6034403c85032545022e01a849280cb091c12980970d7100ae01a8591016e01041228035016e180c02080cf0e0500a62c882910052119404582350e0500a62c882bd09fe50f404f4005800a063c00e8605000a0f042f582fd00521622002c01d000a172c0c787b50bd211e401585d7073201940aa80290c061afcbb7940b1e4e00ac3da93310112221c05b80a880cb00140c7801d00ae141c419816700ca1eec2f5851d09b616ca032c5e902c6502c793864100ae20cc40485e5005601943d781b9017100160c787b50bd200743bc80bb0b9e00541d087bb000a015c419972d0bca55e4015864100ca1ebc13d80b8800b063c01587f30f6a007423c81550052180c1cc85bb0d7e1fbc141897b0f5e02dc9728e9f0f1e001439580a88177063c2db83d101762044419816b0052033c3d78ef9281502ee0c787790b6e)))) (q (q (ReplayFast.packedGroup 6 0x3060ac81770181071643f8616837f04f484741bda14e428c18790a881d344c4074910c835f1fb49128011035d039607284cf09964cea0ddc1971c7106de15592df010d01466a880508253035c0bc40098252002204dc09b0011027e04f800881430284004408d811a00220dac22d001106c61538008835f0aec00441a9855a00220d2d3df0011040e081800883470784004419f84760022099c133001106761308008833307b400441938d0e00220c7c55d0011061e37380088307075c0044181885e00220b9c265001105ae1ee800882d31c4c00441678cba00220b1c2170011057e34c800882bb1b24004415baaae00220abce8b00110536aa0800882634fac004412ba72a0022093d447001104469a6800881fb17dc00440f98bea0022079c5dd001103be2e2800881af20c400440d38bc20022065c513001103162828008818720d400440b18bfe0022057c5fd001102ae2fc800881531724004409d8b8e0022049c873020901fe8879129061e44ca027c30b225100be54780088007008403c8009005e000c2be810b0af200842fe837d00fe013c1f780050fb23aa47408033067202ca027c0070fba013a03fc009005e000c2be810b0bfa0df4289811b003a02e474040738a1a0022017c009000617f41be8ce30012160400387dd005e013e45680070fba0112017c0090bfa1664a234003801217f41be80030b02001c0178ce3117600242cc815d01f215e40398581009d01ce00485a106fa18ac2c496630261013e00387dd00e500be00487dd031e0272001c0090afa00242c080090b420df42cc815f02ba00fc8a485890ebe0b0c00187e1070e0e0c2bc818900fe3b0c21e850d0a0a185446a93e1003a013c11e802b0fba00ba03fc0090b32057c0d6837d02ba00fc2fe91490ebe5d5c03f802b07e101fe049807e813b0074058851310e5024e1be83830f821f64196803b1d2901fe7508ea9060e3a6a03bc5af0a7a0c7a03ac009000e20440d2407382fe00b2037c57900110196ac7800880b306240cb845880af5114004404b8ce20022020d1f323f20c1c8fe403b80b20b52017c19702fe33dc0168d11101633aa016c0fd041a3442014cf6d001100962be80088043160400440158f425d02009c30521490026004803b0316004a004c02101560e8400a800900ae004c419880907e200bc1bc80ef284205fc032827f0db64b7c0e580250a160444382807900fe3b648654025839609fc419802f2c421b34b34924904b601e4037805b0196071c35286288043002405580572af1004e00987bb01ae02aa009c12b02c6007400485d50026204440b86ab00ae0014080860b013a18643ef85210042059c23885cf2815008600480570d9e54dc09381c702d5004e2ea81630012004c0028101281600742e781450bb6058c004842b2b621ebc20187b504f602bc36f83648027058ca0240098012004c15e80250082001400e802108f200a401d802b0b9e18140544029804a01d2004c009004a1aaa009c009004a1aac0148025000a004c010940a805300943204009804a00241e8812b107100960c5803b004a01740bf818b0076009400a80090052062430186db00ee0054b63880b04723c9c35c4025831600ec0cb8041280a00b41d38025068500a6010940b028a053415c817f0082002441c802b00961644069829104f200a430b80930db60ef43d583550aee08e4aed80f30efe4714876803900e5024e0bf860306fe148c11c404b8c0a05fc00482b9107200ac0498279050a010430186eb2e62260c423804b0f62002415c87b71071024e04986050dd5017649f802b8056063c0bf805d0056030c01a818f0312157400a8079106a06d4153815b02ae1f040b4815301be0314b3a834119a905a63ec80b682b7056c859811901b60ce4663415b82a615f411c80df02b6334c69d83412cea1f14850415b86721c441b08cd481bf037c34a4157a26a42a40a9c11901be036a061c579005502de859813b2201021609d90f480bb1604015c035001202dc020801500ba4b7c00e8829050214d40614029810a00ac01440ed81da44aa094c57906fa0dec26382ac824b4a7400e813d0276447c8eb93ef23f5048e897949e823700d41f841118e96061a080c507045103ee87990f7060e43c2073d2a7252e0c1c94e40d780420012016c02d0ac502aea0280010221027e2c085790f821a147fa8581015617d42fc85af098e11fc36980952151026e01a93dc81133b0c04f4087802600740cb800102fe33246838f2704720e94aa0808903da03ac2c08079096a0cdc0d391050bfa0cdc1a683391176509a009c0130002501400e817f0dd6021cabc8093a80a010413980fb01860efc29a9420810f05fca028035016e0104004853500ef20a4142401380024b7ca02801300bb00d40ce4013874a173c0af80890002501496f8f270026010430180d302fe1ed43bc86bf073216ec3f7898311161b142a79420802755e4a02400180260002027c04f0665004e2f88013000100de810840f26c5004e009867f074a550401b80930af2129202cc2df039d004e000845b006e0054009933f1a79013609491228027004c2c08000802700dc000809300ee01342e493bd02a6016400e805d0fb2000401b8015002644ec3e9842e80ef00dc00080930b9217840b986610c5605749f097010caa) (q (ReplayFast.packedGroup 6 0x42c1ce865107de0ddc1bc837b013e054c15887cd05ce1e1400481a9058a131423f80bd039e1b4c3fa824303e600c20a9c0c300de00143d6802502160e741f783770042057cbb783f301364464b81896f029f00c409fc17f03164e4c35e8c3e813f030c03780050f5a0094085839d07de0dec1bb81890ca21174897802102be4854bb7809b000602ac3e087b92e060b5c0f181cf015a027c9c9411f8f5a0374071d09121160c1c84640dd80061dac07140d581aa2e7c0bf818b1992000462840d581aa06140cb800116f903560c8819716c502b608b815280d7009c097832725fa1f6a029d0a90616429a017c0ff01921bf409c90a90616429200ac06f004a053c1ad806b11a200543eb80d500a602ec056801d005e0142056c02500d6037409f8053025600541a987d7029e0d6c46881b3023e03fc01780ac8367009403580dd027e014c095801511a2053c1ad8353006603fa029c06b029e0d6c012807500a5005603a8025029e0d6c03580530029028640b8b9e80a7545c0eb80f302d6018c0cc4015804a053c1ad806b01ba04fc468812b00a600bc00a4053803a5b5c05680fe805f035c0ce809d02d212fc01380a0802b01ac46880dd004a04fc0a7807506b601340d980fd02d600bc0c3806300a64c34013830d078e005491941b382be01320ccc043094e108c4298619021d053e012806b029e037409f88d103321f5c06b8173009b00740bc804c83330094035814f033a065205dc0a1237e02ea0cac0f309c104fea81830906320e9409f416d8b5e05962a482e30fb5053e91d85110ed6055c919809d00ea1372072c16701b9013e027913281bf071c65b40dd80de037403580251086107cacd802e81bb01ac01280432a2e108c30c923300ea01bc06e84b301a604ba06ec147025d01ae9c58025041e48ec3b5923300d601d4081406b841e159c1ad80dd00d605e4000801d01ae1d9401a833702f901ae107856701ba01ac1078ec321a6448407b81f1220a0004012801d009a01f4099810a80d7083c2b38ec306b64494890856f01ba4b3400082b30c2a01fc012801d0fae1f4489580e90e221fd403582f506aa11840dd832103de401c831406ba20a01ac2b393692d6e09dcb9d852b20c6053c65b40dd841e159c06e812f0fae0d5402b80a927f903761078567075a083c2b38025247648cc3b58075020603dc03580dd04ee04f400e40138026428a041c08321e1035689591350616447a064d0f521e60c2c87b40bb804e034c0584097812e02ec182830f253502fe17682ef074654fa05dd29306164a3a051c09d016101360df90f4807f43f409e90968063028c01887d3227900c605d8031007e3ab4051804d036602fc40880bb013a00fc2cf80b0817f010ca5580bf020502ee018803f009a028c01291b0814700fc018911722460c2c8964095815603e4a3085450956127c06a81c881270074065809280d3193c062841c80a30014049403f9d5a06cc07c80ab018a007404a912d007e131c3ec85af039a18644b0403f812a44b4062801d015603e40189137007e13ac3ec81b31d5a16bc87c81950276038429e90ab0abe018c91980c926d204b443e83c7002900fe062801d012a44b401f90ab027618d201fc4c90816025489680af227a120426480c5003a41fc06f80a30e2e43a43ec80dd01ca44249d5803f0102430c00d821100d2435c99280508147031400e8095225a03948848073043e065c064840b034e00fc051802b004a38f204ac0c5003a01cc0578ead006206cc34681cb28c2203c66b80bb2126430c89c82cd0242120426384c9012a093c20581992ee9048605580f90b5e074c33a861908390326874840d0192092c83f40e5a8ee037e3ec819481ab011c07092db05ad00c601880d5080e037c0d98ead01c642ac89680af01f203bc03984c5099a133c04a947920fe087c0b281a71a5a14f409040e3815601ac07281e281bf035401880e32259035606a80af03c206cc06a867b1d5a05b485584cf20fe01cc2668031080e03bc0f2913d00de102ca3c87d90f823b0c983818902ca007419786f10232037a0f2c7c10305078605580d58062101c07781e10152448c06a833702f243a401a817d003907863e9805681df027406295b2806300c4884912d0c9e03bc20e8421001a4632077c64f1d5a06cc0178103008614e42114031a21200c42b380ef28c2048605d801c81df00c42ad8ead0366040a018cead0d1a06cc0f08ec321ae3ab40d9880f28c214448618425212603bc2a1853901e6137489c85af20fe00c426b886f024244da0f1c0f3098a07220f0c1df0a72040a0efc02f0206010c21186190c2a1d1429341dd818a00720e5d109225a0c1c88b41438042007409d80792101047e07f80b30672050a07fc0ff211d02f603c81dd009e02f488e8307221d013e027911c817b009417f811f2a0606b40578eb91d6e450c83590c70e3208640ef8047213204ac09b814f216202f40e587490159072e02380f90156127c06585af0abe02cc0e59609116d077e062841e83bb01e489941db86f60dcc1f78f5082f705ec89441d781de0274a8b41d381de03e429c81c883a348cc0e441cf839e447a0e5c5a90b4e072a0e7d135060e44420e6c02500de16a42d381a924661eb20e5c53b0a9107262d7800386ea000a0e3ccb10f2e32320bbc2eb0039) (ReplayFast.packedGroup 6 0xe6c4888863027605442429290807f0074004806f020d00f608a8167102e349a01cc0070066083c01a8021012e010c01c801d02760104094820f033a56ac0d24033806a001c010803d0066013401f4043803a04f40a1403fa15206e48514033807a002400e8f5100e600d43e6804d0f5a010c05790af006602da01ec073001201bc0c480af006a00740108137027600f43e0803f009e154409280472395013e0578009255e011c8e8403fa1e6154487f403d803a04ec09b8073015e00d40038009004200f401f80fb008f01bc0c481172eae011c02d947902ce00b201fc03f2395011e03781890232008401297570246016ca3c8695103e116201fd1cf060e472201ec01d01ce049409d91f7060e47fa01ac009006a3d4401f806f004a013c023803c809f008401a803f00123d44039800300de0094023804b8d4e06a2023c4c9281244bc043875e8087000c037864b2a921b4c35681a8807f00d40268009015602bc00e80070042009401f87cd0f82010c09e909b212e422c84c83d700e600cc0e282f102fa060c84a81a7014d00ce0108032808700d4026801d0042001c01f87cd21fa02bc880800921121f0401290f10a56010c1788032808743fc0c190fb0fea065c71f403f823e04f407d403d800602ac07c80af00de00940b281c8806b008403c8034807747348e48305239500d601a8007041e1f4c0ce82f1032900d60108007041e1f4c07687cd01a200ce3f18030805f0cdc160400f80a64292005d61b0141001e007802100de009400380950016008c062801d0a1e1eb2011c003015603e40138423083e186424f810e8017001c00180ab01f202bc007802100de009400583c70b124c8c011802b093e05b2015c00309920482011c021004a01a2005c007004200940348021000e03e4005800f012a00940d6812b05fe540c004806f004600ac42185890f5a099c0cf801c8057001c05580af004201bc012842325fa107c3ed849f0d0a18e4a2e81a10ee1008e976947929e205741bb826710865c1469e82a30076437a005c03d0fcd001e010800b01a600ac00380e528b9001e012806f0042003c005802f0046034c01580072a060024019803d108603242c4837706da0ba401d4033804a01bc010800b004601d40038423083e05a40c3809d01a6129c3b083cb284605ca017c0d300ea540c023854b242a108cacd8619005e5444259402f813a4d240b1836d2eee053408540238016034c0158021004500ae01080250fa6028c8d8402381a60f1c00a858880170094010800b0046108c30c959b032601d4007806f031200ac06b87bd01fa00cc00c80710062061c0038021004a008ca55804f25fa01bc00780750326108c30c80330d26006496f80a9094e066403b8065005e167408281550f2e1afc5d84033804602a496d8527096500ae025800a8047010c023812a801f05140a3800b80124ff2003c00f001601bc01280210a22001c00694712956566c3ed84d103bd001e005806f004a0084288809d260e10f4a2186210c2a055c2b58f0f09ba001c31881c2801f0084012950300de115c7618f43028a051c0048090801701bc01280210a221ef40af4009804201bc012800501860024005976f009a04c401a803f1d8601ac04195030a2201ec0ad800f0fb60bbc02e82e500665a44006959b00563c7c0ef400f8a220274a3892fd0cb2510c008863102ae008c02a800e810701ac026800b0012008401581bc80f701ac01f80c3004201bc01295031e1e152c041406b807e04c401a80c3009a002c004806f000a008401287c107b24c1c0ea806b009644ba035c15b0dfa01ec0bc402b807e04c401a80c3009a002cbb7800900de001401080250312017406d802b062a1bf4895912f015a510c219405d804201bc01f8ec3026200d4026800b0012001401283bd00ba022419783292892042c1c182b50dfa52bc0818178807f04c401a80c3009a002cbb7800900de00140108025007e03b410787c103aa05ec0c4806b002602b402e89148027004c853406b83ea1bf40358012807f04c401a80c3009a002cbb7800900de001401080252a06023c3e0947701ea07540ad86fd03d2062401f9081015a0ef4485408f80420094a8180c3009a002c004806f000a00bc023854b0846020e3ed808300ba063c342408382164f941ce961280f70034a55818702ae03bc0cd88030ced01ae2a88139211901360108078807f0c54059400b804201e40054033806602cc18a88e4801706c400480c3004201bc012819d0136027c085804d013a02c4069812f2ad20e7c0478111017612fa004c0c301360fcc099839f054a4cfc0378009025e009c099839f06e60db41b781b1004a027c085802100f202ac07c80050382002c19587c105c61a0c0e48033023e127c0d1400b82660e7c004809f00de009c0e0809b01860fcc15281b1011e04bc0c480250216008403c80dd000a0c9ca8581d926fe04b406c806b0f9a52aca3780310106420c836803f212a423482a909921161da433586a905f201ec005408381661afc05a406b801201bc09783270362009404f810b0042030c03c80dd000a1f6c035808282670024061806f07de55a41e0812e8107008408f813d0106184a04fc0c300de04cc22e812e8013008403c80c307e600ac01080c3004a01bc002815f0f5a485404d80030752))) (q (ReplayFast.packedGroup 6 0x2ac0628073000a002400582372a922354014843d225e00640bb80028017001c00480050042000406e84cf28f2031400e8073004a01e40558031027e051443f802903c6038439c875f06ae06da004c001004203742679479018a007403980790c2e00c40bf8158800b0094037802101f202ac0008005018a002c00f80790012078c070800d003210f406e84cf28f2007403988d5029d002e01080ab000200940378079018a03e4002800903c603742679479003a01cc6d28527002e1864313800b001a1b4c0a7400d90fe0294095400b80de009401080ab0002001c06280f9000a04240868357010d00260a58145029205dc897801a800b01cc26280c5002200346d2843d0392185430f964d056e1b5a001c52703c500060108079002600040ee8003000a001c10a8025004206b40959503005a03e43eb87d900de002c004831706364bb401580cb008a587c06a400b835a04ac08e807300890016003802100de00941aa80092edd000e0128021035a04ac17f803100de001ca81802d0fae008c9fe8005019e000c1cf800b04ce046a005c021004a0bfc0d6806f006204ac9fe8005018a04fa001c0c50182040436c4001802600b405580f9000e1f5c3e887c50fb200840378025039e000c0c4887f02560194005836f017a000401780270102072491981ab00c605acb804003800e1f643eb8021039e01bc0058013000e1f443e287d9004201bc01280bd00064ff410a803306a602e40714033831200d401b803301e2065c6508797191100de846911b0a56440a01ac18b01bd000e00387c50fb2008405e8013000602ac07c806f06aa062401a802f805e429409b908c806b04bc8d183c1019900ce8488307211500b6003806f028e05149fe800506aa04bc9d74013800e009400981451ea20d5c0854013800e1f143ec802100de1f5c00981cf001602f40c48033005e00b48524033800e01bc012803306a6405c9b48001225d00ce085875f00025092016c06f000e1f643eb80210026073c0058189004a045c88a910300660d540b38353021600040168239019600f2019c113000e1f643eb80210026073c037818901f2009408c803506ae00dc0658033008a08549fe403785c2021c03e93fd225e02647438036806b01bc00381890232045c0898021004a0d64085976f00da00cc0d381148067000c010806f01964b7c34a87190062128439281a8805f154485483072145004e76a8094801700140494009815603e4421812f0846107c0a38619093e0742003c013018a004c00387d302bd001e0038021005e00540de8039001200d4000800b00662e7c0c28b7c80170414010806f000e00bc1078ec300260024012800b0142570c1198479011900d6003802f00420414037820f1d86004c004802527fa00d400580510142570c1198134806b002406a8033804201bc003802f041e3b0c07b80130012009443895c32c36035c11982aa805f00bc030801300b605aa017c021244a004c04e80072751004e0038021003a004c01d8035006602ac017803900c2527c09d801d026e05c48e7830f239100e609d80f6806700fc01d803500260024010806f004a01040218f51007200ca021c01d0312046408b806102c206bc267947905a61162019c0410076004c019801c808301043de8056807b069c01e40418082010c010803b003a00d40bc80848087008403780131d8600ec197803f006a0074004802500b2081c31080f3028e05bc26e861d2b55010606b8126807b00f4683403f8042000c03a403b8042004c06e895f002900d6009801d004201bc0128035290e4c1c0178e850076051489781f6805f008403780131d861f041979307290e00740048025015202ac8978049005e1bf201dc0350fa603cc0588039802600840379487003a1eb42628073009500d6009801d000e008402681bd006702bc3d681db000602ac07c80af00de009426281e303520384a57808a802700840038035006600e403c8012807300e40198035003a0024037803b007e010402381070fa61f040038021022e0464021818d1872059c1978c490ff6205c0764047808200fc01c87c1006a00740038025009e010c02385410215013e0378188808301bc0c48041008f00e40108009000e007401987c1009a07d40bd8551005e444a020c01d022e00fc01d80350a6e007401080250472069c0c68c3e807f00ec01c87d30f821f340198035003a001c010806f004a06040c48117047200fc0d38115007a0cbc2ce80ed08c61fecacf8cee807f00e43e980330302009400e806f0312045c11c87c1006a001c0108041022a16ec01f4041800e1f040378189008603ac3e98181004a045c11c85190d1a00842dc852f11fe239c03c80408087010c2a8928f0272474a021d2950272475201fc5190d1a0cbc2ce803f0a5e23fc47380410ff60192020c17b0aa2017a01fc0eb00c900ee01c87d30f821f343468033006a0074004802100de009401d81810312045c22c82391a0e167428c81a70b7200fc47f826d0a5e05d4675403f91ce0cdc19e403b8042001c00e8035006600e401f803b0f9a001c0048021004a03ac09c80c703ea02fc1bb904080770074069813b02de07d401d805b293d00fe019801d000e00240108025007e045c22c82391876341c0b3851901e205042e081a71a2214bc2eb88f91206) (q (ReplayFast.packedGroup 2 0x43ec807f041e1f5c3e8806f004a00240de80e9000a04dc079805702be02a40c4811700164ff40be82150b1205bc1e3806709be00d413b81a70752444488590610fea06ea005c007004a0d5cbb7818b0689002600080070fb2008400a4005803a000e04e8001000e1f5c02b4001804a01bc010800100f2) (ReplayFast.packedGroup 1 0x1c3eb81b5000a000400387d9004201bc012804d0006144490a800901fe04dc0074005804201e401080070f8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37938 : (runProg 6 (evenMask 217) (s37938,get4 s37938 0) p37938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3237 u61 61),Z6568,(R u1 Z3 1)⟩,⟨(R u29 Z1056 29),Z4151,Z7390,(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5007 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z5621,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3508,(R Z6748 u4 4),(R u65 Z227 65)⟩,⟨Z1208,(R Z4297 u84 84),Z7678,Z1208⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5118,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2613 113),(R Z5964 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z503,Z3713,(R Z6838 u4 4),Z503⟩,⟨Z1376,Z4535,Z1376,Z1376⟩,⟨(R Z2051 u39 39),Z5254,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),Z6124,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z783 16),Z3876,Z7010,(R u16 Z783 16)⟩,⟨(R u93 Z1494 93),(R Z4923 u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z5368 u84 84),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z2970 u60 60),Z6400,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z3280 62),Z6618,(R u65 Z29 65)⟩,⟨Z1119,Z4188,Z7511,Z1119⟩,⟨Z1761,(R Z5038 u76 76),Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z5688,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3568,(R Z6768 u4 4),(R Z294 u72 72)⟩,⟨Z1242,Z4350,Z7707,Z1242⟩,⟨Z1953,Z5147,Z1953,Z1953⟩,⟨(R u124 Z2662 124),(R Z5996 u4 4),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z550,Z3760,(R Z6857 u4 4),Z550⟩,⟨Z1400,Z4576,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z5279,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2855,Z6180,Z2855,Z2855⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4054 u76 76),Z7090,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z4942 u76 76) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R Z5411 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3029 124),Z6444,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,Z6682,(R u65 Z67 65)⟩,⟨Z1145,Z4220,Z7559,Z1145⟩,⟨Z1819,Z5066,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z5738,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3595,(R Z6800 u4 4),(R Z347 u72 72)⟩,⟨Z1310,Z4418,Z7771,Z1310⟩,⟨Z1975,Z5186,Z1975,Z1975⟩,⟨Z2750,Z6032,Z2750,Z2750⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3811,(R Z6882 u4 4),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1421,Z4671,Z1421,Z1421⟩,⟨(R u108 Z2175 108),(R Z5316 u84 84),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2873,Z6244,Z2873,Z2873⟩⟩,⟨⟨(R Z930 u84 84),(R Z4082 u76 76),Z7214,(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),(R Z4965 u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),Z5476,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6480,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R Z6721 u4 4),(R u65 Z118 65)⟩,⟨Z1177,(R Z4256 u84 84),Z7622,Z1177⟩,⟨Z1854,Z5088,Z1854,Z1854⟩,⟨Z2575,Z5810,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z441 65),Z3651,(R Z6819 u4 4),(R u65 Z441 65)⟩,⟨Z1347,Z4479,Z1347,Z1347⟩,⟨(R u103 Z2024 103),Z5218,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2796,Z6078,Z2796,Z2796⟩⟩,⟨⟨Z722,Z3845,Z6961,Z722⟩,⟨(R u29 Z1473 29),(R Z4904 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2220 108),(R Z5341 u84 84),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2889,Z6360,Z2889,Z2889⟩⟩,⟨⟨(R Z985 u84 84),(R Z4119 u76 76),Z7319,(R Z985 u84 84)⟩,⟨Z1641,(R Z4985 u76 76),Z1641,Z1641⟩,⟨(R u109 Z2412 109),Z5554,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3259,Z6580,(R u1 Z13 1)⟩,⟨(R u93 Z1077 93),Z4162,Z7493,(R u93 Z1077 93)⟩,⟨Z1723,(R Z5014 u76 76),Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z5643,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3530,(R Z6753 u4 4),Z247⟩,⟨Z1212,(R Z4310 u84 84),Z7684,Z1212⟩,⟨Z1936,Z5127,Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z5976 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3719,(R Z6843 u4 4),(R Z507 u76 76)⟩,⟨Z1383,Z4550,Z1383,Z1383⟩,⟨(R u103 Z2061 103),Z5261,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2841,Z6136,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z787 16),Z3880,Z7022,(R u16 Z787 16)⟩,⟨(R u93 Z1498 93),(R Z4927 u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),(R Z5375 u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2987 124),Z6410,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3297 124),Z6654,(R u65 Z34 65)⟩,⟨Z1125,Z4196,Z7521,Z1125⟩,⟨Z1774,(R Z5046 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z5701,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3574,(R Z6773 u4 4),Z298⟩,⟨(R (R Z1252 u72 72) u84 84),Z4356,Z7725,(R (R Z1252 u72 72) u84 84)⟩,⟨Z1962,Z5158,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6008 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z557,Z3765,(R Z6861 u4 4),Z557⟩,⟨Z1407,Z4599,Z1407,Z1407⟩,⟨Z2136,Z5292,Z2136,Z2136⟩,⟨Z2859,Z6192,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4060 u76 76) u84 84),Z7096,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z4948 u76 76) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z5426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3034 124),Z6452,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,Z6696,(R u65 Z71 65)⟩,⟨Z1152,Z4231,Z7570,Z1152⟩,⟨(R Z1839 u44 44),Z5072,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2532 49),Z5746,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3615,(R Z6805 u4 4),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1322,Z4442,Z7807,Z1322⟩,⟨(R u103 Z2007 103),(R Z5197 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2764,Z6046,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3817,Z6893,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1430,Z4679,Z1430,Z1430⟩,⟨Z2180,(R Z5322 u84 84),Z2180,Z2180⟩,⟨Z2877,Z6264,Z2877,Z2877⟩⟩,⟨⟨Z934,(R Z4088 u76 76),Z7238,Z934⟩,⟨(R u93 Z1592 93),(R Z4969 u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2359 109),Z5499,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6488,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R Z6728 u4 4),(R u65 Z128 65)⟩,⟨Z1190,(R Z4266 u84 84),Z7631,Z1190⟩,⟨(R u108 Z1858 108),Z5092,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2579 49),Z5849,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3671,(R Z6824 u4 4),Z455⟩,⟨Z1354,Z4498,Z1354,Z1354⟩,⟨(R u103 Z2028 103),Z5230,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2816 103),Z6086,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z767,Z3852,Z6974,Z767⟩,⟨(R u29 Z1478 29),(R Z4908 u76 76),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2225 108),(R Z5347 u84 84),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u49 Z2895 49),Z6368,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z991,Z4124,Z7333,Z991⟩,⟨Z1650,(R Z4991 u76 76),Z1650,Z1650⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5577,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6538,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3264,Z6593,(R u65 Z21 65)⟩,⟨Z1095,Z4170,Z7502,Z1095⟩,⟨Z1737,(R Z5020 u76 76),Z1737,Z1737⟩,⟨(R u49 Z2502 49),Z5654,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z267,Z3536,(R Z6758 u4 4),Z267⟩,⟨(R u8 Z1217 8),Z4318,Z7689,(R u8 Z1217 8)⟩,⟨Z1943,Z5133,Z1943,Z1943⟩,⟨(R Z2649 u60 60),(R Z5984 u4 4),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),Z3733,(R Z6847 u4 4),(R Z511 u76 76)⟩,⟨Z1389,Z4556,Z1389,Z1389⟩,⟨Z2068,Z5267,Z2068,Z2068⟩,⟨Z2845,Z6148,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z3884,Z7054,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1505 29),(R Z4932 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5381 u84 84),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3011,Z6420,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3307 124),Z6664,(R u1 Z43 1)⟩,⟨Z1133,Z4203,Z7533,Z1133⟩,⟨(R u103 Z1796 103),(R Z5057 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2520 113),Z5716,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3579,(R Z6777 u4 4),(R Z326 u39 39)⟩,⟨(R u93 Z1286 93),Z4374,Z7733,(R u93 Z1286 93)⟩,⟨Z1967,Z5172,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z6016 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3774,(R Z6871 u4 4),(R Z562 u76 76)⟩,⟨Z1411,Z4606,Z1411,Z1411⟩,⟨(R Z2159 u44 44),Z5298,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2865,Z6212,Z2865,Z2865⟩⟩,⟨⟨Z894,(R Z4068 u76 76),Z7110,Z894⟩,⟨(R u29 Z1564 29),(R Z4954 u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,Z5445,Z2329,Z2329⟩,⟨Z3044,Z6460,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,Z6712,(R u1 Z100 1)⟩,⟨Z1161,Z4238,Z7576,Z1161⟩,⟨Z1845,(R Z5077 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z5770,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3633,(R Z6809 u4 4),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1329,Z4450,Z7835,Z1329⟩,⟨(R u103 Z2011 103),(R Z5203 u84 84),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2779,Z6056,Z2779,Z2779⟩⟩,⟨⟨Z696,Z3823,Z6909,Z696⟩,⟨Z1440,Z4694,Z1440,Z1440⟩,⟨Z2209,(R Z5328 u84 84),Z2209,Z2209⟩,⟨Z2881,Z6286,Z2881,Z2881⟩⟩,⟨⟨Z958,(R Z4099 u76 76),Z7246,Z958⟩,⟨Z1606,(R Z4974 u76 76),Z1606,Z1606⟩,⟨Z2382,Z5521,Z2382,Z2382⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6496,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3489,(R Z6735 u4 4),(R (R Z189 u72 72) u76 76)⟩,⟨Z1198,(R Z4277 u84 84),Z7644,Z1198⟩,⟨Z1863,Z5097,Z1863,Z1863⟩,⟨(R u49 Z2589 49),(R Z5874 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z472,Z3677,(R Z6829 u4 4),Z472⟩,⟨Z1358,Z4514,Z1358,Z1358⟩,⟨Z2042,Z5240,Z2042,Z2042⟩,⟨(R u103 Z2821 103),Z6094,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z773 u80 80),Z3856,Z6981,(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R Z4912 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R Z5353 u84 84),Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z6380,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z998,Z4131,Z7345,Z998⟩,⟨(R Z1656 u80 80),(R Z4996 u76 76),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2455 16),Z5597,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6550,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3272,Z6608,(R u65 Z25 65)⟩,⟨Z1114,Z4175,Z7507,Z1114⟩,⟨Z1756,(R Z5025 u76 76),Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z5662,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3542,(R Z6762 u4 4),Z290⟩,⟨Z1223,Z4328,Z7697,Z1223⟩,⟨Z1948,Z5141,Z1948,Z1948⟩,⟨(R Z2653 u60 60),(R Z5990 u4 4),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z522,Z3739,(R Z6852 u4 4),Z522⟩,⟨Z1393,Z4571,Z1393,Z1393⟩,⟨(R u45 Z2084 45),Z5272,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2851,Z6156,Z2851,Z2851⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3958,Z7085,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z4938 u76 76) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2316 109),(R Z5389 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),Z6432,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3314 u126 126),Z6673,(R u65 Z63 65)⟩,⟨Z1140,Z4211,Z7543,Z1140⟩,⟨(R u103 Z1808 103),Z5061,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z5724,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3589,(R Z6795 u4 4),Z343⟩,⟨(R u93 Z1299 93),Z4386,Z7754,(R u93 Z1299 93)⟩,⟨Z1971,Z5178,Z1971,Z1971⟩,⟨(R u62 Z2742 62),(R Z6024 u4 4),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z568,Z3797,(R Z6875 u4 4),Z568⟩,⟨Z1415,Z4619,Z1415,Z1415⟩,⟨(R u108 Z2164 108),Z5306,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2869,Z6226,Z2869,Z2869⟩⟩,⟨⟨Z926,(R Z4075 u76 76),Z7166,Z926⟩,⟨(R u29 Z1568 29),(R Z4959 u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z5459,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6472,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R Z6717 u4 4),(R u1 Z104 1)⟩,⟨Z1171,Z4251,Z7587,Z1171⟩,⟨(R u108 Z1849 108),(R Z5082 u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2556 113),Z5785,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,Z3642,(R Z6814 u4 4),Z406⟩,⟨Z1336,Z4466,Z7848,Z1336⟩,⟨(R u103 Z2016 103),Z5212,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u126 126),Z6066,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z3829,Z6949,(R Z718 u80 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4708,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2213 u44 44),(R Z5335 u84 84),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2885,Z6350,Z2885,Z2885⟩⟩,⟨⟨Z979,(R Z4106 u76 76),Z7284,Z979⟩,⟨(R u16 Z1626 16),(R Z4980 u76 76),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2395 45),Z5537,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6516,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3498,(R Z6739 u4 4),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1203,(R Z4291 u84 84),Z7662,Z1203⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5109,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2603 113),(R Z5956 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z3707,(R Z6834 u4 4),Z491⟩,⟨Z1369,Z4526,Z1369,Z1369⟩,⟨(R u8 Z2046 8),Z5248,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2828,Z6114,Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3868,Z6995,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1490 93),(R Z4917 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5362 u84 84),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u62 Z2952 62),Z6388,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z1007,Z4138,Z7362,Z1007⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2472 108),Z5610,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3229,Z6560,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,Z6570,(R u1 Z6 1)⟩,⟨(R u29 Z1057 29),Z4152,Z7391,(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5008 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z5633,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3510,(R Z6750 u4 4),(R u65 Z232 65)⟩,⟨(R u8 Z1209 8),(R Z4298 u84 84),Z7680,(R u8 Z1209 8)⟩,⟨Z1924,Z5121,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z5966 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z504,Z3715,(R Z6839 u4 4),Z504⟩,⟨Z1380,Z4536,Z1380,Z1380⟩,⟨(R u103 Z2057 103),Z5257,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2833 103),Z6128,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z784 16),Z3877,Z7011,(R u16 Z784 16)⟩,⟨(R u93 Z1495 93),(R Z4924 u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5369 u84 84),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z2975 124),Z6402,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3289 u60 60),Z6620,(R u65 Z30 65)⟩,⟨Z1121,(R Z4190 u84 84),Z7514,Z1121⟩,⟨Z1762,(R Z5041 u76 76),Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z5693,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3569,(R Z6769 u4 4),(R Z295 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4351,Z7708,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1954,Z5150,Z1954,Z1954⟩,⟨(R u124 Z2665 124),(R Z5998 u4 4),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z551,Z3761,(R Z6858 u4 4),Z551⟩,⟨Z1402,Z4587,Z1402,Z1402⟩,⟨(R u109 Z2122 109),Z5280,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,Z6186,Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4055 u76 76),Z7093,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z4943 u76 76) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),(R Z5414 u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3030 124),Z6445,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,Z6684,(R u65 Z68 65)⟩,⟨Z1146,Z4226,Z7560,Z1146⟩,⟨Z1821,Z5067,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z5739,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3596,(R Z6801 u4 4),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1316,Z4420,Z7775,Z1316⟩,⟨Z1976,(R Z5193 u84 84),Z1976,Z1976⟩,⟨(R u62 Z2754 62),Z6034,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3813,(R Z6883 u4 4),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1424,Z4675,Z1424,Z1424⟩,⟨(R u108 Z2176 108),(R Z5317 u84 84),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2874,Z6246,Z2874,Z2874⟩⟩,⟨⟨(R Z931 u84 84),(R Z4084 u76 76),Z7215,(R Z931 u84 84)⟩,⟨(R u93 Z1583 93),(R Z4966 u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5480,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 Z3087 124),Z6482,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R Z6723 u4 4),(R u65 Z125 65)⟩,⟨Z1180,(R Z4258 u84 84),Z7625,Z1180⟩,⟨(R u108 Z1855 108),Z5089,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2576 49),Z5813,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3653,(R Z6820 u4 4),(R u65 Z446 65)⟩,⟨Z1348,Z4487,Z1348,Z1348⟩,⟨(R u103 Z2025 103),Z5225,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2808 u39 39),Z6080,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z724,Z3847,Z6963,Z724⟩,⟨(R u29 Z1474 29),(R (R Z4905 u76 76) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2222 108),(R Z5342 u84 84),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2890,Z6362,Z2890,Z2890⟩⟩,⟨⟨(R Z986 u84 84),(R Z4120 u76 76),Z7320,(R Z986 u84 84)⟩,⟨Z1643,(R Z4986 u76 76),Z1643,Z1643⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5555,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u62 Z3169 62),Z6533,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,Z6582,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4163,Z7495,(R u93 Z1082 93)⟩,⟨Z1733,(R Z5015 u76 76),Z1733,Z1733⟩,⟨(R u49 Z2496 49),Z5646,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3531,(R Z6754 u4 4),(R u8 Z261 8)⟩,⟨(R u8 Z1213 8),(R Z4312 u84 84),Z7686,(R u8 Z1213 8)⟩,⟨Z1937,Z5129,Z1937,Z1937⟩,⟨Z2626,(R Z5978 u4 4),Z2626,Z2626⟩⟩,⟨⟨(R Z508 u76 76),Z3721,(R Z6844 u4 4),(R Z508 u76 76)⟩,⟨Z1384,Z4551,Z1384,Z1384⟩,⟨(R u103 Z2062 103),Z5262,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2842,Z6138,Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3881,Z7027,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1499 93),(R Z4928 u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),(R Z5376 u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2988 124),Z6412,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z35,Z3298,Z6656,Z35⟩,⟨Z1127,Z4198,Z7523,Z1127⟩,⟨(R Z1788 u39 39),(R Z5047 u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),Z5708,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3575,(R Z6774 u4 4),(R Z299 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4366,Z7726,(R (R Z1253 u72 72) u84 84)⟩,⟨Z1963,Z5159,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R Z6010 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3767,(R Z6862 u4 4),(R Z559 u76 76)⟩,⟨Z1408,Z4602,Z1408,Z1408⟩,⟨Z2156,Z5293,Z2156,Z2156⟩,⟨Z2860,Z6196,Z2860,Z2860⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4062 u76 76),Z7101,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z4951 u76 76) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3035 124),Z6454,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z87,Z3339,Z6704,Z87⟩,⟨Z1154,Z4234,Z7572,Z1154⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5073 u84 84),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2549 113),Z5749,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3619,(R Z6806 u4 4),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1323,Z4443,Z7809,Z1323⟩,⟨(R u103 Z2008 103),(R Z5198 u84 84),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2772,Z6048,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3818,Z6896,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1437 u60 60),Z4680,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2182,(R Z5323 u84 84),Z2182,Z2182⟩,⟨Z2878,Z6272,Z2878,Z2878⟩⟩,⟨⟨Z941,(R Z4094 u76 76),Z7239,Z941⟩,⟨(R u93 Z1593 93),(R Z4970 u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z5502,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3091 124),Z6489,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R Z6729 u4 4),(R u65 Z129 65)⟩,⟨Z1193,(R Z4270 u84 84),Z7637,Z1193⟩,⟨(R u108 Z1859 108),Z5093,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2586 49),Z5853,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z459,Z3672,(R Z6825 u4 4),Z459⟩,⟨Z1355,Z4499,Z1355,Z1355⟩,⟨(R u103 Z2029 103),Z5236,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,Z6088,Z2817,Z2817⟩⟩,⟨⟨Z768,Z3853,Z6976,Z768⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4909 u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2230,(R Z5348 u84 84),Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z6370,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z993,(R Z4126 u84 84),Z7338,Z993⟩,⟨(R Z1653 u80 80),(R Z4992 u76 76),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5580,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6540,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z3266 62),Z6596,(R u65 Z22 65)⟩,⟨Z1107,Z4171,Z7503,Z1107⟩,⟨Z1749,(R Z5022 u76 76),Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z5656,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3538,(R Z6759 u4 4),Z281⟩,⟨(R u8 Z1218 8),Z4322,Z7691,(R u8 Z1218 8)⟩,⟨Z1945,Z5134,Z1945,Z1945⟩,⟨(R Z2650 u60 60),(R Z5986 u4 4),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z512,Z3735,(R Z6848 u4 4),Z512⟩,⟨Z1390,Z4562,Z1390,Z1390⟩,⟨Z2070,Z5268,Z2070,Z2070⟩,⟨Z2846,Z6150,Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z3885,Z7082,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1506 29),(R Z4933 u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R Z5383 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,Z6426,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3308 124),Z6668,(R u1 Z44 1)⟩,⟨Z1134,Z4206,Z7540,Z1134⟩,⟨(R u103 Z1797 103),Z5058,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z5719,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,Z3581,(R Z6778 u4 4),Z340⟩,⟨(R u93 Z1287 93),Z4378,Z7742,(R u93 Z1287 93)⟩,⟨Z1968,Z5173,Z1968,Z1968⟩,⟨Z2731,(R Z6018 u4 4),Z2731,Z2731⟩⟩,⟨⟨(R Z563 u76 76),Z3793,(R Z6872 u4 4),(R Z563 u76 76)⟩,⟨Z1412,Z4607,Z1412,Z1412⟩,⟨(R Z2160 u44 44),Z5299,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2866,Z6216,Z2866,Z2866⟩⟩,⟨⟨Z906,(R Z4070 u76 76),Z7112,Z906⟩,⟨(R u29 Z1565 29),(R Z4955 u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),Z5449,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z6462,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R Z6713 u4 4),(R u1 Z101 1)⟩,⟨Z1167,Z4239,Z7577,Z1167⟩,⟨(R u108 Z1846 108),(R Z5078 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2553 113),Z5775,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3635,(R Z6810 u4 4),(R u8 Z369 8)⟩,⟨Z1330,Z4451,Z7844,Z1330⟩,⟨(R u103 Z2012 103),(R Z5204 u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2781 u126 126),Z6060,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z714,Z3825,Z6914,Z714⟩,⟨(R u124 Z1443 124),Z4696,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2210 u44 44),(R Z5329 u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2882,Z6288,Z2882,Z2882⟩⟩,⟨⟨Z959,(R Z4102 u76 76),Z7248,Z959⟩,⟨(R u16 Z1623 16),(R Z4975 u76 76),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2383 45),Z5527,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6502,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3491,(R Z6736 u4 4),(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,(R Z4278 u84 84),Z7652,Z1200⟩,⟨(R u108 Z1864 108),Z5098,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2590 49),Z5922,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z3679,(R Z6830 u4 4),Z475⟩,⟨Z1359,Z4516,Z1359,Z1359⟩,⟨(R u8 Z2043 8),Z5242,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2822,Z6098,Z2822,Z2822⟩⟩,⟨⟨(R Z774 u80 80),Z3857,Z6987,(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),(R Z4914 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2269 108),(R Z5354 u84 84),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2939 113),Z6382,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z1000,Z4132,Z7354,Z1000⟩,⟨(R Z1657 u80 80),(R Z4997 u76 76),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2456 u44 44),Z5601,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3211,Z6552,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3273,Z6610,(R u65 Z26 65)⟩,⟨Z1116,Z4176,Z7508,Z1116⟩,⟨Z1757,(R Z5028 u76 76),Z1757,Z1757⟩,⟨(R u113 Z2509 113),Z5666,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3547,(R Z6763 u4 4),Z291⟩,⟨Z1229,Z4332,Z7699,Z1229⟩,⟨Z1949,Z5142,Z1949,Z1949⟩,⟨(R Z2654 u60 60),(R Z5992 u4 4),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z531,Z3756,(R Z6853 u4 4),Z531⟩,⟨Z1394,Z4572,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z5273,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6164,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z796 16),(R Z4050 u76 76),Z7086,(R u16 Z796 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z4939 u76 76) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2317 109),(R Z5398 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3023 u60 60),Z6434,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z6674,(R u65 Z64 65)⟩,⟨Z1142,Z4212,Z7544,Z1142⟩,⟨(R u103 Z1809 103),Z5062,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z5733,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3591,(R Z6796 u4 4),(R u103 Z344 103)⟩,⟨Z1304,Z4402,Z7761,Z1304⟩,⟨Z1972,Z5179,Z1972,Z1972⟩,⟨(R u62 Z2743 62),(R Z6026 u4 4),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u16 Z571 16),Z3799,(R Z6876 u4 4),(R u16 Z571 16)⟩,⟨Z1416,Z4651,Z1416,Z1416⟩,⟨(R u108 Z2165 108),Z5309,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2870,Z6230,Z2870,Z2870⟩⟩,⟨⟨Z927,(R Z4078 u76 76),Z7169,Z927⟩,⟨(R u29 Z1569 29),(R Z4960 u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5460,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3082 124),Z6474,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z6718 u4 4),(R u65 Z115 65)⟩,⟨Z1172,Z4252,Z7589,Z1172⟩,⟨Z1851,(R Z5083 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z5797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3644,(R Z6815 u4 4),(R u1 Z408 1)⟩,⟨Z1341,Z4470,Z1341,Z1341⟩,⟨(R u103 Z2019 103),Z5213,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2785 u126 126),Z6068,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z719 u80 80),Z3830,Z6951,(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z4717,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2217 108),(R Z5336 u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2886,Z6352,Z2886,Z2886⟩⟩,⟨⟨Z980,(R Z4107 u76 76),Z7285,Z980⟩,⟨Z1628,(R Z4981 u76 76),Z1628,Z1628⟩,⟨(R u45 Z2398 45),Z5538,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3100 124),Z6518,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3500,(R Z6740 u4 4),(R u1 Z195 1)⟩,⟨(R u8 Z1204 8),(R Z4293 u84 84),Z7666,(R u8 Z1204 8)⟩,⟨(R u109 Z1905 109),Z5110,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),(R Z5958 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z3708,(R Z6835 u4 4),Z492⟩,⟨Z1370,Z4527,Z1370,Z1370⟩,⟨(R u8 Z2048 8),Z5249,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2829 103),Z6118,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z780 16),Z3873,Z6996,(R u16 Z780 16)⟩,⟨(R u93 Z1491 93),(R Z4920 u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z5363 u84 84),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u62 Z2953 62),Z6392,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z1010 u4 4),Z4146,Z7369,(R Z1010 u4 4)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5003 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2473 108),Z5613,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3233 u61 61),Z6561,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3246,Z6572,(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),Z4155,Z7489,(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),Z5637,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,(R Z6751 u4 4),(R u65 Z233 65)⟩,⟨Z1210,(R Z4300 u84 84),Z7681,Z1210⟩,⟨Z1928,Z5122,Z1928,Z1928⟩,⟨(R u113 Z2615 113),(R Z5968 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z505,Z3716,(R Z6840 u4 4),Z505⟩,⟨Z1381,Z4538,Z1381,Z1381⟩,⟨(R u103 Z2058 103),Z5258,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2835,Z6130,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3878,Z7012,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1496 93),(R Z4925 u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R Z5372 u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2976 124),Z6404,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3295 124),Z6624,(R u65 Z31 65)⟩,⟨Z1122,(R Z4192 u84 84),Z7516,Z1122⟩,⟨Z1763,(R Z5042 u76 76),Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z5697,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3570,(R Z6770 u4 4),(R Z296 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4352,Z7709,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1956,Z5151,Z1956,Z1956⟩,⟨(R u124 Z2671 124),(R Z6000 u4 4),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z555,Z3762,(R Z6859 u4 4),Z555⟩,⟨Z1403,Z4588,Z1403,Z1403⟩,⟨(R u109 Z2128 109),Z5281,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2857,Z6188,Z2857,Z2857⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4056 u76 76),Z7094,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z4946 u76 76) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z5420,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3031 124),Z6448,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,Z6688,(R u65 Z69 65)⟩,⟨Z1147,Z4227,Z7565,Z1147⟩,⟨Z1824,Z5068,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z5742,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3613,(R Z6803 u4 4),(R u8 Z356 8)⟩,⟨Z1317,Z4422,Z7789,Z1317⟩,⟨(R u103 Z2004 103),(R Z5194 u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2757,Z6036,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3814,Z6887,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z4676,Z1425,Z1425⟩,⟨(R u108 Z2177 108),(R Z5318 u84 84),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2875,Z6252,Z2875,Z2875⟩⟩,⟨⟨(R Z932 u84 84),(R Z4086 u76 76),Z7235,(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),(R Z4967 u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),Z5489,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6484,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z6725 u4 4),(R u65 Z126 65)⟩,⟨Z1181,(R Z4260 u84 84),Z7626,Z1181⟩,⟨Z1856,Z5090,Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z5843,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3654,(R Z6821 u4 4),(R u65 Z447 65)⟩,⟨Z1350,Z4494,Z1350,Z1350⟩,⟨(R u103 Z2026 103),Z5228,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2809,Z6082,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z729 16),Z3848,Z6966,(R u16 Z729 16)⟩,⟨(R u29 Z1475 29),(R Z4906 u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2223 108),(R Z5343 u84 84),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2891,Z6364,Z2891,Z2891⟩⟩,⟨⟨Z988,Z4122,Z7327,Z988⟩,⟨Z1645,(R Z4987 u76 76),Z1645,Z1645⟩,⟨(R u109 Z2420 109),Z5567,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u62 Z3175 62),Z6534,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3261,Z6584,(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z4164,Z7500,(R u93 Z1083 93)⟩,⟨Z1735,(R Z5016 u76 76),Z1735,Z1735⟩,⟨(R u49 Z2499 49),Z5649,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3533,(R Z6755 u4 4),(R u8 Z262 8)⟩,⟨Z1214,Z4314,Z7687,Z1214⟩,⟨Z1940,Z5131,Z1940,Z1940⟩,⟨Z2628,(R Z5980 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R Z509 u76 76),Z3722,(R Z6845 u4 4),(R Z509 u76 76)⟩,⟨Z1385,Z4552,Z1385,Z1385⟩,⟨(R u103 Z2064 103),Z5263,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,Z6140,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z789 16),Z3882,Z7029,(R u16 Z789 16)⟩,⟨(R u29 Z1502 29),(R Z4930 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),(R Z5377 u84 84),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2997 u126 126),Z6416,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3299,Z6658,(R u1 Z41 1)⟩,⟨Z1131,Z4200,Z7526,Z1131⟩,⟨Z1789,(R Z5050 u76 76),Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z5712,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3577,(R Z6775 u4 4),Z300⟩,⟨(R u29 Z1255 29),Z4368,Z7729,(R u29 Z1255 29)⟩,⟨Z1964,Z5160,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z6012 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3769,(R Z6869 u4 4),(R Z560 u76 76)⟩,⟨Z1409,Z4603,Z1409,Z1409⟩,⟨(R Z2157 u44 44),Z5294,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2862,Z6202,Z2862,Z2862⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4063 u76 76),Z7106,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z4952 u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z5436,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3038,Z6456,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z6706,Z88⟩,⟨Z1155,Z4235,Z7573,Z1155⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5075 u84 84),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u113 Z2550 113),Z5757,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3620,(R Z6807 u4 4),(R u8 Z363 8)⟩,⟨Z1327,Z4444,Z7810,Z1327⟩,⟨(R u103 Z2009 103),(R Z5201 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,Z6050,Z2773,Z2773⟩⟩,⟨⟨Z671,Z3820,Z6904,Z671⟩,⟨(R Z1438 u60 60),Z4691,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2187,(R Z5326 u84 84),Z2187,Z2187⟩,⟨Z2879,Z6276,Z2879,Z2879⟩⟩,⟨⟨Z953,(R Z4095 u76 76),Z7240,Z953⟩,⟨(R u93 Z1594 93),(R Z4972 u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),Z5505,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6490,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R Z6731 u4 4),(R u65 Z130 65)⟩,⟨Z1195,(R Z4272 u84 84),Z7641,Z1195⟩,⟨(R u108 Z1861 108),Z5095,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2587 49),Z5856,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z465,Z3674,(R Z6826 u4 4),Z465⟩,⟨Z1356,Z4510,Z1356,Z1356⟩,⟨Z2030,Z5237,Z2030,Z2030⟩,⟨(R u103 Z2819 103),Z6090,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z771 u80 80),Z3854,Z6977,(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R Z4910 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,(R Z5351 u84 84),Z2231,Z2231⟩,⟨(R u113 Z2927 113),Z6372,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z994,(R Z4128 u84 84),Z7341,Z994⟩,⟨Z1654,(R Z4993 u76 76),Z1654,Z1654⟩,⟨(R u109 Z2424 109),Z5587,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6546,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z3267 62),Z6600,(R u65 Z23 65)⟩,⟨Z1108,Z4172,Z7504,Z1108⟩,⟨Z1751,(R Z5023 u76 76),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z5658,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3539,(R Z6760 u4 4),Z282⟩,⟨(R u8 Z1220 8),Z4326,Z7695,(R u8 Z1220 8)⟩,⟨Z1946,Z5138,Z1946,Z1946⟩,⟨Z2651,(R Z5988 u4 4),Z2651,Z2651⟩⟩,⟨⟨Z518,Z3737,(R Z6850 u4 4),Z518⟩,⟨Z1391,Z4563,Z1391,Z1391⟩,⟨Z2073,Z5270,Z2073,Z2073⟩,⟨Z2847,Z6152,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z793 16),Z3886,Z7083,(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z4936 u76 76),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2314 109),(R Z5385 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3015,Z6428,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3309 124),Z6670,(R u1 Z45 1)⟩,⟨Z1135,Z4207,Z7541,Z1135⟩,⟨(R u103 Z1798 103),Z5059,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z5720,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z341 103),Z3582,(R Z6793 u4 4),(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),Z4380,Z7743,(R u93 Z1292 93)⟩,⟨Z1969,Z5174,Z1969,Z1969⟩,⟨Z2734,(R Z6020 u4 4),Z2734,Z2734⟩⟩,⟨⟨Z564,Z3794,(R Z6873 u4 4),Z564⟩,⟨Z1413,Z4608,Z1413,Z1413⟩,⟨Z2161,Z5302,Z2161,Z2161⟩,⟨Z2867,Z6218,Z2867,Z2867⟩⟩,⟨⟨Z907,(R Z4071 u76 76),Z7113,Z907⟩,⟨(R u29 Z1566 29),(R Z4956 u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z5454,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3079 124),Z6464,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3430,(R Z6714 u4 4),(R u1 Z102 1)⟩,⟨Z1169,Z4240,Z7580,Z1169⟩,⟨Z1847,(R Z5079 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z5779,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3639,(R Z6812 u4 4),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1332,Z4452,Z7845,Z1332⟩,⟨(R u103 Z2013 103),(R Z5207 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2782 u126 126),Z6062,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z715,Z3826,Z6947,Z715⟩,⟨(R u124 Z1446 124),Z4706,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2211 u44 44),(R Z5330 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2883,Z6292,Z2883,Z2883⟩⟩,⟨⟨Z960,(R Z4103 u76 76),Z7255,Z960⟩,⟨Z1624,(R Z4978 u76 76),Z1624,Z1624⟩,⟨(R u45 Z2385 45),Z5532,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3096 124),Z6504,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3495,(R Z6737 u4 4),(R (R Z191 u76 76) u84 84)⟩,⟨Z1201,(R Z4280 u84 84),Z7659,Z1201⟩,⟨Z1867,Z5101,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z5930,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z476,Z3689,(R Z6831 u4 4),Z476⟩,⟨Z1360,Z4518,Z1360,Z1360⟩,⟨Z2044,Z5243,Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z6100,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z776,Z3861,Z6988,Z776⟩,⟨(R u93 Z1488 93),(R Z4915 u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2270 108),(R Z5357 u84 84),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2942,Z6384,Z2942,Z2942⟩⟩,⟨⟨Z1002,Z4134,Z7357,Z1002⟩,⟨(R Z1658 u80 80),(R Z4998 u76 76),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2466 108),Z5603,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3216,Z6554,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u62 Z3278 62),Z6612,(R u65 Z27 65)⟩,⟨Z1117,Z4186,Z7509,Z1117⟩,⟨Z1759,(R Z5036 u76 76),Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z5674,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3563,(R Z6765 u4 4),Z292⟩,⟨Z1231,Z4334,Z7704,Z1231⟩,⟨Z1950,Z5143,Z1950,Z1950⟩,⟨(R u124 Z2659 124),(R Z5993 u4 4),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z533,Z3758,(R Z6854 u4 4),Z533⟩,⟨Z1395,Z4573,Z1395,Z1395⟩,⟨(R u109 Z2115 109),Z5276,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,Z6166,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4051 u76 76),Z7087,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1527 93),(R (R Z4940 u76 76) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),(R Z5403 u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3026 124),Z6436,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z6676,(R u65 Z65 65)⟩,⟨Z1143,Z4218,Z7545,Z1143⟩,⟨Z1815,Z5063,Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z5734,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3593,(R Z6797 u4 4),(R u103 Z345 103)⟩,⟨Z1307,Z4404,Z7762,Z1307⟩,⟨Z1973,Z5182,Z1973,Z1973⟩,⟨(R u62 Z2748 62),(R Z6028 u4 4),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u16 Z577 16),Z3800,(R Z6877 u4 4),(R u16 Z577 16)⟩,⟨Z1418,Z4655,Z1418,Z1418⟩,⟨(R u108 Z2166 108),(R Z5313 u84 84),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2871,Z6232,Z2871,Z2871⟩⟩,⟨⟨Z928,(R Z4079 u76 76),Z7203,Z928⟩,⟨(R u93 Z1580 93),(R Z4961 u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z5469,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6476,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z6719 u4 4),(R u65 Z116 65)⟩,⟨Z1173,(R Z4253 u84 84),Z7592,Z1173⟩,⟨(R u108 Z1852 108),(R Z5084 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2558 113),Z5802,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3647,(R Z6817 u4 4),(R u65 Z434 65)⟩,⟨Z1344,Z4471,Z1344,Z1344⟩,⟨(R u103 Z2021 103),Z5215,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2786 u126 126),Z6070,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z720 u80 80),Z3842,Z6954,(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),Z4718,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2218 108),(R Z5339 u84 84),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2887,Z6354,Z2887,Z2887⟩⟩,⟨⟨(R Z983 u84 84),(R Z4108 u76 76),Z7308,(R Z983 u84 84)⟩,⟨Z1637,(R Z4982 u76 76),Z1637,Z1637⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5547,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6520,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3505,(R Z6742 u4 4),(R u65 Z221 65)⟩,⟨Z1205,(R Z4294 u84 84),Z7673,Z1205⟩,⟨(R u109 Z1906 109),Z5116,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R Z5960 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3710,(R Z6836 u4 4),Z495⟩,⟨Z1374,Z4531,Z1374,Z1374⟩,⟨(R u8 Z2049 8),Z5251,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2830 103),Z6120,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z781 16),Z3874,Z7001,(R u16 Z781 16)⟩,⟨(R u93 Z1492 93),(R (R Z4921 u76 76) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5364 u84 84),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u62 Z2964 62),Z6396,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z1042,Z4147,Z7371,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5005 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2478 108),Z5618,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3234 u61 61),Z6564,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3258,Z6578,(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z4156,Z7490,(R u93 Z1076 93)⟩,⟨Z1712,(R Z5012 u76 76),Z1712,Z1712⟩,⟨(R u49 Z2493 49),Z5638,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z244,Z3528,(R Z6752 u4 4),Z244⟩,⟨(R u8 Z1211 8),(R Z4309 u84 84),Z7682,(R u8 Z1211 8)⟩,⟨Z1930,Z5123,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z5974 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3718,(R Z6842 u4 4),(R Z506 u76 76)⟩,⟨Z1382,Z4539,Z1382,Z1382⟩,⟨(R u103 Z2059 103),Z5259,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2840,Z6132,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3879,Z7015,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1497 93),(R Z4926 u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),(R Z5373 u84 84),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2986 124),Z6408,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3296 124),Z6628,(R u65 Z32 65)⟩,⟨Z1124,Z4194,Z7517,Z1124⟩,⟨Z1765,(R Z5043 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z5698,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3572,(R Z6771 u4 4),(R Z297 u72 72)⟩,⟨(R Z1251 u72 72),Z4354,Z7722,(R Z1251 u72 72)⟩,⟨Z1957,Z5152,Z1957,Z1957⟩,⟨(R Z2677 u84 84),(R Z6006 u4 4),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z556,Z3763,(R Z6860 u4 4),Z556⟩,⟨Z1406,Z4593,Z1406,Z1406⟩,⟨Z2133,Z5284,Z2133,Z2133⟩,⟨Z2858,Z6190,Z2858,Z2858⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4058 u76 76) u84 84),Z7095,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z4947 u76 76) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z5422,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3032 124),Z6450,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,Z6692,(R u65 Z70 65)⟩,⟨Z1148,Z4228,Z7567,Z1148⟩,⟨Z1830,Z5069,Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z5743,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3614,(R Z6804 u4 4),(R u8 Z357 8)⟩,⟨Z1321,Z4427,Z7803,Z1321⟩,⟨(R u103 Z2006 103),(R Z5196 u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2763,Z6038,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3816,Z6889,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1427,Z4678,Z1427,Z1427⟩,⟨(R u108 Z2178 108),(R Z5321 u84 84),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2876,Z6256,Z2876,Z2876⟩⟩,⟨⟨(R Z933 u84 84),(R Z4087 u76 76),Z7237,(R Z933 u84 84)⟩,⟨(R u93 Z1591 93),(R Z4968 u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),Z5494,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3089 124),Z6486,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z6726 u4 4),(R u65 Z127 65)⟩,⟨Z1184,(R Z4262 u84 84),Z7629,Z1184⟩,⟨Z1857,Z5091,Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z5846,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3656,(R Z6823 u4 4),(R u65 Z452 65)⟩,⟨Z1353,Z4496,Z1353,Z1353⟩,⟨(R u103 Z2027 103),Z5229,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),Z6084,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z750,Z3850,Z6972,Z750⟩,⟨(R u29 Z1477 29),(R Z4907 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2224 108),(R Z5345 u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2892,Z6366,Z2892,Z2892⟩⟩,⟨⟨Z990,Z4123,Z7332,Z990⟩,⟨Z1647,(R Z4990 u76 76),Z1647,Z1647⟩,⟨(R u109 Z2421 109),Z5572,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u62 Z3176 62),Z6536,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,Z6588,(R u65 Z20 65)⟩,⟨Z1091,Z4167,Z7501,Z1091⟩,⟨Z1736,(R Z5017 u76 76),Z1736,Z1736⟩,⟨(R u49 Z2500 49),Z5653,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3534,(R Z6756 u4 4),(R u8 Z263 8)⟩,⟨(R u8 Z1215 8),Z4316,Z7688,(R u8 Z1215 8)⟩,⟨Z1941,Z5132,Z1941,Z1941⟩,⟨Z2647,(R Z5982 u4 4),Z2647,Z2647⟩⟩,⟨⟨Z510,Z3724,(R Z6846 u4 4),Z510⟩,⟨Z1386,Z4555,Z1386,Z1386⟩,⟨Z2067,Z5264,Z2067,Z2067⟩,⟨Z2844,Z6146,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z790 16),Z3883,Z7030,(R u16 Z790 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z4931 u76 76),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2306 45),(R Z5378 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z6418,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3300,Z6660,(R u1 Z42 1)⟩,⟨Z1132,Z4202,Z7531,Z1132⟩,⟨(R Z1791 u39 39),(R Z5053 u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),Z5713,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3578,(R Z6776 u4 4),(R u8 Z308 8)⟩,⟨(R u93 Z1281 93),Z4370,Z7732,(R u93 Z1281 93)⟩,⟨Z1966,Z5161,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z6014 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3773,(R Z6870 u4 4),(R Z561 u76 76)⟩,⟨Z1410,Z4604,Z1410,Z1410⟩,⟨(R Z2158 u44 44),Z5297,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2864,Z6204,Z2864,Z2864⟩⟩,⟨⟨Z883,(R Z4066 u76 76),Z7107,Z883⟩,⟨(R u29 Z1557 29),(R Z4953 u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2328 109),Z5438,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z6458,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,Z6708,(R u1 Z99 1)⟩,⟨Z1158,Z4236,Z7575,Z1158⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5076 u84 84),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2551 113),Z5760,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3632,(R Z6808 u4 4),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1328,Z4447,Z7811,Z1328⟩,⟨(R u103 Z2010 103),(R Z5202 u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2776,Z6054,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z682 16),Z3821,Z6905,(R u16 Z682 16)⟩,⟨(R Z1439 u60 60),Z4693,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2189,(R Z5327 u84 84),Z2189,Z2189⟩,⟨Z2880,Z6280,Z2880,Z2880⟩⟩,⟨⟨Z954,(R Z4096 u76 76),Z7242,Z954⟩,⟨(R u93 Z1595 93),(R Z4973 u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2364 109),Z5516,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3093 124),Z6492,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3488,(R Z6734 u4 4),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1196,(R Z4276 u84 84),Z7642,Z1196⟩,⟨(R u108 Z1862 108),Z5096,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2588 49),Z5865,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z471,Z3675,(R Z6828 u4 4),Z471⟩,⟨Z1357,Z4511,Z1357,Z1357⟩,⟨Z2041,Z5238,Z2041,Z2041⟩,⟨Z2820,Z6092,Z2820,Z2820⟩⟩,⟨⟨(R Z772 u80 80),Z3855,Z6979,(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R Z4911 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,(R Z5352 u84 84),Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6378,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z996,Z4130,Z7342,Z996⟩,⟨(R Z1655 u80 80),(R Z4995 u76 76),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z5593,Z2435,Z2435⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6548,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z3268 62),Z6606,(R u65 Z24 65)⟩,⟨Z1111,Z4174,Z7506,Z1111⟩,⟨Z1755,(R Z5024 u76 76),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z5659,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3540,(R Z6761 u4 4),Z283⟩,⟨(R u8 Z1221 8),Z4327,Z7696,(R u8 Z1221 8)⟩,⟨Z1947,Z5139,Z1947,Z1947⟩,⟨(R Z2652 u60 60),(R Z5989 u4 4),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z519,Z3738,(R Z6851 u4 4),Z519⟩,⟨Z1392,Z4567,Z1392,Z1392⟩,⟨(R Z2082 u72 72),Z5271,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2849,Z6154,Z2849,Z2849⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3889,Z7084,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1508 29),(R (R Z4937 u76 76) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),(R Z5386 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,Z6430,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3310,Z6672,(R u65 Z62 65)⟩,⟨Z1137,Z4210,Z7542,Z1137⟩,⟨Z1799,Z5060,Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z5721,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3585,(R Z6794 u4 4),(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z4384,Z7747,(R u93 Z1293 93)⟩,⟨Z1970,Z5177,Z1970,Z1970⟩,⟨(R u62 Z2736 62),(R Z6022 u4 4),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u16 Z566 16),Z3795,(R Z6874 u4 4),(R u16 Z566 16)⟩,⟨Z1414,Z4618,Z1414,Z1414⟩,⟨(R Z2162 u44 44),Z5303,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2868,Z6224,Z2868,Z2868⟩⟩,⟨⟨Z908,(R Z4074 u76 76),Z7165,Z908⟩,⟨(R u29 Z1567 29),(R Z4957 u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5458,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3080 124),Z6470,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,(R Z6715 u4 4),(R u1 Z103 1)⟩,⟨Z1170,Z4250,Z7582,Z1170⟩,⟨Z1848,(R Z5081 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z5782,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3641,(R Z6813 u4 4),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1335,Z4454,Z7846,Z1335⟩,⟨(R u103 Z2015 103),Z5208,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,Z6064,Z2783,Z2783⟩⟩,⟨⟨Z717,Z3827,Z6948,Z717⟩,⟨(R u124 Z1452 124),Z4707,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2212 u44 44),(R Z5334 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2884,Z6349,Z2884,Z2884⟩⟩,⟨⟨Z962,(R Z4104 u76 76),Z7264,Z962⟩,⟨(R u16 Z1625 16),(R Z4979 u76 76),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2394 45),Z5536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6512,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3496,(R Z6738 u4 4),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1202,(R Z4288 u84 84),Z7661,Z1202⟩,⟨Z1871,Z5104,Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R Z5954 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z3690,(R Z6833 u4 4),Z478⟩,⟨Z1368,Z4520,Z1368,Z1368⟩,⟨(R u8 Z2045 8),Z5247,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2827 103),Z6108,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z778 16),Z3866,Z6993,(R u16 Z778 16)⟩,⟨(R u93 Z1489 93),(R Z4916 u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5358 u84 84),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z2946,Z6386,Z2946,Z2946⟩⟩,⟨⟨Z1004,Z4136,Z7361,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2467 108),Z5604,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3228,Z6556,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 Z3279 62),Z6616,(R u65 Z28 65)⟩,⟨Z1118,Z4187,Z7510,Z1118⟩,⟨Z1760,(R Z5037 u76 76),Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z5675,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3566,(R Z6766 u4 4),Z293⟩,⟨Z1236,Z4336,Z7706,Z1236⟩,⟨Z1951,Z5144,Z1951,Z1951⟩,⟨Z2660,(R Z5994 u4 4),Z2660,Z2660⟩⟩,⟨⟨Z536,Z3759,(R Z6855 u4 4),Z536⟩,⟨Z1396,Z4575,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z5278,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2854,Z6170,Z2854,Z2854⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4052 u76 76),Z7089,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z4941 u76 76) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R Z5408 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3028 124),Z6440,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,Z6680,(R u65 Z66 65)⟩,⟨Z1144,Z4219,Z7556,Z1144⟩,⟨Z1818,Z5064,Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z5737,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3594,(R Z6798 u4 4),(R u103 Z346 103)⟩,⟨Z1309,Z4406,Z7770,Z1309⟩,⟨Z1974,Z5183,Z1974,Z1974⟩,⟨(R u62 Z2749 62),Z6030,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3810,(R Z6880 u4 4),(R (R Z589 u4 4) u44 44)⟩,⟨Z1419,Z4656,Z1419,Z1419⟩,⟨Z2171,(R Z5315 u84 84),Z2171,Z2171⟩,⟨Z2872,Z6241,Z2872,Z2872⟩⟩,⟨⟨Z929,(R Z4080 u76 76),Z7207,Z929⟩,⟨(R u93 Z1581 93),(R Z4962 u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5472,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3085 124),Z6478,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R Z6720 u4 4),(R u65 Z117 65)⟩,⟨Z1175,(R Z4254 u84 84),Z7611,Z1175⟩,⟨(R u108 Z1853 108),(R Z5087 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2574,Z5807,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z3649,(R Z6818 u4 4),(R u65 Z440 65)⟩,⟨Z1345,Z4476,Z1345,Z1345⟩,⟨(R u103 Z2022 103),Z5217,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6072,Z2787,Z2787⟩⟩,⟨⟨(R Z721 u80 80),Z3843,Z6959,(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),Z4720,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2219 108),(R Z5340 u84 84),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2888,Z6356,Z2888,Z2888⟩⟩,⟨⟨(R Z984 u84 84),(R Z4118 u76 76),Z7312,(R Z984 u84 84)⟩,⟨Z1639,(R Z4984 u76 76),Z1639,Z1639⟩,⟨(R u109 Z2411 109),Z5550,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6524,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3506,(R Z6743 u4 4),(R u65 Z226 65)⟩,⟨(R u8 Z1207 8),(R Z4296 u84 84),Z7677,(R u8 Z1207 8)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5117,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2612 113),(R Z5962 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z502,Z3712,(R Z6837 u4 4),Z502⟩,⟨Z1375,Z4534,Z1375,Z1375⟩,⟨(R u8 Z2050 8),Z5253,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2831,Z6122,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3875,Z7004,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1493 93),(R Z4922 u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5366 u84 84),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u62 Z2965 62),Z6397,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u29 Z1044 29),Z4148,Z7387,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),Z5620,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3235 u61 61),Z6566,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37938 ok37938)
