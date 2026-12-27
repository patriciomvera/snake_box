import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s26837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737552788455440) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 7822338308443889827870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 1135019264605519936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905641205973) (lf 6789077437138304417806) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9740205138888510980100) (lf 1008906378532012067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433773) (lf 9150485872852442087464) (lf 1433773) (lf 1433773)) (node (lf 16309215443) (lf 139654620758136) (lf 16309215443) (lf 16309215443)) (node (lf 2089211) (lf 11006738468) (lf 2089211) (lf 2089211))) (node (node (lf 9731956877) (lf 6346391609265000529936) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 139649520484396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761933) (lf 1130537657895387172) (lf 761933) (lf 761933)) (node (lf 3178789) (lf 135256305746036) (lf 3178789) (lf 3178789))) (node (node (lf 1269899) (lf 112159850332176) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 1116991671687970868) (lf 532541) (lf 532541)) (node (lf 7986864231) (lf 639585920856735752) (lf 7986864231) (lf 7986864231)) (lf 3424599))) (node (node (node (lf 1335435) (lf 918821190502735902) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 9371909846634584522782) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1135043453861691456) (lf 57729259986953) (lf 57729259986953)) (node (lf 69827109511255) (lf 9530114062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11476770955) (lf 139646432993344) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 8265105207707556298792) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 1130480481410842632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114833145) (lf 11140956198) (lf 17114833145) (lf 17114833145))) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 819750793988456494) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114587351) (lf 101165472481336) (lf 17114587351) (lf 17114587351)) (lf 3457325)) (node (node (lf 15033680016) (lf 9372080975723843518480) (lf 15033680016) (lf 15033680016)) (node (lf 8523358271) (lf 136351522422836) (lf 8523358271) (lf 8523358271)) (node (lf 13282128667113555558440) (lf 101164197019656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162467))) (node (node (node (lf 11074084997) (lf 1135001672419213347) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 6715398561528040243240) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9298167929425630068808) (lf 15772246155) (lf 15772246155)) (node (lf 136905775440055) (lf 9933013012) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5167751181) (lf 15033720928) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 9297969755648862617644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 137997836992520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 12348932152) (lf 3260675) (lf 3260675))) (node (node (lf 47830836371463) (lf 783705504295010320) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416622761) (lf 7896125293534955274286) (lf 12416622761) (lf 12416622761)) (node (lf 942147) (lf 13288562758) (lf 942147) (lf 942147)) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 9297933719155262193694) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1144014369366474806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13429788191944442740780) (lf 639588119879991308) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3342701))) (node (node (node (lf 2617434119) (lf 963869287243235380) (lf 2617434119) (lf 2617434119)) (node (lf 11611185293) (lf 100066832859176) (lf 11611185293) (lf 11611185293)) (node (lf 990904631520952460) (lf 9298167931624653324364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528440393833) (lf 6789149506826970382372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96217938911367) (lf 1144030862041055299) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 7527172396562072010796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 1130493676355878932) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 134153707094086) (lf 3277077) (lf 3277077))) (node (node (lf 118208171532435) (lf 7527091316375616405520) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 9150593962542034059310) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 16846323828) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 30239321546759) (lf 7527091324072197799966) (lf 30239321546759) (lf 30239321546759)) (node (lf 117111747322053) (lf 139650191573046) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727329415221) (lf 828739304229896204) (lf 68727329415221) (lf 68727329415221)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 9664225296) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 9298077834343338311710) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 15033172032) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104664461493) (lf 90169483231246) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13490004103) (lf 1135007169977540662) (lf 13490004103) (lf 13490004103)) (node (lf 1417385) (lf 8265060171711282511912) (lf 1417385) (lf 1417385)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347516) (lf 90167202086948) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9731940489) (lf 7526983229984559317008) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 8265105209906579554348) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 156136825651212) (lf 9371864802941729341456) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389107765) (lf 7822320306140008218676) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 738665112659066888) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 1089541) (lf 1116982328389730334) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 9298275992726942973982) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874249) (lf 8265060189303468556360) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826975260759) (lf 9530359822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 9298275998224501112872) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 17114800353) (lf 1098969576328986662) (lf 17114800353) (lf 17114800353))) (node (node (lf 5704687637) (lf 9371702673355143708688) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136297) (lf 8264961095818015064110) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457348688) (lf 1107986671658254392) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391797)) (node (node (lf 352291) (lf 7527028273677414498334) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 9371909858729212428340) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 107761266884616) (lf 7449976939) (lf 7449976939)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 954858789453594670) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9297942731852075089960) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 116561923440716) (lf 59928820162629) (lf 59928820162629)) (node (lf 135805995245751) (lf 6789149499130388987926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 918813498284261508) (lf 16912449571) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 7527091331768779194412) (lf 134702591025331) (lf 134702591025331)) (node (lf 761939) (lf 1130504670935449612) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 1098979471933636664) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044238822162438) (lf 9297942718657935556624) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516157) (lf 116559910174766) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 138001997742150) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 125906229469349) (lf 7822203200455068467230) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (node (lf 1648378493627318318) (lf 81373255860236) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3342703))) (node (node (node (lf 10134560903) (lf 1116991671687995444) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 900812289283194920) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693419988264583272) (lf 9002758795676143108132) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 783713206245908618) (lf 1135024764781297750) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1499191) (lf 9298059827641410191404) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1130494776001740822) (lf 2056395) (lf 2056395)) (node (lf 3293463) (lf 901200) (lf 3293463) (lf 3293463))) (node (node (lf 118209782145159) (lf 9297978747454954586128) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 819754092523339828) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 138005084799080) (lf 7315693605) (lf 7315693605)) (lf 3244363)) (node (node (lf 88859811084653856798556166) (lf 9371765731446508404766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528305913909) (lf 9395896332) (lf 66528305913909) (lf 66528305913909)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 1116971880478433296) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 123155906297886) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 1008922871206674496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298276040563618513076) (lf 747675610448707598) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13490069641) (lf 1335360) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 9372062998708729348180) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1139548161054572732) (lf 828753598149492774) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1543675923) (lf 9297870661063897497616) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 9298276000423524368428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 91269867831334) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 1288081174635470862) (lf 136349106503696) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12685058221) (lf 9371846808334429126708) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 747672310303211528) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 954855490918711336) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 774711499179786280) (lf 3154485291) (lf 3154485291)) (node (lf 110514207752328) (lf 123158724870216) (lf 110514207752328) (lf 110514207752328)) (node (lf 65427854778423) (lf 6789149498030877360148) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 3020005387) (lf 1008918477656555596) (lf 3020005387) (lf 3020005387)) (node (lf 29140480991253) (lf 9297942734051098345516) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996332616565440534) (lf 1130512367248523272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072801) (lf 882806689014251576) (lf 2072801) (lf 2072801))) (node (node (lf 117110136283283) (lf 7379472327789397770256) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023593) (lf 1008901980485582894) (lf 66524816023593) (lf 66524816023593)) (node (lf 193520556802128) (lf 13154345028) (lf 193520556802128) (lf 193520556802128)) (lf 3178809)) (node (node (lf 1400995) (lf 9150341752166807830558) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 9298276004821570879540) (lf 12819292319) (lf 12819292319)) (node (lf 15772246187) (lf 1107960283043332104) (lf 15772246187) (lf 15772246187)) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 1144009973803499566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068316684945203691532) (lf 7379508369780556333096) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 138552156323916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805189939383) (lf 108861718052886) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171471) (lf 17046683715) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 9297978762848117375020) (lf 103916265447589) (lf 103916265447589)) (node (lf 1007711) (lf 1130538755796418572) (lf 1007711) (lf 1007711)) (node (lf 3178761) (lf 13154222148) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 7527082309176361648144) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 1892515) (lf 16845176912) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 9371729702649489375262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 16443662547) (lf 6789140486433576091660) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 100059853537315) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 1008898681950699560) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513262256791060496) (lf 123159664394326) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 136905775554745) (lf 828752498637864996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44531361898509) (lf 1135030262339436640) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 9150503889449974857772) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 134148204101712) (lf 3473693) (lf 3473693))) (node (node (lf 1515671) (lf 954842291477413904) (lf 1515671) (lf 1515671)) (node (lf 2056371) (lf 7822239241346715402292) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 138005219033198) (lf 16443547813) (lf 16443547813)) (lf 3244369)) (node (node (lf 100616656707719) (lf 1008893184392560670) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 13422362688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 112434676557187077582389300) (lf 9396125708) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 1134986279256612880) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 8265096195010743402526) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259987013) (lf 1117010363385823296) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298276040562678857908) (lf 828740403741523982) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1006739467) (lf 117653516083264) (lf 1006739467) (lf 1006739467)) (node (lf 3691405331) (lf 139649252048936) (lf 3691405331) (lf 3691405331)) (node (lf 121510330671253) (lf 9298276029010826690656) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902398014) (lf 108862791794726) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161191059) (lf 6715371526736136437776) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 7896017207143898185774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (lf 3244331)) (node (node (lf 1302673) (lf 9298113855443775946768) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 57731139051561) (lf 9002758780282980319240) (lf 57731139051561) (lf 57731139051561)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 954857689941966892) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 8264916056523206393896) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 136905775538359) (lf 108861583835156) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5167521805) (lf 14227767363) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068487) (lf 16845438984) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 12348686392) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 8264916043329066860560) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297269) (lf 8265042160611307880494) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 1130537660042870852) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 55528894308389) (lf 94568603549726) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 954863182198341686) (lf 17114325151) (lf 17114325151)) (node (lf 68726792233005) (lf 1098953083654569992) (lf 68726792233005) (lf 68726792233005)) (lf 3178861))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 9150395800859894513704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120960038027460) (lf 9371900864724097204300) (lf 120960038027460) (lf 120960038027460)) (node (lf 9150697582724241866934) (lf 10067230742) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603766799) (lf 1117009266760155220) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460757) (lf 1008900880973955116) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 1130504671069667342) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 13288210502) (lf 3457297) (lf 3457297))) (node (node (lf 12282159239) (lf 9297969740255699828752) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751533025017898) (lf 9371900848231422787630) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8929278100447367282850) (lf 2056296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 9150395795362336374814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 9224480056519836713138) (lf 747674509326467084) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 954863187500105782) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 7527172394363048755240) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 136354475212896) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))) (node (node (lf 10035389073414974177288) (lf 1144050655733727352) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93694038668630720082395158) (lf 117659287601196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820749) (lf 16845668388) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 16509747304) (lf 3408159) (lf 3408159))) (node (node (lf 1515657) (lf 109960827043856) (lf 1515657) (lf 1515657)) (node (lf 9224227824150015983770) (lf 918833285130879028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167)) (lf 3424597)) (node (node (lf 6715398561535624495238) (lf 7527172388865490616350) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 13690830912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104664576181) (lf 1098955282677825548) (lf 139104664576181) (lf 139104664576181)) (lf 112161125400643))))) (node (node (node (node (node (lf 286725) (lf 819744752043212816) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 7896125284738862252062) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1144026463994478656) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905641205941) (lf 9076473702282449567758) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79791760605864921497911300) (lf 1116992774085738550) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435793) (lf 9298059825442386935848) (lf 11745435793) (lf 11745435793)) (node (lf 14430134419) (lf 139654889193596) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 11006754852) (lf 2056435) (lf 2056435))) (node (node (lf 9731956877) (lf 6641539514444890226704) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 8265096202707324796972) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024093) (lf 1130538757407031332) (lf 1024093) (lf 1024093)) (node (lf 3195173) (lf 134148204101736) (lf 3195173) (lf 3195173))) (node (node (lf 156134677839884) (lf 8265060158517142978576) (lf 156134677839884) (lf 156134677839884)) (node (lf 8389140541) (lf 1135006070465888308) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751)) (lf 3490135))) (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 9150593953745941037086) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874309) (lf 1144050653250650176) (lf 57729796874309) (lf 57729796874309)) (node (lf 69827109511223) (lf 1107963581578215438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13624254603) (lf 13422362659) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 9150593959243499175976) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 1130481580922486792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089213) (lf 11140972582) (lf 2089213) (lf 2089213))) (node (node (lf 3556941843) (lf 7822176171160722800656) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136309) (lf 7379517380278345973806) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038111) (lf 138001058168888) (lf 14967038111) (lf 14967038111)) (lf 3359023)) (node (node (lf 1335331) (lf 6641584558137745408030) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 108807751456828358694338600) (lf 828737105206640648) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195235))) (node (node (node (lf 13221568645) (lf 1135001675037114412) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 783718698434543656) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 9371954905720602493000) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905775308983) (lf 134150351650836) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112711552835723) (lf 15033172035) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 1130538755527983112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 134152767569976) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 95667175669776) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 8265060175009817395246) (lf 16711622837) (lf 16711622837)) (node (lf 106994141370981130044981282) (lf 16845946950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 88255274414894044026257412) (lf 9371720695450234617886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 7527172402059630149686) (lf 175926223028284) (lf 175926223028284)) (node (lf 69826438324271) (lf 639588120282644492) (lf 69826438324271) (lf 69826438324271)) (lf 3162479))) (node (node (node (lf 4764917767) (lf 963869282075697204) (lf 4764917767) (lf 4764917767)) (node (lf 12684992653) (lf 8264961092519480180776) (lf 12684992653) (lf 12684992653)) (node (lf 120960037978252) (lf 9371954907919625748556) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528440393785) (lf 91270471270436) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6420178585566483398790) (lf 1008923975214694486) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 109962706092076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 1130504671472320532) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 135253218738246) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 100065222246416) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 9298167915131978907694) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 16846340214) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 30239724199943) (lf 100066161770526) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 8265096208204882935862) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727597867109) (lf 9076626823570268815372) (lf 68727597867109) (lf 68727597867109)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 954842291477176336) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 9371864810638310735902) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 16643981376) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104664330421) (lf 738668411193950222) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11342520453) (lf 1144014371850010678) (lf 11342520453) (lf 11342520453)) (node (lf 1417361) (lf 9150503887250951602216) (lf 1417361) (lf 1417361)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 1098968476817358884) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9731940489) (lf 86871082516496) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 9150593961442522431532) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353237) (lf 1130512369261789222) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 1279072875734794252) (lf 116557896908816) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499757) (lf 8265042163909842763828) (lf 499757) (lf 499757)) (node (lf 6912794663) (lf 738665112927502344) (lf 6912794663) (lf 6912794663)) (lf 3473755))) (node (node (node (lf 872488965) (lf 1134996726899245086) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 9372062969021915398174) (lf 12416524425) (lf 12416524425)) (node (lf 12101424440460528091144) (lf 9298077857433082495048) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826975260727) (lf 134149948997646) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7453250302387237781643) (lf 13690830915) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9372062974519473537064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 1130494775062216712) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089185) (lf 7305793459875714990136) (lf 2089185) (lf 2089185))) (node (node (lf 10182981059645083369476) (lf 6420241635954756255760) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 9297978763947629002798) (lf 35737953542185) (lf 35737953542185)) (node (lf 193520556818524) (lf 1130538758749208632) (lf 193520556818524) (lf 193520556818524)) (lf 3424565)) (node (node (lf 417827) (lf 92369580261406) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 9150593965840568942644) (lf 8523341871) (lf 8523341871)) (node (lf 7315742795) (lf 108860778528776) (lf 7315742795) (lf 7315742795)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 1008901980485435427) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 9371729708147047514152) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310323415) (lf 91269531746326) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7527046280383705464964) (lf 16912769148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 100067101294636) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 1130511268005314572) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 108864805060676) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044239291965446) (lf 9371729694952907980816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499763) (lf 117659421818926) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 1269840) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 99517413499013) (lf 7895990176750040891422) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9150485880549023481910) (lf 581699) (lf 581699)) (node (lf 7986913395) (lf 666609717644263436) (lf 7986913395) (lf 7986913395)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1135006073083625524) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 918826688061112360) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 136353669906516) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543863466164280) (lf 7305739405685070168100) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 783713206245908614) (lf 1144031964036055126) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 9371846803936382615596) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 1130504671606538262) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 16375513168) (lf 3375389) (lf 3375389))) (node (node (lf 1237141) (lf 900799095143661584) (lf 1237141) (lf 1237141)) (node (lf 2056383) (lf 7379517383576880857140) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 138005219033192) (lf 7852564517) (lf 7852564517)) (lf 3293515)) (node (node (lf 88859811120682653817520134) (lf 918821190502973470) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 9371954895824997842998) (lf 125908377247941) (lf 125908377247941)) (node (lf 68727329300533) (lf 76972793921548) (lf 68727329300533) (lf 68727329300533)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 1116982327450206224) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 136350046027806) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 1117009263874179136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298276040563618382004) (lf 9076545759876487626766) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 13490266249) (lf 548928) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 9150593984532266614870) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089087) (lf 9002839861568947552294) (lf 2089087) (lf 2089087))) (node (node (lf 3422724115) (lf 9371657637358869921808) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9372062976718496792620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 137999850209318) (lf 6510338135) (lf 6510338135)) (lf 3326247)) (node (node (lf 10671546511) (lf 138548129792016) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 112162266251316) (lf 16980091061) (lf 16980091061)) (node (lf 135255433986214) (lf 91268592222216) (lf 135255433986214) (lf 135255433986214)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 1144006672785104936) (lf 1409392645) (lf 1409392645)) (node (lf 7181017131) (lf 7379472340983537303592) (lf 7181017131) (lf 7181017131)) (node (lf 110514207752328) (lf 136352864600136) (lf 110514207752328) (lf 110514207752328)) (node (lf 113039213253971786519593014) (lf 91269397528596) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 5167489035) (lf 1008918473160097859) (lf 5167489035) (lf 5167489035)) (node (lf 64324987412517) (lf 9371729710346070769708) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 137997836746760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040033) (lf 891813886658396216) (lf 2040033) (lf 2040033))) (node (node (lf 12147925125) (lf 7527046280379342618640) (lf 12147925125) (lf 12147925125)) (node (lf 11511308765289750364200) (lf 1144009971319963694) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843423) (lf 16845930564) (lf 1843423) (lf 1843423)) (lf 3211577)) (node (node (lf 1466531) (lf 9371702681051725103134) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 900819985864589366) (lf 17114325175) (lf 17114325175)) (node (lf 137454725709994) (lf 9127657480) (lf 137454725709994) (lf 137454725709994)) (lf 3260777))) (node (node (node (lf 1006706695) (lf 819754099167117364) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 98967321215016) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114947084) (lf 139651667968076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372063017957968363734) (lf 10066984982) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17043571204107) (lf 963886879429279828) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 900814488306450476) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844770111562) (lf 1130484879860072462) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3293449) (lf 13154238532) (lf 3293449) (lf 3293449))) (node (node (lf 10671546503) (lf 98965710602256) (lf 10671546503) (lf 10671546503)) (node (lf 516139) (lf 139649654702126) (lf 516139) (lf 516139)) (node (lf 1990891) (lf 16845209680) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 8412526040113757855906) (lf 810734798640676894) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 8265060179407863906358) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 90169349013516) (lf 16577880275) (lf 16577880275)) (lf 3309943))) (node (node (node (lf 13355835527) (lf 100060054945846) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 1116985074618204200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513262256791027728) (lf 136353804124246) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712130745) (lf 828752498772082724) (lf 16712130745) (lf 16712130745))) (node (node (lf 44531361898505) (lf 1144037459110920227) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258007) (lf 9298077842039919706156) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321741) (lf 1130504672546062372) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 884840) (lf 3490077) (lf 3490077))) (node (node (lf 1220745) (lf 1134986279256588304) (lf 1220745) (lf 1220745)) (node (lf 1400987) (lf 8264961099116549947444) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845)) (lf 3342673)) (node (node (lf 100617059360903) (lf 1116979577060065310) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 1008916274136809536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905641320661) (lf 9396142092) (lf 136905641320661) (lf 136905641320661)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1144003925214478352) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440740) (lf 9150539910550412492830) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 40136939708425) (lf 1117015860944044096) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 9076626824669780443150) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 136347495456832) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 8265096200508301541416) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 9372063005305799114848) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544365527102) (lf 11140726822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013723795) (lf 756683906530738192) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8264952088618760306734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 1130538757541249062) (lf 6376054815) (lf 6376054815)) (lf 3326251)) (node (node (lf 1843359) (lf 9371900831738748370960) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 66527500509225) (lf 7231952413996934955016) (lf 66527500509225) (lf 66527500509225)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 9150359772062875484200) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 9371900862525073948744) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140204444672215) (lf 9932767252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 42334217707533) (lf 14362632278) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 7822230229749414133804) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 85221278810120) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 101162049732664) (lf 3195139) (lf 3195139))) (node (node (lf 954862087049461892) (lf 9150359758868735950864) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639145) (lf 9298059828740921819182) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 1130538759554515012) (lf 942181) (lf 942181)) (lf 3506491)) (node (node (lf 29140078338053) (lf 7822194193255813709854) (lf 29140078338053) (lf 29140078338053)) (node (lf 1144019320927797406) (lf 1008906378532094006) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13429788191944845590604) (lf 1098953083654602760) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195245))) (node (node (node (lf 1543626759) (lf 12080144436) (lf 1543626759) (lf 1543626759)) (node (lf 11611234469) (lf 9297969753449839362088) (lf 11611234469) (lf 11611234469)) (node (lf 990904631520952460) (lf 8265105227498765598796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372063017957162926262) (lf 134150485868566) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 25840603750411) (lf 1117009263874179139) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322458773) (lf 1116987273641459756) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1130511268139532302) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 13288407110) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 9371756716550672252944) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 8265105211006091182126) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 2056300) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 1368103) (lf 9297969747952281223198) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007157) (lf 91268860657676) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 954863182198366262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 109962437656616) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 138553498501216) (lf 14430150867) (lf 14430150867)) (node (lf 1024123) (lf 108862657576996) (lf 1024123) (lf 1024123))) (node (node (lf 1225023080250851340) (lf 1144050653250650179) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 123156845821996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 137999715991588) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 901228) (lf 3440927) (lf 3440927))) (node (node (lf 101165137297544) (lf 9150485859658302554128) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548349) (lf 12080119860) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 6051171642093026263048) (lf 7986815079) (lf 7986815079)) (lf 3539285)) (node (node (lf 8486322024707362447522) (lf 8265042151815214858270) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 954875276826345536) (lf 1630279) (lf 1630279)) (node (lf 134706483601589) (lf 1098955282677858316) (lf 134706483601589) (lf 134706483601589)) (lf 116559171977283))))) (node (node (node (node (node (lf 548869) (lf 819734301515366416) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 8265060166213724373022) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 14227767360) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905641074869) (lf 6125057700878335901710) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9740205152082650513412) (lf 1116992771199623222) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433769) (lf 9371846801737359360040) (lf 1433769) (lf 1433769)) (node (lf 16309182611) (lf 8265105231896812109908) (lf 16309182611) (lf 16309182611)) (node (lf 2056427) (lf 134151425392676) (lf 2056427) (lf 2056427))) (node (node (lf 9731956873) (lf 6715326490739862650896) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 828753601303609382) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 134148204118120) (lf 3227941) (lf 3227941))) (node (node (lf 156136825323532) (lf 9150503874056812068880) (lf 156136825323532) (lf 156136825323532)) (node (lf 4094074925) (lf 1144013269854847028) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719)) (lf 3539287))) (node (node (node (lf 1335443) (lf 954852741804097566) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 9298167906335885885470) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 1144052852273938496) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528440279095) (lf 9530310670) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 11476787339) (lf 13423108168) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 9298167911833444024360) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130485978969063432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833121) (lf 135251071254566) (lf 17114833121) (lf 17114833121))) (node (node (lf 5704425491) (lf 9150341744470226436112) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558569) (lf 100067235512366) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114587295) (lf 138001058218040) (lf 17114587295) (lf 17114587295)) (lf 3408175)) (node (node (lf 303139) (lf 6715371534432717832222) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 139650057355316) (lf 4228309023) (lf 4228309023)) (node (lf 13282196222757367775272) (lf 828737105475076104) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3228003))) (node (node (node (lf 10000375941) (lf 1144008874291871788) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 95668786282536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 140204310421719) (lf 90170020102166) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552835717) (lf 16644333688) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 819749694476828716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553853078) (lf 1130493675819008012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326211) (lf 135252279214136) (lf 3326211) (lf 3326211))) (node (node (lf 10256777031044682629126) (lf 7822203192758487072784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622825) (lf 9150503890549486485550) (lf 16711622825) (lf 16711622825)) (node (lf 1892581) (lf 138001997692998) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 99517413531813) (lf 783713200876404766) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028280) (lf 109963377180726) (lf 175926223028280) (lf 175926223028280)) (node (lf 69826438291503) (lf 6789068428839538032652) (lf 69826438291503) (lf 69826438291503)) (lf 3244399))) (node (node (node (lf 4765048839) (lf 1008905283517022260) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 9150404808059149271080) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 9372062994310682837068) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528440295481) (lf 747687705076613156) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 711647915559436422) (lf 1117010366271782998) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 8265042159511796252716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 16845537300) (lf 2056403) (lf 2056403)) (node (lf 3211543) (lf 852048) (lf 3211543) (lf 3211543))) (node (node (lf 118208171532423) (lf 7822239221555506102288) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 9371954891426951331886) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 16845209704) (lf 7852630117) (lf 7852630117)) (lf 3457353)) (node (node (lf 56628540203047) (lf 8264961087021922041886) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 9298113876334496874550) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727597867093) (lf 107761535320076) (lf 68727597867093) (lf 68727597867093)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954852740864573456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 116558836432926) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 16912449600) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134705544077493) (lf 6789149494732342476814) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13490004101) (lf 1144014369366499382) (lf 13490004101) (lf 13490004101)) (node (lf 1384593) (lf 9371864816135868874792) (lf 1384593) (lf 1384593)) (node (lf 12544308438262509879364) (lf 9371954912317672259668) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050138345532) (lf 101166210285606) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1187981) (lf 7822131135164449013776) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 9298167914032467279916) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 137999850012710) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 1302559) (lf 117657408552976) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9150485879449511854132) (lf 8389107757) (lf 8389107757)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 1144003926154002462) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 9372080983420424912926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 116561655005256) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826975162455) (lf 82473304375316) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1155085) (lf 954875276826345507) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 828747552714588168) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072825) (lf 882806687403638840) (lf 2072825) (lf 2072825))) (node (node (lf 12147925139) (lf 6641602564839673528336) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023605) (lf 9371765740242601426990) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348688) (lf 1130512371275055172) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359031)) (node (node (lf 1351843) (lf 7822176178857304195102) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 7315742763) (lf 9127460872) (lf 7315742763) (lf 7315742763)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 1008913530592428078) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 6715425583125804515368) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 140204310323383) (lf 101165136543766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 918828891648401546) (lf 16912449603) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 8264961094718503436332) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 13153992772) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 6715425569931664982032) (lf 10671546515) (lf 10671546515)) (node (lf 499755) (lf 123156980039726) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 1007696) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 125906229502117) (lf 8264925058224903012382) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 9298059833138968330294) (lf 614467) (lf 614467)) (node (lf 7986896947) (lf 82472767504396) (lf 7986896947) (lf 7986896947)) (lf 3195253))) (node (node (node (lf 13355786375) (lf 1144013272338382900) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 11274813480) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513262256791060552) (lf 138552693194836) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1693419988264583224) (lf 101166076067876) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1187857) (lf 1144031961552699459) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 137998776516630) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 16509747280) (lf 3391773) (lf 3391773))) (node (node (lf 10134659209) (lf 918813493921579024) (lf 10134659209) (lf 10134659209)) (node (lf 1466539) (lf 7527091336166825705524) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 138005084799084) (lf 6778560549) (lf 6778560549)) (lf 3457357)) (node (node (lf 88859811120685952352403462) (lf 10603724830) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 9298276005921082507318) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727329169461) (lf 1107962482066587660) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1116971880478695440) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 138549069316126) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1135023662652096576) (lf 1646665) (lf 1646665)) (node (lf 9150688575524852891828) (lf 828740402130911246) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7379454313395251101828) (lf 116553870237760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3557187603) (lf 136350717116456) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 9371954913417183887446) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975227967) (lf 9076626837863919976486) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3422740499) (lf 6346436645261274316816) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 9372080991117006307372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 137999850242086) (lf 8523620447) (lf 8523620447)) (lf 3457321)) (node (node (lf 14966579351) (lf 139647641436176) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 7822338320538517733428) (lf 16980091053) (lf 16980091053)) (node (lf 66527500738633) (lf 747672311913824264) (lf 66527500738633) (lf 66527500738633)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 810742501865848876) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 7527046293573482151976) (lf 7181033515) (lf 7181033515)) (node (lf 13490503816) (lf 138551887888456) (lf 13490503816) (lf 13490503816)) (node (lf 113038991888536552793096246) (lf 101165002326036) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1140957189) (lf 1117004865827602499) (lf 1140957189) (lf 1140957189)) (node (lf 64324987412501) (lf 810742495222071340) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 10402988040) (lf 135804116164807) (lf 135804116164807)) (node (lf 139654890193120) (lf 108863999754296) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 14295408773) (lf 94567664025616) (lf 14295408773) (lf 14295408773)) (node (lf 101717107974313) (lf 7527172397661583638574) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843421) (lf 138001863475268) (lf 1843421) (lf 1843421)) (lf 3277113)) (node (node (lf 1351717) (lf 774706001621647390) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 918834384642506806) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 9127690248) (lf 68726792478765) (lf 68726792478765)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 98960543318068) (lf 1543577607) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 7822230227550390878248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372063017957968363702) (lf 10067181590) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 17043571204103) (lf 963886874261880899) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025317) (lf 918828887084367916) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1130485979371716622) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 7822230214356251344912) (lf 12282224791) (lf 12282224791)) (node (lf 1007679) (lf 8265096203806836424750) (lf 1007679) (lf 1007679)) (node (lf 1990851) (lf 16845226064) (lf 1990851) (lf 1990851)) (lf 3293509)) (node (node (lf 8412490009117514285188) (lf 98966650126366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 9371864823832450269238) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 738667311682322444) (lf 16577880243) (lf 16577880243)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1134999473396121640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396644407632368042000) (lf 138552827412566) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712114361) (lf 9002839860469435924516) (lf 16712114361) (lf 16712114361))) (node (node (lf 44531361882121) (lf 1135043456478969976) (lf 44531361882121) (lf 44531361882121)) (node (lf 65425170161703) (lf 9371864818334892130348) (lf 65425170161703) (lf 65425170161703)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 901224) (lf 3522845) (lf 3522845))) (node (node (lf 1515669) (lf 1143993478645547024) (lf 1515669) (lf 1515669)) (node (lf 2056363) (lf 9297978767246163886132) (lf 2056363) (lf 2056363)) (node (lf 134155788124324) (lf 6051162634893771505672) (lf 134155788124324) (lf 134155788124324)) (lf 3375445)) (node (node (lf 127005875364007) (lf 1134993975837982750) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 1117002666804314176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905641320629) (lf 134149814779916) (lf 136905641320629) (lf 136905641320629)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 810737553727979550) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 9298113863140357341214) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874311) (lf 1135030259721961536) (lf 57729796874311) (lf 57729796874311)) (node (lf 69827109511283) (lf 107761669537806) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5033287691) (lf 138546787123235) (lf 5033287691) (lf 5033287691)) (node (lf 92487031301390908245950482) (lf 9150539916047970631720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653364932) (lf 9372081019704308629600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783967) (lf 91266445082662) (lf 17114783967) (lf 17114783967))) (node (node (lf 14161207443) (lf 7379454313390888255504) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9150395804158429397038) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 1130511270958104632) (lf 8523603999) (lf 8523603999)) (lf 3375405)) (node (node (lf 15100797073) (lf 9298275985030361579536) (lf 15100797073) (lf 15100797073)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 13282196222757368004680) (lf 7305739390291907379208) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1008913530458210348) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 9297933724652820332584) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 8265105225299742343240) (lf 15772262603) (lf 15772262603)) (node (lf 140204444672183) (lf 9932963860) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3020005381) (lf 14362001475) (lf 3020005381) (lf 3020005381)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 137997836943368) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3219847) (lf 12348883000) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 9297933711458680799248) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 9371846805035894243374) (lf 136901614297257) (lf 136901614297257)) (node (lf 827459) (lf 138001997496390) (lf 827459) (lf 827459)) (lf 3522875)) (node (node (lf 55528894341157) (lf 8264916051025648255006) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 1116992771199598646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13429720636300764741676) (lf 6789041407241773760524) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244397))) (node (node (node (lf 2617368583) (lf 954862087988478004) (lf 2617368583) (lf 2617368583)) (node (lf 11611234445) (lf 819747495453573160) (lf 11611234445) (lf 11611234445)) (node (lf 112713499443340) (lf 9371909871923351961676) (lf 112713499443340) (lf 112713499443340)) (node (lf 9372058511608756486326) (lf 135249997512726) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 25840603750407) (lf 1135023665269669972) (lf 25840603750407) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 1135001672419377196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 1130512367651176462) (lf 1827027) (lf 1827027)) (node (lf 3178773) (lf 13288439878) (lf 3178773) (lf 3178773))) (node (node (lf 14429905047) (lf 819734301314039824) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 9150548926545760272430) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 2056302) (lf 7315726437) (lf 7315726437)) (lf 3227975)) (node (node (lf 30239724216359) (lf 9371756724247253647390) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 136351656640566) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68727597867123) (lf 828739302619283468) (lf 68727597867123) (lf 68727597867123)) (lf 3375485))) (node (node (node (lf 1122313) (lf 963870386754863158) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 7896107275837910876200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 139653010145376) (lf 16309199059) (lf 16309199059)) (node (lf 1040507) (lf 11006509092) (lf 1040507) (lf 1040507))) (node (node (lf 1225023080250851336) (lf 1144052854756982908) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 136350985551916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761941) (lf 137999716024356) (lf 761941) (lf 761941)) (node (lf 3490079) (lf 16509747308) (lf 3490079) (lf 3490079))) (node (node (lf 1302683) (lf 9298059812248247402512) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 954862082686713908) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 6124958618387998687240) (lf 7047274567) (lf 7047274567)) (lf 3359063)) (node (node (lf 8486285992611741450374) (lf 9298059819944828796958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 1008918473160097856) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104933028053) (lf 81373390077966) (lf 139104933028053) (lf 139104933028053)) (lf 136350381572163))))) (node (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 9150503881753393463326) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007083520135) (lf 14362001472) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104664461525) (lf 6789140487533087719438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11342520455) (lf 1135007172595253302) (lf 11342520455) (lf 11342520455)) (node (lf 1433745) (lf 112161460944936) (lf 1433745) (lf 1433745)) (node (lf 8929188018558074372242) (lf 9371909876321398472788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 135250937036836) (lf 2072701) (lf 2072701))) (node (node (lf 1187983) (lf 711647910256951312) (lf 1187983) (lf 1187983)) (node (lf 135802102669463) (lf 9298113870836938735660) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 1130504672680280102) (lf 15101305037) (lf 15101305037)) (node (lf 3260709) (lf 134148204118124) (lf 3260709) (lf 3260709))) (node (node (lf 156136825651220) (lf 9298077826646756917264) (lf 156136825651220) (lf 156136825651220)) (node (lf 499765) (lf 109963242962996) (lf 499765) (lf 499765)) (node (lf 7986798663) (lf 90169080578056) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 1116979577059827742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 9371954882630858309662) (lf 12416524453) (lf 12416524453)) (node (lf 57729259970569) (lf 112163608428616) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528440148023) (lf 9530343438) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13624270987) (lf 13422362691) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 9371954888128416448552) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 1130493675550572552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089209) (lf 91266713714726) (lf 2089209) (lf 2089209))) (node (node (lf 3556941829) (lf 9297915697060171284496) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023607) (lf 7896026214343152943150) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 1130537659237564472) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 319523) (lf 756691603112132638) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 8265096207105371308084) (lf 8523341879) (lf 8523341879)) (node (lf 1925227) (lf 9076626821371245559816) (lf 1925227) (lf 1925227)) (lf 3260771))) (node (node (node (lf 11074117765) (lf 11678277678) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9372081006510169096264) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204310421687) (lf 9076536757075279380502) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 774698310208405636) (lf 16643981379) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 7379517379178834346028) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 1130494775330652172) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 101162318364728) (lf 3416479) (lf 3416479))) (node (node (lf 10256777044239291965458) (lf 9150368766067990708240) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1116994424628740264) (lf 9371864819434403758126) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1925349) (lf 138001997725766) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 99517145063557) (lf 95668115193886) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223011896) (lf 7822320307239519846454) (lf 175926223011896) (lf 175926223011896)) (node (lf 13503584176538450182190) (lf 7231790286609372577804) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 1116991674574110772) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 9371765736944066543656) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 117661971955796) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306077753) (lf 747687705345048612) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 783705509597364358) (lf 1117010363385823299) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 9150485875051465343020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 884816) (lf 3277079) (lf 3277079))) (node (node (lf 118209782210711) (lf 9150404794865009737744) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 9372080992216517935150) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 16845226088) (lf 7315693637) (lf 7315693637)) (lf 3162443)) (node (node (lf 88859811120685952419553314) (lf 9150404802561591132190) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 8265105215404137693238) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727597867061) (lf 108861046964236) (lf 68727597867061) (lf 68727597867061)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 117658348077086) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 17046683712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298276040563618513108) (lf 91268994875406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11342585993) (lf 524323) (lf 11342585993) (lf 11342585993)) (node (lf 95669055717520) (lf 116559507521576) (lf 95669055717520) (lf 95669055717520)) (node (lf 12544200348022960848916) (lf 9298276022413756923988) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852565098911132447113276) (lf 828753597881057318) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1187977) (lf 9150296708473952649232) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 9371954890327439704108) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232471756) (lf 16845684774) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3260711)) (node (node (lf 1288081174635470870) (lf 123154966773776) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1024061) (lf 9298059832039456702516) (lf 1024061) (lf 1024061)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 6715389554328785485864) (lf 1400875) (lf 1400875)) (node (lf 13490503876) (lf 117661166649416) (lf 13490503876) (lf 13490503876)) (node (lf 69826975031351) (lf 90169885884436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140957195) (lf 963882476215304227) (lf 1140957195) (lf 1140957195)) (node (lf 31339638579237) (lf 8264925065921484406828) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 1130511267736879112) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980582625) (lf 107764488110136) (lf 16980582625) (lf 16980582625))) (node (node (lf 14295408787) (lf 774698305040252944) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119913) (lf 11677466670) (lf 66524279119913) (lf 66524279119913)) (node (lf 193520556818512) (lf 13154607172) (lf 193520556818512) (lf 193520556818512)) (lf 3424567)) (node (node (lf 1368227) (lf 8264898036627138740254) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9371954894725486215220) (lf 12819292335) (lf 12819292335)) (node (lf 7449960491) (lf 74773770665992) (lf 7449960491) (lf 7449960491)) (lf 3211625))) (node (node (node (lf 13221798021) (lf 1116988373153112110) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 810740296198815784) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 136353133035596) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204310192311) (lf 107762206408726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 918828891648401540) (lf 17046986878) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 9150404810258172526636) (lf 134702322573461) (lf 134702322573461)) (node (lf 778315) (lf 137998105378828) (lf 778315) (lf 778315)) (node (lf 3383707) (lf 13154189380) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 810727102059282448) (lf 12282159251) (lf 12282159251)) (node (lf 1007677) (lf 136351119769646) (lf 1007677) (lf 1007677)) (node (lf 1990887) (lf 2056272) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 125906229436549) (lf 9297942726354516951070) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 9371846809433940754486) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 6125057699778824273932) (lf 16577896691) (lf 16577896691)) (lf 3211639))) (node (node (node (lf 10134610055) (lf 1144013269854871604) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 954855485616947240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513254010118275088) (lf 139652204838996) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16712130805) (lf 828752498369429540) (lf 16712130805) (lf 16712130805))) (node (node (lf 9346855575561) (lf 1117015860944044067) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 8265060173910305767468) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 1130538756467507222) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 134148204068944) (lf 3440925) (lf 3440925))) (node (node (lf 1237129) (lf 9664200720) (lf 1237129) (lf 1237129)) (node (lf 1466523) (lf 100067638165556) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 138005084799086) (lf 16443547845) (lf 16443547845)) (lf 3178833)) (node (node (lf 100617059377319) (lf 954849988058808350) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377182341) (lf 918844280247222336) (lf 125908377182341) (lf 125908377182341)) (node (lf 112434676557187077582389332) (lf 9396092940) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 1134996725959720976) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 139648580960286) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 1144030862041055296) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298262528114529304756) (lf 101164599672846) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1138699) (lf 117653516058659) (lf 1138699) (lf 1138699)) (node (lf 7717953587) (lf 138549740404776) (lf 7717953587) (lf 7717953587)) (node (lf 134705007206597) (lf 9372062999808240975958) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093884496544902529086) (lf 107763280150566) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013707411) (lf 6641584550441164013584) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 98967723868206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 137999850258470) (lf 6510338079) (lf 6510338079)) (lf 3162411)) (node (node (lf 8191210140077751713934) (lf 9150539902853831098384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551150149804) (lf 8265060178308352278580) (lf 138551150149804) (lf 138551150149804)) (node (lf 66527500738601) (lf 747672312182259720) (lf 66527500738601) (lf 66527500738601)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 11544059948) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 7822194198753371848744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490487432) (lf 139651399532616) (lf 13490487432) (lf 13490487432)) (node (lf 136905775538391) (lf 107762072190996) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3020038157) (lf 14227767331) (lf 3020038157) (lf 3020038157)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 9127813128) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 891813888269008952) (lf 3162371) (lf 3162371))) (node (node (lf 14295670933) (lf 7822194185559232315408) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 109962840309806) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 138001863524420) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 29140078370853) (lf 7527046288075924013086) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 12214337590) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 74774039298056) (lf 68726792429613) (lf 68726792429613)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 918833290969448500) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 8264952085320225423400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 9298113888429124780108) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372063017957968232630) (lf 10067214358) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 25839664226311) (lf 1008922875703066708) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702859460773) (lf 11543248940) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810643) (lf 1130493675953225742) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 135253084520516) (lf 3408145) (lf 3408145))) (node (node (lf 14429708439) (lf 9150395787665754980368) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 9150539919346505515054) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 1269864) (lf 1990819) (lf 1990819)) (lf 3342661)) (node (node (lf 8412526037914533249156) (lf 7822230222052832739358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 1144006672785080360) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 139652339056726) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 9076626836764408348708) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1224988445433233416) (lf 1135043453861691459) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 794717) (lf 1130512369127571492) (lf 794717) (lf 794717)) (node (lf 3359007) (lf 16375513192) (lf 3359007) (lf 3359007))) (node (node (lf 12416360585) (lf 7527172381168909221904) (lf 12416360585) (lf 12416360585)) (node (lf 2056347) (lf 900818886352961588) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 127005338427527) (lf 1144001175226941470) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670170696942895236) (lf 1144024264971190336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104664576213) (lf 135249326424076) (lf 139104664576213) (lf 139104664576213)) (lf 98966985793588)))) (node (node (node (node (lf 1204363) (lf 819744752982736926) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 8265105202209998159902) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 1144037459110920256) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528440377399) (lf 108861181181966) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 9597722763) (lf 139648916504640) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 9298113868637915480104) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 9372081032898448162936) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1148555360443547838) (lf 11140923430) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 7527028265980833103888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 9371756733043346669614) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 16845832248) (lf 15101321431) (lf 15101321431)) (lf 3391789)) (node (node (lf 1843345) (lf 9372062961325334003728) (lf 1843345) (lf 1843345)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 13282196222757368004648) (lf 828737103596027912) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 1116987276527599660) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 9371720700947792756776) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 9150593976835685220424) (lf 13758980235) (lf 13758980235)) (node (lf 136905775440087) (lf 9932996628) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5167489029) (lf 15033172003) (lf 5167489029) (lf 5167489029)) (node (lf 93089501971846011145191444) (lf 9150395803058917769260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917328870719638) (lf 137997836976136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227907) (lf 12348915768) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 9371720687753653223440) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622839) (lf 112161863598126) (lf 16711622839) (lf 16711622839)) (node (lf 843843) (lf 13288824902) (lf 843843) (lf 843843)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 9150359766565317345310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1135007169977516086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13429788191944845393964) (lf 78074720927756) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3309933))) (node (node (node (lf 4764852231) (lf 954862082686738484) (lf 4764852231) (lf 4764852231)) (node (lf 12684992677) (lf 7379517376979811090472) (lf 12684992677) (lf 12684992677)) (node (lf 120960038027404) (lf 9150593979034708475980) (lf 120960038027404) (lf 120960038027404)) (node (lf 2039929) (lf 1098960780235997206) (lf 2039929) (lf 2039929))) (node (node (lf 96217938911371) (lf 1144030864524427348) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 1144008871808335916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 137998239596558) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 13288456262) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 7379517363785671557136) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 9371909855430677545006) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 16375570548) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 56628003282983) (lf 819741997895434270) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 138550679928886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727329415253) (lf 101164465455116) (lf 68727329415253) (lf 68727329415253)) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 963870381587324982) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745468585) (lf 8265042157312772997160) (lf 11745468585) (lf 11745468585)) (node (lf 14295916691) (lf 138555109113976) (lf 14295916691) (lf 14295916691)) (node (lf 2072827) (lf 11006705700) (lf 2072827) (lf 2072827))) (node (node (lf 79724190736521) (lf 6198817656675055681552) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 138550008840236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369933) (lf 137999716040740) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 16375513198) (lf 3522847) (lf 3522847))) (node (node (lf 1269907) (lf 9371846788543219826704) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1008905279020466228) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 6789041405042750504968) (lf 7047274535) (lf 7047274535)) (lf 3408215)) (node (node (lf 8486322021408760414342) (lf 112160789856286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 1117004865827602496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104933028021) (lf 6124994650483552600078) (lf 139104933028021) (lf 139104933028021)) (lf 756694357259911184))))))
set_option maxRecDepth 524288 in
private def p26837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e4813503187a601dc25d84108e1f01843874fa18a1212823edc5151f411eee3ed87ba8f8b1f443e247c98b921c4c39f87c88e6f1fb439b8358a05f0e44172502d8b9e194a7b6c1af1ed9129e32183168947128c26b84a68fa7190c26143f787a20fda371c5490ca518d60a4874f0b0f1f64371453b85d607aa29bc53d0a7614dc256858705de1d843e98634a0134024042502b8b5216f2814c1110291405e80b876088af115c22a84eca04f12d427650258b060ff2811c309061a0de23d1c7db0f46150a3e9c7910fa507fe0d781fe9f9b027c08180e68b13069c02b85891f99408618281fea03f3d0c37c501d84820de280dc1a70b120bdc0f55019834e162c0f550098daa1cfc3b18fc88f6f01340bd470b8f6e1c4a131c2eb0cce0aec385900884bb098c12e8378a02f1e44388501589be1162262c7590f59130e26184dd09893df603c8f7ca02711ec26050118b9e15bc2ac500da01a0522797c3d11e5d403e17b90088f6f1cfc3db859ea01b103c3af45878b0e12b41ff46d38f6a021418cc7910da50c5e18b836506311cc60d28730a017183c1518612a013069c80445a5834e0bb410681eb0fd61692804c57f00c207aa205c3d308151c3e0d3811105d607ac0a486e78e1e103e3e386e685cf01cc20742e385ce0d7417150079e36063a7b6c0791ed940160ab85230981400e8008b83071a2ad2800c38306fa0dfc5604fff835a011c0e84619873e145c7d646138c3215243094ffd8cf613fc05d8fa90b72095c7fdc7e50e431f2c3904c158bce17a460a4ff98afa168a7fbc57303b13fd624a84ec9fe7027c0634ff18b9e18427f7c5cf0ade18427f6c3af06213fae2ab80269fcb3f9470b4fe99fc23b927f3c1bf1bbd3f9671286671c553f8e39f87b6837f37d43338dee806b069401a824f037d3f8677586671d713f7e04f80e29fbb027c065465b8d0219fc35a46578cae153c32d4fdb835e08062c782009fb3039c11d809f04c93f5e1e885050a0e0fe239ec3590e9a1cf2397c7d70e5d3f5632a8653061e12fa7e9c09f01911f363ed87cc9fa3027c0724fcf836208ec0134fcd85da07aa7e5c01b0ab13f262c583fd87960ff27e3c02b006a36327e2cf010cce3b127e1c3cb00ca0ffa7e0c29f06f13efe3318ebc9f7b03ac3684fbb9f7625642f289549f77179c2f489988fd703ac3d6476f8eb21dba3bac7eb0fda1dd2693c429083a32c2673cd27056e339a7dcc48d0fc61de63eb87789f6f156434185d309d93ed61ac87410fda1cda3efc39d077d1b1e3ef86c70f2a14aa7d9c38107811f563f1866d0d931b243ea468987061a221efc3c907bd371e01a803d1b8d1d663ec87589f6306940df46898cf61a222e8c6830ba13ebe1e4856108460f7a2e8c5d109d91cc615b856300720702385c3330e161f6439840cf82ae148c0cb40cd819a00440674fad9f4a14aa7d5c50907c2116a7c9c39d1f25181e30385f70ab13ea61c685b90d193e9e2968fa587863e8e3cd879d0e911bee33f850b0bfa1a42259c4b30f021bea35ec04d07e51aee00686bd0d75104e03b84129f4314b434d8f9f9e321e4a209c3d3097616342094f9d876e1a7a7cdc563037d125e18a84c1053e11ec09d44938926125c2764f998a4e06827cbc2cd0ced3e56284845e9f270e0c1e14f919d723b943328eec8e671c0c399469f8d021a7a39ac7c70e693e3e1e881ad009e009a7c6c47b09d93e2e7c585a28dbf1f6c36f47c38fb21f0a7c5c7030f5d3e262b9804f07e91d563c887548e071f6c38140ab830202aa7c3c0a701c910361e9840c9f0b0f4c2074f8181da06827bec3d31f011bde7be86f68d9f1b3c37b4f838d0208042c7869e9f0316442074f7f8b1e07fa7bec7ed0f253dee0978135004d3de6284849e9eef0f4c2094f759ece14b27b9c3d30b22104a7b8c1af0b220802370c7c70dc11ef63e887bc9edf173c30747518fb61d427b6c59103fd3dae3c9877d8fda1df27b4cf430f291c7e3f0871e8d9f1b3c3c9852c9ecf3ca43ca47838f3a1e0a3c0c6c90f013d9628684609ec71cac3eb86ee9ec31e54376c6c70dda061a7afc7510fb61eba78bc5431e2e1ee27aec5e707121a2a7adc72b0fae1f8a7acc5450ca93d5e36587e69eab3c643ee4f47870e3d1a7a9c36d04f93d460d881b306f13d3e38587d90e9d3d3621f84ec9e9719fc1ca86909e6319ec7984f4980ce025400880e49e8f19ec28185e70d150bf61cd82fc9e8b1d0c7a1c7e10dd91c5e79983be8d731ae438b823695d30e0c1bf8ae88e531f843944f4187aa0f5c2764f3f818a072c1324f3d8242176c2504f3b853e3ce611c839106f13cde28181869e6b19ec19685e7077e1a24799cf290e852c8e1ce839b16450bf614982fc9e63140c3454f2f8ade0fda380c70101d71f6438540e981d2005c0754f2d8fea1d2e1df86cd8d9a1d2a3d0c6b90f42150a391c7ed0e453cae23d84a09e531f843ef4f2780ce0392792c39f07863c8e0c88f218e823c7e3f686f69e3b064478dc7f30dfb1e7437e4f198fda1faa78bc7d90f413c561e18f138fd61fb43a04f118a2e284a787c39d1e1b0e041e180b70e920624365c6cb0de503ee05b818901f61b5e37687e10dad0f1e1e38af1017224ea1e3c0b7018226121e2c3c706920f12785c4f70702061a784c517073e063a298c43d08b114be29884c70a5d) (q (ReplayFast.packedGroup 6 0x3ca43a650af899a1232856c47b093942ae27d85e50d1542a62f28f30a14f3d5434550a58cda1b243f850a38e721fca850c62f0d31427e1d3909d8c461a6227cc38509f20304094818aa1373d5434c47838f061fca84cc58d1e75425e2b881d2a12b0f5427644538fca1db4229509380960742848c13d0c360c52847c1d303a2151400781fca11b01dc206503580820752399d06f05721cca392c6150c1e0a7c81a4117822e0aaa13ac57f00ae118c0f5829307460d6439282748e631d64398471d8e6e1c7412b508b808e0752844c74107853f8e2b98fe2a10f1cd41994e858ae6013c742508583fa1cec0ff5083809615c416d81d6a10315cc02783f8a0ff1d0c1e0507d805e021283dc5530a8e185283cc22705aa075a7f1c04f07ed00ae015857901ea3f8c041507780220f5226cc4d903813f3613c8fcca0eb09bc23143fd8af20ff27d4c04d1f5141ce0808ff2a0df0ae483750718ada0f7a837c56b038141b609b82e0a0d710f42435069853e0c52399c7330665136626c812a9f7b161402b80f304de020c7de81e8898b16440fe425b84b60de21fec4c507f93d7e1ef8f5f0b41419e2b881d6a0cb0a7c1d78314a0c7135426050618a8a3e1282fc1371e553fde0a8811e9d0b07fc0fe81d70e76075273cc57303ad391e2b981d48fb309840ea47078082074226cc6e10e0d118e2bf820f03d1117622e84d908c5057e7238e4481c7009c0af80e28b930ec418a4485890a175408f41099c1205e408445a78a561c9c3ca4537853e0b72084c7d900d6089473c83fb035e042420a842f02de39fc7368e831c8a15f47fb875d0eb21f143d685370cca199c7438e850b1e07f43c882670b4e172229bc57d0b3a14e429b85c91d0e099c82ec58f03f9414e06c8b4a9f7f126c16f4f738482156273cc7d900d63dcc73d40a1814209123ecce09021210540bc816f1cc61f647df8e6d20a639123ecc16f02f2105402e8fbf1cda39fc72287d91cf13ebe2248fae8fb30bac3ec4e799cf610b473c505b87660de282cc55d0b3914ee030853aa0af141424f4fc98a0e11623ecc57f03d603ac3d687d8826304c408f47d1806e1f423ebc35b063504263eb806b1f9200fc0849055844a0252723c4ad1d0d1f5e0bc8f9b1c8e05bc7368e451cc63efc17587d71cf5414e17587d6a0a32fe41988c4ea04b254c4c8832d12dd40662849017893e4046271845a9ffb1dc43a94fc99f9238227eac3f507e615bc2504fc99c8e39f46e980f1021e25e27dfce6d1cfe08347314fa989363cba7cdc06d0819169633285a49f07196432983b11ebb14940cb4e479cfa391c03687ca9e8310fc0554cf599ea33dc2764e479cfa10343e547ed85d60bb472347e18afa0ff23ecc5610b411dce389877288e71dbc23947d78e62405c7e447d188963eba3e5ce7b083a39fa3e4c6e100191f1e2d487c88f57164420847a989ee14aa08ecf4102391e9e2c78fd48b4b15fc2d240fb871603ea3d2c5830b9114de03185368f3b0e347fe479b835e3e0a3c8c3d120211e3e3308fbe8f1b06947cd478b8cf63ea2347c67b0d1d070e0d281c2838306940e043dd87920f7217ec31f05f907b60d381ec87ff0f2c1ff41e9834e07a20f3c1a703cd1a5e33e86968d3319f434c474d8cf63d72345c67b0d1510061e584008d1b19ec346469b8cfa1a6a37fc74d0dfd1bd63a686f48db71d3436d47398f3a1ce239fc79d0f351b0639f86c08d8b1cfc36246d58e7e1b5238cc7910e311b0e3c886c28ec31e443b046e98f221ba23b6c7cb0ed91d963e587648e2b1f2c38a46d98f961b62395c7d70e551c9e3f0872686b31f841ac47678fda1d9a396c7ed0e590a763e3829c88771f4421d42378fa208da3b8c7d10ee11c6e3ec871a8d6f1f6435b45438f56150a3c4c7a90a851e1e3d385428ed71e942a144d38f1e134a3b4c78b09a51d9e3c384d28e731e3426947278f12134a21dc76908751c6e3b3843a8e331dac21d43598e720d6214ec727053908de38c82368d831c6c11b400d8d82003235fc6bf00191ade35b800c8d871b0c00646c58d8a00327fbc05f20493f26032901885cf0f4c1734dc7835a3fda01ac56900691cc60328fc88d7b00e46e340cf82fa033a2ecc2130e6116ce1e886bc823f05fc08f44438d061762122c1b1048907f60d781fc83f706bc0fd43d587aa110a0ecc1ad03b1075e0d681d683a706b40e941d5835a07520fcc1af03f10fce1e883f287f30f441fc44878d0a16ca208c3d308210aae0d982aa87af0f5c24341d1835a07420cbc17d032d1a4633f86909e630e3c79843f587a20fd21f8c3d107e10c3e03a830ea06316348184f7180f23dc27c4c3d11f113d2e2868f4aa09f24644948623124941360a68026a0971644824c06b035e089413c81fca08f10b47c250458b1a3e1279dc06d1f091cee1d78f3a8de71bcc1ac879d0e751c4e39f87128a77083429d5043887e117a3f5c7eb0b413dfe2908f9c84c70834131430f835e0c3c7bf44c5898a1682820c4371f0940fe0d783050b1e07ea810c1af204140f624687950eef1f843bb503b8062021281cc18d03413fd67a283bc823b1744276811d090d046608c84ec893312647fa5037834e09bc0f441eb834e07aa29dc1a70afe14ea81ac39306f1080603a81af061e0802810c58f204140ce03c8f729fc71b547f185a0a04f) (ReplayFast.packedGroup 6 0xe7c4e6479b84021e6c8f3c0711eb9479614f85d2a3c72f6c1928a92a3c30db41af83731ee5477e1b6835f05bd477606f8026a3b70a8c221483d87360f0a41dc83b107a15628ecd0db0ced475e34691d5a30a1fa27bfc63b1efd474e1508026a35f46bc60451d18a120f848bc849ca23f0e3427f85b90d1a1f9c365911e88b7029c04f845aa383176c17251958c9a46528d7cc7d173e46bc8e051cb887a10fc12251c1863a1a9c1e287431e860cdc8e091cb239f14241f0813722f2127a8e0c31d23813dce7a88f7306f147361cf839b13c9472e8b691c6a37b0e748de51c987062b34577839b2311471e1c18b0b159a2c0c1cd8717224140860389020a38b01c40ff51c39e8a0f128e0c383078a1d0c7a1918722da2bba8dfc22f04c946f61cd8b28a37732b42ac802301cd46e60b88f5ca36f03640c851b59f9631528d9c5490a8a19628d8d16505c91c163de8704a35f068414083910d0205f429283b904b605c48d6d135032d46ae1bc8f51047a15628d4cfcb1511469e11d80e6a34b1d0c7a19054a26b3f6489a80671fb1096e1c882c704b5468e0338f5ca34310dc217806d1eed467e03581f8a33b0d5c139519b87c211628ccc0a50489465e1638378a2e345c47c951958c8e15628c9c5db0ced464611e906aa31f0e6c38b518d815a41528c5c51b032146261e08743230f3d0c7e5479d87061e2c3ce87e906a6461636683c2a3070ec41bc5181847a121a8bfc31d07891f6602387d8a2fb050c8bdc51b031d45e62718458a2ef0f848bac137094545ce1cd83c322e31d0c7a1916ca2df2c3c8b6c50321fd45ae14f8155062945a61f18574a2cf0f84251516586da0992165c2cb04c9458e2ef87a28c83048479b46398c7219042ac402b885200aa3edc67d0fb53a161108e8487fb10741fe51318afe44c288dc38322353ec62bc90588ad715ac7d850e78766439a78ec51d1e3941d602b9074853b06ac14e46c183521b0235cc1a90d7108de0d4823688770f3421d4719879a1c6238dc3cd0e3545861c5911ea2b314748ac50a1874e428282ac38f20a93f360388fcc9a4315c46905071807a41c286ac4fb21a91a3e1c6868e9e6b0e0c79a4fc59f8a19843328ec2a2730f4c89c4e47809e391a3d5c0790f55371e0278dc6a2bf0eb478f8f190a3a45640c7861b027a130286fd0df04a1447e280911ea2bb1fa48adc6cd1f2545661d686988ba70e3c2818f431e52061c2e98f30a2af0e4c09b860b05c145560f78feca1431464850515386fe0ef28a8c4fd21fd453e28e8f1f1e32063c17786989f9714047e5514d8a2a14aa8a5c6050941452628987a8896712cc0c75147864a0f128a2c52507721a7a3e4c09900661f228a1c52b1f3f3e7c34c50c38c0a430a8a0cfa30a5944fe0aa83b1062144861c190aaa0ab140c0c44fcb817206227aec3b91eb90c06035905485ff0c041a882fe88c7015c2314e8580d6163c7424fb1857a07021fec06507f9348611391208fd70f8421b41e98fd607a2682c16f098132ee01e856d1f6132b600e8fca820304047e84ca99a0a32ec654820d19593446327831a9a0b3444690820f1a09344610b820b1a2144f62178094a0f315c483c44d98ad60af426c513b807e025289cc17f030206bc03c8026a26f012422c513580e610d2169d07903ae0b4c25051338a3a0642898c55d041e1682897c503071e1a32262c079098944b6281868ca257140c864512982fa06823e4c7c90255449e19f815d0c860c524bbc17f03020f440218026926325dc0608930922b247c06089149fd705740bd492b818224aa2aac17f030215547f5434d8a2e0d32892c39f0781448e2c880791d09448616a81d2a23f03040c4511d826e0d040bd511b89ea432288cc5230c86059c26042f987360be488bc3c10e5f1cbc3a243e587ca10da0b2c16102ca009a298c50d08f60f84880849d0a62181a88ac5150cfa13dc393511388f6127a888c5f90c121562887c515213a44367cf852a8c2b153c2a28614a21713dc87f509d874e4272884c4f721fe441e7b4852aa20b13dc87f91039ed214b236dc6db0f3d4406201842e8def138c26f84c0869b064412cc6f70a55095612c834d04a943fe1c580b7031143f628a851713ed43ee035827c9ccf362c744820f1ccd43e60f78316a1cf193c8734bcb97962e341938b6a97970cb418f8bcaa1ef3ca485450f5877e43ce7898698a1e31c8c13850ef8b1e07ea876c4f50e9943ae118879c823f120c08f50e980e207e2873c15d062943961d6851d0d3542de15787368ba7048485b44f9871613e42f686f50fd21a3a1ebc5d307ad045e2ea8116a1c71f5479850e183ba09c286fc3570581427628a909c84af08c412b468f8b7213fc347478b89fe1e2a7adc5ed1eb507ce0f98feca1bb1b0c3c450bb8a3242ea86dc5db1e6143661d08698a1af0cac3ef50d5871217b4345477588f2188424887750d31426e28d83ad0c42426c85450d3853e0b82868c4df08bd433e38b868aa19b186c09e8316a197147484f50c9877e3ccc34650c789424316271845ea18704dc2504f5b87123d6c34550c18ade0fd285fcf190d3542f623f811e8ef71bd43bd50bb8c421a6285cc47b097d42de2ed82e0a16b077417d4b898bca179c5c445298e7e14a27fdcffb04a53c761d68f1d0d3142ce2c6840a9eb73d6c16150b18fde))) (q (ReplayFast.packedGroup 6 0x48e69089177015a45945ed8b4d078a06d43a3871523c603bc549923783ba08628f1c7410742478c549518d8e863d0c3a083a12352463490352358c0a48ce09b82e2a37702dc3a087430e6e3d0c38f8291245e46ec12851658722459416e45c9853e0cdc2e4483d86fe20f2011c02318f509ee1d7817d02aa44fc1bc827b1eb948c61c0839d245747d47e5501fa03e3f2a792c51b1e49489e2c79144a36b3d0c9158393244e46d2917c121026e061c0c184fd016e2c0a916cacd22a22f8a915c50d0a1646d28abcb0b22a243fc1188c890996455a914c393155e45445aa92278c161a428abd1570e6d1e6e3cd9144a2af0a448ab51fd87861d0c7a191fca44b0d9c13252238bf2182490f522183de44fa0e4c0ed0391487e0d08cad82fa055489f83b106f20c542c7823d195a07f290cc13305b946d61c091b51f964544577521787023f2a908c0232421484e27e8188a42331f43518c7a84b7186c8a240238046096c34383430d261ad2903cfcb18bd478e896862318f14636311912c84b7008c12d831d23c5096e14080ed004631f40d08175077205f419b868107220e0c18e91bd077a1d0c7a1918d1e52096c86d82e4a31b0e441b682c7231a09928e4c4c70d3145be0ad840509851a3e3f2868ea123401c8ac5011a2b242440c7451189ae4042011c0230a220e849094023804603b4903916f053e07bc89f81a0a2df14441c191c917d648448b7520d826e0a8490751c98a220e0c35391c9241a1bc47a186f50e421d0c3f483c322420d4c1cd8be3159a04dc79880b70bb6094490ac1b505c547268e48b0aa4230e6c8fa52078a2231f43538a93241a3d0c3a183c5066231e28f1d211078943460b78f5d034141360d991d295430e6c7fa473b87422a82320c68d1eae41522f1c4d521a114461408022839344a439d40238bc6008c3208383209a0e841e187431e86485c1d0838307861d0478f8c430e863d0c90c838307420f0c3a08f19053e0ec489f815503b606bc18a861b0b1e1a642888519032e0344038879d03fa2c2432481c8a09b2d947c987431e8645ba320c5e3070641345b283a10c8141368268022a36f1a1411e8378a35f0e440e6860305bd41361ce8391053e46ba621c51d236d008e011921495431f743f4914f0e95008e0118f808d83054c8264023a37a0e0c01186418786140c1c882470e86481c7a18f2920aa3f2c798868d01361594360402387063e4c3a18f430c823e4c3a387150e863ca43a08f190722178c07680230512436c8e382e105c60d940da8c43243e2f6c8508aa103ba478a90fc0cf02ae05ec90dc0670129478e61e8aa1064a478a621cbeb18862a9c19281dd23c701fc10c40239f261d0c79487411e320e448de85e3070619ec15680ed00460a2490d90db05c219dc148861b0d2e1cdc1358bdb0e5a478c17d521b8d0e1ad28d7c383230f48741e15173a3ea3cda41dc7430785178e2f19173053e439c41d91e907060f0c3a191871e86485a8c3c7410e863c7c7a1921a90770a7c8a2913f02aa193432381db035e3d748d780d1169a07261c1839d0f3a3e4c3a087430a061c8c7a18f290ba6461c13881870d160d7c57781210bb641ac17181c9107545ce2f180ed22e63e0290ec5d30e8545ce1c8829f22e5178e2f19214a43748648c5916d161148668b689bca42f45b45575215a37a484e1c183c324231d0c7a1920ca41f053485e520da2da2bea905c1430a3648261de92019e42063a896c72d0e46077419292008bc73e048a286a70c36178a3e0c0ad1f29178e8de838307861d0c794912d237a0e0c1e185e317b60e0c1e187410e5a482463c8357064e42d41448a928bc71d0c7948f430722091c5b08f3120aa3f2c90385e3015e1b062d686c10f8216f2904c38307860e44903c7430e8219ec2e982910e6d48161ab826b05f5480e1d48190a3ef05fc1508f38a3cf140c1c782a3030d477607091dca38f072c09982e2a37706d416e518b81b20ea48c551afa27e05548f381fca2e70ecc340817d227e05541bc8f5d047601c407342a39eae3cc2011d1af173e31f48b9802303421a9c15191bd07060f0c3a18f4322da471a151c6a705120a8c8bbd17723ee2a8a8bbc331064a2fa2151d1450c3646f41c183c30e863ca47a187410e5a0e448fe91770546163421783e10ba60a448dd90b517d244845f151bb9546448454d42a3a28a0ee40be868107223d442e9836d054641ac8dd5201a16a47fe1ab8270a2ef2d848908f3116aa176c8bb51fd9f9631328fdcfcb17a547e67e58b42a377196406783912376073489a51f1801e3f62426c093086920ee41d855904622132878c391039a0992011c02303411e761ce8f93046243c43a04023853e44fc1d98155062a19347ae807103fa0a240d786a701ce008c05280a7013e47c48fd879d23fa117483591f8a3fb140c7878b42a3f70e0c5578f930e863ca48c3912115de3eac58151f987c646528f8cb6122e22c2a8f5c60f05c145ce8f891eb173e0e0c14091c7239245cc8b68f430e860a141e2833114c547261c1917317d1471e1c18acd16160e6c19383c32392471c3a191771e52436a8fbc32714c547c663e91af23e22e7a8facf450785466e284919aa3e347c40d050899e3e42228f9c3e108b947c614f913f02aa09e47ae51ef85c647b672384a2a3d71a9c63e51e9873a) (q (ReplayFast.packedGroup 6 0x130a938c1b715f549be1088e0a9f5749242718faaa22f445c17e526d808205ea935c5ad046d49a615e8f30a4cf0e1c27e8129030d3d6e28181291eb545f61d2917ca4cb179415150cb8a8a1842858c5032162432a718c2bd1c6139e60278e78a4c71bbc39582bea4c33d0c7948f3705763cc2909c38323b7476c1de4f639ec62dcc1958bba9ec70c841928b7e9c2b3d8c16146018c02156264acc9517ce2faa64acc931936189c64a4c938c4618bc6494ddda4261d026cfcddd1b3e03bc70a50a58c464292910c3412441497e7108de901de36b290cc2e100960b7a065c017001e032a0e3c1c72431453e1d3914f0dd5497628e83ad031d496e1c9860b0a161a42180c03f060144ce1d69132a4b30fb409c8f78894b142423084e30949495e021845ca4ab490402082dca4a7100c21a525187360ef2927ce4708b949361e08f13213d19662a9854d0cb1492e23d924987c23de2923c1cf05c549162c78658a4873cb434d524185ba487c0ea523f80ce3f4280ec685203948f623d850907c21272910c29f244148ee1d3851d22b20bcc0c7522f808a011c1714f8d8a123e32916c48309d948a6789922386fe0f0a2e0c3b10b81422e90f908b05b9404628e83ad1e3e3c64808521f85ba15c41705183853e460a12ac0bb0b7209528e5d1cb06f148562868690a4273c648ac521187420f0a0f2c1e503c643728fdd1fb04a1481e1d18f190e5a484c39b51fd846209428fdc121242947e62918196a3e318f418a51db9e663cc2838c44920e1472628484588daf1b5c12851c18a46059c0cb51bb8b1a1952151c2a322d9466605b80f69b2b0ea41d58a269b1f46641bc4d839b1e360c1098d94a36b139426d849e9aff03d46bf44b38a3612ca0e1c70503851ec63de87b08daf06d436b41f382b207ca848c61b027a42420c2c0b9030946b61c78fcaa3470b7486dd1a30dea1fa486d51a98c423c728d1c121231b0e3c79b4dff9c1a0bbc6ff5157890218dc2fa91da846f08dc35f4be797d218845f350ef853e0c42863c069234513be1c784ee916702b44594641871e140c32050858c1e0b7a80fcd7b1afe084c6c050078b1e01c40fe46d782420b7207bd0550dae03da7edc51b075a42840a190069f670eac85d4f398e5a1baa656c16f062922ce3659054803b0074604479b80d64172376c06b03fd1b960358fda8d2f0ed479c45c18c86059c18a45bf89fe11343464075a1de3dc40fc8075098513be79b8f310242470214dc509218d08be29283b90f3504561c1868a8047193c34f401d803a0e0490883a1022a0c741a183371f661d043a18f191e86008c903923b0c461a642638fcb21fe2bba011c023003a484408a831d066e0d0c28683a11f661d0c7a187411e320e4c348860b0535045600e921100460454117838107420f0c8da8742845f0e041c983a10a1a1a44356860b07861d043a18f191e860a6c1d7829f07420e4c1e187431e861d0478c850d0d22182c33e822f22aa07bc0aa831309de186c8ac422f87260a7c1e187431e8648bc16e83af0a1a1a44304867f03aa391c0238f6509d60de411791bb15f50a6e2df90ff15f5045600e8381004648441d083c30e8646d400e838124220e841e1802307261434348860b022a0a6c14f850d0e863d0c3a08f1f072648bc91482dd188613bc0aa913f0b2f08840bd44ef937a454450c429b87261434348860b0bb61ab41c083a107861d1436487431e861d04916922922ae0c9c311866c822b0074076828e803b008c00e85ff1e9648441c083a123f9007600e8023242213bc140833706820c741c983a10b820f143a087430e8e1d1478f8f190e5a3d0c38a86c9070247ec8d491f9240e428431181dd231a310c85a869705fe035c14881ab022a0a6c2e185c5028a1b9437682e50bb619ac2cb87a31f9622ca376c31d072606d416a82190d2203bc28586ec89df008c00e8337072648442868f4b05aa182c3048281063a0f143a18f430e823c641d0838109de02b4376c5bf031113be07684ef034116fe27e85bf191113be22f84df08ba09941b3817109de0fdc8f881968b7f131c27e86990c462f8a277c26508be0d9c26f91ac83931bb43a1401d85020a2490880230392407c14f8121072619fc8e484ef0b7e05f40aa913f07620c540d783790b1e08f4842801d00e244440cb84d50d2113be1d083c50e821d0c78f8f4307020a7c1c9867f23f2310c27785f90c1232b47e58a0489df0e4c34884ef030d472690880230392407c14f83930cfe03b49118f4aa03f0a242e0d177026e04841d083c50e821d0c78c8f430702407c2e086230d32131c0c345c18b822f8a80fcc890b8313f40c341c9804619fc8e481c900460e4c8e4829f05ba071417086090bf219fc076921e8b7f0e842e0833116c2317c2df8a228b830e8452389af151216fe1c0901f188514e62e085390b7d472614091c8a4770e048fd51c98512472291ccf450fbd484e9028696a3c70e048c451c9a47245dc0119211078a1d0c7a191c9070206248fd84fd1e96182c5f151c9a2ee0f143a18f430e823c648f183a116c2188c1c091c8a3c745dc1e287431e861d043968f1907260e841c0923b23c60b7417182910c1642d431192131911478e0da9177078a1d0478c87470e2a1d0c7a183a12476077410c91e301e609846ee523b9546188c8e4d1c90311) (ReplayFast.packedGroup 6 0xe7c28b8fa6a6971d2439f87a8a6930c9c928436f86de0da4188534784c2391a7e1c58b1f853d3e7a781eca68b47d478550f387421464879930ca6873d0c8c645298a2a14a486c534186b60d7481887ab06214cfe73e8dad04223ae299ec51f217144ee75b913aa64b1454992533b8a12127299cc5051e5546c61c881c5236149d693a83c4a66f0e0c8a691430f2a1e7c79486cd266b045433183c0a0db0a7c19b906c8fab1f5408a45ff8bfe4c9a999d2d50e914a7e2978fa3253d43d61d090f4a6630df41968f2ca6570eb485d531b86fa4a7270cc387030d381e70c8e06a5570eac8a1527d8d9a0f120c2c5010309483e1c0931aa2bb0cec93e50df8a2a4aaa180c10b060141ae097920e84830904835456b807215aa13ac20f04e91dd61c290de81c714643ba406f80de038a098c3e90262009a590c3a7164142fe1c0932a9fb745743c54a5d8a2a42fc29549a794ee29747ed89a6a65f0e841ce839b165936a66d484231b654cb616f8fa905b948d61c581888fa705743e951ed826e18148f69234a6370e2c98d5235868648d2995cff503113fde0968ff6a62715bc1fc52db81b24b6a901c0d9240547ae14f91ea9d6f005c00780c69d6316442ac4e9d861e12f26cec215040e3a72121c243090d366e6cd84191b39106e758841b1d6d4bb697683f2a6234c446d493131b654ca61c58186a64f0e4c34845298a521fca992cf9f0a5942fe85f8792a647145486c532186ca0d6c16f45a580ae169298fc51507423e9a98ecfa307894c6e1c78adc826311fc0985319884e3b328c1c17d23054c5e28a852ca62b0e040c45311a6223b3c20d8edaa62710646d553118842109c765530f89e613c45fd530d870648427fbc4831fed4c2e0ae90eea5af085c7724d939b264b5c48e53099f120fc42d9856f05c525ee278910e85430a844bd4c198c4618bc60c5307980602e44ba530587424752976c04f25d94c0e1c991110d21450e28a9142a603143422c52ff8cea0b9297ec38122494bee09e8258854311944c24131854204c2521c3a914853fde1508ff6a5f30e7c1e152f780860fd297ac46917dd46ae1c891aaa5e71ddc24652d99db23b942108dac93cf0ecc34f49a5a5b2279c4d883271349465e03680410129096628b8259031d416e16891969d1f1a0414f905a9b13144c2954d839b124bcc7478209042a360a979cd89042e08346c14e8f9b0a083c7304d899b123a3c10282111b053a3e74782071b4536267378e6504163622978c19302f5364e2358465123d361e9788d87041208546c94d879b0e083c73152f19cfe36cc1038e9ea5df15bc30752ed8722012402691b08057015401552eb82ae12fa038c06f00e243ba504c4f509e62822600c4f509e63002974c46b1855474e7a891d306f14b9e79983c4a5cb145c29652e38a9e15143075085835a06cc84252e180de019c0bd51d58706475408a50858aae152c84252dfa2420e0c38b52dd9e521e2a6d0ce8d1d7a08241078e6d008236824f3c331064a279a96dc3a906994b664d389f30652277a4e0c39d1f26488c4e04b3588d611a459a52d788d229e285ac3a32169487e17085cf23d7487c8f552d58e7e14ba969c37f070624f2300c513095d17ce2f98600a5a345847a292229e5b0e8479690baa59f0e841cf8a269ec705f47b18196a57b391c7ff845ca4c704a493192669c2b17a470a52b18ae21842943d28725622eb2943c5e725793d8e08d837886173d8c5318a57063e29c208dc30b0235445e1cd9116a4df0044943501f86560cbc60d4e19a03e085c9374e079c0e386410a901e9c1b383470382091c314b362b786168237046c965c5d505554b260db8a70a33b0774194919d216949f60a7927ca58f3ccc3ef52c58c0a41b2961c17120254b061d0922a8dcf1b9c0f64daf841236ba621c3ab18854afe84b8fff1b8e424c25252bd8bca2e9a161c37d058545561be837f157942461c1868c9f6f16347db42b384620e141ac41ef875e07bc1d6851d22aa424418942538e3e0d64159825285f70a4c1cd92510e5e0bea95dc1ef067644fa934d2610df13cde9348f36a22f0c7c88b52b99e8e2d8270ac3871c291c962b78724a37f06d48df4e159c2a499a95bcf4b0c9646443034019803e006407352b58c76404a959cfef09414ac62f48c8aa537193c80945d78bae120c15552978c463772921d24316fe4a6c5b95243a4864a6c94b524398360c8c5dd4c938742490a17cc29305f12f9e6498be685f30c7c17c52afa5461a6a956c01f00260322955c51918e14aa61be929ea54f0e041e1414b8526481a0a3c7b90b0e001e0a58007028d48ae1c0922aa5073cdc798812125054a967a192669eaf499c7ab90d4a5033d0c94052a3871e1fbc3fa874ba4c21d2a70ac1291c294a8601f80c8a40f19f43119206a4eb49d43a0529f87424a7619683c0a5370c7c1938baaa533188c86c5297865a2fa294ac52320254a4e1cd83a117d54a46049817aa51f093439b528d865a3022945c5cf0ca9008e1d98022a51304a42f482c2a50f003c07351c187624702942c5cf0c2a1952158c2b104a14a0e2ed8f2aa5031d0c908527f863e2faa930c38f24c149f61529154a2a70e748a9527b88fe11f415542af86ae0abc12852798246049c362463d8c7a451293bc173086d49d678f9132a4e7190c0ae84a7098a)))) (q (q (ReplayFast.packedGroup 6 0x44226a9c6c70d19042608281089a8f37641048dea9a8b3aec75684191d6534de1cf92a69a6b0e0c7d6433d867a43e2693c4f71a4d34b614f92409a4f0e049a64427867e109a691cfa3078134761ce83c29a130c9c1e24cdd840e39f266dc0ad24691dee1d8916a8843499c3bd84908837108420d8da299a33ccc8924ccd87260b82213c29f076647c2210cd9b0842109c7554ccb8bca33261c190ce8e2f0e2438b90d4998f12b472d4cbb8742450a656c7951e524352456c32b078922a619292508fa311a429647bb827a3c223d8c60522e91e9630d93228edb1d1c38a821c8eaf3b1475a84ad1c991d567aa91208e67147c25f459f8a4213b21e9c39f23a90f462cf83d307a21ccc7668ecb083a3b3a399c3d30e66105c2118eda8e670f4c76c84191dc91c2e28b934b25f11b5619b930a8c8306a40d5835888a31db422845bb9e861e5429745a5a5aa1f9a2cfc8a907a60f44217459587420f022c9c5030a55162629192ea8aef112c22486408ae3138c8e4455f80a603cc214808288df158c2d043dd8c1641b21bbc49f21821282169c66714b105de3338732819716a43d240678b1a1e42001c0031a9d00c69ab8d62805b0e3c89540039ab600b40018e470502019c2bb90810b3e32ec1b58371006210d4065858f195a467a065c0030b3e019c21a8577210200c40168e7906c60dc406592c509c20dac340837109ca05bc188810b897e195a065c00300ce164c65d40678006167c033842d1971019e001802d0ae6391c1e8855f0d0a13a41bb84e109b606b403e859f268e15dc1459081086a00c47588fb700ce113407a898080cf333c6638cd10b4a3322018c0030ae6013c01684db09ca0b4a001d1630062000c03e84371ef900c66ad9163000601f46a78d1d0abe019c69a8d130062159c22481a700ae0f7c3a787570daa032c041820b1a46354c6b48d6702ee1614085417799be344c1ba836b1ace09f41378b3e821734d42b383c900e6359c2d487a10b9635ac2c690408197000c6a78d1d01e603d466f870b199d019e6ad80031a9e34742af80671a12083c89887ad01d6032c2268ccb0e16336c83a8d368197000c03e8d1d0abe00b40bb40679a9e356c001855f1fba1d443d791311a1d000e841802d000632c46a2804101963334033810f2279019e8418d4700ce0f7466e40cb80823474016810b04c2032c89e43dd9a9e420c696855f0fa21d4c3b8846e8007356c0018d5c82ef10dc53c4003997234cc2c485711ab2139426d849d1a9e11241e485790aba16a468e855f0cfe358400183dd115a315c3a787510f421ebc2ee9058800711241e485790aba16a42af848b19ca05dc68f86671f621ebc3a885bb00063eba2c4cd59008200b40ea8261008200b40ea82470aba353c841855f035a1d542c48ccb0b2a11347d887b120551d56020802d03aa091c27083d3035a136c34284e906ee3edc2bc855d1a9e157c224902b0f7e1eec3aa87af0fa241646938cd0a2c7420c6a14d53805a1a0c33f8d52a10f19cc6b650839a9e34cc68e83fb0abe356c224842f184d11be22680f108dd017e02f87e0a0772a643108a909aa715c484182d5236a185a69ec30f0ced34e631587a29a4f197c3308d61005a1a0c33f9083236a183a68ec4e909b61162686d35d1a892fd66938cb3084234f22afc55f082a167c6998d43082e353a2afc415005a13a426d903b0abe32e48cb8bf50216117c7c4935a97eb34d42cfcf890aef00b427484db268e117a2afcd5920761054214855f0b3e15dc1078bf51efa34225fac1ad0ae63ac4686459f8cbe34cc2cf866126ae2fd46b0459f89c20f4c0d684db0d0a13a41bb85731f6e358a2cac65f0cca198468e8bf51a7115de6998d5d197615dc2ca859f1ab516567c48445005a391c12387af0f7640ac6a9455fa0760f4c20a868509d20ddc27084db035a156c2cc85951d623edc6868d33005a0dac1b88e791fc6157c16a86050626347c6b182ed14c940ee9ac8d588a8749e42a14fdd80623eba758c6850d060f4c75845bb8f76458c2dd402d843e089c0164d6d8d061a048dd4bf58d0619fc5fa4d3b80e6039a5fac2d5256100b60168d5897972f2c5d98b7706462fd2016c02d26bd1c2e023826102063f72016c02d1a66080c69d84270ac21c2c18c87b526a6343a385c2030e16343a69dc02d1a3e1a0c33f865f0cce35842b8860f25620b6c8da470b80ae40ea2c4c68509d20ddc27084db1a7634b41e98fb6805b347c2c4935f005a1c2c398c6671ac11c2e2c4935f0e6200b6016849b0e151cc6398855f8aba157c6b64731840616249af8d0f08421cc49a95009826e3f8a016cd0f084201641019009005a3392385c3fb045210d47f145898ae60f441148d1f0d0a13a41bb84e109b606b42c48cab19623edc661866505da32ec2bb822904060a246e38cbf055a167c84387b28b13356c1018d1f1a8632ec2708573035a0f4426d868509d20ddc7db855d0aee358c68786650e161622398c7310f594d7e1148cb8a077109c81d459f8aba167a9aecd59084232e2675c2ed05ee33aa695c62f19df34ac68d82eb19dd4d6e69993598846353a9abc6651a3d32ee3428683035a0f442b985588e031c0465d422180d601041108094a6ab15bc99c53538afe168a9a8c5a9049e16f20f4c57f03d14cde1d084f5266d4d3e278914ca69b) (q (ReplayFast.packedGroup 6 0xc67c803d1a3e084c2b18d4300623fe43d787511ab63ebc6a740318d06138434084e50cbe1e9c01840eb9efa0022037cd5900123df46a1841d1a9d00266ac8009044601ba065c7311a3d01be6ac80010006002411681e900de03ac5408d1f1ab613a426d87311f52353c6998459019503ae03781211ab200040018009045a1a040f48a850cfe2a0c3598a7f14d20e0c1d0934480df35640008003001208b434081e9150a19fc541836306d6136c1b884e505ba294403785db046a0c4c52f83a714d20c7c90940099ab2000400184e909b619fc03e827505120a3408580eb01a205b422f8009198a39f467e844d126230ac8cc8ae0801309d4144828d01d600046ac810b02e605b4687857f03d2158c23787af0e06136c274845f0512022c26d84e500060dc41b182dd06d619fc7ea816f093e1af41888009038233ac037823519dd05b601f8ff281d700046ac82750216343c0f4800301d633fc67e8cd70aba1d72075c57f03d211bc3d787ad0e0603ac17a8cd90bb214ec669816d19a90bd62bf846f0f5a1d64075856300ba1d740f58d2505da0bac02f8d7119da40c46a4410ba6b6010c146828909d2136c08581731faa3fcc22f410b86d613840b7828d032e042c35981a08217343c1b583710622042c0188d6319d62f7213ac0011ab207a4001836309c20dac1b8827526b6043c021921b02de05cc188819705ba347c0d086b304d601bc5264275800235640f4836b06e209d43598a8102de00c4188810a84eb07a4001836306e205bc0b9865b04ea0b74337806f14a107a600182f503d233ca17ac0030426083467842f18afe1c3a085c4e10d0213946b6810a84eb1a04542836b06e20c4452f84e109ca13046958a7c84d71a0c26d867f09ca1844309856f093d08d633786131fde127a0f4c2130412341a0f3cd1f05723582065c44914f101be001806f19e6340415d8ce080df339c15c82bd19c5015e6238b911eae30ea004cb6b158e2f0c5e384f917990006001861d0002158c2ae8cfc8003000406583010c3a079c037800900ae0ba400181e9046a1eb43da8759063209ac83e8d0284d7015c00186810ce6421c32b84a91f8641f467b42358afe16820f4c61d01960c0400081e700de00242bf81e90f5e16820f4c26b046a187406583010002079c03780090afe069c38181e90f4509ae18088a6846b032c180861d0002079c037800905e20bd42bf831d0cf219fc34085cb0c3e18ac2d18c45188e1eb433a80eb1ade2fdc231826b070608ce7da83be83d3032c180861d0002079c037800905e20bd418e86790cfe1a040f48c47150a2fdc1c183bf0e8208cc575827f167a08d439b423384661cda0f4c57f000619e431185a30f5a1ed4075831908c6170c11a8d5519fe00bc0e0878d0abe0e1413a400985d2079c0018cf11a2e06942b181e90af211bc00480590f5e342c8438d1b07fa1e8c2d48d1487fb1a042e5861f0c56346433a8c4483cf000c107821519e101be000861d0602032c00181e719fe345c2bf805700dd079e000861d0602000c2bc81e70c3a000418080cb03d201540b88ce883d3000c678802f0af21b4c23741e780ae07ac07587ad03ce44c467e41e78af201be0f580eb0f5a11ba000c3d102f2187418080cb063a000c33c8cb31956330465381a70afe158c104846f07fa1ebc3d68cb10ea21c0c07587c30eba328c03987c5015a027c08181e90012000403081c10f1a32941c29031198616bc0f3826b0b8e099c7ef8167082232fc2a8907100de012465745c78cf21a045e78bb30d2a170c1df87a30e82173439b45af870a00240d381e305ea0a4c2d78d390b8d16be2d785a90e3907a60018ca7041215fc23787af0e061f1408180730f5a03ac2b181e903d6099c17490871fbe330c807819319491f160018ca7194200d465f475d84de01740f4461d8c3a35440658d67000633ec6898207060200bc7de8cdf020e13a426d8d650eba0a243e28ccf08be03d4226824f12651f1627484db1fe644dc066475d8cfe1a045348a83150a247498680f523491d6e159874286030c046ac461d82f232f2180c179044732e42148d4e81972fd418e80cb1aa20c0465e8ae91f9a420c66f40cb84462fd418e8003019639f453d8215060232ca065cf7d04462fd418e80030d020c0467a83cb0afa2ba47e68c37114629ec68690c1194e32fc65185630b52017c3ad875d0ec21e8c3e287b501961674133861d207e330a860c003042a335c841c0f3021a25e2686c00319fe08546604cf5800613a427084db09ca32c467a821514f50c061808ae980060dd4274836309b619fc3408c37186a2fc41328ae90742117c57183bf184e4b743a14bf59efa05e45fa8d0c9fab136c2728fd4949b2934527832714b141d62a286529e430e7c1c084f71be347d40c44c439f263c84621444f86da0d7c16e444b8896113c6f484491bc9113e226844f1d99112e7738df108963b42836c5131ee941961cf8f74a0b31d2439f91489fbb04847854fb786fa4a7a7d8c33720c93e8e19883c49eeb13dc7aac3811f593cce1c084f707423eb275dc12126893ace7b491489d5b0ec40aa8eab866e41a26f5c62121b1038e2f284fb01c537661d085151a6b13d469a4da389ee45347d18d6a9b370c746b5433d8c860cf26b5c3810b291f4628a87d09ad33dd43a64d5d8a2a) (ReplayFast.packedGroup 6 0x3d5c3fd867b070206bc0d181b30e821d0c7a18f291e164154651912f024e048c2f585e1056a02640cc913f101a21e488580af073620e439b85ad04fe079442441e1865608dc0f091c31e1507861958f570ff619ec1c081af034606cc0d6812702460be473a82b5078a1d043a18f431e5241548978099033244fc4068879221602bc1cd87370b5a078204ccf1f0ff6068c412839f0a2e32e40c8873700c209a404c824d24d50be619582bd25ce328a11bc1af035a39847188e9281373d5c3fd867b09ee0e040d781a3035a0c741a2833f106221e41cd9251052600b48ed90bf0e821d0c3a387370aca17847a18f290e2a093404d85ad1e163cdc019812303c20bec17c82191cca01542bd90dc83c307740f08236903f0504478886510373d5c46b469587020e6c928869523b51f261cf83a1073620ac47e8ca1110d09262ed8c44828305042a885570d66206c416833704921f2435586548f93147c96142498282206c359882d066e207c18e83810a96155c307824911ba140c1e087431e863ca40c381210e6220e4786887c8493152c35985570c1e050440d882d066e207c18e838109fa0f043a18f43030e048439887c910863c3412447c98a961acc2ab860f0282206c416838109fa0c7419b881f07821d0c7a1818702421cc479490bf25be1f2443ec19f1985207e0cd881e905b0c742a585570c2232cc5428381105220b446e91db073e2f1a416c381105a21ac93388459c2a3d0c1a8907e905b0e048ed8f57073e24c2414c8f510ce3d5c46c481b8d66206c0a081b30336232c4148a7921ce207a414c5030a96155c3088381078647543a18a851e86311a40dc1af02821acc40d835b2616066c40f81ad1196205e281838107861a548ea47fd89fa3c320a0c6ab02811cc60d981ad205d1a562ed87430d2a0b8a0a0c6b30281150e3a1930c8493067c40b419d8e821d0c39b8f43049248d20a0c5510aae194c43e819d07421cc44728519105a146447a85030ffa0e841c081a3033620a48929209005a476c0e490bf0e8204f40a085651e3e3c64658819122b2439443380990c5a18a42d48542905b23d40d781b3063a0c5c189813d06b60ec440d882910ce49a40c74731833a0e842ab85510ca606bc0d98731063a0cb418b8313027a0d6c1d8881b103a218485d8f1b24b9206e0d981ad15d11cc60ce83a110361cc4474481b833a0e841c081ad0a06206c8ed81c90bb6179c090888310c1206e1d08730833b155c2a8865311fa23e40ce88f9035e06cc0d6831d065a0c4c657886c833b140c0d881ad033a211440d8f431e5241543a680ad198221b240dc3810e86449453e419d8a060e0430f881b11161d0c892819d1059222e28181ad1e863ca48c68f310e9a04842ed886d11070cdc171487d870206cc0d6887d11fa23ac44588f9199e0e6c68491db0e821d0c2ed85e71e3e3d0c436917d231a20b409082e5072221148b6819d103521f61d0887d1ad61d0478c8cc5217622ea43ec87d11ea2394441862f21e521f6193888710fa18848794ccf91160c9c47c4cc591ca42844414cc3902e204c854880c99830e441324cbf863e32f61c1918f0d1532e628b9208996705d499c4cb1835e06cc0d6833721de32be1ad8ae8995713d4653c383065a33443a64ca59ece3622651c4f502292f360be8bcc99430ec40d781b302ce344240fc39f0736207a471c8e310c223a427a85e70229311e8c68c4582424ce261dc5150d352fd605b8182979f13d48ea4bcd8d020ee47a84bc7833620925e1c4c70c3d2e463a0922296d737746b54b3d9052179c40e4ae985ba04dc8424ae1a3460b7a542ca8511ea21ac2f488dc950b2a1442e85e510cd2b1e2118f5e950b179c2f688d88ce3147c282847b1e5619c42604a7f863e0f1253ec19b105929e61cf83a1105929460d781b30762059c321831a82bf057c73d44a782ba129a499c5fd1e5524c60cd881c9147148495a483f89ea36223f0c5170a3a31f23eac35b06211f2605b883e8f8b182c82f47c387ea4c423d6c017001e03223d3c13726711e8e14f833705c11e361ce92d08edf0e7c84492028ebb0e7c1c08f148db711ac29740fd8db603f23acc5130b5d0586241816109811d46325864502d91cc685d8f131ad51c7627b914c8da7145c90146c18706475a0e4c381039235aa35ecf431e524a0a34ac121268519e67a18f29231a3cf434546758bce0cb43ea442189fa04a42104639811a0224013462b883a11b43b787e08c3f470c87f461d80e61032303c5d10926185a2f9c45d1b8e39f22e3c38325f116be278852a8b471f743f38f1f0d9606442b1d18d0f9241521e8c3710cfe0d8c00182dd0c2d04c61e881308abf0f448d5455987a24c0a2a6c3d1209914c61e891d289f30f442f944db87a24ada239c3d10d8111be1e891dc88c70f447b943fd87a24782180c3d123290bd61e8863882cb0f440b2427587a23dea111c3d10a6107a61e8911083cf0f447e741c187a2181a0b6c3d10ab1009e1e8802682173e142a683d480bf1074239805e81d701b4823406f8ac63e2c2ec4045843e448a01ec4f50a2a354a018c04520e5002602183f2800300f403780091ab20004001836306e233e468f8563042603ac6a180311ff21ebc38185d919ca3ea416f8d6103ce41bc528802f044a32e201ec06f001235640008d331efa))) (q (q (ReplayFast.packedGroup 6 0x140c40387270e7212bc3a187e71005132628d83cf0796203c33e8621095e1dfc2648694901f146c1e783cb079a1e0c466867b0e4e1ce43a1877f0fce12c4257813d0c361d3440188a110aa0ecc7554807873e0f241e5877f0f0a3d0c34a86ff262a3504698819101e203bc2168dac8f07140c46644c989921e0c995480387060e7c99a47ff8a4642e2075c58d01d51fe68e08f828fdb17ec0b647d18602065a119c3a10cfa08c41bf82328f774ba46304791853e33323bac5590ea33da430b47318746438234ac3cd079e1c9a264c4c9098e188425746398a12479c79881210fce22cc80b4619a64243ba2d1d287175632242f68c9886a70d4c1268df08ab313cc3e8455786fe4c7a2a8c23f0155152e10287ec89f30d947a94015802a18e226dc0150ea1019e00a8066826300540984473802a1562237c01509f10ede00a84da860f00542394301802a11ba17ac01506010ad600a82f484eb00544bb4165802a0592111c01504e907a600a8222838300540f441b3802a1e420d8c015038105b600a816c804f005401341af80c2406a0d6c3250d29068e8cd84e3249105060db8774804b0df498f4015802a0a3441781ad035e00540878d8680430c1c1a3401b871a1e2c2dc8ffa802b201c448801b028200541408503119e0e843dd401b9122005414088370c32050400a828505021aac89481b30aa21a042a58557076e118c35381b1035e09f4010801b01ca068c27a8193072e32c40d6882f004a204c40183310d2a05e43ff4025804a3c320d1c80f003a0e5a0a0c619119500961cd8874802b224400a88470c3205040d08bcd0722232c0a088c10d4e216200ac8cf11221864465861902824c343a4873f0e863ca47a187411e320e0c30c88470b46201c33e82470a0648ac8c68f31225e04842ed85650e62009400a85e1056a1cdc2d685bd0f72068c8b388a5118211ac98b41a3834622c43fc932310ce16043d048479122201c42388c509ee3c3c41b48c58c32050446048bb849e39f244fc5170edd216627a884710b223141ce85e723a9222e1498358910f429c99548839e3e3c6492e90cd22b1186630c88068fff1ffc0d781ad1b0d21f6723804b094521e67e5910b15e521b67b68e9c8a9b072c2a6486b8222016c35b4705854a047a037c21300dd0bbe08882ef029115a62268569006a1c149a8486787421454957485d8a42217217dc37d05f521961d1912c87a31a0c1e8404580060112430c5151bd51a5e0be869690bb057494d485780063a12429c50b12650586291816090a3141485643dd87260f721fec36707f921260d78eb09087000c6794253870a094a41cc38f250507960d381e4906b0e8c8ce42fb863e0bea13dc68104f50d2e1be9116855f0d2c157483187464812416c00320b5071e1a081c687fb0dd41fe482b854e110a414cd230a5520961cf8a42903f0a940a78fec903b140485f481b87020e7c28b8d27078603c4791480d87024c7a3fbc38102524d123e4c5152205186635880ed0cfe1f241ca861922523d4230cc3990c320ec43fb480187024d123fbc7f7101a1f241ca81b1035a099414486ad015a207440d8800903b227c66784f7217d206e3fa86cd112220bc8a38874901b1f241ca8bcd0c31200643a909d11891fee0ba849e8fef1ac446047c98d6223043518891119e0e8427b87bb9e1a20da385c4fd02520cb40e446198d623e0230bc3871f95168e1d0839d10a115ee1cf922a894f13d4360431b867e49ca17cc3810a02061a13fc38f01370c941e04099867e129a012c01509120504432886b004a026417c87930f2a3c7c7a18f291e16328c09085db04fe218428987f70346026c40e839f03223c2402d813f0ac50be604c81af067e129c17c427f94a211ec7958643103a13543dd84c0813313dc1c08853073609fc18e91d507861b049a285db0e861d240908f431e521cfc82a809905f109fe1c092510e861d2439f827f10ae142435e82f9a292218213fc39b223e478c41a828b1001026627b928309aa142417c8857103a113497240258282219427b80150702152c2ab861110ce00944298099073634243a087430e924d1478c8f290e7e048484e8d8910da238c2928bcd072e09fc17cc55102ae05ec25180eb217109fe1448346804b050443281af036602641d8827f02aa0c6c30d82f9004a32843a0886d1e324c8a17cc861263a452213fc1af03660c7489f40998282219400a848910d6219c04c8237167909a61c08618813313dc3fb83810346479c65187dd0fce1fa478f873f0d9a36249a4886110a6009440e839f0a2e0644784805b0222168a012c1af036632841d8816710da366c188401582820e0404c8a85002a2194435886710ba13dc65187e70fd24cdc39f86cd10da36242d7934910c2145c4298ca11039005604c8025002a04ec0a08269103623c2134ca850a96155c30b882904d20cb427b838111ba3d1c65591db0fce20941d0839b0e7e237c43c8d891942234a134c1291c8502662a585570c2e0e040d7881f0132237443592671e861d0c3ca914911d21f241e0831d063e129c44340998132216211bc3810e1507869a583c28133009400a813b0131026e0d781b3067e44fa04ccf57035e026c04c9261063e1e5443c84a72292234a04ccf5703c220c41c081af036608dc04c912524a2209489f88788133) (ReplayFast.packedGroup 6 0x143c347a1800a1e82361c0050d851aee00286ba8f53325c2f28c868f230e7c1ce89ca89bb13747d0477da26631da344c3d90919094e794867b04a61a2239ccf93261a2d7a36fc00508d213d45a08c5d115e0e747c98515260a129c3a085651e321a6c34c85c50b8640ac2e58f168d534c7c63b46a5873a2d7a34ac7950f3e498493e4663852642d231dcc730e9a2e72319c52d0a2a31da300cf39216917c61c1889e8bdf206c79040a181420de2160c4d10e6e46fc16045c78e8634222a0c391038a0a7c570453fa1563d9c2d7453da54a1e52264c7430b8d123e1d6867d1e3e3c6491d8736879f074484b887c83df0a7c19a81ee879b0e0c84f8f1326910f2e28083ad103a453c98a43c986b640421a7c0c104ad002e2c688c4800b0d3c463848f10d213dc1e783cd000a0f2c2d34005891e002c002886909ee0f244668893071e1ce445c84c910ee4d24193839b0e861d2465e90bf1e863ca439f85db015a463429781210b7e22ac2528f9507d60fb421e843f09b6219a264c00b000a193c0b388a71171123e351800a869f232c4688005069e0f4e31d9144869f0f2435088cd0cf621a427b834e879321a428988bc800b208c434851709ee0f2400243cb8cf62332002c00511990f2633d834f8d2a1e543d440058792001443484f7100e0d3c28b852b0f2a3d0c0c3812110a6232c35188fb0f3e1b341aa847b0a161284305886f253a22821e4c86909ee0f2c1e4834f100d0f2e43484f706aa201a1e4c86909ee09644348517027a13dc29587951e86061c090818d07a60684351886909ee14ac3ca877711960f241e788a111c21aa4247848d063a21bc2ed83930f4622341928833011e05ea005c8cb11a1001633188cb0d4a0014244886909ee201c1a785170a560d543c9877d0cc61a1c4658541079e14fc29e83cb0992180431987cf0f9a17bc0058fad1135002e2fe8d5e800b21a427b8807069e145c29587951e86061c3bb87930efa198c34388cb0a820f3c29f83cb0f22132430086330f9e1b7c3e6800524ce238435088da800b21a427b85410792002c00283cf0a7a04ac2f8848c8f23232c352c8ed0d42239a331c8690a2e13dc1e483cf1026201c295834f0f2a1e7c7a187770d9a061c09086a50cc6218c44c88d50d524d24246831d10fe176c3c8466390d213dc403834f0a2e14ac3ca8f43030e04841aa8259027a1e7c36687770f261df41e783cb0992180430d8663112a21ec354929d07660c74834885e8cc721a427b83c9079e198c461848d10e621542ed83930f451a9643488cb11421a94476481390d2145c27b88cf1132204c35448cf90d2145c27b84c9100e0d541a788cf1f5a21ca467c8690a2e13dc4038355069e36243cf86cd07ba233c94e8892919f0d3c1aa886909ee3eb442a48cb90d213dc1e783cd0cfa14542d348c59eee104c0398f5c90c72354431848f90d2499c09486ef0ef2123a31bc63f0c6e05b2461c3cf105d23061c0920a916b0ecc323869e91670e7c85f48b185260c8c70a48a788f6149426048a58c9e3e72448c1571145222628c8c9282cb148c0b28196910b08f411d909490eb3d743ff8073014e0c04073448f87920f3c278848e90d30f4c461486782ca4a52409c327065a21fc1ee886290134b1c3c54807879e0f3428b85a68f0b0ee406747698f2a164a352c8e10cc7144c1e483cf09e216bc35286a90f2a198c97946a9879e0f3429586a90f260d3c3b3475989ea32943a646a9879e0f3441483550b4d1a961e783cb0c023dac3ac43d387a6224a258c43d02d90f4e25883d3114d09267948f43231a0924798442b9d6e10321e9c813033e20241e988cd0d5214cc352880711a10f4e35487390a0622e421583d28ecb147c80946ff8446009c1f6849e8d5f0124797442b870619ec1e483cf07960f341cf851b0dfe1da43b387270eca1bac37c842b20aa03bc0c846a98336231c35786a90e811abe69b88228d53208c1e783cd0d5223443c2867d0ece140c35788cc90b7003c1fa48598b1a0b9a427cf47065a4b9a423c3e9222520de0b3864f252920be2f4842090330a7c2e04815853e0cdc873463987c218e42ed91d0896312c4409c19b1045203e19392de896312c435288d109621abc46388930a66201e28e83ad0cfa0f3c1e68d370e823c7c78c8767031e456485d84fd027a186c45e9013117120161c191249007193c26144b18962233237fc3cf079a134c37f86f5032203c40c444b18962224c46385030cf60f3c1e68d370e821d9c28e86a911a11e1628e88d08963224c39c84b111711dfe048817a896312c43bf84c711260f4e1e985db0bce22f43d3885a8f0710fc111477f91260e7c1c1867b079e0f34281918509a51ce61e483cf0967179427d8fb9224112c6258851b033e12cc3c18f4307920f3c1e583cd0e4e19ec1a78d411a6220640c4842d1a9a03d465b44b38a360f3c1e586f90efe45f4257861b10ee1e0c466833f079e0f3433d87390fce4762258c51b079e0f2c1e684b311ee19ec3c2888510061be43bf84b1095e04f430d880509a61bd40cf8815240646b48c69055109e22d409080ad1f623eac434926711b5201628188f6900723dc33d85030d291e1628d84c9879e0f2c0a184b10f0a1bfc8be44b3879e132431383a5028612ca264c4c90a360f3c1e583cd111219ec0cf880510e6)) (q (ReplayFast.packedGroup 6 0x1a9c47d85150a5a1e547948854800f001c1d891c1224e05843e94007800e0a042dd848301a2055c937813b0a5e1e7c366917f02f601f407e40078d4e015c0ab818d019e0ed400384c30ce619bc7298ee525b23ae477581730dca239c71d40079efa12a42978e531d361e7c366917f1d72237400386e90e2214ec77245bb82ae148c8028859097d015e27b880d00ad06be72984a91dda130c46d8f7d000e3a6c3748711035d05867be809905ce153c31f8161055506162dd926681f321ac29787990db21e547a184f7030a03e244cc80d10a713dc471897b113214bc2958469099a20bc63241858c2e38640948bfa81f321ac5bb885316f247040b380b9030a034407c812100fa01fc0bd833b149d22e66018617170922663ca8f4311c6499c4bd47bb9f7622e23a6c4f70f7611ac29787950f3e3d0c79486cd0e9a22649338bb11a122dd244cc3831f2642ac86a8b1c8e9b1d346478d0917c91d3608a8f930e9a2d5a3ddcbcb07022c8c1e087431e863ca44988115171230e486a8b8c8d9f11a4367463b8f2a1e7c366863a864313dc3dd886b0642180628a88988643300c5c28bc1166629dc30b8293064218023ddc4f712ee145486c87f30fea1cfc36687bb0a5925de997897b12ee478c918832b149525de5a38bd512ee2a324bdcb9924622c7a4bbc1dd05f524ce4a789711eae25ca498cc2b0c2e2e3a44cc52d11323e7a47ec157200a230c33b8481259a116247dcc17170a3d5c61248ed91da266a3ddc52708d21eec7c98b3491f314549a548f787d210ca45cc8b9132d23d6933894e91e325c44cb8d0912c923b64ad8f57134123ae0bf922c91d30df4933831f1541239e1318e9a91cb226434c48e398b2305c9188b5890e721cc061802691c3145c48548df82da07348b248dd9d360bac75c48db9ca6130c77682f71efa3a6a46cc95d129a24144b3839f2635235e48792df122123561938cbc8f0723543c1891691ab0cac192894c91a703645a440ef9bda36c40778e22822f0ee42908193014e229c1ea8023022e46da3d4c7a9143505a60b48163004d1d363a683830bca4d245b848d191a22e0461085ed1825234660a8b830bca2df2467c95325522642466c7d31efa0262465c999130e25f41ed84651d99206619c8818918f10b40bd48c5874214541c1925d24121be418e8f292326328a461c4d720c522f64ba89a1133e44844cd48b9933a17b44ab42cb86da0b2a457c1cd23be43c2439c873004d22ae789932291430a7c328855e81fb03f429744918bca124244fd0812269226e337867305c122661d58b20912b09941b692ff089d224e2358c36911b11a462947d1876a1f4243fce7920ce127243dc405085d17de33f852308f64a543ff85f709da163432a81b12382110469d410b821613b243bc47b08de18dc1f5933a90e7079c7a0486f88d611a4613486b88d64bd242acb7b10aa3012434c2a50621110e240844290cf302c84e8bb690c705747d8485f90be2e8453f8bdc90bf0e8498d909d16dd1e460ad879090ab4354606485397022df44bd8b68908b11a45fc483389e213cc500481b88d2313a40bc3292169201e23d850921851ea62f685e513b11e460a880268f070c7c48c477d80e6009a0dac0710d6206d21ccc32d108a4542158c3511c2906d66388399180e26340da82b0834747cc8cd81a31d6e1e0a0dac3a109ee06d2158c2b100e10e660388c07050213dc15886a3073214547aa475d870237c2158c6a318ed06f638f837d073a08c415882b2837706ec0de88328e73052438ec40f00191b7e1d084f71e191ae61d78339053e0c548118fec8587176c09082c28d53377468446a58eba456231dc38324c244922ead0230baa4912319c5650f990a6e1c3818880e331d4038898d05361aac60385030336201c786828115f10cbe1f684a2853701c44c68c070d561ce43a08f1f0336206c3be8a0e82830cbc0a0407198e2301c038898d0c660a0414d83a118ed18ce60384f500e22634353828118e60a1454883310c3e2be2038c07118e10e661d086a480e3301c4c6838300e21e441e187411e3e283c3698b4a80e326340388853053713d40dacf0d15f101c64c681b507320e841ce839b16be2c9c03886a710bd01c60aa8f5d0d020e4419b918300e2469a0dac24709ea0e0c1e187431e5248ac0da86330dbe0e0c1e187431e864154056934502422f3c2ed829b07060f0c31d87490e7e1c74643463b9eae4d2c28a8ba88c671a9c31d41b587060f0c3a1922b0e921cfc7948bcf048e13d443186df036a18cc23586a9239e30ba354c7490e7e1c743d441b5848e48ac253838307861d0c79487490e7e4d140908863179e176c1c887a31e86415414480af0e8e1c543a0856509ea19ec1a185d3102e0a440da87370b5a16f43dc86b90d522f6454880f5064a48da36fc4f507061b7c42a486398961a9c639912118ce473c36d8c2e8b97172c2e285c30f9b1f34815485f9632213c5ae4855a63e3172429c39d16950f5e1eb84ec8e331c643c448338d861e22409c4f50a5a3d9c3c5455990261562411c517141d206e8298a0e90271e547a191ac8d9f145c36786d2900f0e841cf8a208f9f16f43e6c7bd0ed50016002886a8ac700142b141e5800a079235fc0050d7d0036002800c8d8b001436246b7800a1ada3b5c0050ed51e2600287888f0f) (ReplayFast.packedGroup 6 0x143423941178bca475202bd19109b5001e02b896f0a4e068402b8007204a26444a9811708f613dc0a38993200a186c35189951156233a0a3c37d0bce32fc8ed900512c60e843278994800f015c4a98117000e238448581470d5a26541cf837d13264a8c34c861b118a04f446186bd1075051e1cf837d10ba228c4b1813d063e4822003c05712a6001c08b847b09ee063433991190dca264c4b185bf07360c7c4c0881d089a446a08bc05712a6262c1be8f5724ce264c7a18743022e1a849088994822f254c9338f430e86264481282b12635015e0038057028e061408b89ed0a2e13dc1138f430f2a14b442285bf03d23032113c6171c322fe4090924a822f06140a38057000e089c60582c1181a045c0f48844822f015c0038147030a089c60582c1181a13dc08b8c0f0eea07a45fc411788f640140be867f0a46142c2768439072a1e141db8bf9022e185c05c91130de20f6422842c19e8e16fc3f387a517f1089e3398c0d0b7e2fe43ba86a7181d06160a38057180a13c47ab9267181a3d0c3ca86ad181614ac2f484cd0841051e5bd805787a6015c2f78a1313aa0cb44278a150d46368c50b4057800e0f4c0c28057044e0b04196884f028e1bbc7a1872b0e8629fc954931b06a217dc91e82c3249517de2348bd1106e22320a3c47b02fa11a478581212496314428581570502051c25042c1903607a42df8c7e844f11a4160832d109e089c7a1874326360d441ce8e1505022d22113c4f7262a499c0568c4918da055c11342c1870231ac93382811e862d3c3a18d1c80af001c1e9818508d20e0427b8b931742015c3a182c11e862e6c98a80ad23e5015e1e98ba107024d245b7805724222e92160c7430e923ca439f90ab269e2e8c3518ba4830b149c0c281a0844f14347a5861520f6117c22e81b30ded06160be83d3000e1a4411381850bee061427b82c10e9a320c7a385bf0fce1e9462942c198fe32042ac85bf189d061627b82c10e9a0614637474d8a2a450495442c189ee31ac64087c924cd089e291817d07a6001c34087850e9a0e54160847b106e142c27680a702ae16248028405076e039c111823922260fa421680c902f60994113834685831d34348852307a6008c3cc82c1030a2f5a160c32d072a0e0427b839b11620a4c68491e3217e1d043a18749189202b4394873f1e9614b42ed82c08f3331ac4748bdc8e9b1a4427b83d3000e1d3441b8799065a20345ef839b1a12478c3a18c511e863f74925480d9e8e179c2df87e7197e2f443d2c6cb0c2d1e6663f8bdd0b7e0e6c18f91e3189d1d36291874d00461e6463688b117bd1e667ab85e7197e2f5a3a6cc6b1eae31fa348c38109ee1a4498f8ba48d230f4c5d080070d221a8c5d1469189ee16945cd85bf106e2e4c5b780b907360c9c85f45a58b4a42a22fbc3950a16055c14085f70d2111be327831687a7001c1e9846908de17bc4ea89ff0d5a28547ab85bf141911be356874d08d21e6423d8891101a11bc1d08c5125461e94802480d88de22323ccc7991eae499c62886eb1e861a9c78c874319064c8c53f8d6b0c362f7c18e81670dee23f23cccc4918da1a9c63783a125464c8c8c881570c36130c46190050dee100c240845907c605b23a6c6a70d5a2e946ec8ba288df47441f09191220211ba1e9c52707a606822dfd23d21b6492a1e9c3d3000e1ab427b802509ee16fc23d91191122320c5f0839b197e0c7c2ed91e3247a314a2dfc6a719063d5c63743d389ee17bc4ea85bf0f2a14b428a83d3174916fe99984f71e521ab429787931e322e8c08a85db0d4e2e9428a83a122fe1a6429cc61b0ced001e003896f000e13dc4a9837d0b7e14e4470890b0e9a4094892474d8e921cfc29545398b7e001c29c89530a461d3453f88cf12c6008c4ca474d92a613dc3a187491e863ca439f9267132225e44c590ed08ca055c94a914d132626041db89948b7f001c29c895309ee16fc53f88cd12c516fe1be87431e864c54933898b0ce616fa37dc47b223116fe794899313161af42df8509130114e62939039000e13dc37d83810e9a14e4470890f0a5a0cb47db87950f3e20a44898f430d9a0e6c93388d910ba243229cc74d000e1bec3cc85390a5e1e543cf8f430d9a499c478899700ae4aa44cd47999322264c2d28f468e9b001c4a946fb800e254c37d8673030a262a37dc4f70dcb242c4c98f57131611ec88c896314fe1d2439f88910a5a1b6628a89948d5f14844524673872a1bea003c527000e06822ebd26716f50c8606c8b2e828f1a8c2fb40f981f24a52003c00708f6149c29c81470b761e1435a4147800e14e423d86a7223216ec80280cf0c360ed40a38289064114e60be850b072a1ab434886a302ae0a042fb4147a32203e631f8876800f001c07c846b170e30b45f88c331eae0cb461a8da30d46224a07cc6af000e14bc3ca8f430bae055c0c686a301f2111434382470952394c77386730a720ba40a340f981f222e2357c281000e175c3518157072a1abc8e085bb24de135c27186911e5e4c0427b88988d5f19cc29788530f261e7c78c86cd10bd19ce7a5850d250a1bdc98086af08bd175e00386130bae234477545d78502001c0be800102c21e141dc80570b76175c26b84e30e9a097422f41618a4e1ad202bc64f2289001e003846b170e30b47ab86ad1869001e356800709ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4c00c8164847b10bc21a823980864c4a0d7ce7d00cf3ae41028e9a80af036450940078502001a017c52302ae1f42003c06712de001c017813724b6019c1c8852700ae1ad44038605068613dc42287a30cee186c2394057800e00bc29382c3034100be033896f0a4e0c8401786b50cb6001c02b850d1e9617e4304823903423fdc0be81af08124a2c2c683d30b12005427180c308bd08e603381c3064214bc3cb86c90f263c64293802f0d6a001c02b8f4b0c1217e42ed865b034244a411c861b0812219c6118bf70cd2166c1448a768473055c35a8f4b0bf2130c37b836680af149c190802f00ce001c27b884500ae14bc3c98f1f1e322cbc60786d310ce4aac0ae861b059627b202bc067108a001c1db8bf1165e149c27b8ecd0342015c30d92ab182e0f6c601405782ae236c2e48238805f019c4b780070a4e08f401781a10f0a06bc2288056805f019c0e1823d000e0e4429381a10f0a451402b855b039a3f64863802e838711ac5f8402f888a0ab41238ee71cfa3ba46d685a90b7a00bc0e1423d86ca149c190865b047a001a1b2c007102a019c4228b2f0a4e001c1db80671d9a068411c8785045e49bc7e98e9b0512112c0ee8a6a8643019c4b780070d4e0c8424684f700ce10841b2861b165e4aac60743659fee0d948b780e910e511ce3008c0e88430c8400380670a4e2fc4466842106ca0682210c46b0a5e1e4c78c86a70c36303c28a88e48643019c4b786ad0d4e019c607884509ee14545fc852d0f2a3d0c8d68c0c84b7142c3e2423997722ed41ed8bb282630c844f640c5885e010c21a407589ae45e2033c5270342019c00382390722055c7fb85230fa2072c09880c504c9019e033861b04b601d427b842088130ec445040678262096c293800700ce06840ab90050dee130c2408365035e0d9e20486b4835f055c46186f722de117c0d7836688133d2c304847308120d9c93780e707ee030c7b243679fee0e44067887306ce3cfa1b2c15709861bdc46190051fee12341b2916f08be06bc439436589023fdc1b2854508120fdc43980e7018614421b2c34305ce11cc0678365235d12361c881cb018a04cc44a4473a32205b212dc527000e04c40d080750f0a2054117825a88a30e440e683e31fb2431c21b425ba28a0e4402b81cd1fb2431c144825a872b249449185a5124d096e6c38920835f030c07341318a4e06840ab80071fee148c0d7847b026e404c25f858d04b60ed43e880cf0022003c1738015026205ec25191b505921a5a12dc527034206bc003825b072a496c35a43958a4e06841618006835f0a040d742cba28a230c37b84c305961ad20f3c95f08ca25820d7c1e70a4e06840ab807509ee001c32d81af047a1ad41ca861b084332ec4ca43d38b1a10d21cac8c30dee130c165d327080646040e0423d834244a41c88785077249bc7e9889f220245143228395047a151c93b88de847b19141c884db0abe08f41658265090e4b84053854c872b05e421b41af83ce149c0d0807509ee001c1ca86b5035e186c65d897f1336262423283db1d9a0ede1f8856f25d906be03a852703420e540ab818d000e230c26193271efa06bc18b932f076e05ec0368289012a465c01f9164876f0e0475d41af89863df40bc834105aa06bc6c38d92835f130c7be8e9b035e33746d643958f0a49bc1f98fd30563112c4c041e78502001c29381a106862064353932f0d5a143c894807503ce0e541588992872b0d0c7fb8523072219bc8e38395019e3f4c44f88af10f610bc31b8027096a1a1405384ec872b19bc1a183652642226c840927683cf001c29381a102ae0d0c40c86a7265e1ab48ab912900ea0e44000930911960e54067926f1fa6079c31f866f051222bc90d855f059605ea1cac38306860e441b2918683cf0d0c7fb8391098601cc0f383791f2e0992158d193179d01de23d84bd00ee404a033c067034101d629381a1050201d4158800724b6149c35a82c388f640140ab87ff0b1a3fdc1c887850c8a49bc0398fd903ce21d40e6848702d9019e8c8847b026e055c8028f791f42019c3ff42c1a23a024c84c42b18a4e068403a800704b711ec09b87b10686055c80287ff01d605ea03ac52700ea0682113c81513c107a61d0839b13d1045626685ae81eb283450a9121142501d61408381000e091c03a80f5043a04541e1867f02fa1d043a187491e323d0c3bb873f242e07a47a585db0c1217e412d82270762059c4508eaa84b713dc98a80ad0b5e133424683d908b9089e6378c6b213a2f5a0f4cc53269e312208ac21d07020f0c10e81e9088a13dc08a421d87420e745a941158e921cfc08a914d1902045c64140f580ea0e0400387850d4620540688185044e0f0c35184f70e821d0c3a387491e861ddc79487150e7e4c540568289056214bc29580f5099a11741ec848d04b644845a88bdf152e0c9c0ee88650cc2087212dcb4f17ba096c54a42b196922f5c547825b84b62192113c185070220ec7a18f29242e313c624912118a101d61c0800710321a9c99783c30d4e0a243a18f4309ee4c5405687411e32206499781e900ea4c8c30d81570dee230c22f407596a62f8454c8343064a077403a8e8c822b1d0c79487411e3222dc6368c6f1692045484885150d364c8c2b285ca83d30e041e187431e86485c47c8c52830b0e6c1ce8b24828f) (q (ReplayFast.packedGroup 6 0x6e118801a837328e40dc8a8888a32eb455e8b97163618045bf424184de2d32119c10f08a20a1c146828b028e1a9c0118171173e31342e381b90466371c2254233836e0904262903f046610d40af8c3c83732a942dc81b88b8f2c3456c884f161509060db82411cce11346e78dd5041e35d2228c28d0d4e0d1a120ce7d0182351a119c7cb1cf908666208ae517162f2459c8bf30cf61d6a0f7c17525661fea02fce6f00be39aa0dccaa514e2295c5238aa3073a3cd20a3c28b028d06a632b928b0b1a1ffa0a3cafb033230240f78a110952171c11981b90a1a17fc92d8147035232243548be28353171c143867d074208cc0dc850d0bfe06a410c8b61046606e42e3867d074214342ff81a904321aa41438b2884330e2c11886090e82123c2e641478466496c634823303720cdc0ae814705d212a42e3839309fa1a2410c86c2828f114412081468d130e841c5884b0786173627e838b0e821d0c78f8f432266497498a818700b602f4058812483df171c1d08233072606e490a85db0a1a17fc92d85cd03de2f9c914915883df08cc19b81ee8b9b288c50c8a1f09fa14642e641ef8b8e0e8411981b90a1a17fc92d86891912321431090bb16d61fd419886cd153618240f78b548d1308cc0dc86890d8714342ff8c788d1313f42e3851d074208cc1c981b9242a176c10c85cd050e2d6a2e6c4792176226c3f784390eee1a24980421987420e2c33e82310c124a043a087430432061c78f8f190c8202f4058888a8b8f1a8c63e44af88f212ba119c6ad046506e660481b9189908ce57d8b9f0332302414386c30d46171c5f48b610466326a2e3c6c3248631f42e38c7d0d862ca444889cc8b8f19f48e68385077e1d0c32087411e3e3cb42e382b313ca0a542e646c383321b0c36bc28716991b0e63c928d0d863022368c35d0fa90a96152812f2179042638381088d871a8c63e867d1b2a08c417483851e5a454c3a087431e3e1cdc3208295142217361c291330306497406e80db017a1ce22e3c3851132454a2ccca570526298a265c3bf0fbe0e845b241bd88ba117c1f6843f004d060e7a192350306132c0de4125824a1ce214ec8db11722eaa0dcc2870d4606e414e8b6485f3009c111874c853b2abc1d092d084331d043a187371e861c7c14886d683731e3457d41ab9cfa113473840bf870222ba059c5010eb902061c08894801b0e0428e83a10cfa0f0c94087410e861d1c44682f91e3e3c6438a80b3017e49740c890e522b2044402d80050b8a170c136826f0d8600343688359091e17343c4829d03720cac10d82190b3202020d4c381035206ac477888106b2171a470c3872511237e4d7832513c9236e80f832d1545229611888a491b304b40998026919f49fc5d748cba472499a462c0c115b1230623c882e91730cc452b463f8c7e04aa45bc1a903561cda443c5e70712221a248c4790921072e0e5802691630a74006475587421d5485d48af86623cb2455c331077d229600d90b70fb91b5e36b818a91471414250409b873a026a33cc38f0cf1222e7d9888a9143140c786489f86624b7a44dc67d08f2428c85d489982961d0244ad26706563fd23adc39d063e0a4c3ad915284670c7c149823291234a5c95441458e3a0512446c5012629222e92e913322b2044406e86230e711aa631186a890f70e2444548778222158a39ec5e7065a484a277c13d0ec90f2e05c83ca839b0a7c0e6839109dd0d5e33e83ab25561cf4314862d06ad21ae4b080b71591219e19c91e490cb4584569485f866a43ba42cc33521a5215614f84ee90a7041c7ae44ef9e523d0c27741cd87220ecc14f817d236e073417a9144903b08fc40e478786da0d7c1704357853a1e1a15fc357057d211e8b0892e906f30643108bbc8e77144c63b435387422e441c1873b091e0d4c897482b87420e6c5ea482987360e7c4f0433d86fe0df4496416782ce0cf240ec3af1f81204e0608900901b133c2954809942a447c4dc4803a14a4272379c6f321fd1196232846912f11f261c6853e88a713cc22947c593421e2c49f45b18a2a285a25ec5b107a904e63068139248d080610084bc8f63458449a47a5817224aa3ccc0b9018224fa2d8c5b106f11d3628588468e0b21144b7416582ca26521d2c3a511811b962168eda83d30e7c0f446e1800e06d20cec38b0339181e2b786068d7b0e3c35e45618ac22b1a369c39f241109fe1cd827e89b300e426c4177842605da34bc39d07420e7c4e84691911a2652339cbf908ca2fc2334d16115ad19568b08ade8c6f0e7431b463f8dc20032267c51713d9114e409878b0b72133c22946378b72129a304c39d244517de2fb896e8c030e0c40445f987d201422fbcc0d17f243ac56b45cb930216e449a42438882090a2e4c387200516fe90781888b3f3f1477b45899322262c4b188b112a5108671e820d1c650bc610682f0823f05bc0b9811f10e5035621084c280af015c5a740d381aa034c361445183ea11422afc5e9143915360ae880289b71a042cf44cd89aa4052011c521004512362a48f5888e711ac53d44518ca20c5a210c4810ca908ee11d80aa881301a403690b887b719240b6432189020c82100c201097d0ede2348b9286cf101403d43659efa426418b416382c61c12190c64910550b2e11a84a0858703645a84165942e03645a9401f803e) (ReplayFast.packedGroup 6 0x1e140ab8ff7000e1494340817d0d4649bc25888751f1a17da258cc0b180a25bc56b9265181910468848af6848306640c28241082225ba253c72d0e460ca441a88310e61104660783ab0822001c37084a70c363ab441b44a789ee450a238c51509ee44248878ada88a344245624241830a303c0c28240883723747294241883606d4228824109ee2edc31792aa88a310444b7441b92de001c208c51506af442456b424589d2472a089c3ab0cfa08c41c584f722922974955803d0f261e543cf85c30c5e16dc39b8f430c820d5c0898186843b15943e7418583320612108c32716d907161c981c483bf0c9c40141b9870213dc05986c1089a3e9a0c2c1b9030a2c5a0e2c60b242906160c281b9128506160dc81df030a07143708b4f0d4645243c9879f1e321b344308fa30512292a0e6c6210a510716351821d155906160dc81df169e061437084110a2607141c185930f2a1e7c3668fa326923ca465185db1e8613d40e68f0b262a290409080ad236107161c8838122921e543cf8f430d9a3c2c7d193490242292459581c5066a14da0c2c21116a213d4556910b1e1a3d0c0c28795102a0912108c211043b13dc10e4411872245243c987950f3e3c6436688611f4634245b38a4b165a071442a421195624cdc55941b98372254c0dc838104220efe68e90590dc109166c48070837306e412286a3073a1b647ba43bb878e02cc4c241d38c42450a0dcc1b9048a1a8c0e943058a2a2c0215ac99d127618dc4c2424583be0ad44c9839d060a0914370430593260e0c27b839d07862f3c3a187490bb63ca439f8991266e045c2ee8d89036a055c1828f5d102a03441c1839d07861d0c7a18741179e129c2b285db0cf6200498a812100660eec49b8965046216d4058879d0e6e044c0f243bb88f63e842e54305917a1f1409b847b1f42262215ac1b9073a077c1c083c30e863d0c15584f50566045c15a916d15ed0ad61ce838107861d2439f87431e860aac27a8d89036a055c29190130ffe0b0414742b3a2da2bf2155d10b15fd0a766489151162509ce8858b10843b087478642539d66442a119c7952291077e35681de842313dc7878ab883bf077c58b821104821b84353932f046609161c184f503f109061c8834302fa0ec414f877b235e46dc15a423396ce0e84836421192861a9c5a8823300e2144c1089109156508461a183a1042108ce27a834310324cbc1088f0d1565084627a91d5261a176c3a08f190a724c8a107c39d1f59077e0ef81b983721b820f0c39d1ee9077e0ef81e083f3144c7d641e18d4e0e7496983c311f226520efc6a703a7042427b8f0f160106e61c090591a3904261c08515073a0782082c5a90f99040e32686470355017e281867b172200b494790be80b3142437f4021841e3812009cb9f033230241468a93028e31ec1458afb06560084967867b050e051c145900109961d1c38a87430e3e1d043918013088a03b40db86d7046247f412980ad0b6a16dc2f980590c820acc14b84710ee21daa02cc1df04e615e410d4021973e0a345498013004201646044021851a0a2c429810f228a0c3c95e8d830d4e008202cc05f00260a3414592bd06560a1c353810500b22abc585839d0e79016601183b300260a3414592bd0656051c80081b702120164081839d22a61c5c3a187450e3e1b248fe80ad0bc6117434f88b51fde186c326830503563224943866b1cd2083c6c641ab88ba3e541f584b0820b1a9c143828d051603b41a381051b0643a43444105850e0a341458105233e0902081c32b050e27341cf83bf0e861a9c79492b880bf051c63d401b8bfe3634745820f1cd1004e0cc810f050e0a3414581470026006c5528a3914ae2a244d78a47104a19ec1c488a50f15006e00d8211042636ca00dc5c706562eb455e8b9700362c6a009c1f903720a2c1468287028e11441199271108601646e381d303a2423c2a485450a8e00440098ca9048a1ad402f8147001e0c6c21b841108360a7202fc3bb0556082a02cc28d050e360c26280ed1cde361473e805f1cd6381c02c81031ba206ac31542198e421a3a0fcc10f03721d7414682870e9a1314145814703f607e42a2800f086a1f0c10c475d867e1d722e3cad90b8e2ff23aec1470d691d363a6814703720cfc35a474d850e0a3414581b9028e1d340e890971ffe371c18e845110fa112c6308bfd10561c5c62a474d828e0a2c1468287063a361c119473986ba1f5a119caa5147229c45448601148d06e60878233228a0a1c146828b10a61d34187814703721ce408d830f077205f434081471b06074c0e8854700220914105c39706f106e610586a703711d36119817110a51ce65528a390b722a222ffc5ff041208546cc45ff9d52081c6dc420b8bfe082c10682171b2d082e753820b1b6d1b0e36187390422084c6db47399b4a085476346c39ce23a2410b8d8a8467043411946899b06381c262927100bd17fe7638da5041e3a422e6cda91b590a766208ae5167230a47ed8bf2846708cc143828d0516051c2e68dc703a607443838545001e1a9c0dc829d028e407c8208431083631044fd8c3f18522fcc27f8ca68b9b043c2e6429d96fe0a7422842419c1a2bec0db8e73048239822e6c2330d4e0a341438147051606e46c184c501da041c7038afb173e407c0db805f80be39f22e3cb31183a))) (q (q (ReplayFast.packedGroup 6 0x8fc0fa88d90381019e3568066838b442c51941b98686148c0ab8ff70fa204cc93682e280cf0a1416481b500ce06e434887050a26049427b910d05fd049623481248373019c16481b50a5e071492d879f0d9a1e547a187931e32144c27b81b9053a42842288fa30aae2b3a14ec29d1f46195460141b98f2a3d0c3c98f190a26189417f81b913110bfe850886112cd07163cf86cd0f2a3d0c3c98f1905c2442c3054067859206d42898393242a14340e285db00ce10ec278914908f2077c3ca83d91e86117422c80ad087210fc063803f07b206d428982ff086e109426585a68877104427b899712ca443c4cd41df89e2452423c903c80cf0b241c992150bb6195c0da81df00ce05e416a8dad1cfa08547724067887605bc0b99255059a3bb47298e7d095a019c8198ed888773ae496b8dac85930b2431f831d08761a446d1870488770c740668de90a5e1e543cf8f430d9a10ec1e2862488770f1421d8471260d18fe16483b5019e038406f88d91fee00bc0ab817b002a010417185db0c7e1a4433985151e6518fe73e81df04f2019a312c84712d9182e5188a2f1a1228ea164c3b5019e0e4c33f817d242a182c164827706f1077e0ef852e8c170ed406780e101be23647fb802f02ae05ec2ffc03f24ad077e3ca8f430f263c640ef910b124a24a484e89188b4f4c544b541df946228fc51781df147501ee0b9807b11b110ee05c886a813b14ac3c98f1f0f2a0eb452e91432266497432085a90b0218a4255876b0b4e027421d45f7899e2b1203dc1f700f5177628988228b8f3db437685b58b1e130a2d2c62114cd15de28a873a883f107c76d456389ae4312279ce53095a3b62267c38b09ee061a09cd21902721fb2170c919214224a20e0c3b502fa40740e082e0899711ac4498d5d15c511ce239892086b3489c8e242b3855608bc15942ff996e169a06ac0d5097d0a7614e899e853311ec92c426d8a92151432e41b989e624fc8839160824b44245764109841a1c3a07ac539031d001600280d701ea04940848a0e824b001460340f5800a03d4625400581ea061406b800505320e7413684f30d4e1ab417f85170d9e0494003828d06b206e4464800d152d0d661ce81b91905049627986a70d5a049217fc6a70c150a6613684f30d5a27b4367822705160a64606426d97f227fc356826d0b8e145c1468bd118a217dc543426d8a2e0e043b78980821313cc1344005800a18fc084425b9ee20802084c0f50212096c600800517f20614136825b0d9e0a2c113426d84da0a6688f8ad684db096c6064227800e25cc88f892e83cb0e3c28b834d0ac60962084c0f5000a4c3c5fc85930a2e14ac3ca8f430cd100b67b485ae800b035c0c280f50bfe09b400285931011001607a80d7030a17fc084848906b209b4504839d140e208499b8a0b102a278419390bf000a164c4db400587064d243a18f43231a00cc1ce83272426177401685650e821cb4391823100be16d405882990256079436e8271000a1e8431282fe82130d641ce822702123c4469a410982122832113ca0714024cdc96f8a0b064e089a1acca1504db1a8c12d826d106616c4295879f0d9a133a136c833073a001c33585151ee9042685487e30ef217941c784f30b4a14fc2bb90ae81eb03d40c284cb180e1a7c08441258a2e14ac3cf86cd0c122c046ec8afe821304940c280f50d5a1a9c27b83a90a2e04241a6852b0b8e1e4c3ca8c0f181a2edc78f8f190cfa30ec1c7923b04da0d6234fc23701e91a3e06c8992824b03d411b80f5030a1a7c092868f09121bfc14586d68dff042427a8c0c8d1f1bfc145868e8dff145c0038688824b0ea428b81c5180a13c42d7834d04b21e4c3ca80dd1e323d0c605888f181e4274092859315ad1a7e07a81850d461a7c2c984890daf13dc1d48517069a14ac12c8795181a223c7a1920f0a711a7e35185930d1f145c344cc0b181a30143e48ad682134b6c4b740f581ae283c06b818501ea201c06b818501ea035c0c289ed0d5a04243538689099f0a2c26746898b624d2a084c689000e1a9c084866a899f18244dc40f5941e03d423d84cf0d1e04dc7d085db073a2f3c50a40f58d1e133c34f828b01e91a7e00380f593821d0c79480f4899f1a3c4fa84f5099e11ec28486790f2a2032267c38f13e627bc267853e8d1f27b4351860a8d1313d42788a1c8cd7244c78789c28c7f0614265c3a9099518de4328bee8c170e742d88f748bff035c4f645f7a69609fa2f9c13302f5171e146831a8b270a2c37044c99e8613222b1c5391e861da229cc05b10ee061a274c0330c7d04961c592350162061c0198124830b035c0c289c68997145c7ba41858a2e419459740d781ae061459744b18a9e432a06bc0d7030a2dea253d109158101be73e8ee91d723b9471d857900dd0d5e4a9846b170d035e0cc80d68483002c8a2422f952e42a454740d7830a090425881b506ae0e4435384cb045e13a414486a31816035c4ae891b0c4e077419484a701a245240ee83a30f261c8c39691ff102d129e7ae81711d19035e27b84890a2614ac3ca8f430f261cb44478bb7181a29b43138817094e0a6406b856289d31a9c25881b509ee302c35185130a561e547948c0d21523012265c17d053e0cdc0aa8ead1d1e44fc7ae80a5200e07c40734357830a090425881b50a260d5c4b744b18d4e) (ReplayFast.packedGroup 6 0xf740e741d5855a002c00280d703aa45243cf86cd030a07140fbc60913d9079e275824483ab0754156800b030a079c002851322921e7c36686090d11079e0f382e903aa0e2c156800b030a08c41d484f7000a0d348a4825901b61e543cf813f1e861b3491a8609017a1a8c607867d228607d6314816083cf0754156800b030a0ea427b8005229209643cf814303bf1b343048bb683ab0ab40058005030a0ea42898f7515ad073e156800b000a06141d484f704b2050c56541c5855a002c06b89b883234c746c4412b8322063c02d811102561b7435b88710286225a0dcc7410e863d0c0d6cf1f0cf6064445b8538832b2b7449791ad15a9002e143800a82c3145c29587950f2609641a686410e6e016c458413983d20f0a099c64310c504b638c9114823b0b7c001806e81fb02e405b89b681f73db421a407b9eda16d40ff406f853e07cc01788d8808f01bc51d4041899e182a017c1811039002e7cc8199008e1a9c023800b0a4e4344351804700f6002c863817900fa034406f88d901f6055c011802f0382192c045803f008601042dd86ed0a2203f40d7870508ca21bc4c283311b4103ee023800b218e037c46c807b02f203ec910808b23660a747b782c881f7011c00590c701be2364068807b0c3605e403e811d23660d6481a82e30bb63dbc9068301002a00fc021901901fa06bc07d870481fb11cc07e411d801605e414f815504f23fb207dc46510de26144c9833121c5019e139899c8017011c351804700ce46e40338341008e01ec06f80e12042236407d920d060204b4005829908f603342fc85ba80170c740058d8711ee13dc08e412d85aa21f207dc0470d02019c099802f00f61914325816109ee03841a0902101a20c7409680fb1f0a04e208ec47325b2047207dc31d07ca361c27b80fb0e0a0e041e287431e863ca40c4822f078d03ee1ca84f7032a03ec30541958e863d0c79482b282c30ed40be82d1058e073c2314133808e01ec033800b09ee0d04810831d026610d409cc13925b2361c23941399b0e0472099c27700cd047648e8a690c3e28ca033c285008e04cc7ae816b00ce06d4289807b025a19641da830f04fa0db41af844f0f0e490490f908b1c8e176c09c858d262210cc27b901902c204747a187430f2a077c437852c823b13dc31b811d194a328a0b0ca5f15062a0446a8a688267037c07088d925e104b614f8155066e07cc7ae92f101be236208ec63712fa485c615407b8a4a3e72037d10b1249011e023829f066e05547f681f5257601bc0b9807b0b8204741718e472342088208ec04700de01ec3378eac80f70a7c95d833702e605547f681f51d5a01ec1718041206a00bc371407b853e0cdc0aa8fed03ea3ab42e790490ff101be023829f066e05540f9817d02c217040da817b024204b409988d90fa208fc27086b906f6452427b8f60808f0a14023406782ae17cc017404782c20d0c02381b900ce09fc033804702c206e48f6834300f604cc15591df055615dc0da867704da0fe421b806f26220b8427b852d267e071203dc343076a4bc40bd87871a7a09f2037c3b5081a3db4070827c80cf05841a1807b02e6180c81a844f23da0f44023823902de019c0dc81b50cbe13dc1da817d0cde047420a808d0112065406f853106f601bc3488705074207e20cac27d1eda08f208ec577036a3e6c0af81ad09ee14b403781c51a8a084c772407b82c217d43018047037215dc0da834309ee0ed40be811d025a04cc0b582d9059e0b6c18087d1203a13840b68379047e236403d81f7080e360c0e28d930a5904760b086030a4e019c02391ed0372176c28783430cbe13dc1da817d25e205ec1e88195023a0754227827d1eda08f41f89311072601ba0eac3b502fa0b5c16681d5203a41da0dcc34300ce13dc06683b502ae033c0dc802f01a204cc97881c10086010420841ad8e0a364c43781e7035a264a208c07d0bb619bc2618f6d05fe0e4e348870510de4c144c942ff835e03f607e844b123d0b86437897884ef0ed40be82771059011e1428046859308a4171427f82e60b8c02082aa808f09fc033816109ee011c0dc8577068614ac3ca8f4305560b8c090920f030d0aae0ea826d0ced09fe0b08047068604cc917924f05c5077e4b5895f04fe25f20e2c7951e861e4c78c82e1221628fc8508a2e808f0a14023419798de1b7c57b404780ce05841a1860509ee0b240da8577008e180c0ea85db076a14ac0e282ff02de05cc2278197012a486c87d419780ce0d0c30186050bb606d42bb84f70a56071417f808903aa113c1e887951e523d0c3c98f19076a05f40cb80df0a620dec34582ab134242844b44197876a065c26683d903be10444c542ff83aa360c7b684351e5e4c4499f84cb12f107163ca8f291e861e4c78c82e1221628c46518a3c808f04cc0b08343008e17fc9784047876a011c0b78043007e065c26a84df08c1011e0b082c9068604cc0bd85770c0a13dc29583e5211a1e547a181b50bb60bfc0568049008e4c442d381c509964cfa17fc45d07b2391c0ef82ff267e132c4c542ff8f2a3d0c3c98f1905c2442c51b42c986860ed40ab80cf005e04cc0e0817b0b7644ec0218510805f3fdc017429da41a0c1c01380872239058603381608533483414c802e838302340bd40678cfe0e4c033829f02aa0cdc0f991831fda)) (q (ReplayFast.packedGroup 6 0x11ec2918157097e14242dd807301ce0f8422d40b188f6148c0ab84bf076a033c2dd807301be02c207cc47b0a46055c25f90130b1a05f433f8f8d087a06c491e85bb23f20d6c90a40bd833200c401281b500461a440b38005028a03e405e81358a46055c809847b097e05f433f850b204e04d48e082a50b7601cc05382f8826b148c0ab901308f612fc28581a90942127409a812f1b8e03ac3e8825b02ea08b41474145860a077a07cc19900621a440b386ad017b02dc6298453190500c60118199004a14240da852302ae11ec25f80bd23820a942dd807307c2492402c8031087e118205ec023004a06640da852302ae404c23d80bd0a4e06a491e85bb23f20d6c90a86b4817b06d402fc50902fa148c0ab847b097e404c07c8685087a409a012c02500be02f40e2846915d902f602f8025017a051423486df17f1051627b8025028a45847a187951b1105160cc8980817b017c0cc80250d21017e02f80250a26066400281df017a07340f181450eea4cc457841e392764cc449741cd89ee2ad40e68abe817b13dc2898199000a078c1c380bd263e051205ec38709ee24bc29687950f3e1ab405e41e3956e24b42ac86ad1581077e27b8005127e2bd456187510a59073e28989871ad2261202fc513220a13dc01281990a5a1e547a1862522c2155c4c440258332008c002805f039e00942358ab903be2bfc35681a315a62bac9988ae683bf18e4571402589ee144c296879f0d9a1e4c78c81cf000a00940ef838703c607d49988ad683eb4c7c56d41e3870e2b7c5898fa31a3a28fc1428ab283bf2b0c55a8861157d009627b851300be14b43ca8f291e861e4c0e780230a12111400286ad0b9216fc05780250cf644bc34586790aca11dc3b385ab0b7a1c6c3dc4025800a2c54560802515b9070e31c81c2839f094c02fc05f038b066449a40bd8d9a24f4930859480bf06640b381c5039e02f402f81cf03322644998896e80bf05541d881cf03320cfc0ef896f070a0e8495193230c360c54148805f24c208ca0efc6ad0332264a05ec0bd12c5073e0cc8023000a068c1ab41c582ce066427b855712dd059e0cc8994828b001456a8775156904ae3cc8988817b13dc6c487930f3e3c6436690a114fe25d2058c223249100b604887ea804704ac60281cf025600b40cc81c502ce008c57b80d709ee3c3c30f832d16ad008e3c280d10952035c0c684f7126e202c4cb8945065a0e743048231217e20043a080bd0162048c3918271228a008c30d89650696078c0a241cf82563014095802d033200140b38f7f13162bdc27b861f17360cb46354167825600b40cc8005036a07140b3825315762c143ac86a3160d059e0028955132e059c8a441c58d4e00b2095c02d0256073c08a86a7181504ae01683810256035c35392671e861d0c08a8d1d169d04569338f430f2a04520cbc39d0c124c6c49d412b825606640168f7f032e07149338f430f2a077c57e8115822a20ba0efd2671e861d0c53f83810732008c5ee41c589e200143578ab91e1a0e6c5b7419783aa499c7a1874314fe0f14196802312cd059e196931c8257066409581b50a2645243ca8f4324ce0712095c12b005a066400281b50a2645243ca8f4324ce0e0488486a7157e14fc35184a682570664002898d22921e547a188f5033226348a487951e8604ac93380d6825706644c691490f3e1b343ca8f4308f2144c278802d0a4a1a040be8005067a499c0c4892d0182254441e894d02aa18f44ab853f12b214349118fa306aa245c393915d025610e41eb402d82ce00b46024167805a065c0168199131500b60b38c0f0a2a073c0169266839f00145bd41c5800a253c8848ab482cf059c06b8129038a0e8440041c581ae499c7a18743070234745a941678332073c0ef8381000a05840e28f430e861e548a481b503ea2c0445683991532059c64041f58db216ba0e7c1cf03bf0e843fb83a109e200140ea8f0d157107560028952839f00140b08f430e86071453f8be0838b00145d24161a4ce256c8a88ac282570cec87c4113a1423c4c53f409d87fa121a005c37f1155001627b82ad00160614089809d000a144c06b81d50a55044e0e2809d89ee02740fb82ad001606141d4812b000a144c12c852b027a050c3cf842703bd02760fb81cf055a002c0c2800502260ba40b0403d807a16dc04e41618a2614ac3cf86cd0c121e547948f430f260ea412c813f069a037406d8231241e16fc0ff80bd03ea309433d8f310bbe05820fac3a904b204fc1a680db0cfa07d49554113855a002c0028185039e07dc1d4851304b214ac0a1879f0d9a18245e08113177d07de156800b030a0ea409581f7045e4bec213422f83ee073c156800b02560d0c00285130a5609a43ca8793053e2b7456f81f98792219a0fbc1cf055a002c0c280050752144c12c852b02861e7c568915b1589073e356812b839e0ab400580d7025613dc00281851b1207563cf86cd03ed073e0e2812b89ee0ab400580050a2614ac3cf86cd0f2a3d0c0c283a904b204fc3c9834d01ba036c09581d50912073c0fc41ffa41e06b49949235113a13a20fcc3a9055a483c0d681870312210427441cf8c121b5a095c4f7055a07541ee800b030a0ea424480050a2612a41a6852b04b2036c3c987950f3e050c78f8f430d9a073c30485f7246a02f409541cf83aa) (ReplayFast.packedGroup 6 0xa7c29b81f30395046e2f78958822f2dec003c6a7000d045606f914881c3244408d89ce80830b0c08a40078d46001a012c0dd1f31001e02080dd0032001c0da87590a260534012815309ea206c34a852c804b03840a6804101ba006400381b5004a1d6463580190082037400381b50eb21a5436d8639186503860a6814f0082037400c8007036a00943ac838909ea265c07081170a4a20fc3ca80df1e863ca41cd8e1903121a2c09a8121015a176c0aa8023028a1292070c0250eb203820a9c0410032001c0da87591321053e0a6804101ba006400381b50eb22d3c289838909ea083a070c81101c1053606e80410032001c0da87591815010600c8c7f181a037427b8007008206d209ac9670eb225a2092cb510237036450a41198502006208bc9110eb2243a08ac68f1291040e11886f281cf0df492840e1873e13dc8a4863b03c9037e1c387950e961e7a06ec28b003101661be90d6806300c402c406f866e01ba06dc509037903461c39262819f13ec24840bd830a2c6a058c4130581029627d8116814314f48a440679d2e3b3c29d8e4e80a33abc761848b1c69011e15f8250807b2e8486a8c6a805b31bc2f68ba4804b32b48a44023829e0a9200cc0190a4e06840238023004a1a8c35384f70a2e00145bd8c0d18161b1c8764023804a00640118287000a303c33e89ed075a2b5c1c58b2f17f22dec44786690462030437586f10e6e3c7c78c8721052a0a5c899915921ca094406e80db0b02170c0dd40238032009401189ed005a13dc00c90fd181e00f423d8ad709ee14ac3c9879522be3d0c66d85e2807b303c1d6852b0f263c6460390bb181500b600c8023004a0a1c4f680050d5a172401686ad09ee1424222801921fa303c5978ad7181a08c401e8c07119a2edc24786eb0fba20e201ec67d0079011e00c89ed004b008c0338287046e1a8c00c84f7004a011c29584d10bba217402840478f2a1e7c36689c1008e0f12033c237050e00642d881e1138d01464dc89c70eb6278a023d261139d00c60c0803080830cb40c840238046301401184f7000a00644f685170a561e547a185d6804708dc00c8025003213dc02080230a5628347ab8115142a1a84788404189ee16c429587951e86499c5064025800a2752011c7950f3e3d0c3669267137622b430489ad0506272200fc13b02fe046200cc041004a0ee429286810332008c0be800500321e140ab885d08f612fc00f926f114e01cc43a92cb01ce136c052850b0415006602080d7003200940cc81b50a26033c02387050d4e04944c98759056a251a023c019033200940da80cf09ee00142e485130082035c353852d008e1e547a18f290c2e43fc43c8af10bce1a2a023c51309ee14b43cf86cd0f2a3d0c0e78625032e1e942df40418032009429281990046001406785c909ee028406f80e104461a9c0208705008e055c42e847b097e16ec05e92f1012610b425185db00ce206c23483b7065a0142033c9930f064b9c34540518c3e2bb2023c0190332010438280250d4e028401180df019e00140da8513008e03440468015060e0a94092899303aa1d645ee839b0775011e437835705421d644c94041804a14947ce861b0d4e0284070802301be088c06784f7000a17240cc804702ae217423d84bf0b76019c0bc8093085a01ec38381af094639f454b85db0d1601443f387e9149a1b2c36682b70081019e02380a10046009442e86a701c2037c111800501624bc2028c52f09ee00142e487950f2e3d0c79486c90d1619b40334047804a1a9c2928f9d0142008c06f80cf09ee00141cb8681033205f40da851300a203440bc808d01260054183870720d60a94154836d0baa46cc308852d0f2a06bc7f48f43008d0346120843480a3066401286a70a4a3e7405080e10046037c11180d10032033c0028397019a014403e8179020646cc142827b0e0e0254184804305fd040e7f892f7094501460cc8019004a1a9c2928f9d0142038401180df0446033c0028397019a0ee4340817d25e2064c05e82a50c9a191c181830108c60fbc25192b100a102f600280b1850a0d1a050c019019e13dc0028397004a0ee429286810332008c293878521a23d740da815502d63e74353861b1ec646cc7f8823f09460c1c1f480b110de1c1405083568163144c27b80cd000a14b43cf86cd24be02f2050c2a10cea264a00cc0230332009400c80b10f09006601283b90d020664011817d000a033c1cb8135023602847ae801924de1a9c08140a1800a008c01283b90a4a1a040aa86a70cb20282081c1951fe6040a08dc005004600940678135072e14241dc85250d021a9c08d8f5d01be038411181671fde15c411a40a18a1205f40aa8153029a00c40de927b0141065632c92cb1b1d059e28484a1094611fc0a2c3ed0fa1046e0be815502a6046c8d983791fe208fc111832f060d04d68a28024819f1a8c01240bd92de254c53f896280631424276843f00b100960118025033206d42918157202600c405e80cf026a051423488450dbe2bb20a2c4f70c36145429685290f2a3d0c8828194826b00c40118025033206d406784f7000a172429181572026186c05e813513261c1499187ef1e52172c34641358062008c0128199036a033c29181572026186c05e84f70a52089c4b640cf804600940cc81b5000a1ab409a40b18162)))) (q (q (ReplayFast.packedGroup 6 0x85e2a49074841f1a1c08d8a9d0bda29620c5c24504b2447c11c40bb8332083a023c217008e02ec14c4047842e011c05dc5010c3d011e123821701760514280804702520b6c1e780ed048e111406681450176374a023c385008e062a10bc0bb088a091c076831d0866007406684cb070a13340a28501042e08640c586f10e42095435682b2843303b421980bb057604a46eb82db0bfa0acc10c8254842f09447239093212e1c1c251821702520b6a266c4cb01da0cac21986a725820902265c01d05320dfc8b08f430e860a64076830b0866068431e921105290d2e05b80c1069504ae12380b7025513261448dc6894f02e46f444a58b0a40da250c851009a4ce224ec49d045e0eac105449d87420e740f944918cfa19ec0fb42ff817a499c16a4187830e13f417f448f870207cc14a88cb0599028631180a121ea0a94245c4c71e19061e1c09217030e0a8409482fe890f0a6416d8f57056511fe02187b688ef16cc1f9804302f511d6128825304d208f493380e79e8a039a239c30f01020b82238d217060d08261be809b0e5e198a103c1f91f2500860108d811c22081c7054021804235f41048d7a80430854010446da5c63e12235c41d1b6511a673e8d9d1b5e364220fc429083d1196749820903a5118e1ad922485eb0bd44f3445b8c4e16921cac395045e0ea415f4459829e360c5394453866e3faa1b9c37311090a4e1f98f2f242906764d48a03140e02fc50540d1863e0a4c06884fd033a29fa07ac51b01e9111e95186990b02140c1c7867b260a0f0c36085eb0e8616a43d08f430cf21ee482a84770b7a111c393433983f24c32148c27f028e0a420fcc339053e1d040fc8742823b0a7c08e90d288a309b40db8296842f372c6e282171ae5011e37886ef0e421cac023415382a60452221ca75149e3d5c537437186e2000c16e443b859a188c168443985c602b49274433884e061406e832d0325109e00e8118884b0c1419482a88827140c4434411800a101e1c190c887df0c1c192823887bb13248c643d78686057404c81330b2e0c6a1e8c5a90c65001600291e88793001446743bf800a16620a3c005028d0eee00288de8773001446243b7800a168a1dac0050c550c2e002830a876300149674399800a4a4a1cac00523990e4e0029176871700148de4389800a22021bdc005155d0d7e00289cc86b300145b14357800a23ca1aac00518c10d360028c5e869700144c1433d800a11d2197c00519090c560028b28861f00145b94307800a2f4a182c00517750c0e0028be8860300145f542ff800a315217cc00514310b860028be285b7001460842d5800a2d52168c00519110b3e0028c8a859b001464642c7800a2c22161c00518b50b060028a04857f00144f842b5800a288a159c00518390aae0028bfc8553001460d42a5800a2af2150c005172d0a760028ba6853300145bf4297800a2eaa14ac005175d0a46002893885070014566427f800a2c3213dc005137909de0028aee84e7001456c4271800a2c0a136c005161509a60028a5684b700145234259800a28e2129c00514c509460028a70848b00145524241800a2a9a11ec005153508e60028a88846f00142364235800a22fa119c005168508be0028b30844f00145b0420f800a2892105c005183d08160028a2683ff001463141f7800a32720fac005193507ce0028b6483cb001458741e3800a30a20f0c38b17e9077e1d6851d04921fbc37c9159031e186c27741d58426083473441d39d523a2c1028ec881ff184c221409f813e03fc95041cfa3f6062a0e6c4bf208a13020e5c005033e30720e2c6830d0a05b20e1c7b1130106f605b80b9146906ee0028a928373001457d41b19eae06a60028c68802700140cf8012832f00146264195800a2d320c8d2df0321064e0028b9e83230e7c281838125fa06e43694185800a31e20bec0050025054e0a989d70bca276a0a9c5e70abd00f61cf83c30e863ca401e8c7e829f167c2ed878f1f8a3be20a6c5cd029a3b942128ece829b10a498c414b800a306c5bf85e9182105160028ad925922dfa09ac00522a904b60028c308237046c54f85e714a9046e2f285e914b50466002898e822f13ec66441158f5228a206fc00518f503760028c0881af0014508401d800a0072050c323029502160028bda80df10540424025800a325200cc51b0edd001e63e8005823200142c98018800b0284037802501ba001c06b812d07424cc408d8005022a045c06f86db0c722cda08bc00716a1045600386ad169d0016003802501ae001408b86ad022a252208dc02501ae001c08d8775167d04b60038b2e8237001c4a140a1800e00145a9406f804a001c06b80a11691001e096811b004a035c0378019004a035c00387490e7e03b48a486e080df03b400c86e10756223c27b87750142074c5fc8c05181614243568c0d038601ba096c135004a035c08d80dd00321b840969148826b03744b7412d86fa0eac7d2411b804a035c00c80dd02360df41df411b800a303a08bc94b128e4cc44a0406f871e13d41d585150a5a1f6c99287950b8a170c3148f431e5219e40c48f3108ee02bc2f5812c800f0df468e4005800e01bc00280250502035a037c00700de046406b406f81ba006414086a3000e061408b811b00de275208dc00712a501be2f8811a805f0e4419b802f00de) (q (ReplayFast.packedGroup 6 0x2ac24e80a100160d3415581ff017e0b0a050c273058e0a44136827b070203d2005c14700164b440e5400b80b21e2c2dc87e50fd21c8436680a100160d3c1134107804a094402c85030286041c3c585b90fca104439080a1845e028412b410784e60a0c16383a504f502ae087817d026e0a2c0a3818b066e47bc0be8337004604dc143828b0c1a04cc3bf810702b210dc72383e9089e009c0d6810d015506b626f844105e904ce14f82e102664904007840d03590b8630683b3053e0b5c170869d062613140d942e193ce4d046c1905d10b606b214bc10f01360a2c0be8287028e1ad432d91cf026e0a5c0d9817b211a40c42908030852f0c7419b802505c2016406e8025052e1f7a170c35f045e201414bc1830e8509461c9837d04a104ce14f8e471f7e14da04dc09b02fa0a2c3538147026647b40cc82cf05b609c417082f9052e0b3204dc17d028e0a2c143809b03320374353849d070247b41e182cf059a07e417c409b85160a1c0be8199013647b416d409b872a009402c91ed05f20b54170823d01360cba0a1c39504720aac183823305820b0c04dc51b0286480404d437d872610921bcccc71e010dde0c0817f00290dd626b88c321321cca1b9c91b16d624a21b8cee11dd60bdc76a435d8a0a0dda070c51f01c242e2181c303113e0b82041c41501050d4e20a859c869310542d0433d882a0cf21a3c41507bd0cd620a83fe846f105411b412d88ce04b218dc42302590c3e20e812c85ff106409642f7882e04b2179c42902590bb62cd812c8493092476d412b8f3204aa115c37f1e5904d6115813485cb0dd41b9411d866e047202ec05d09490a9e0e5897285430d8c1b8429b871e14e214bc50306a509de7cd814c81c3141428f876508f64ce42c6849f1f0a003c073404180820382134c50323a9092e14581b880ef01dc1258e0305d6386a125c2ed05ed01de6ff8e12806311ec03b901302a200c2124ce55095a3be210fc21f0fb1038e25e84ec81b326ac06c8a44819f038c06785e509f60d243bc87e30d1501160279139008905a67eb8f7702d205b421e88eb0486009a0b4c3210c92174437b843f02d108ee483890f120624440f4873c8433158c2f1845f098210f41ed412b82562bd20dbcd9f036e35fc6de420980ae26420a6c14d086e04b20fdc4e3090608ec013413382660c6a0eecf43231a04841a191ed05c609c47238050839f066421341c99252248c493891b0eaa24920dbc0f301e235da0d9c435043204b20d6c43103474c4409640a7814e1df20c4c71f1e86073a0c1c5090a060e3c7a186790312138c3e0412d825a2fc207ac3c30e8219ec45b8503109e1d0c7a18f1f01ea3c920b0c39d014904b609686ab186e06b40c181610742140c7868ae2830706cc61a4161836630d40968161178a06dc2818183074204b419383cd2426072496f85190bb604840da9339185905861c181ad03060e8409681a307220a7c0ee8c3324221d043a18f191e863ca42e990bb20aa4634798831d036a02b409085db02ae092417281611fc611720eec1dd0347068c5c341e3866a15020eec39107060e84433883a834704b41d081a30e7a06de3598c32834706cc0db81a313f906de0d981ad06fa14743b78281167506ce358812c835b060c4bc41a3833604b20c1c19f025900be8fb802e82c3485c4fc92170336078a0abc38307420f043a0851d0da61d0c7a192df0a061cf40d640fd81fa204c484413586b60d74112816f062104567f1932c81ff0fd49aa83f281cf3cbc2b781b3092610f41fa40d1807a31ac2f68c7e807b0edc01e819b022900f65d888d1070600f2050c3b9055501fe0ae8649054e404c07f405987060e34139402586f200740128047870e0e0414c402586f2037c012804705561ab4351841e808f0de40508025003a01fc023830f0532485c7a288a8808f0de406f80a1004a011c00e807f050203441828471062a3d0c3a1805881a33f2c7a187431152037203fc30b04d2094c11c825101ce3f2a023c6a3003a01fc09a830b069603440238307055607fc1cc83bd0e821d0c78c8f430d5a0a6c1a684c72531034613982770732462203fc2a1008e0a92012c37901be02847c086ad0d4600741a3807f01ba0c2c1cc802502ae03441408f4b08ea4a1430a83c508e607ec3a087431e860bfc0ee8e951c9210ec17980810702123c903829681a30e6418580ed026a06e41de87410e863c647a18161090e060a012c399068e0c2c07681b5004a195c1048d29026a06e40d18269047a034412941a3868e0c2c0d192bd1ced068e0db84511e5a0a5203fc0dd003a0c2c07686ad0d4603e41a38399036a009432b8efd1a52082409a81a3257e0ef473b8741037204b4127824b1bc61cdc89d83bf00fe369a104c30b05020f143a08f19010a428414a81f304120902050c0df01420de2243d151087710ec17040a1850a028209ac135070e0a620c1c48b0d31028635682890d461274076843301ba00741e281350e86028414a81f303060792050c3c50e82007409a8085032a02840c2434b81da0d2a17bc2f71c0111ae00e8192883f0e640768433079f478c0cb438581261faa1bcc0df028e0462054c0a906f10d2e05c834b04ed05860b082cc830702dc0c142b3909e061212ac5e521c5091600e848684334b6420f846b1b55083e08d820f1551) (ReplayFast.packedGroup 6 0xb5c27184810312078c03a80cd026a3d240ac82b10896050c07881cf1cf9059e4668613066e05740bd8fa90299055602182928297067c0a2c8cd0282051c0a28613102a1ad20a2c14710ba1ad20a0c007034104ce00281a0824b0cdc0cf81730f460b8c1ad82210da9046619b829f01c205742298537033e0f5c11083170d62487a070c51f066e057409b90b906ca114a054c6510c860cdc14f815d038e02a442f836906d6035c08c813701c10466358921f022a040e0b9814c81af057442f836b06d2147c19b9291012604dc21b822d036642042b9840502d102a632486b10c860cdc14f815d01524a440498137086e06cc02292ef05bd02a67fb829f038e07c40138181061a1ac428f8643066e000406b80a908f612d490f811502e6068a07cc9250c4224a206fc39b101d02de05c80b715d903064c380c1127902f648c891712522494858892680af049402b4013899208b2003c1ff000e037400980bd0332037c219811907420f3a05ec19901be10cc21380470d0e02f407c818d0369037e06f86ad030a037206fc0df0332109c02381190d5a12440c58103016e004c1394103a0aa3d0c3a1814120aa3d0c3a186f10e42140c24e8295041607cc0f283bd055e040a06fc0bd0332046421381550d5a0a1406f850302660a5410581e504820cac30f41338a06046409985db260a0372099c1331e861d0c0a0d30d01b904ce82a918d0696048426e8166825314641d08f1521b102f60ee80ed0103109c0c9808103620092040c0dd03fe109c0238081017a064c219849d077a1d0c7a19267035102f6040842702321ab409984fd02520a6405e8f0f030a0a92099c2cf05b60b542818f0f030a09c2094c1ff01021274213804724ce3d0c3a183c302660462040c42703fe0a140948141052a0b34120926701020cac37783510e5623847ad81f50d5a07da0a0c12903420a140aa84270232011c1d080130d5a10cc1de87410e861d1c78c8f430e3e1ca438a9217030e0a040a59267028209c40a28bc321b1052e14e91510549050693382d1047a09c405b8140828b186c2ed92150e72076c0a2915103c20b4414e823d0cc20af410d414584da09c42f482a482530a14213811905320b6c93386ef0e5604cc16d8427053204a4023843302960b141408144843b119473a4201898a0802071c0a901c507e6283904283c73b9c76882f71db9073e1278aec824b049409892df11a62832041cfd11f0e1182029c053010506ee6a582f31aad00160cf8004821b2a5c54c8a91021a43ca0dcc51d037102a605484ec83730c9c92641958a8e0fac1ea413d8b76470206bc15d01ae141c19b850508ee053406b815d06e9035e0028426802706140ff80df000e06e428183a11e1a04640cc81ff000e004c1d080d717221f8478c90d90c360e845c88f1f24ba04f414f83371f6240440ca835b243a1822009c3a10a063c340094185830a07740c281ff000e037c0e781930742140c11a824707023d5c1e181f9245647540d48743032e178437d92610a12437c2238c92830b07fc1d880df000e035c0c2833903fe035c06f8007050206546218013802604620c2c185000e1cf40ab81930662078c0dd4207800a04620ffc005084e1a9c35181f981be06b60d6819283bb066408c41cb9e6244bc8b6821c835b0acc06e418d81ba061406f8f2d0d46001a0c5c6ad01bd062624992ee82fb13cc776411f811a022408f4161a2662a620acce211c3e0c3c71241439bde379417f8de6823b0e4408e40a78a0a11ec85c80a709d904ce3568244821f116c532862f1555043681d8a94820f0e640ff83c923c502fe2c2805d04de1f1a05dcffd046d02ae00783f681430de4770409b930a24ec2dc899c80b3243c0968a06805f319464f85b91625002e1d7802e800b0a1c02c8147000a0d54145809a800b092c06e8059001606640508287000a02ac2dc828d0472227c1a640ab81ba066414380aa81430a1c0be80a10332092c06e8059017616e435382c10466081c0ff40bb81ba0664055c005001613ec36040a1814202ac0cc82be815702840558199051a0eea055c28b014202ac00584fb050e0e2c20380bb0b7206e205dc059032d02ae0a380ba8143092c0508059051a037401280ab1fb60fba055c0250c02065a050c24b031a0164005828d050e009412d822f000a08cc18a84fb064a16e42034059828e037c1458059050e0a34005817d014208bc0cc837b04b613ec1af800507ba227c36083c30242089c3a183431e8602fc126931481430284090828b00b203741ce9172814305f4145828d001613ec24480ab020e04340cc8337021e028415f816105690286118805909f60ea405f82a9014242aa087c0dd051605f400584fb051a0164055823109120a1c083810d066e1a9c24e80be821b08c402c830504a60e741818343017d041e055828b051a002c0be80dd074613ec083831d0686332c0c24107874608c402c80bf878647543a185db08720622055c17d05160164146800b09f609cc12c839d113e09b40558283064a33243ef85db03ba1d0a055c27300b21a9c0cc81e504f607e497c40a18fd21b347c980dc80170a340d481990015026e0a381cb06b21e3413f400b8516026c0be8147052e062c14380a1032e02ac00581b88157127440a839481430a2c04d8147052e062c14380ed020e))) (q (q (ReplayFast.packedGroup 6 0x3b8c0318053041a084c7528e87043e3bf46fb844d0769014e003819f03362a1c53689210af626aa025ce5d1d8a010c04a806b1d4a0c5c175820d14c1011e003816f0086024c1fb87651f363b8c1878eec804b001c28f80a6800f001c103401d9cf20532003c01d008e3e0400381ad0049011e06e80ed207211ac023807d004a0e0c029801d06160ef43a18f291e861d0439686ad0d4e12440768081010a0d5c1028301020e485c8c6905522da44bc798805f10f6049c05785650bc201c42d6804b0c62072a042c46b008e01f4012838300a6007418583bd0e863ca47a186ad01da0214038811321e6222431686290712485c8b6912f07a23cc2042c04700fa00941c18053003a0c2c1de80ed01021d0c7a192170d7a14240cb407d800e3e02029c6a70762001c1cc404781ba1a9c7c08007073200942818f0d003a011c3568491068a0f0c91586c123aa1d043a185650bb61cb445b8f430cee415430d80b5015e02140c9804b9e864634091887b05f60bf42d680610b7a1ef435f404589061cca016c15d007a00b435886ab0026147c8b784c30dee0c5c260819f098a120c1d78027092e05ec216828104f201d4066855080270a14009402b94b22aa47ab8a9c803f057401e86b1005a11bc009819b033e03a4147801f008a012c0bd836700a600ac09d846310d1014e7fb86d510e64204231404b811210b40fd8732808b007c358815d08de00f4009819f051e14d418b86490da2026428f842f086e117425a817305ca09948f5802a803f1ac40ae846f007a004c0cf828f033603a418b86510c920264130801f232205b41f19169086e184c14f811e803f1ac40ae846f007a004c0cf828f04c200b418b86510c920dbc04c80c9255a090c051816d008a4c4c30c801f0276231a022c5350d6210bc21b8575204e05cc1508612805b023423f814c803f1aac01e80c5007a038435a851f02ba004c02283170e66135c271933d09ca007c0bd808900fa067c30d802b033600b408a844301d20a3c0fd80ad14a6012c1048aa901ee2492025c0e91fca0cb406c8146808b147c2628201267a130c26b84e309ca1e6c00f817a8057038435a851f00fe004c01e815d256239e4022802b098a10ba022c04b038100ae73c81d104c2066c01e8437012203a442880e1005a3b0c71582091fd206fc07890248027038435a803d02ba024c929814d08fe00ac06b80128057057401e80e10d6a024c0a6847f0a6a06cc94880452272045c0158fef05b202a2015c15d007a038435a92910126053429a847f0366011489c811706120c3425a861b0512067c101851f03360ba40588363109202a42ad83e307ce033401580d10196014a058c093036612d4144902701620e5c0f380e28163024c0d984b50c360a2423f84052522080c15680b111b210fc05183f90ab600ac02980fd0af200d41a487b30e6a3f9c07482090666385a07ec0e901fa0f1c1048dc281fb199c7604053806a03a46f08dc1037e082201ac12b078e03f48af8f1d1fd21bac07881c2805700ac01a8f051dde3a2c2b48df8806b00d41a485791dfd00d66fa87b506321ebc381812b078e03f47e380351e3a3f846c680f300a500ae7788f071cbe3c0c6dd802b1bf5045e28f86f70eca130427284810906007c0c49321092d038635980e0822b08740ea81d281cf214499c84a10a3e000408a40e1800e04ca01ec0e10366057407080e7119a05e408b808f0116021c08c819b06ea4cf4399812502e6138c241803d004d04f675e830f1d6900f610186b1007a3fa40688eea807b00f417b830f1d9e3bdc75e8e551c7a00247f187bb02a6234408882bb08be030c73f839f15721ff426c403d9d6a38e47708edb0576199c01e4119822e023c0a04117822e001c070854d119a046208bc17900fa0574070854d01ce23340cd933d0e66067c092811703b601ac04a847f06e21ac410788d101a23e8c17683310ed9045e368811706e200b63588153041e23440688fa30e82220c0168c82822f3d24004804302aa39e40ac80950ac63adc08b828101b2010448b8f571245045e140804104120bb40e987bb02a6179446940e182ba03840bc836481c32334070800703fe0462070c15d1efa038418b8337067605340ba80e7119a066c28f819f09821d9435586b1022e15141fb83f10092158a08bc7651cf23df418b831d05ce3e1400780ff0ac63adc1408143003629b434b8a97022e2a3a070cf7d0ca212e425a82e701c23e1208ac5b307ea065424c40e1826a053409e864f0002233408c819f01c2115c3d640e1826a0004466864f027a046429a84ed033e053400b865102ba1ac40708115067608b40bd90091b8d04560a6813d01ce0c84466815d051e391c1d7827d09f21b541fe8311032a0c7408a8d87041d045600d8443078a1d044d5915f153103860cf814d027a1944327861b01ce23340ae8289050203841c8825f0da20c740f7814a81c3039c19088cd02ba058414f833701c204520b0ce7908c609941b682e5062206ac18e814b8286006c53683c50e823c7c0a2814786e623fa0a2c0d902c226aa0a1c8d10f76083c34b80570041046635a81470341039e0ae8001028a147c08c87652172194484c8f85001e05340738135837632d208cc1450d6205140a5851f03360004466815d0c264b8c0b381731e76046439983610722) (ReplayFast.packedGroup 6 0xcd400a8763012e1b1401980391bbe4d1c73640379d7a0c3c75c40038006019c0b7817902e6021400284a9008a00dc7738e9b1c76394c20d805d0ace018491f844b011d00de022808d0006019c0b78173000a12a403a8051006e390472c8efb00c2159c224808e806f05cc0b78067008a01ec002817300ce000c022808d00ea014401b80610b0a069c222844b0892027c9508e3f1c4e025c01d811104de1aec38681ec806f12a4002808502e6019c0018045011a01d402880610b0a02240128179014600dc02f808300b5028e2c2826f03da1dcc11b403780c200dc04f8dfd1c4e159c0474037806e156c2b685671c4e3a040748281206900de030808f1b9237f401b80e9068e099c7a7408f8076044431a834680a338cc7508ea30076159c22483470ea61ef43b8902b067a091c028845d016e376a03ac0450006019c0b9808f1c6601d4750408f82f205bc022806702e601ec1758e3500ea3afa03dce2d1cae01d601d8567089202ec1a340458006019c0b980fd004a05bc0bc8085000a12a401e8f4900ba0c6c7128ef51d3e01d40229099232e01ec779854b017d01d61378963176e2f5c4f18b25073e13f478682811595017674d8ee91c76394c20d8e2100c21614088826f0dce052202dce0f1c2e37f47108e271c4a00ec224857f041a1582001c17302de00942e3803d05d2019c0018e411cb200ec08884a91dd23bec2b38449068e1d3c2c3814900b6018c714904b1dbd000e048816f004a171c0bc802d02e605bc01285c702c600f400a808f0486164407e81790c9205b402e867f00060a84309857480bb05bc01285c70612023c25a803d02e6058c00a84c5075e0ddc0338179000a02bc0a9904b00ea028c22589810502017405b8de91b9237bc01d857920a2158202ecddf1d72017470b408f82de00942e3817302c600f400a8377000a130c083879b061a0c2427184e504f201d2045c11100ff403419a40758aa2097407b80cc80cf00940b7817902e612a47578e4f1c6e044403f80670b8e00f403a8ecb00c63b4c0a48583081e1d7c19a407580ce412c03a406782de00940bc8eaf00fe05cc71b8e4f022212a474b806102921ba4388806680ff393c17482eb0b8e3a5a03ac16f1c9e387402d81791d5e00940b980051d9a01d402e8de480eb3b4c768806d1a6638dc7278d2f095200fc02880951d9e15742bc80751dae01fc0848e9680ff3db4186830904b901d633282ef0dd21ed41a9405d81e211741584051818e033405180f6806329341968442804b024c01e8087011605bc05780a701220264018802507ee15147c280d4804b0094049816f015e01d40a584be804b024c02e80a702e6022c06e80fd004a024401e808702f20214028811708da0b2203dceaf06363af2028c61302660344468882900f6014462b873d172901ee196821080bb05cc049808b01ba00144c0844b05120332018c0af015211ec0b98d05002e452c1654025812604b42228025013e129a012c093025a1114004808f040608a473e8ecd004a3df408b4025888a3ba42258e9b1c42033402e82470e01005e00b810301f9005e00b847b028602640538031004a05bc06b4031815e05c4809858d25160cdc7f74025802e15bc24d847b028602a4057817b02b605440ae84bb004a000c7c7804f0062060407f84ed080611040b685fb02ce075a012c47b0286005c24d817b0976056c2b780af004a0a842fd803100f60fa42018791048605b203dc0a901fe04d4008810a804b11ec00b849b02f602bc0ae8143024e21b46c1815b014e12c401283e91f09009624d817b02ba02bc00280a9010a026405380bd0ade1844135815b0bb61e442aa860714da3e1c05181e9036e29341348140802f11ec0a18099014e02140578005018a02c406480e1024205d40b9816b2026163400b91d107d600f400081351efa0b9c0b384570096360c05e81b7134a29340a083dd01b229da00bc0b102e611ec0a180170446101409a80e6802f02c40b5847b028602bc809858d025e05cc0ba812101c203240628099014e02a40428005002e06047c283e7038a00948138441014605b403f81610476059c025807b0255059e0b3812682c3029c23d81b702c2012c0b3c28903b1058609389a500f6360c5368a4d07ba05020aacc6b15fa1ff4605415380be06047a6414b815e42646824143820e05bc0d940df81be24120a0c14117da0cb45df414186460c7c61040fd88f603f2099ceeb1dee0c6c76a40eb85c600aa06bc11301d6035a05ec0bd11fd04ae6c180bc824f08b41428f70824b0d042c44123a09e051a08fcef51dd20c3c76f41198b1a4b8c0a74117808a3b34765830f1d9d01160228ed905fe3b92022c2f706363b6a003c045000d00b60168006803f007c00340e781ce001a08ac1f9000d044e99e8006820f1ccc00340ff86ba001a07ed057000d03de7e4800681c7228c00340e18942001a06ec0ff000d03660ef800681af1d9400340cb8ce2001a064c7a7000d0316428800681634ce400340af8a3e001a054c505000d029e358800681331aac00340918d66001a042c19b000d020629a800680fb14cc003405f8a0e001a029c6210251012e003850510fd011e021804b008e0fda025c16f1cba010c2168eed1dc6018c1da844507f2011e003804702de39740bc8ec5033e012c1f0842d1dda)) (q (ReplayFast.packedGroup 6 0x6c08b81b5003a00fc0488f2f07ee3f8c2a485450132194c0b7817302f202840af82e3029e016c3ab401d8366006e001801d0122006a00ec0050855006e04c8003014e1eac7cd828904c2361c00bc10d14d9005602e8146802301c4003c10d134d000e0578007007a024400d801500be026404280030002005c7f1801d0052012422a80c311d606cc01380790512361c0028011050229b41c081390e823c7c0a24029803a006c00380150122005c7f18003014e026402f803d2086158c0148289001e01340d98f6d005a3e140b8811922ca360c015401d8036001c00a8091002e3f8c001805f014e026401e801d2086158c014800f009a00b40b8802f1f0a3df409392e30232360c075402f800e0054048801b0006005c00e8563028500b605781cc805300f405783f70f221234260401d800a012475b83f720c206ca00ac01b000e005400e401f825a129a00ec3f10a8a0fcc0078f85000e006c00481b28037000c0a6401381e203cc6bc4007800e05c40ba801b010a029c0488099002627b46028c0d181e302c28e8f5721522dec3ee83371e32427c5db40138132001c0b8817500360c7404280a7003e004c6368c6f02ae31aa009c0a7010a001c0b881750036004c00e8099003e0c740028029073e02bc64184fd25fa22cc8f18741015a01842b1915e80530e7c96f828102a9007e18e8a0d142a00a41d0801e80530c7451592df1eae07a419b89dc803b001c0b8817500360c7404280a7003a283404c8a150d2e007e96f8a12803b02140038171002605d400d831d014e0e7c00e8057063a029c04c839f24ea320496f8c82803b0e7c02b8c6d100a1d0478f9133013231ba009c099000e05c40ba801b063a021400280a700260cfc19b88ed12660e8400e88d7141900761d687bb242626744cc870b12b1006e0658016802702440038005024a001c00280a7063a0214091898b002625bc0f48991113e0e044ca81b912d1004e488890701be243a008c92511fe246448d86a91251001e00180a7015e06cc0a6800702f6057425b84bb0026006c00e83e9009e049c4368d830122013c008801f0c26402c30782dd0aa60d841ea80810ba1007e0a78a94803706cc25d84b7029a029c057856f0ae60f9c048814f05c6049c068886d00362a5200ec3f9002b024400b4013800606cc25b9253029a02bc1f283e30f2207140a94007800606cc2029253029a021400280a7015e05ac04880170026138c27284e7090212d404c802d0312053c00a83e30ac6001c0808f71041201dc5ee4015829e05340d99081024e03ec6c1845915162aac4d88a6507962492009c003029a01340b581b3080a494c0428005014e02bc00b801300be02641f181c502a6009c07288d902fe115c10c8167003a03ec6c1802b017a00c40db401382d602bc2608003029a005c02a861b009a0fe403680150132000c0a68017210206cc2029253010a001405380af002607f414080cd003e1b0c0178035005100be017809b18160e840aa401f800a033400b801f00522a5200fc1bd1229005600a801e80db026424640558ade029c7b740299bea3f9c0bc814d0cbe37bc3308df71af2029c04c80290ae612346e983370676085408d402982f20f4c0a681b30cbe37a46bc80990052111402f83e508be410c6f9817102ea10f46e6816d00aa1214013840500e601e432b8dbf1bb60ba4051402982f235e484083f91ba600a402682151b9215ac384831900de01540b88dcc80cf266c4ba89a108f212ca032d09b1809018e1c0812880c32fe46288c4f0d4a310c28186a9194e186c3108b3f17a22e4c431807080bb03e44c640519de636d41798ee6808b10342058545015500ce0198de8807304f475c40379c123a0c73180bf1d0100ce6f3830f1bdd00961408208802b0ebc40f86d50275001e04e816c800700140b9816f004a000c01d81130986041c00384e509ce12040198037008a014400a805d1cf63a643728e390b8e1e6c186803905d21f4c11f81770e4a3b8202ece472102030c08a4051808a00cc001816f000a009401d803d0b8e3a62022c0370066000c0b78005004a00ec089804302f205cc04280451c66014490d8fe31e5e0b8c7258e9f1c1e398c08881a500720adc2ec82130e12245c06989a280a312a40b9816f006600dc0228e331d42392c74f855d00c615f402883350ec21ed41a983290691011601b816f000a0094001803b020e120427384e50986044c003804302f205cc254885700d6171c3cd830d012a009c17487d3047e025c39282e30089016e15c8ba0808b016c72a8e3d1cfe018c088804480b7016c7178e4304260ae4169405b8afa01447228e5b007205da028c063011500de019800302de0014012803b02f205cc25480371d1a38d47268eb51d7a171c08880630afa0ba403f4045a052069401c871c806f00cc0b7802502f200f42e38e8c806700140128003007605bc0bc8173006600dc75a403b808601b42168094806f010c05784a9006e0254204806d1e5e394471c8edb04c63b8201bc42d0dca39441788e38806705bc0bc84a900ca162c0198e4d1caa083401b83350ec2395c3da855d069100de72a830f1ca500ce2c5806502e612a4019840105d6076c3af8763081e1c4c0a481eb02221082019c00302de0fec003858b00ca069c012817902e612a471a8111006e) (ReplayFast.packedGroup 6 0x488099010a00144f680010012001400180070016029c606400b81da002c9838c0320aa1bac37a8f1f0fd2462c8be8b331782447c7988f4715be176c08e8b848017140c1c7867b0a3618841d6841321364cac78e87ef0fe63d0c32086fd0536063a000c00d000a002400083ad181d000604280010006001c4fb862107560e9c4e289df014e27d431c89ef019e1794460825502420a8c4e9831d136a0a84005400d801200140428001000600344fb80a713ea42ec31c87ef21ee27ba006cc0f0006029c31091590fde30340c180648013302c002c0a700060024002838100a500161c08003000e00340048129073e0f0c3a08f1f22f612ac09f8f250a36001463f4009801a0e7c001800700020e040078c9f2456002431c8c64801f000c0068c83073e003a006c0850002000c0038381001a00444d98a2b145a0cc41e287431e863ca490b90ab141618e45064011870214641d08053104e28a40088503261a43cc12386c123aa1d04915862d0c52159478c81050d3500360018007010a0e0414482850d2e00340298011945222844df400d945a27448b889c280130e041e187411e3e45ec09f8f250a36001423c80f5192100161c083c30e863ca47a186cd0e8248ac33d850323aa45b482a912f116e134c2b280b501a616ac3df85bc8007000c00281b4800f001404c800d002226040048007223e0a2449f4011814e002400380910002024c0a683d901320e14033899e800f02440068009000e0fec0098085132200541d685190c424cac3f88f190f0212bc4b88b9100210056483890f0eaa2432009c0010012024c0a683e113020034004911f00230a2449a400d814e264a004c0a7132625bc00886930122002407c90f2801325bc1c180110012260400980910a863d0c0e1867b07421904457800d0502251a009c96f00220e0c04288ff115e0244487401192de00244c084ff010a024404c899f1252244c65383310a360e7c0c8400f814a03d2004c96f001200040428099001e244c494839f0122267c31c833125be266a007c0090706000404c80a70c7202440e488af1321002604c80a713420a9c4938381115e02444ce4007909a0006048800300020014003808502f205d40048099063a003c0088013014e05343d581710ac6011420580e31a4212c488e83371b0e048a009c14d0f560c740028563008a038c1f690790512361c00a4011800600040028007063a02140bc81750012003c04c80a7029a1eac0098563008a102c07183ed051241e42588d87066e0042009c0030002001c18e808502f205d4004800f0132029c0a687ab02e200640098563008a102c30e80e31a4212c4010911d002d00660018001000a001c18e808502f205d4004800f0132029c0a687ab02e206d42b180452166102c30e80e301de12c4690911d066e11a4087400f813205343d58005036a3e24028800f0032007c576801b117637a200dcaed000a004c00d83811e4a01641158a0a80372ffc4f591a9180500660a68f89013200140da82890502006c6f4812d0031006e0a68f89000a06d405c80198032361c535401987020f140ce80190e822d1c5a28f192655003e028814d1f12026405380051302003c144828100361a5c059844d08d2005200dc0051b0e246a007c981126a16e40608911054e14044594009800e05e40d94007800e007400480030f5610342058f9b211a003c2a28289045a05ec1fb81371b8d0026003801b03660024011816f023e000c00281b5000202140d98203049205f418781151dba3c9c11482250ad200da011c01d0366010c04c8003042e0fdc00480070366021c00080990006195c01180da801300740d980430036001c0028f8900120fd42b78289246600e405b90248037000401940078006001c13b8117000f009400d8003000a06d40008099014e02140138043012a01a4035802900560c5c003402b8c3626ac53686a5153100a600280432436056404c809500d601a40da80290c36001401980f112de018c4ca40298eae0924187820d1d31009e0d98025800a000c3d5803b004e360c7f18e79026e0092013c005007642cc54a814f1f520096846817a8037000c00281b5003a009400190b301320004002803b00061eac7c8840d0816423430e800f0a8a05ec1fb8137092a012c0d7801b01de2492012c001000600140da801d004a026404281b3008605bc0b9921b012a05f47728e2100d6195c10b86d107ee186c053809900be00142b182cb1a5a0a04104804102ca0bb48798a6c804b000c0d9804302de0fd40be8099042d00760018277022d006e1168d83062e043a000c01d007e001400080cd0f5a0a2404a40018036001400e8117010a009c91f8159007e024422a80291d6e009400d80011aae352c1878d3e8003007400d8091007e045c0138005010a48fc22a80291d6e0a0400e8179003600140018117036a00e4048803f004e021491f84550052029c035809902e605bc0ac816500821884000807d0926053c32b86d10f46409487981308053045c1f58099000a09d404a80a702f205cc0b78159000a000c0da8085005200ac1428208805705e40b9816f022e000c01c802b205a092433280468057153c25882a100fa0622014c159000a038c23e828502ca08247f4814f0c42195c329813d0b1e1b4442c806302624092013c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26837 : (runProg 6 (evenMask 217) (s26837,get4 s26837 0) p26837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h80 h88 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z5278,Z988,Z988⟩,⟨(R Z1791 u39 39),(R Z5723 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2986,Z7057,Z2986,Z2986⟩⟩,⟨⟨(R Z163 u12 12),Z4493,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5379,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u109 Z2121 109),(R (R Z5836 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7547 u44 44) u108 108) u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z381 80),Z4769,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1385,(R (R Z5487 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6392,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3488,(R (R Z7830 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4868 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5605 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2586 49),(R Z6742 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4217,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z5302,Z1018,Z1018⟩,⟨Z1828,(R Z5750 u96 96),Z1828,Z1828⟩,⟨Z3005,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z226 65),(R Z4551 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5403,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),Z5956,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 Z3291 128),(R (R (R Z7613 u44 44) u108 108) u118 118),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z459,(R (R Z4791 u39 39) u103 103),Z459,Z459⟩,⟨Z1415,(R Z5521 u96 96),Z1415,Z1415⟩,⟨(R u109 Z2420 109),(R Z6510 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3531⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4903,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u29 Z1557 29),(R (R Z5629 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2651 u56 56),(R (R Z6832 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4361,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z5328,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5781,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3034,(R (R (R Z7274 u44 44) u108 108) u119 119),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4630 u39 39) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1329,Z5441,Z1329,Z1329⟩,⟨(R Z2238 u108 108),(R Z6016 u119 119),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,(R (R (R Z7714 u44 44) u108 108) u119 119),Z3323,Z3323⟩⟩,⟨⟨Z530,(R Z4815 u96 96),Z530,Z530⟩,⟨(R u76 Z1453 76),Z5553,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u49 Z2502 49),(R (R Z6575 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3614⟩,⟨⟨Z907,Z5220,Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5662 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2760 u56 56),(R Z6895 u116 116),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4446,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1133 88),(R (R Z5355 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1975 u118 118),Z5809,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3054,Z7490,Z3054,Z3054⟩⟩,⟨⟨Z343,Z4671,Z343,Z343⟩,⟨Z1356,Z5464,Z1356,Z1356⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R (R Z7779 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z551,Z4840,Z551,Z551⟩,⟨(R u93 Z1487 93),Z5578,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩,⟨⟨Z944,Z5249,Z944,Z944⟩,⟨Z1749,(R (R Z5686 u39 39) u103 103),Z1749,Z1749⟩,⟨Z2953,(R Z6986 u116 116),Z2953,Z2953⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4019 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,Z5283,Z993,Z993⟩,⟨Z1811,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1811,Z1811⟩,⟨Z2990,(R (R Z7088 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z176 76),Z4507,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5385,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2136,Z5844,Z2136,Z2136⟩,⟨(R Z3180 u64 64),(R (R Z7552 u116 116) u118 118),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z390 80),Z4775,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1401,Z5494,Z1401,Z1401⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4875,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5610,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),(R Z6800 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨(R u88 Z1027 88),Z5310,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1837,Z5756,Z1837,Z1837⟩,⟨Z3011,(R (R (R Z7154 u44 44) u108 108) u119 119),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4560 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1299 93),Z5415,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u128 Z3296 128),(R Z7620 u116 116),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4798,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1422,Z5527,Z1422,Z1422⟩,⟨(R (R Z2456 u44 44) u64 64),Z6527,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5199,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5642,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z5338,Z1101,Z1101⟩,⟨Z1936,(R (R Z5789 u39 39) u103 103),Z1936,Z1936⟩,⟨Z3041,Z7321,Z3041,Z3041⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4641 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1337,Z5445,Z1337,Z1337⟩,⟨(R u45 Z2298 45),Z6060,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z7720 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z536 u12 12),Z4824,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R Z6588 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩,⟨⟨Z924,Z5228,Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6910 u44 44) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4459,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R Z5363 u96 96),Z1160,Z1160⟩,⟨Z2045,(R (R Z5818 u39 39) u103 103),Z2045,Z2045⟩,⟨(R (R Z3073 u44 44) u64 64),Z7498,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),Z4686,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1360,Z5471,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3428,(R (R (R (R Z7799 u44 44) u104 104) u108 108) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z558,Z4847,Z558,Z558⟩,⟨(R u93 Z1491 93),(R Z5587 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),(R Z6664 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3665⟩,⟨⟨Z959,Z5257,Z959,Z959⟩,⟨Z1753,Z5699,Z1753,Z1753⟩,⟨Z2962,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2962,Z2962⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4037,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R (R Z5287 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1815,(R Z5733 u96 96),Z1815,Z1815⟩,⟨Z2994,(R Z7101 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1254,(R (R Z5391 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2159 u44 44),Z5851,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3209 u118 118),(R Z7583 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u1 Z408 1),Z4782,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z5506,Z1407,Z1407⟩,⟨Z2382,(R Z6426 u116 116),Z2382,Z2382⟩,Z3505⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4880 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5616,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2617 113),(R Z6810 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4286,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z5316 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5763 u39 39) u103 103),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3019,Z7216,Z3019,Z3019⟩⟩,⟨⟨(R u14 Z255 14),Z4602,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1315,Z5429,Z1315,Z1315⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7691 u116 116),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z495,Z4803,Z495,Z495⟩,⟨Z1431,(R Z5537 u96 96),Z1431,Z1431⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6543 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5205,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5650,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2726 113),(R Z6861 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3795⟩⟩,⟨⟨⟨Z87,Z4418,Z87,Z87⟩,⟨(R Z1116 u24 24),Z5342,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,(R (R Z5794 u39 39) u103 103),Z1946,Z1946⟩,⟨Z3045,(R (R Z7363 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z300,(R (R Z4647 u39 39) u103 103),Z300,Z300⟩,⟨Z1344,Z5452,Z1344,Z1344⟩,⟨(R u45 Z2304 45),Z6096,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3351,(R (R (R Z7749 u44 44) u108 108) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z542 76),Z4829,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1473 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2514 113),(R (R Z6608 u104 104) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨Z930,Z5234,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5672 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2927 113),Z6948,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4469 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),(R Z5368 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5823 u39 39) u103 103),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3082,(R Z7517 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z357,Z4702,Z357,Z357⟩,⟨Z1375,Z5478,Z1375,Z1375⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R (R Z7809 u104 104) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4852 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1495 93),Z5591,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),(R Z6696 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3691⟩,⟨⟨Z970,(R Z5263 u96 96),Z970,Z970⟩,⟨Z1759,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1759,Z1759⟩,⟨Z2968,(R (R (R Z7017 u44 44) u108 108) u118 118),Z2968,Z2968⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1010 u24 24),Z5293,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1821,(R Z5740 u96 96),Z1821,Z1821⟩,⟨Z2998,(R Z7122 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z195 1),(R Z4531 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1266 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2180,Z5866,Z2180,Z2180⟩,⟨(R Z3234 u64 64),(R (R Z7598 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5515,Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4887,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1553,Z5624,Z1553,Z1553⟩,⟨Z2644,Z6815,Z2644,Z2644⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4342,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z5322,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5771,Z1871,Z1871⟩,⟨Z3029,(R (R Z7258 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4623 u39 39) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1322,(R (R Z5435 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2232,(R (R Z6004 u44 44) u108 108),Z2232,Z2232⟩,⟨Z3318,(R (R (R Z7705 u44 44) u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z505,Z4808,Z505,Z505⟩,⟨Z1443,Z5546,Z1443,Z1443⟩,⟨(R u49 Z2491 49),Z6560,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩,⟨⟨Z898,(R (R Z5214 u39 39) u103 103),Z898,Z898⟩,⟨(R u93 Z1595 93),(R Z5656 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2754,(R Z6871 u116 116),Z2754,Z2754⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4438 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z5349,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5801,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3049,(R (R (R Z7379 u44 44) u108 108) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z308,Z4662,Z308,Z308⟩,⟨Z1352,(R Z5459 u96 96),Z1352,Z1352⟩,⟨(R u109 Z2315 109),Z6128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z546 76),Z4836,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5571,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z6632 u44 44) u108 108) u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3642⟩,⟨⟨Z934,Z5244,Z934,Z934⟩,⟨Z1712,(R (R Z5681 u39 39) u103 103),Z1712,Z1712⟩,⟨Z2942,(R Z6963 u104 104),Z2942,Z2942⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4486,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),Z5373,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z2084 45),(R (R Z5829 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3105,(R (R Z7524 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z375 u16 16),Z4726,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1381,(R (R Z5482 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u45 Z2334 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R (R (R Z7821 u44 44) u108 108) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4860 u39 39) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5599 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩,⟨⟨Z983,Z5268,Z983,Z983⟩,⟨Z1763,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1763,Z1763⟩,⟨Z2979,(R Z7024 u116 116),Z2979,Z2979⟩,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z5279,Z989,Z989⟩,⟨Z1799,(R Z5724 u96 96),Z1799,Z1799⟩,⟨Z2987,Z7066,Z2987,Z2987⟩⟩,⟨⟨Z164,Z4502,Z164,Z164⟩,⟨(R u88 Z1233 88),Z5380,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 Z2122 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7548 u44 44) u108 108) u119 119),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z382 88),Z4771,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6396,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3489,(R (R Z7834 u116 116) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4871,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5606 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),Z6793,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4223 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1020 88),Z5304,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1830,(R Z5751 u96 96),Z1830,Z1830⟩,⟨Z3006,(R Z7150 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4557 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5409,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),Z5960,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R (R Z7614 u44 44) u108 108) u119 119),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R u14 Z465 14),Z4792,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1417,Z5522,Z1417,Z1417⟩,⟨(R u109 Z2421 109),(R Z6512 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3536⟩,⟨⟨Z830,Z5195,Z830,Z830⟩,⟨(R u29 Z1564 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2652,(R Z6833 u116 116),Z2652,Z2652⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4362,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),(R Z5329 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),Z5782,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3035,(R (R Z7275 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z283,(R (R Z4631 u39 39) u103 103),Z283,Z283⟩,⟨Z1330,Z5442,Z1330,Z1330⟩,⟨(R Z2239 u108 108),Z6024,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,(R (R Z7715 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z531,(R (R Z4818 u39 39) u103 103),Z531,Z531⟩,⟨(R u76 Z1455 76),Z5554,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2505 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩,⟨⟨Z908,Z5221,Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5663,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2802,(R Z6897 u119 119),Z2802,Z2802⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4447,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1135 88),Z5358,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5810,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3056,(R (R Z7494 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z347,Z4674,Z347,Z347⟩,⟨Z1357,(R (R Z5465 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z6192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R (R Z7780 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z554,(R (R Z4841 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1488 93),Z5579,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩,⟨⟨Z953,(R (R Z5250 u39 39) u103 103),Z953,Z953⟩,⟨Z1750,Z5688,Z1750,Z1750⟩,⟨Z2957,Z6990,Z2957,Z2957⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4021,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z997,Z5284,Z997,Z997⟩,⟨(R Z1812 u103 103),(R (R (R Z5729 u39 39) u96 96) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2991,(R Z7089 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z181 76),Z4510,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5387,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,⟨(R Z3181 u64 64),(R Z7554 u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4776 u39 39) u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1402,Z5500,Z1402,Z1402⟩,⟨(R u109 Z2361 109),Z6416,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4876 u39 39) u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5612,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2591 49),(R Z6801 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z5311,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1840 u44 44),Z5759,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3012,(R (R Z7155 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z244,(R (R Z4591 u39 39) u103 103),Z244,Z244⟩,⟨Z1304,Z5416,Z1304,Z1304⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7688,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4799,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,Z5530,Z1424,Z1424⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6528,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5200 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5644,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2687 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z5339,Z1102,Z1102⟩,⟨Z1937,(R (R Z5790 u39 39) u103 103),Z1937,Z1937⟩,⟨Z3042,(R (R Z7325 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z296,(R (R Z4642 u39 39) u103 103),Z296,Z296⟩,⟨Z1341,(R (R Z5446 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u45 Z2300 45),Z6064,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,(R (R Z7734 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z537 u12 12),Z4825,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩,⟨⟨Z926,Z5229,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5669,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2895 49),(R Z6911 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R Z5364 u96 96),Z1161,Z1161⟩,⟨Z2048,(R (R Z5820 u39 39) u103 103),Z2048,Z2048⟩,⟨(R Z3074 u64 64),Z7513,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4690,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1368,Z5472,Z1368,Z1368⟩,⟨(R u109 Z2326 109),Z6252,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4849 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1492 93),Z5588,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R Z6668 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3668⟩,⟨⟨Z960,(R Z5259 u96 96),Z960,Z960⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨Z2964,(R (R Z7010 u104 104) u116 116),Z2964,Z2964⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R (R Z5289 u39 39) u103 103),Z1004,Z1004⟩,⟨(R Z1817 u103 103),(R Z5735 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2995,Z7105,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z5854,Z2170,Z2170⟩,⟨Z3211,Z7585,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),Z4783,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5507,Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R Z6428 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩,⟨⟨(R u80 Z755 80),(R (R Z4881 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R Z6811 u44 44) u108 108),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4311,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),Z5317,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5765 u39 39) u103 103),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3021,(R (R Z7220 u44 44) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R u14 Z256 14),Z4603,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1316,Z5430,Z1316,Z1316⟩,⟨(R Z2212 u44 44),(R Z6000 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 (R u120 Z3307 120) 128),(R Z7697 u104 104),(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨(R u76 Z499 76),Z4804,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1437 u12 12),(R Z5541 u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6544 u44 44) u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5207,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5653 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R (R Z6863 u44 44) u108 108) u116 116),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4422,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),(R (R Z5344 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1948,(R (R Z5795 u39 39) u103 103),Z1948,Z1948⟩,⟨Z3046,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3046,Z3046⟩⟩,⟨⟨Z302,Z4650,Z302,Z302⟩,⟨Z1347,(R Z5454 u96 96),Z1347,Z1347⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6104,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3357,(R (R (R Z7750 u44 44) u108 108) u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4830 u39 39) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1474 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2515 113),(R (R Z6612 u104 104) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z931,(R Z5236 u96 96),Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5675,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2933 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4471 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1170 u24 24),(R Z5370 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5825 u39 39) u103 103),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u128 Z3085 128),(R Z7518 u119 119),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z360,Z4705,Z360,Z360⟩,⟨Z1376,Z5479,Z1376,Z1376⟩,⟨(R u45 Z2331 45),Z6360,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R (R (R Z7818 u44 44) u108 108) u116 116) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4857 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1496 93),Z5593,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),Z6714,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3696⟩,⟨⟨Z979,(R Z5265 u96 96),Z979,Z979⟩,⟨Z1760,(R Z5712 u96 96),Z1760,Z1760⟩,⟨Z2975,(R (R (R Z7018 u44 44) u108 108) u119 119),Z2975,Z2975⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u24 24),Z5295,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1822,(R Z5744 u96 96),Z1822,Z1822⟩,⟨Z2999,Z7126,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z200 1),(R Z4543 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1267 29),Z5398,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,Z5867,Z2182,Z2182⟩,⟨(R Z3235 u64 64),(R (R (R Z7605 u44 44) u104 104) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4788 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5516,Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6444,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3525⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4888,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2648,Z6829,Z2648,Z2648⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z5324,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),Z5773,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3031,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3031,Z3031⟩⟩,⟨⟨Z263,(R (R Z4626 u39 39) u103 103),Z263,Z263⟩,⟨Z1323,Z5436,Z1323,Z1323⟩,⟨Z2235,(R Z6006 u116 116),Z2235,Z2235⟩,⟨Z3319,(R (R Z7706 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z510 u78 78),Z4810,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u76 Z1447 76),Z5549,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2492 49),Z6564,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3595⟩,⟨⟨Z900,Z5215,Z900,Z900⟩,⟨(R Z1604 u96 96),(R Z5658 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2755 u56 56),(R Z6875 u118 118),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4439 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1122 88),Z5350,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1972 u104 104),Z5802,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3050,(R (R Z7380 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z314,Z4663,Z314,Z314⟩,⟨Z1353,(R Z5461 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,(R (R (R Z7776 u44 44) u108 108) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u76 Z547 76),Z4837,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),Z5572,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,(R (R (R Z6636 u44 44) u108 108) u118 118),Z2522,Z2522⟩,Z3644⟩,⟨⟨Z936,Z5245,Z936,Z936⟩,⟨Z1723,(R (R Z5682 u39 39) u103 103),Z1723,Z1723⟩,⟨Z2946,(R (R Z6964 u44 44) u108 108),Z2946,Z2946⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4487,Z139,Z139⟩,⟨Z1186,(R (R Z5374 u39 39) u103 103),Z1186,Z1186⟩,⟨(R u109 Z2110 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7532 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4727,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1382,(R (R Z5483 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u45 Z2335 45),(R Z6380 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R (R (R (R Z7823 u44 44) u108 108) u118 118) u119 119),Z3463,Z3463⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4865,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1500,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2577 49),Z6734,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3715⟩,⟨⟨Z984,Z5272,Z984,Z984⟩,⟨Z1765,(R Z5718 u96 96),Z1765,Z1765⟩,⟨Z2982,(R Z7028 u118 118),Z2982,Z2982⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4003,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z991,Z5280,Z991,Z991⟩,⟨Z1800,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1800,Z1800⟩,⟨Z2988,Z7082,Z2988,Z2988⟩⟩,⟨⟨(R Z165 u12 12),Z4503,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5381,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u109 Z2128 109),Z5838,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7549 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z385 88),Z4772,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1395,Z5491,Z1395,Z1395⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R (R Z7837 u116 116) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4873,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5607 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),Z6795,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4226,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1021 88),Z5305,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1831,(R Z5752 u96 96),Z1831,Z1831⟩,⟨Z3008,(R (R (R Z7152 u44 44) u108 108) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4558 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5410,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z5968,Z2187,Z2187⟩,⟨(R u128 Z3293 128),(R (R Z7616 u44 44) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4796,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1418,(R (R Z5524 u39 39) u103 103),Z1418,Z1418⟩,⟨(R u109 Z2424 109),(R Z6520 u119 119),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5196,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2653 u56 56),(R Z6834 u118 118),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R Z5332 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨Z3037,(R (R Z7313 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z292,(R (R Z4638 u39 39) u103 103),Z292,Z292⟩,⟨Z1333,(R Z5443 u96 96),Z1333,Z1333⟩,⟨(R Z2240 u108 108),Z6048,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3327,(R (R Z7716 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z534 u12 12),Z4819,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1459 76),Z5556,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u113 Z2506 113),(R Z6580 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩,⟨⟨Z920,(R Z5224 u96 96),Z920,Z920⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5664 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2805,Z6906,Z2805,Z2805⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4450,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1146 u118 118),Z5360,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2041,Z5815,Z2041,Z2041⟩,⟨Z3061,(R Z7495 u116 116),Z3061,Z3061⟩⟩,⟨⟨(R Z348 u103 103),Z4682,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,(R (R (R (R Z7797 u44 44) u104 104) u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z556,Z4842,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5580,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),(R (R Z6656 u116 116) u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3656⟩,⟨⟨Z954,Z5253,Z954,Z954⟩,⟨Z1751,Z5691,Z1751,Z1751⟩,⟨Z2958,(R (R Z6994 u44 44) u108 108),Z2958,Z2958⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4022,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,(R (R Z5285 u39 39) u103 103),Z998,Z998⟩,⟨(R Z1813 u103 103),(R (R (R Z5730 u39 39) u96 96) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2992,Z7096,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z182 76),Z4511,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5389,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R Z2157 u44 44),Z5846,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3182 u64 64),(R (R Z7581 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4777,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1404,Z5501,Z1404,Z1404⟩,⟨(R u109 Z2363 109),(R Z6420 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3500⟩,⟨⟨Z724,(R (R Z4877 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1509 29),Z5614,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2615 113),Z6803,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4250,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1039 u116 116),Z5312,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1848,(R (R Z5761 u39 39) u103 103),Z1848,Z1848⟩,⟨Z3016,(R (R Z7181 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z247,Z4593,Z247,Z247⟩,⟨Z1307,(R (R Z5423 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨(R u128 (R u120 Z3301 120) 128),(R Z7689 u104 104),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨(R u76 Z488 76),Z4800,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1426,Z5531,Z1426,Z1426⟩,⟨(R (R Z2459 u16 16) u64 64),Z6536,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5201,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z5645,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2688 49),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4404,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5340,Z1105,Z1105⟩,⟨Z1940,(R (R Z5791 u39 39) u103 103),Z1940,Z1940⟩,⟨Z3043,(R (R Z7346 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4643 u39 39) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,Z5449,Z1342,Z1342⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,(R (R (R Z7741 u44 44) u104 104) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z539 76),Z4826,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1470 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩,⟨⟨Z927,Z5230,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2908 49),(R (R Z6925 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,(R (R (R Z5365 u39 39) u96 96) u103 103),Z1164,Z1164⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5821 u39 39) u103 103),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7515 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z353,Z4691,Z353,Z353⟩,⟨Z1369,(R (R Z5473 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2328 109),(R Z6280 u119 119),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z593 76),(R Z4850 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),Z5589,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R Z6680 u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩,⟨⟨Z962,(R (R (R Z5260 u39 39) u96 96) u103 103),Z962,Z962⟩,⟨Z1756,Z5705,Z1756,Z1756⟩,⟨Z2965,(R Z7014 u104 104),Z2965,Z2965⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z5290 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1818,(R Z5736 u96 96),Z1818,Z1818⟩,⟨Z2996,(R Z7120 u104 104),Z2996,Z2996⟩⟩,⟨⟨Z190,(R Z4527 u96 96),Z190,Z190⟩,⟨(R u29 Z1260 29),(R (R Z5394 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2171,Z5856,Z2171,Z2171⟩,⟨Z3229,Z7586,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z420 1),Z4784,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1409,Z5508,Z1409,Z1409⟩,⟨(R u45 Z2385 45),(R Z6432 u118 118),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3512⟩,⟨⟨(R u80 Z757 80),(R (R Z4882 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z5618,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2642,(R Z6812 u116 116),Z2642,Z2642⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z5318,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5766 u39 39) u103 103),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3023,(R (R Z7241 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨(R u14 Z258 14),Z4611,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1317,(R Z5432 u96 96),Z1317,Z1317⟩,⟨Z2229,(R (R Z6002 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u128 (R Z3313 u96 96) 128),(R (R Z7698 u44 44) u108 108),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4805 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1441,Z5542,Z1441,Z1441⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6548 u116 116),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3585⟩,⟨⟨Z883,(R Z5211 u96 96),Z883,Z883⟩,⟨(R u93 Z1593 93),(R Z5654 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2743,(R (R (R Z6864 u44 44) u108 108) u118 118),Z2743,Z2743⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4427 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),Z5345,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨Z3047,(R (R (R Z7377 u44 44) u108 108) u116 116),Z3047,Z3047⟩⟩,⟨⟨Z305,Z4651,Z305,Z305⟩,⟨Z1348,(R Z5455 u96 96),Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z6108,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R (R Z7751 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z544 76),Z4831,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1476 29),Z5567,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2518 113),(R (R Z6616 u104 104) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3639⟩,⟨⟨Z932,(R (R Z5239 u39 39) u103 103),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5679,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2934 113),(R Z6953 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4482 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R Z5371 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2056 u56 56),(R (R Z5826 u39 39) u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u128 Z3091 128),Z7519,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z366,Z4722,Z366,Z366⟩,⟨Z1378,Z5480,Z1378,Z1378⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R (R (R (R Z7819 u44 44) u108 108) u116 116) u119 119),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4858 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1497 93),Z5596,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2574 u116 116) u118 118),Z6717,(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,Z3707⟩,⟨⟨Z980,(R Z5266 u96 96),Z980,Z980⟩,⟨Z1761,(R Z5714 u96 96),Z1761,Z1761⟩,⟨Z2976,(R (R Z7019 u44 44) u108 108),Z2976,Z2976⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u24 24),Z5296,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1824,(R Z5745 u96 96),Z1824,Z1824⟩,⟨Z3000,(R (R Z7130 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨(R u1 Z207 1),(R Z4545 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1278,Z5400,Z1278,Z1278⟩,⟨(R Z2183 u108 108),Z5868,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3243 128),(R (R Z7606 u104 104) u116 116),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4789,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5518,Z1413,Z1413⟩,⟨(R u45 Z2398 45),Z6496,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3527⟩,⟨⟨(R u80 Z812 80),Z4901,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1555 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2649 u56 56),Z6830,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5325,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5774,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3032,(R (R (R Z7272 u44 44) u108 108) u116 116),Z3032,Z3032⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4627 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨(R Z2236 u108 108),(R Z6008 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3320,(R (R (R Z7712 u44 44) u108 108) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z512,Z4811,Z512,Z512⟩,⟨Z1448,Z5550,Z1448,Z1448⟩,⟨(R u49 Z2493 49),(R Z6572 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3596⟩,⟨⟨Z901,Z5217,Z901,Z901⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5660 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2757 u56 56),Z6890,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4442,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),(R Z5352 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5806,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3051,(R (R Z7381 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z317,Z4666,Z317,Z317⟩,⟨Z1354,(R Z5462 u96 96),Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3412,(R (R (R Z7777 u44 44) u108 108) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z548 76),(R Z4838 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),Z5574,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6640 u44 44) u108 108) u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3645⟩,⟨⟨Z941,Z5246,Z941,Z941⟩,⟨Z1733,(R (R Z5684 u39 39) u103 103),Z1733,Z1733⟩,⟨Z2947,(R Z6984 u104 104),Z2947,Z2947⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨(R Z1200 u119 119),Z5376,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u109 Z2115 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4730,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R (R Z5485 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6384 u118 118),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3465,(R (R (R Z7825 u44 44) u108 108) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4866,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5601 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),Z6735,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3716⟩,⟨⟨Z985,Z5275,Z985,Z985⟩,⟨(R Z1788 u39 39),(R Z5720 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2984,(R (R Z7046 u44 44) u108 108),Z2984,Z2984⟩,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4018 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,Z5282,Z992,Z992⟩,⟨Z1801,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1801,Z1801⟩,⟨Z2989,Z7084,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z175 76),Z4506,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R Z5382 u39 39) u103 103),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2133,Z5842,Z2133,Z2133⟩,⟨Z3158,(R (R Z7550 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R Z4773 u96 96),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1396,Z5492,Z1396,Z1396⟩,⟨(R u109 Z2357 109),Z6408,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3493,(R (R Z7843 u118 118) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4874,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5609 u39 39) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2589 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4241,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1026 88),Z5306,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1834,(R (R Z5753 u39 39) u103 103),Z1834,Z1834⟩,⟨Z3009,(R (R (R Z7153 u44 44) u108 108) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4559 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5411,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),Z5976,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R (R Z7618 u116 116) u118 118),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨(R u14 Z476 14),Z4797,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1420,Z5526,Z1420,Z1420⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5197 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5633,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2681,Z6837,Z2681,Z2681⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4390 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨Z1934,Z5788,Z1934,Z1934⟩,⟨Z3038,Z7318,Z3038,Z3038⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4639 u39 39) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1335,Z5444,Z1335,Z1335⟩,⟨(R u45 Z2297 45),Z6052,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R (R Z7718 u116 116) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z535 u12 12),Z4823,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1461 u96 96),Z5558,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u113 Z2507 113),(R Z6584 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩,⟨⟨Z923,(R (R Z5227 u39 39) u103 103),Z923,Z923⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5665,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2809 u56 56),Z6907,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5362,Z1148,Z1148⟩,⟨Z2043,(R (R Z5817 u39 39) u103 103),Z2043,Z2043⟩,⟨Z3067,(R Z7496 u118 118),Z3067,Z3067⟩⟩,⟨⟨(R Z349 u103 103),Z4683,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,Z5470,Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R (R (R (R Z7798 u44 44) u104 104) u108 108) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z557,Z4846,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5586,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),(R (R Z6660 u116 116) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3661⟩,⟨⟨Z958,Z5255,Z958,Z958⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨Z2959,(R (R Z7002 u44 44) u108 108),Z2959,Z2959⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R Z5286 u39 39) u103 103),Z999,Z999⟩,⟨(R Z1814 u103 103),(R (R (R Z5731 u39 39) u96 96) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2993,(R (R Z7100 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R Z5390 u39 39) u103 103),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R Z2158 u44 44),Z5850,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3183,(R Z7582 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4781,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1406,Z5502,Z1406,Z1406⟩,⟨(R Z2381 u78 78),(R (R Z6424 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3503⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4878 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5615,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4282 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z5315,Z1042,Z1042⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5762 u39 39) u103 103),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z3018,(R (R Z7208 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z249 14),Z4597,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1309,Z5426,Z1309,Z1309⟩,⟨(R Z2210 u44 44),Z5992,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z3302 128),(R (R Z7690 u44 44) u108 108),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4802 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1428,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1428,Z1428⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6542 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5203,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5646,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2694 49),(R (R Z6857 u104 104) u116 116),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4411,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5341 u96 96),Z1114,Z1114⟩,⟨Z1943,(R (R Z5793 u39 39) u103 103),Z1943,Z1943⟩,⟨Z3044,(R (R Z7355 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4646 u39 39) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,Z5451,Z1343,Z1343⟩,⟨(R u45 Z2303 45),(R Z6080 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3341,(R (R (R Z7748 u44 44) u108 108) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z541 76),(R Z4827 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1472 29),(R (R Z5563 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩,⟨⟨Z929,Z5233,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5671,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2921 113),Z6946,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z5366 u96 96),Z1167,Z1167⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5822 u39 39) u103 103),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u128 Z3079 128),(R Z7516 u116 116),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z354,Z4697,Z354,Z354⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨Z2329,Z6288,Z2329,Z2329⟩,⟨Z3454,(R (R Z7805 u104 104) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z4851 u39 39) u96 96) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),(R Z6692 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3689⟩,⟨⟨Z967,(R Z5261 u96 96),Z967,Z967⟩,⟨Z1758,(R Z5708 u96 96),Z1758,Z1758⟩,⟨Z2967,(R (R (R Z7016 u44 44) u108 108) u116 116),Z2967,Z2967⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z5291 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1819,(R Z5737 u96 96),Z1819,Z1819⟩,⟨Z2997,(R (R Z7121 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z194,(R Z4529 u96 96),Z194,Z194⟩,⟨(R u29 Z1261 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2179,Z5861,Z2179,Z2179⟩,⟨(R Z3233 u64 64),(R (R Z7590 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4786,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5513 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2386 45),(R Z6436 u119 119),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3517⟩,⟨⟨Z776,Z4886,Z776,Z776⟩,⟨(R (R Z1552 u78 78) u96 96),Z5620,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2643,(R Z6813 u118 118),Z2643,Z2643⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4338 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z5320,Z1065,Z1065⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z5767 u39 39) u103 103),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z3028,(R (R Z7250 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4621 u39 39) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1321,Z5434,Z1321,Z1321⟩,⟨Z2230,(R (R Z6003 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3317,(R Z7699 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z501 76),Z4806,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R (R Z5543 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2490 49),(R Z6556 u119 119),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩,⟨⟨Z894,Z5213,Z894,Z894⟩,⟨(R u93 Z1594 93),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2752,(R (R Z6869 u116 116) u118 118),Z2752,Z2752⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4434,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z5347,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨Z3048,(R (R (R Z7378 u44 44) u108 108) u118 118),Z3048,Z3048⟩⟩,⟨⟨Z306,Z4654,Z306,Z306⟩,⟨Z1351,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2314 109),Z6116,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R (R Z7752 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u76 Z545 76),Z4835,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1477 29),Z5569,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z6630 u44 44) u108 108) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3641⟩,⟨⟨Z933,Z5240,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5680 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2939 113),Z6956,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4483 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1177 88),(R Z5372 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2083,(R (R Z5827 u39 39) u103 103),Z2083,Z2083⟩,⟨(R (R Z3102 u108 108) u116 116),Z7520,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4723,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1380,(R (R Z5481 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6368,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3460,(R (R (R Z7820 u44 44) u108 108) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z605 76),Z4859,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),(R Z5598 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,Z6720,Z2575,Z2575⟩,Z3708⟩,⟨⟨Z981,(R Z5267 u96 96),Z981,Z981⟩,⟨Z1762,(R Z5716 u96 96),Z1762,Z1762⟩,⟨Z2978,(R (R Z7020 u44 44) u108 108),Z2978,Z2978⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1016 88),Z5298,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1825,(R Z5746 u96 96),Z1825,Z1825⟩,⟨Z3003,(R (R Z7138 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z221 65),(R Z4550 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5401,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),Z5872,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3263 u119 119),(R (R (R Z7612 u44 44) u108 108) u116 116),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z455,Z4790,Z455,Z455⟩,⟨Z1414,Z5520,Z1414,Z1414⟩,⟨(R u109 Z2409 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4902,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2650 u56 56),(R Z6831 u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5326,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z5780,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3033,(R (R (R Z7273 u44 44) u108 108) u118 118),Z3033,Z3033⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4629 u39 39) u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1328,Z5440,Z1328,Z1328⟩,⟨(R Z2237 u108 108),(R Z6012 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3321,(R (R (R Z7713 u44 44) u108 108) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z525,Z4812,Z525,Z525⟩,⟨(R u76 Z1449 76),(R (R Z5551 u39 39) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2497 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3613⟩,⟨⟨Z906,Z5219,Z906,Z906⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5661 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2758 u56 56),(R (R Z6894 u44 44) u108 108),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4443,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1132 88),Z5353,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5808,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3052,(R Z7389 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z340,Z4670,Z340,Z340⟩,⟨Z1355,(R Z5463 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2319 109),(R Z6148 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,(R (R (R Z7778 u44 44) u108 108) u119 119),Z3413,Z3413⟩⟩,⟨⟨Z550,Z4839,Z550,Z550⟩,⟨(R u93 Z1486 93),Z5576,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),(R (R Z6643 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩,⟨⟨Z943,(R Z5247 u96 96),Z943,Z943⟩,⟨Z1735,(R (R Z5685 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2952,(R (R Z6985 u44 44) u108 108),Z2952,Z2952⟩,Z3874⟩⟩,⟨⟨⟨Z160,Z4491,Z160,Z160⟩,⟨(R u88 Z1228 88),Z5377,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2116 109),(R (R Z5835 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7546 u44 44) u108 108) u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z380,Z4768,Z380,Z380⟩,⟨Z1384,(R (R Z5486 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u45 Z2337 45),(R Z6388 u119 119),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,(R (R (R Z7827 u44 44) u108 108) u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4867,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5603 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),Z6737,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3718⟩,⟨⟨Z986,(R (R Z5277 u39 39) u103 103),Z986,Z986⟩,⟨Z1789,(R Z5722 u96 96),Z1789,Z1789⟩,⟨Z2985,Z7055,Z2985,Z2985⟩,Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26837 ok26837)
