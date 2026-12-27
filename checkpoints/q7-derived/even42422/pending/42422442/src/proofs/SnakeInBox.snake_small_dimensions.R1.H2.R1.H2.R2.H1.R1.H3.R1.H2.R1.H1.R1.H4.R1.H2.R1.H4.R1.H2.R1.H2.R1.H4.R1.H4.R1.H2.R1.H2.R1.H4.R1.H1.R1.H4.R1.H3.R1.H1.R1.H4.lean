import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s43827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 8707755005684329529380) (lf 57349)) (node (lf 103915460010125) (lf 10939531328) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 963869282075672628) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 138005085356148) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2751537159) (lf 3342661) (lf 129749620490288) (lf 2751537159)) (node (lf 11363464594523139899412) (lf 1144052852273938499) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038939215052822) (lf 918844280247222336) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363561) (lf 1130538762775740532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675913) (lf 3309943) (lf 9076861052532334362712) (lf 1543675913)) (node (lf 2056381) (lf 9372080988917983051816) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1080981565830070358) (lf 876645) (lf 876645)) (node (lf 140204444672231) (lf 1107962482066325516) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6715398561535624495238) (lf 1135001675037114412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 9372062976718496792620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 17181925390) (lf 16040911047) (lf 16040911047)) (node (lf 141304224653533) (lf 1098959680723877908) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1138823) (lf 3309861) (lf 9076843009546522525732) (lf 1138823)) (node (lf 34637904994319) (lf 109957605818435) (lf 34637904994319) (lf 34637904994319)) (node (lf 1654982) (lf 9298077846437966217268) (lf 1654982) (lf 1654982)) (node (lf 9298240007368016167084) (lf 1130538759554515012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 3293523) (lf 140753461166128) (lf 1155085)) (node (lf 9002839869819446395028) (lf 783718700582027304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1135024762163740736) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 828753600028393480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 303139) (lf 3408255) (lf 303139) (lf 303139)) (node (lf 499757) (lf 7896017206044386557996) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 9298276037806919712880) (lf 1925349) (lf 1925349)) (node (lf 9372058511608756486326) (lf 891802890870751246) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10920688686960707141640) (lf 1080959575597277230) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1646665) (lf 8855256906177794457646) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 137998776270870) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304358953151) (lf 747680004737122326) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 972878685722574886) (lf 2483200005)) (node (lf 1071961176664260774) (lf 1080976073842098252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 900819985864589366) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 140750776918086) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 148437156880394) (lf 3539297) (lf 140751985377368) (lf 148437156880394)) (node (lf 101717107859607) (lf 900812289283194920) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 9298077857433082495048) (lf 778323) (lf 778323)) (node (lf 16980582645) (lf 8560172030501967134728) (lf 16980582645) (lf 16980582645))) (node (node (lf 95119098552453) (lf 918841537642201128) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 963864884029161516) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1130533257969762312) (lf 7315693637) (lf 7315693637)) (node (lf 136905775456473) (lf 5369102350) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1044928033423917192) (lf 963869287243235380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 137999849750566) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304157634800) (lf 8781397866791225835556) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 107764488110128) (lf 2617319431)) (node (lf 3691421747) (lf 131948912312387) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 9150503894947532996662) (lf 16443285653) (lf 16443285653)) (node (lf 62129856946257) (lf 1130537661385048152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 434197) (lf 3244399) (lf 8560262136579375169606) (lf 434197)) (node (lf 101717040857256) (lf 918826689403387944) (lf 101717040857256) (lf 101717040857256)) (node (lf 761933) (lf 9372081006510169096264) (lf 761933) (lf 761933)) (node (lf 69827109511223) (lf 6125057699778824273932) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239321546759) (lf 810742501865848876) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663171) (lf 9150503889449974857772) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130537656284774412) (lf 1892455) (lf 1892455)) (node (lf 9187586568371679461560) (lf 1108015258624950286) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 24741897609229) (lf 100066497658934) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 1144009971320225838) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 16844980272) (lf 16040943787) (lf 16040943787)) (node (lf 3383707) (lf 891813892295540772) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3490073) (lf 972867685371740196) (lf 548869)) (node (lf 846771849111306380) (lf 136350381572160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 1135006070465888308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 891820486613844036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004103) (lf 3260743) (lf 17180524592) (lf 13490004103)) (node (lf 99517816152213) (lf 7379472340983537303592) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1117002666804314176) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 747672307484442632) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153933104447496) (lf 3539321) (lf 9076870070726705397868) (lf 153933104447496)) (node (lf 1466539) (lf 7379481350381815316524) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 9150666042126304673878) (lf 876647) (lf 876647)) (node (lf 136905775440055) (lf 140746884251660) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8486322024707295297670) (lf 810743601377476654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 7527082325669036064814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 137998641790996) (lf 15503777959) (lf 15503777959)) (node (lf 9445872513900345131196) (lf 6125057705276382412822) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3227943) (lf 1153055656032239652) (lf 1204363)) (node (lf 34637770711055) (lf 1117002669690388552) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395977) (lf 9150548929844295155764) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 138001997496390) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167489029) (lf 3539287) (lf 107764488208452) (lf 5167489029)) (node (lf 30239992635415) (lf 9371729708147047514152) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 138546787385408) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 1153012773199069192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1351843) (lf 3539327) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1130480481410842632) (lf 1990887) (lf 1990887)) (node (lf 66528440295513) (lf 1062939679260966926) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 101716168335525) (lf 1135002771931029550) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 900815587818078254) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 137999715532836) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 1153061709118619838) (lf 972859988790083606) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 1044926379995037734) (lf 10000343173)) (node (lf 35737416622121) (lf 1135019264605519939) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352197) (lf 1080963973643763766) (lf 14564352197) (lf 14564352197)) (node (lf 140203907735727) (lf 138004279394384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 3309923) (lf 140753998643318) (lf 1204243)) (node (lf 135801968418967) (lf 1080956277062369320) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 9150548940839411433544) (lf 1810643) (lf 1810643)) (node (lf 16712114357) (lf 8560181037701221892104) (lf 16712114357) (lf 16712114357))) (node (node (lf 125905424130181) (lf 1080956277062172707) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187619047702576) (lf 1135001672419377196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 140754333794312) (lf 6778560549) (lf 6778560549)) (node (lf 141303956283609) (lf 17180262414) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1400875) (lf 98962489499700) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 8855355985369596788782) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 137999850012710) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 101166076002340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 127555697705008) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 138549404860512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098997070428668052) (lf 8855401025763917086774) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129856716849) (lf 140754334449752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 3408241) (lf 1044953867785797712) (lf 1237015)) (node (lf 136351858458792) (lf 9371864816135868874792) (lf 136351858458792) (lf 136351858458792)) (node (lf 16980353229) (lf 9298122895628379537484) (lf 16980353229) (lf 16980353229)) (node (lf 69826975260727) (lf 7305649320498383061004) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88859811120685952419553314) (lf 900814494413422636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953832472922519257092) (lf 8855401020266358947884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 137999849668622) (lf 7047274535) (lf 7047274535)) (node (lf 2072827) (lf 738671705970737172) (lf 2072827) (lf 2072827))) (node (node (lf 59926672416805) (lf 1116992774085738550) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 9298276001523035996206) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 138004682096688) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260681) (lf 140749837729828) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3440925) (lf 1098968476817162276) (lf 286731)) (node (lf 8707709974640019669132) (lf 139646432968739) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8855337974269622157364) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1130522266879852612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 900812293645844612) (lf 3457353) (lf 140751984590896) (lf 900812293645844612)) (node (lf 101716973625493) (lf 8855211866882985787432) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 112156629106752) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 666607514862911496) (lf 7986913395) (lf 7986913395))) (node (node (lf 156134677839884) (lf 3391869) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548349) (lf 8855220876281263800364) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 9372062999808240975958) (lf 942187) (lf 942187)) (node (lf 140204310323415) (lf 101165002031118) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241189) (lf 900815587818102830) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430052551) (lf 9150395804158429397038) (lf 14430052551) (lf 14430052551)) (node (lf 62129454227529) (lf 1130512368053829652) (lf 62129454227529) (lf 62129454227529)) (node (lf 2089087) (lf 7305649325995941199894) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3506473) (lf 972868784883105830) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 963882476215304227) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271052884082760) (lf 1116991671688233012) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 1130531063107223622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472331) (lf 3490139) (lf 140750777417798) (lf 13758472331)) (node (lf 11437512784544503578662) (lf 810740298346299432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384969) (lf 1144046255204073536) (lf 14564384969) (lf 14564384969)) (node (lf 13724936103172250566708) (lf 140746615554056) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1351717) (lf 783718705078321192) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 7896026213243641315372) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 137997836484616) (lf 1990819) (lf 1990819)) (node (lf 1693419988264484952) (lf 140748494503950) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 128105521160359) (lf 819754099167117364) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 1080959575597252654) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 137999715794980) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304359002353) (lf 747687701318516772) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 8560262118987189125158) (lf 11074117765)) (node (lf 62125695672361) (lf 1080981565829988419) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832836805) (lf 900819987475267638) (lf 14832836805) (lf 14832836805)) (node (lf 16040943791) (lf 138005219033168) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3228009) (lf 1153030369411907652) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 7527172394363048755240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1117002666804510792) (lf 2056403) (lf 2056403)) (node (lf 16443547829) (lf 8560262102494514708488) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641602578041397330052) (lf 1116999921246863400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028272) (lf 900814489917128748) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 137998104920076) (lf 15638241445) (lf 15638241445)) (node (lf 136905641107641) (lf 972885277557686286) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11611234443) (lf 1135006070465912884) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 963865984212058158) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579047833768) (lf 1130534359494672422) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3318163) (lf 972867685371478052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 135252279214128) (lf 10134560903)) (node (lf 12282388627) (lf 1117024657037197379) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 1080963973644025910) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129454063665) (lf 140754334580840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832446984211) (lf 3195253) (lf 1108004263508508752) (lf 47832446984211)) (node (lf 1007677) (lf 9298122875837170237480) (lf 1007677) (lf 1007677)) (node (lf 53332690018385) (lf 1135019264605683788) (lf 53332690018385) (lf 53332690018385)) (node (lf 69826975031351) (lf 8781388846397831544844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100617059377319) (lf 963864889196724268) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758963909) (lf 1080958476085887020) (lf 13758963909) (lf 13758963909)) (node (lf 7986798663) (lf 138001997414414) (lf 7986798663) (lf 7986798663)) (node (lf 2072701) (lf 738671708118220820) (lf 2072701) (lf 2072701))) (node (node (lf 90673421238059478307651620) (lf 1144014369366499382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 7527091336166825705524) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 138001864130628) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195149) (lf 8560172045895129923620) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 8781623046772594769956) (lf 1138821)) (node (lf 26941189349391) (lf 918844280247222339) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 7896125296833490157620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 3178833) (lf 140753058463792) (lf 11476770955)) (node (lf 134702322458773) (lf 783718698434543656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 1144026463994478656) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577880275) (lf 738665111048454152) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734794252) (lf 3506557) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389140541) (lf 6715425585324827770924) (lf 8389140541) (lf 8389140541)) (node (lf 942115) (lf 1144046255204073568) (lf 942115) (lf 942115)) (node (lf 9372063017957968363702) (lf 747687700647411726) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26940786647049) (lf 963865983540813870) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909063) (lf 7379517380278345973806) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 1130494776001740822) (lf 66528037642281) (lf 66528037642281)) (node (lf 14093884496544902398014) (lf 8781388851895389683734) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 1098969576328527910) (lf 4630585349)) (node (lf 1071961176664260774) (lf 112156629106755) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7718232147) (lf 9298239976024551850036) (lf 7718232147) (lf 7718232147)) (node (lf 13503521126143666995246) (lf 1098987168984891462) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891447050372) (lf 3440993) (lf 17181376592) (lf 918828891447050372)) (node (lf 93696104730988573316399126) (lf 819747495453573160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136354006221000) (lf 7896125307828606435400) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980549875) (lf 1107986672530669576) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274378863047984037892) (lf 900812289282998307) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 9297978762848117375020) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 1130512367248523272) (lf 7852597349) (lf 7852597349)) (node (lf 136905775554745) (lf 972868784883023886) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128104447385737) (lf 900818892459933748) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 7527172397661583638574) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1130534359360454692) (lf 132506789388457) (lf 132506789388457)) (node (lf 1157564759124410608) (lf 747687703466000420) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 1153049059096592422) (lf 13221798021)) (node (lf 11216124826914795126824) (lf 1144031964036055126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14564237461) (lf 9371846809433940754486) (lf 14564237461) (lf 14564237461)) (node (lf 17114718383) (lf 1130533263338471512) (lf 17114718383) (lf 17114718383))) (node (node (lf 945853788350218387) (lf 3244397) (lf 1153049061109858372) (lf 945853788350218387)) (node (lf 101717107974313) (lf 9150485872852442087464) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321741) (lf 9298239987019668127816) (lf 6510321741) (lf 6510321741)) (node (lf 66528440377431) (lf 738667307118739468) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 8412526040113556504708) (lf 1144006672785104936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9371846803936382615596) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 137998105182220) (lf 16443547845) (lf 16443547845)) (node (lf 136904835801273) (lf 17180524558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8633859947400709554314) (lf 100060054945846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 9371909855430677545006) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 12349038640) (lf 16040960235) (lf 16040960235)) (node (lf 3449251) (lf 1098968476816900132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 108857020432432) (lf 13355901063)) (node (lf 1482805) (lf 1135043456478969976) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 9150666024534118629430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488242360368) (lf 140754334613612) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159239) (lf 3342709) (lf 1071986461069115472) (lf 12282159239)) (node (lf 11585104751533025017898) (lf 1134999473396383784) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1585320401457348688) (lf 9372026965513663807564) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113038991888536552793096246) (lf 101164465389580) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127005875314855) (lf 107213927219244) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490495621) (lf 9150666019036560490540) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 138004547862542) (lf 16577798375) (lf 16577798375)) (node (lf 114852565098911132447113276) (lf 101165002260500) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90673421238059478307602444) (lf 112161125400640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9297978767246163886132) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 138003206307928) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211535) (lf 1153029267752779812) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 9002902910864219226148) (lf 90117)) (node (lf 130304812884133) (lf 6442999872) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 98962489475124) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 138005219573878) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 4899282953) (lf 3162439) (lf 130849266335792) (lf 4899282953)) (node (lf 11363716799950764785684) (lf 6420241649148895789096) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441748167) (lf 963880277192015936) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419347177) (lf 140753863925876) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972877333) (lf 3342711) (lf 1153051261475323992) (lf 5972877333)) (node (lf 1564851) (lf 6641611587432091074604) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 1117010363385905238) (lf 942181) (lf 942181)) (node (lf 140204444672215) (lf 140746883989516) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8486322024707362447522) (lf 1135001672419401772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130493676355878932) (lf 16040911015) (lf 16040911015)) (node (lf 141304224653501) (lf 140747420860436) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204359) (lf 3326245) (lf 1153049058962374692) (lf 1204359)) (node (lf 61026184060943) (lf 1080973872671359048) (lf 61026184060943) (lf 61026184060943)) (node (lf 1949898) (lf 9371864822732938641460) (lf 1949898) (lf 1949898)) (node (lf 8855504637150434525356) (lf 140750642700356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3020005387) (lf 3359063) (lf 140753863868464) (lf 3020005387)) (node (lf 9002857884217955877012) (lf 8855220874082240544808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1144031961552699456) (lf 6510288983) (lf 6510288983)) (node (lf 68727329415221) (lf 747672310303211528) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 3441023) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 810742497369554988) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 9372063014101892137072) (lf 1990885) (lf 1990885)) (node (lf 2039929) (lf 90165322481678) (lf 2039929) (lf 2039929))) (node (node (lf 10920940892388331929636) (lf 1116988376039227438) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535120453701) (lf 9150404811357684154414) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 1130531059885998102) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 1044936279760633894) (lf 4630683653)) (node (lf 26941189365801) (lf 1117004868713644108) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309215443) (lf 918834384642506806) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 140754334302278) (lf 16175194343) (lf 16175194343))) (node (node (lf 148437156880390) (lf 3162467) (lf 1108015263054217324) (lf 148437156880390)) (node (lf 135802102669479) (lf 918826688061112360) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 9371864833728054919240) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 1153029265873731592) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125905692598437) (lf 963862690173468712) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564847) (lf 94564442964012) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1130534357481406472) (lf 7315693605) (lf 7315693605)) (node (lf 136905775456441) (lf 118753161773070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8560118005452542083208) (lf 963869282075697204) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 9371846805035894243374) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803241) (lf 138001058676774) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162371) (lf 9002758795676143108132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 108863999754288) (lf 4764803079)) (node (lf 3557187603) (lf 136350381572192) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269854691524) (lf 9298077847537477845046) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856946225) (lf 1108004263844298840) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147925139) (lf 3285391) (lf 1153040265150922822) (lf 12147925139)) (node (lf 136351858475188) (lf 8855355982071061905448) (lf 136351858475188) (lf 136351858475188)) (node (lf 1024093) (lf 963882476886474828) (lf 1024093) (lf 1024093)) (node (lf 66528440279127) (lf 738667307924226060) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 30239724199943) (lf 819749701120606252) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 140754333827084) (lf 7449944167) (lf 7449944167)) (node (lf 2056315) (lf 140753461166094) (lf 2056315) (lf 2056315))) (node (node (lf 59926403964941) (lf 100062001127478) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 9150666020136072118318) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224444023324234301610) (lf 138003205521456) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178761) (lf 101166076264484) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3522841) (lf 1044925280483409956) (lf 90119)) (node (lf 1062952877763674276) (lf 136347495456832) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 1144013269854847028) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 1130512371275055172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342520453) (lf 3293511) (lf 1044953867785797680) (lf 11342520453)) (node (lf 103916265447589) (lf 7527046293573482151976) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1135017065582231616) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663541484) (lf 74770012028936) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 153937533648916) (lf 3187075) (lf 9076897092324469669996) (lf 153937533648916)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 9298239994716249522262) (lf 942183) (lf 942183)) (node (lf 136905775308983) (lf 1153040261258608652) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1384489) (lf 819750800632234030) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 7896017207143898185774) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 101165002874900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445872513900345000124) (lf 738672805482364950) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3309863) (lf 101166210220070) (lf 1335435)) (node (lf 61026049777679) (lf 1135017065582231619) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418185) (lf 9298122882434240004148) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 972886379418288198) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 3277145) (lf 972885284000301124) (lf 5167751181)) (node (lf 65424633258023) (lf 810740296198815784) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967257) (lf 139646433230912) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250681396) (lf 101164196954120) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1368227) (lf 10939293760) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 137997836206088) (lf 1892515) (lf 1892515)) (node (lf 66528306077785) (lf 1071946878649925646) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 92919941079177) (lf 1144009971319816227) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852103) (lf 918829986595995694) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905372803303) (lf 138001058660388) (lf 136905372803303) (lf 136905372803303)) (node (lf 1153061709118554302) (lf 140747555078166) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 1071947978161913894) (lf 11074084997)) (node (lf 62125695688745) (lf 1144026463994478659) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564352149) (lf 1116992771199598646) (lf 14564352149) (lf 14564352149)) (node (lf 16175194287) (lf 138004547862608) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 3342691) (lf 891820483728162884) (lf 1543675923)) (node (lf 135801968320663) (lf 1116985074618204200) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 9298122893429356281928) (lf 1810635) (lf 1810635)) (node (lf 16980549861) (lf 1153030365385375752) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499013) (lf 1080956280485314600) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 1144008871808335916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 1130484879725854732) (lf 15906709733) (lf 15906709733)) (node (lf 141303956283577) (lf 12348686350) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154485291) (lf 1080962877555081268) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 9150503890549486485550) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 1130522264866586662) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227907) (lf 882795691481890852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 129754720993328) (lf 2617434119)) (node (lf 12282405043) (lf 138546787385411) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269451923604) (lf 9150548930943806783542) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129722695761) (lf 1130533264412213352) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659603) (lf 3457393) (lf 1062968266563715152) (lf 5838659603)) (node (lf 516157) (lf 963862685677174824) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 9371909871923351961676) (lf 6510338135) (lf 6510338135)) (node (lf 65428660084791) (lf 738667310071709708) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88859811084653856798556166) (lf 900814488306475052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9150548925446248644652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 16844718094) (lf 7986864231) (lf 7986864231)) (node (lf 2089211) (lf 828752501322055700) (lf 2089211) (lf 2089211))) (node (node (lf 59926672416781) (lf 1116992771199623222) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296242312) (lf 9372062977818008420398) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478765) (lf 138005084799024) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293449) (lf 7305793448880598712356) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3473693) (lf 1107975676206120996) (lf 548875)) (node (lf 1062952877763625100) (lf 139648916504640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 9150485879449511854132) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 1044942873944719428) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1138699) (lf 3391821) (lf 1062977062656868400) (lf 1138699)) (node (lf 134702591025317) (lf 9371720700947792756776) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068102) (lf 1080976068271767616) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852679219) (lf 675614714117668872) (lf 7852679219) (lf 7852679219))) (node (node (lf 156136825323532) (lf 3416479) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362575925) (lf 9150368781461153497132) (lf 4362575925) (lf 4362575925)) (node (lf 876611) (lf 9372081014206750490710) (lf 876611) (lf 876611)) (node (lf 140204310323383) (lf 738672804676943886) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 26940786663433) (lf 918829992434565166) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 9297969756748374245422) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 137998642053140) (lf 66527500738633) (lf 66527500738633)) (node (lf 69826975227999) (lf 738672807629848598) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 872488965) (lf 3260715) (lf 1044926379994775590) (lf 872488965)) (node (lf 131403384971431) (lf 963882476215304259) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756680) (lf 1135006070466150452) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826438324271) (lf 1130533262130511942) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988677) (lf 3318163) (lf 118759604551760) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 8855247895680004816936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885015) (lf 1135043453861691456) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028083) (lf 972878683709308936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29140078370853) (lf 810740302842593320) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 819749696624312364) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 138001058430984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1693419988130267224) (lf 91262686642190) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 128104447402121) (lf 819754092724666420) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 1116988373153087534) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915945) (lf 1130522264732368932) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304358969585) (lf 828753601907441700) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8781623047872106397734) (lf 13221601413)) (node (lf 62126769446957) (lf 1117010363385823299) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443482329) (lf 8855337975369133785142) (lf 16443482329) (lf 16443482329)) (node (lf 17114718439) (lf 17181925456) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 3309929) (lf 1044942872669454404) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7896107275837910876200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1135017065582428232) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513076) (lf 1153040260990173192) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113757855906) (lf 1134999476013858856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223011888) (lf 8855337969871575646252) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 138001058463756) (lf 16443613413) (lf 16443613413)) (node (lf 141303956185305) (lf 118753162035214) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15772000427) (lf 1144013272338382900) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 8855401021365870575662) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052578913616040) (lf 1130537658029604902) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326211) (lf 1044925280483147812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 17181376560) (lf 11208302727)) (node (lf 16308953267) (lf 1135039058432458864) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1116992771199860790) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 1130534364192292972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 3228021) (lf 140751984590928) (lf 10256777044238822162438)) (node (lf 516147) (lf 9371909852132142661672) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1144026463994642508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 65427854778423) (lf 9002749775282748817420) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 96218610196615) (lf 963864884029186092) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 1116987273641721900) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 16844980238) (lf 7986798631) (lf 7986798631)) (node (lf 68727329366109) (lf 8560027921910960783380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 90673421184014633310388236) (lf 109962102112320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 7896026217641687826484) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 138001998348358) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244301) (lf 8781532974780047196196) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 9076770951952484466724) (lf 1204357)) (node (lf 61026184060971) (lf 963880282359513160) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097415308) (lf 918833286473154612) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307497500845) (lf 1098986069473263684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 3211601) (lf 1071986461069115440) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 7379481348182792060968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 117654187327552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 7969732104954111623176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1564823) (lf 3539325) (lf 1564823) (lf 1564823)) (node (lf 4094074925) (lf 810742495222071340) (lf 4094074925) (lf 4094074925)) (node (lf 548899) (lf 1135043453861691488) (lf 548899) (lf 548899)) (node (lf 9372063017957968232630) (lf 90163174998030) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 57727649128485) (lf 95668451147822) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430036103) (lf 7527091332868290822190) (lf 14430036103) (lf 14430036103)) (node (lf 62129453998121) (lf 137998776008726) (lf 62129453998121) (lf 62129453998121)) (node (lf 14093884496544365527102) (lf 9002749780780306956310) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1107976775717486630) (lf 1409392645)) (node (lf 130853629149350) (lf 112163273048140) (lf 130853629149350) (lf 130853629149350)) (node (lf 12470512451469747699730) (lf 9372026952319524274228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203907735787) (lf 1130537660177088582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215997189164187654) (lf 3473761) (lf 1062968271664152664) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 7379517376979811090472) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 918844281589432392) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 140749837500424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414891845003001860) (lf 900812295390167080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 9371765739143089799212) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 137997836746760) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300009) (lf 1044926379994693646) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 128105521160329) (lf 918833290969448500) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 7896107279136445759534) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 1130537657895387172) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304291885304) (lf 7969741127546529169444) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9076861025044543668262) (lf 1105927)) (node (lf 11216124835161333678120) (lf 1144031961552699459) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443449493) (lf 7896125297933001785398) (lf 16443449493) (lf 16443449493)) (node (lf 9372026984762366017710) (lf 1071975466825269336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 3309933) (lf 9076861041537218084932) (lf 1220629)) (node (lf 136901614297269) (lf 9298059825442386935848) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389402717) (lf 9372026963314640552008) (lf 8389402717) (lf 8389402717)) (node (lf 66528440377399) (lf 6051198665889813790732) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368103) (lf 1144021519011135528) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130531059214909452) (lf 16443547813) (lf 16443547813)) (node (lf 9445854497302812360920) (lf 1044953867785797646) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1417261) (lf 900819991971561526) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1080959575597514798) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 16845832240) (lf 15906726091) (lf 15906726091)) (node (lf 3482023) (lf 1107975676205858852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 140750776483888) (lf 13356032135)) (node (lf 29140480991253) (lf 1135043453861691459) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 9372026953419035902006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13577312604388730732592) (lf 1130537662861443182) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429642887) (lf 3162487) (lf 1108015258624950352) (lf 14429642887)) (node (lf 1564861) (lf 1144006672785342504) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 9298276018015710412876) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204444672243) (lf 972854491231944716) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127004935774343) (lf 1080958479508570156) (lf 127004935774343) (lf 127004935774343)) (node (lf 15369609413) (lf 9298239971626505338924) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 138004682096654) (lf 15638257863) (lf 15638257863)) (node (lf 141304224719085) (lf 972858889278455828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95119232770189) (lf 112155286855744) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 9371765743541136310324) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 138004280049768) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3244303) (lf 891802891542118436) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 9076689887159191650340) (lf 155653)) (node (lf 130303739076749) (lf 131952334995520) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1080962874132135988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 17181376635) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 134148203872304) (lf 9740205152082650513412)) (node (lf 101716973740197) (lf 6641602578033813061672) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 109957605818432) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153054011731837160) (lf 140754334679156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972877321) (lf 3424633) (lf 8781713156148537688168) (lf 5972877321)) (node (lf 1564843) (lf 6715398563727063498796) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 1135024762163822678) (lf 827459) (lf 827459)) (node (lf 140204444672183) (lf 140749837533196) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8486285992611741450374) (lf 1144008874291871788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687883271) (lf 6715425586424339398702) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 1130494775867523092) (lf 16577781959) (lf 16577781959)) (node (lf 141304224522429) (lf 140749837598740) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335431) (lf 3162407) (lf 9076861023945032040484) (lf 1335431)) (node (lf 25841409253391) (lf 1080973869248479299) (lf 25841409253391) (lf 25841409253391)) (node (lf 1949894) (lf 963869282746941492) (lf 1949894) (lf 1949894)) (node (lf 9298240007368015970476) (lf 140754334285892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5167489035) (lf 3424599) (lf 140753998102576) (lf 5167489035)) (node (lf 9002857885867424645268) (lf 9150368779262130241576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 131948912312384) (lf 5973401673) (lf 5973401673)) (node (lf 68727597867109) (lf 7969741112153366380552) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 352291) (lf 3473791) (lf 352291) (lf 352291)) (node (lf 1024061) (lf 8855247897879028072492) (lf 1024061) (lf 1024061)) (node (lf 1876131) (lf 9372081028500401651824) (lf 1876131) (lf 1876131)) (node (lf 66528440393833) (lf 972867685371379726) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10920940888539839889416) (lf 1116988373153112110) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48933166964805) (lf 9297978763947629002798) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751456828358694338600) (lf 140754333909014) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 1153061709118619886) (lf 7969741119849947774998) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 140749837746214) (lf 4630814725)) (node (lf 35737416622125) (lf 1117004865827602499) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 963870381587300406) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 118755510911056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155209) (lf 3195235) (lf 140753327554668) (lf 1155209)) (node (lf 135802102669463) (lf 963862685005905960) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 963880277863219272) (lf 680011) (lf 680011)) (node (lf 16712114405) (lf 891787498379329544) (lf 16712114405) (lf 16712114405))) (node (node (lf 99517145063557) (lf 92369916264488) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 1080958476085624876) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1130537656016338952) (lf 7852564549) (lf 7852564549)) (node (lf 136905775325369) (lf 127550328537102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1044936279962468488) (lf 98962489376803) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 7896125293534955274286) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 1130511269750145062) (lf 132506789159081) (lf 132506789159081)) (node (lf 3187075) (lf 9076545771971115532324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 12348686384) (lf 1543626759)) (node (lf 3691405331) (lf 136347495694403) (lf 3691405331) (lf 3691405331)) (node (lf 990910679371776148) (lf 9371864823832450269238) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129856913489) (lf 1130538760896692312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147925125) (lf 3309935) (lf 1153049061244076102) (lf 12147925125)) (node (lf 1116994424628740264) (lf 9150503887250951602216) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810637) (lf 8855401037858544992332) (lf 1810637) (lf 1810637)) (node (lf 66528440148023) (lf 828752500785184780) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540203047) (lf 94562295316515) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 137998775795726) (lf 7986815079) (lf 7986815079)) (node (lf 1024123) (lf 675621311187435540) (lf 1024123) (lf 1024123))) (node (node (lf 33538393350181) (lf 1080963977066709046) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044945627757707400) (lf 9298239972726016966702) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 138004279394352) (lf 1941613) (lf 1941613)) (node (lf 3211529) (lf 972878685588357156) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3375389) (lf 1062939679261327396) (lf 286727)) (node (lf 1062944631225090188) (lf 138549404860480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 7527172400960118521908) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 138001863278660) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490004101) (lf 3342663) (lf 1062968266563715120) (lf 13490004101)) (node (lf 103916265447573) (lf 7895981175048344272936) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 1144024264971190336) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663541480) (lf 972852292208410632) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 153937533648904) (lf 3219847) (lf 1153056760375722092) (lf 153937533648904)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 9372026971011221946454) (lf 843843) (lf 843843)) (node (lf 140204310421719) (lf 9076861010750892507148) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 26940786663461) (lf 95668450885678) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821732469624815622) (lf 810743596881182766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 138001058529300) (lf 1908841) (lf 1908841)) (node (lf 9445872513899808129212) (lf 828752501456273430) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3326247) (lf 882796790993518630) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 1144024267454660680) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 9371909858729212428340) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 1130522267014070342) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 140750643200068) (lf 9887797121270128132100)) (node (lf 65424633159703) (lf 7379508369780556333096) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1117024657037197376) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316468) (lf 972852292208689160) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1400995) (lf 136350381572163) (lf 1400995) (lf 1400995)) (node (lf 138551150149804) (lf 819749694476828716) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990891) (lf 1130493675550572552) (lf 1990891) (lf 1990891)) (node (lf 1693419988264583256) (lf 1098968476816801806) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 128104447402149) (lf 1144009973803499566) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 963865983540789294) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 1130511269615927332) (lf 132506789404873) (lf 132506789404873)) (node (lf 1148555360443678910) (lf 140749837615126) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 1098969576328790054) (lf 13221568645)) (node (lf 62126769446959) (lf 117658683703382) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443400389) (lf 1135007169977516086) (lf 16443400389) (lf 16443400389)) (node (lf 17114718443) (lf 138004682096720) (lf 17114718443) (lf 17114718443))) (node (node (lf 3422724115) (lf 3178857) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1134999473396121640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 9371909869724328706120) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 972852292208951304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 1080971124227833896) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 7527172396562072010796) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 1130493675819008012) (lf 16443580645) (lf 16443580645)) (node (lf 136905641238745) (lf 118759604551694) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 90068884478223274941366282) (lf 1116991674574110772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 9298077843139431333934) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855486620552901755048) (lf 1130531060959739942) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260675) (lf 891802890870849572) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 130854232637488) (lf 4764917767)) (node (lf 12148170899) (lf 139648916504672) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854576788) (lf 9298122883533751631926) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129722695729) (lf 1130534363923857512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838659591) (lf 3482023) (lf 1071975465952673872) (lf 5838659591)) (node (lf 499763) (lf 8855401018067335692328) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 1080976068271931468) (lf 8523620447) (lf 8523620447)) (node (lf 69826975162455) (lf 7969732107153134878732) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940559313576148996) (lf 9298122878036193493036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 16845832206) (lf 7449927751) (lf 7449927751)) (node (lf 2056435) (lf 7231862348601457147924) (lf 2056435) (lf 2056435))) (node (node (lf 59926403915789) (lf 1135007169977540662) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 138005219033136) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326217) (lf 882795692287361060) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 140748494864420) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 139646432993344) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9298059832039456702516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 1130531062973005892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739467) (lf 3457357) (lf 1071984262045827120) (lf 1006739467)) (node (lf 134702591025301) (lf 6641611585233067819048) (lf 134702591025301) (lf 134702591025301)) (node (lf 972895731106496662) (lf 1117004865827602496) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577896691) (lf 738665108900970504) (lf 16577896691) (lf 16577896691))) (node (node (lf 156136825651220) (lf 3441021) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575917) (lf 9297942734051098345516) (lf 4362575917) (lf 4362575917)) (node (lf 876579) (lf 1117024657037197408) (lf 876579) (lf 876579)) (node (lf 140204310192311) (lf 101165136265230) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727649128487) (lf 918829986596020270) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 9371756733043346669614) (lf 13490512007) (lf 13490512007)) (node (lf 57731139051561) (lf 1130533258775068692) (lf 57731139051561) (lf 57731139051561)) (node (lf 14093884496544902529118) (lf 7969732112650693017622) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1062940778772693030) (lf 1409359877)) (node (lf 131404458746023) (lf 112156629106723) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 1144013269855109172) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438291503) (lf 1071965571220619334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758472325) (lf 3375457) (lf 130854232637520) (lf 13758472325)) (node (lf 11437512780695877238806) (lf 9297969753449839362088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043081) (lf 1144050653250650176) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114419) (lf 1044936277747367944) (lf 16712114419) (lf 16712114419))) (node (node (lf 29139809902597) (lf 92369916002344) (lf 29139809902597) (lf 29139809902597)) (node (lf 8523358271) (lf 8855256905078282829868) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 141303956300021) (lf 101166210138126) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 101716168319113) (lf 98966985769012) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 1135002771931004974) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1130531060825522212) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224751857) (lf 7231871364596804927524) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 1153040263003439142) (lf 11074183301)) (node (lf 62126769446953) (lf 1135024764781297750) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832836757) (lf 9150485880549023481910) (lf 14832836757) (lf 14832836757)) (node (lf 140203773452463) (lf 1044953869060997208) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 3342697) (lf 140750642348100) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 900812290893873192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 137453719142602) (lf 1144024264971386952) (lf 137453719142602) (lf 137453719142602)) (node (lf 2023543) (lf 1153049057083326472) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 1134999473396146216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 9150485875051465343020) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130511268005314572) (lf 15906676933) (lf 15906676933)) (node (lf 141303956185273) (lf 130849266335758) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745452171) (lf 1144013269854871604) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 9150548926545760272430) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 1130538757541249062) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 1062939679261065252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 972885277557686320) (lf 13355786375)) (node (lf 16308920467) (lf 1135039055815114819) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1135007169977778230) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510992432) (lf 1130537662727225452) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159251) (lf 3277173) (lf 1062977062656868432) (lf 12282159251)) (node (lf 1007679) (lf 1080956277062631464) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 9150666036628746534988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 113039213253971786519593046) (lf 9076536751577721241612) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 127005338443943) (lf 94568939520044) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 1135001672419639340) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 138003205521422) (lf 6912794663) (lf 6912794663)) (node (lf 14020088513050675216444) (lf 747678905225494548) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 90673421238059478307651596) (lf 109955995164736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 819754094670823476) (lf 1925323) (lf 1925323)) (node (lf 68726792429645) (lf 16845832272) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293453) (lf 9002893903664964468772) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8707908128071660404772) (lf 1335429)) (node (lf 26941189316623) (lf 963880277192015939) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681671) (lf 8855355988668131672116) (lf 16040681671) (lf 16040681671)) (node (lf 139104127393965) (lf 1130537660042870852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 3244369) (lf 1108015258624950320) (lf 13624500363)) (node (lf 9002857885867424759972) (lf 7527055300772736909352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1080981565829988416) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1556630) (lf 3359103) (lf 1556630) (lf 1556630)) (node (lf 499765) (lf 7379508371979579588652) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 1144050653250650208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9150697582724241866934) (lf 101166075904014) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 57727112224777) (lf 95663954616366) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 7896026214343152943150) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 138001058545686) (lf 66527500509225) (lf 66527500509225)) (node (lf 115457101795695841518534718) (lf 9076536757075279380502) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 140748628820006) (lf 2483134469)) (node (lf 130854635823274) (lf 1080976071694614604) (lf 130854635823274) (lf 130854635823274)) (node (lf 1761491) (lf 9372062981116543303732) (lf 1761491) (lf 1761491)) (node (lf 16175194347) (lf 1107994368239648838) (lf 16175194347) (lf 16175194347))) (node (node (lf 148435076464646) (lf 3490145) (lf 1071975470918910040) (lf 148435076464646)) (node (lf 101717107957911) (lf 7896026211044618059816) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 8855355999663247949896) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 7305793433487435923464) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414894044026257412) (lf 900827139132686376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 900814488306450476) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130522262853320712) (lf 7047258149) (lf 7047258149)) (node (lf 141303956299993) (lf 140748628738062) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 828755251310133384) (lf 918833285130903604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 900815589428756526) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899561) (lf 1130538757407031332) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304291885296) (lf 8560036937906308562980) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1153052357631524902) (lf 1006706695)) (node (lf 11216124835161333661736) (lf 131948912312355) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443482309) (lf 918834385984782390) (lf 16443482309) (lf 16443482309)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 172051) (lf 3162479) (lf 972886377069412422) (lf 172051)) (node (lf 136901614297257) (lf 9371846801737359360040) (lf 136901614297257) (lf 136901614297257)) (node (lf 794717) (lf 9298276015816687157320) (lf 794717) (lf 794717)) (node (lf 69827109511271) (lf 666609713886167052) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 30239724216359) (lf 783720904101576748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 918828888426643500) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845)) (node (lf 9445854497302812360888) (lf 1108004263508508686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26941055131685) (lf 918834384642531382) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 1116988373153349678) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 138001863180336) (lf 15906726059) (lf 15906726059)) (node (lf 3514795) (lf 140748494602276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 891803995751907463) (lf 3260741) (lf 118753162035248) (lf 891803995751907463)) (node (lf 64324987412517) (lf 1144050653250650179) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 9372062982216054931510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 1130538762373087342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429905047) (lf 3252619) (lf 140753326932048) (lf 14429905047)) (node (lf 1548467) (lf 9150666016837537234984) (lf 1548467) (lf 1548467)) (node (lf 1585320401323098192) (lf 9372062994310682837068) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775538391) (lf 1044912086343614476) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100617059360903) (lf 1080958476085649452) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758931077) (lf 9372026947921477763116) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 138005084798990) (lf 15638257831) (lf 15638257831)) (node (lf 141304224719069) (lf 1044916484390125588) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 130303739125925) (lf 117658683621440) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 900818886352961588) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824868412175078228012) (lf 138004548485228) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260687) (lf 7969885242734605287460) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 1153030367264423972) (lf 286725)) (node (lf 130304812884109) (lf 131948912074816) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1116991671687970868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 17181925560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520455) (lf 3227975) (lf 135247849717808) (lf 11342520455)) (node (lf 101716973740181) (lf 774711499179786280) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1080973869248479296) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011731837160) (lf 140754334695542) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972860937) (lf 3449251) (lf 9076861061328427384936) (lf 5972860937)) (node (lf 2056383) (lf 783720897457799212) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 1144031961552781398) (lf 827427) (lf 827427)) (node (lf 136905775440087) (lf 972854491232206860) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8486322021408760414342) (lf 1144008871808360492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 810743594733699118) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 81372115238932) (lf 16577781927) (lf 16577781927)) (node (lf 9445872513900345131228) (lf 9076861015148939018260) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3211559) (lf 9076870031144286797860) (lf 1597575)) (node (lf 61026049810471) (lf 1080973874818842696) (lf 61026049810471) (lf 61026049810471)) (node (lf 15973564614) (lf 8855401024664405458996) (lf 15973564614) (lf 15973564614)) (node (lf 9298226494919463764140) (lf 108859906195526) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3020005381) (lf 3490135) (lf 891820490707484740) (lf 3020005381)) (node (lf 1499191) (lf 9297942731852075089960) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 136347495694400) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867061) (lf 8560036922513145774088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 417827) (lf 3506559) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 9150395803058917769260) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 9372081032898448162936) (lf 1925351) (lf 1925351)) (node (lf 66528440393817) (lf 1044925280483049486) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10920940892388331929608) (lf 1135002774548742190) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729259987013) (lf 9371765740242601426990) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 1130494776941264932) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9445881521099734106302) (lf 101165136478230) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 972868784883367974) (lf 9463472261)) (node (lf 62125695688749) (lf 1135019267223158860) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309182611) (lf 100062001102902) (lf 16309182611) (lf 16309182611)) (node (lf 17114734831) (lf 138003205521488) (lf 17114734831) (lf 17114734831))) (node (node (lf 1147016) (lf 3260771) (lf 140753864425588) (lf 1147016)) (node (lf 100617327796375) (lf 92365419708456) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844770111562) (lf 8855401035659521736776) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641205941) (lf 7969885227341442498568) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125906229469349) (lf 92365419733032) (lf 125906229469349) (lf 125906229469349)) (node (lf 2089151) (lf 1116987273641459756) (lf 2089151) (lf 2089151)) (node (lf 7852564517) (lf 1130538755527983112) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283625) (lf 129749620228110) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1044936279962452104) (lf 98966986031156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 918829987938271278) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1130512369261789222) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195139) (lf 1153012775078117412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 118759604551728) (lf 2617368583)) (node (lf 7717969971) (lf 138546787385379) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269854691476) (lf 963870382258569270) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129856913457) (lf 140751984877656) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 98966046916740) (lf 3342703) (lf 9076861042636729712710) (lf 98966046916740)) (node (lf 136351858475176) (lf 9298077839840896450600) (lf 136351858475176) (lf 136351858475176)) (node (lf 2072797) (lf 9150548943038434689100) (lf 2072797) (lf 2072797)) (node (lf 69826975260759) (lf 7231862344203410636812) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88858040197222780681601030) (lf 94568939257900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512800755778) (lf 963864884700430380) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 137999715434510) (lf 7047274567) (lf 7047274567)) (node (lf 1040507) (lf 6125057704176870785044) (lf 1040507) (lf 1040507))) (node (node (lf 26941055082509) (lf 1080963973643788342) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 9372026949020989390894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 138004547862576) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227913) (lf 1044936279626416164) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 1071946878650286116) (lf 548871)) (node (lf 1062952877763674252) (lf 138546787147840) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 900818887963639860) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 972885279906660420) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490266249) (lf 3424585) (lf 1071975465952673840) (lf 13490266249)) (node (lf 134702859493557) (lf 774711501327269928) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164759) (lf 963882476215304256) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753663525096) (lf 1044909887320080392) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 153937533632520) (lf 3375485) (lf 153937533632520) (lf 153937533632520)) (node (lf 1126004373065187498) (lf 783720899605282860) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843811) (lf 9298276023513268551766) (lf 843811) (lf 843811)) (node (lf 140204310421687) (lf 738671705165299726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 22542605918217) (lf 900815593925050414) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 8855247898978539700270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 1130511268542185492) (lf 66527500754985) (lf 66527500754985)) (node (lf 9335178535360133824700) (lf 7231862349700968775702) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 91264834207782) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 1144024264971190339) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 1080962874132398132) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 1044943973456347206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11610988683) (lf 3391835) (lf 1098987173078532166) (lf 11610988683)) (node (lf 11437260579116744491030) (lf 7527082322370501181480) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900407449987498056) (lf 1135039055815114816) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13724936101522781798452) (lf 1044909887320358920) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1466531) (lf 774711505823563816) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1130494775062216712) (lf 1925283) (lf 1925283)) (node (lf 13872496543863466164312) (lf 1107975676205760526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101716168335497) (lf 1144009971319988270) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 95663954591790) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 1130512369127571492) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304359002361) (lf 9076861016248450646038) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 140748629082150) (lf 10000375941)) (node (lf 35737416605737) (lf 117654187327555) (lf 35737416605737) (lf 35737416605737)) (node (lf 14161584277) (lf 1144014369366474806) (lf 14161584277) (lf 14161584277)) (node (lf 140203773485231) (lf 138005084799056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 3211625) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1144006672785080360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1080973869248675912) (lf 1728715) (lf 1728715)) (node (lf 16980549813) (lf 1044909887320621064) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229436549) (lf 1116985077504344104) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 7896107278036934131756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 1130494775330652172) (lf 15638241477) (lf 15638241477)) (node (lf 136905641238713) (lf 17181376526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745468587) (lf 1135006073083625524) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 9371864819434403758126) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 1130533259983028262) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293443) (lf 90165322580004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 134152767569968) (lf 4765048839)) (node (lf 16308936883) (lf 139646433230915) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 9371909859828724056118) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 1130537662458789992) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838921751) (lf 3178869) (lf 1098997064119550032) (lf 5838921751)) (node (lf 499755) (lf 9150548923247225389096) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 1117004865827766348) (lf 8523604055) (lf 8523604055)) (node (lf 69826975162423) (lf 8560027917512914272268) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88859811120685952352403462) (lf 918828887084392492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 9371909854331165917228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 138001863180302) (lf 7449927719) (lf 7449927719)) (node (lf 2056427) (lf 7305649324896429572116) (lf 2056427) (lf 2056427))) (node (node (lf 90671650296583557193433100) (lf 1144014371850010678) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 819754092523339828) (lf 1679563) (lf 1679563)) (node (lf 68727060930637) (lf 17181925424) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178765) (lf 7969876235535350530084) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 8560262117887677497380) (lf 1106053)) (node (lf 26941189349415) (lf 918844286085726280) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 9371846808334429126708) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 1130533261996294212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885787659) (lf 3490125) (lf 1099005860212703280) (lf 2885787659)) (node (lf 103915996881045) (lf 6715398561528040243240) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068054) (lf 1135019264605519936) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443662547) (lf 828752500516749320) (lf 16443662547) (lf 16443662547))) (node (node (lf 156136825651212) (lf 3473789) (lf 156136825651212) (lf 156136825651212)) (node (lf 532541) (lf 9371729710346070769708) (lf 532541) (lf 532541)) (node (lf 942147) (lf 1135039055815114848) (lf 942147) (lf 942147)) (node (lf 9372063017957968363734) (lf 972859988789870606) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57727112241161) (lf 963865988708352046) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 819750793988456494) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 140754333892628) (lf 66528037642313) (lf 66528037642313)) (node (lf 14093884496544902529086) (lf 8560027923010472411158) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 1071947978161651750) (lf 2483101701)) (node (lf 104465350082726) (lf 112161125564492) (lf 104465350082726) (lf 104465350082726)) (node (lf 1728595) (lf 9150666023434607001652) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567834670) (lf 1130534361642156102) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13758734477) (lf 3408225) (lf 135252279214160) (lf 13758734477)) (node (lf 11437512784544503480342) (lf 9371756729744811786280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885001) (lf 1144052852273938496) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320629) (lf 1071957875511640072) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88253503491431971867082756) (lf 107213658521640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 9150404810258172526636) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 891787501265010696) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554793) (lf 91264834125838) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128105521160357) (lf 98960543318068) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 1144009971319963694) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388489) (lf 1130533259848810532) (lf 132506789388489) (lf 132506789388489)) (node (lf 1157564759124410608) (lf 7305658340891777351716) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 11215908654132681343016) (lf 1135024762163740739) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443449541) (lf 9298059833138968330294) (lf 16443449541) (lf 16443449541)) (node (lf 16040911023) (lf 1130531064315183192) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3178861) (lf 1153040265016705092) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8855337967672552390696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 9150666034429723279432) (lf 1810525) (lf 1810525)) (node (lf 69827109511283) (lf 9076861008551869251592) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8412526037914533249156) (lf 1144006675268616232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901)) (node (lf 141303956054201) (lf 135247849717774) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15772016811) (lf 100066497396790) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9298122879135705120814) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 140754334040102) (lf 7449960491) (lf 7449960491)) (node (lf 3416479) (lf 1071946878650023972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 140750642249776) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1144046255204073539) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 1144014369366736950) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510795824) (lf 1130538762238869612) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 3309941) (lf 1071984262045827152) (lf 14429642899)) (node (lf 417835) (lf 1116985074618466344) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 9298239989218691383372) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 113039213253971786519593014) (lf 747674507178983436) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 100616656707719) (lf 94564442988588) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369576645) (lf 1144008871808598060) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 138004279394318) (lf 16040927463) (lf 16040927463)) (node (lf 14020088513050138345532) (lf 828753600833699860) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 90673421238057828838834188) (lf 112155286831139) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 8855256909476329340980) (lf 1663115) (lf 1663115)) (node (lf 68726792429613) (lf 118759604838488) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162383) (lf 9076680879959936892964) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 8781695104366632828964) (lf 1597573)) (node (lf 61026184060967) (lf 109962102308936) (lf 61026184060967) (lf 61026184060967)) (node (lf 15973564614) (lf 9150503893848021368884) (lf 15973564614) (lf 15973564614)) (node (lf 9298240007368016167116) (lf 1107993268728021060) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 111062084059275) (lf 3293521) (lf 140753326932016) (lf 111062084059275)) (node (lf 9002857885867424759956) (lf 7895990182247599030312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1117010363385823296) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 747672308155727880) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1144052852273938528) (lf 1892581) (lf 1892581)) (node (lf 9372063017957162926262) (lf 882795691481792526) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 57727649128457) (lf 1080959579020197934) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 819750796135940142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 1130511268676403222) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304358953199) (lf 1153011674626949142) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 101166210482214) (lf 4630618117)) (node (lf 130854635823270) (lf 1080976068271767619) (lf 130854635823270) (lf 130854635823270)) (node (lf 1990867) (lf 9372080995515052818484) (lf 1990867) (lf 1990867)) (node (lf 132507192090799) (lf 1130538759688732742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997189164187654) (lf 3514795) (lf 1108004267937939544) (lf 1215997189164187654)) (node (lf 105015777091751) (lf 819747497601056808) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 9150503904843137646664) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 882780299124572168) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99517413531813) (lf 918826693899681832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564855) (lf 918828887084367916) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1130531058946473992) (lf 7852630117) (lf 7852630117)) (node (lf 141303956299961) (lf 12348424206) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1044936279962468516) (lf 963869282075574307) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 8855337970971087274030) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 140754334023716) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304291852528) (lf 8707610890496253411364) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1153055656166457382) (lf 1543577607)) (node (lf 1466419) (lf 131952334995552) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 8855355989767643299894) (lf 14832672917) (lf 14832672917)) (node (lf 62129856946281) (lf 1098997064589541464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 172037) (lf 3211631) (lf 1044943972181082182) (lf 172037)) (node (lf 136901614280873) (lf 7896125290236420390952) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369933) (lf 9372062992111659581512) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511255) (lf 6051207673089068548108) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 56628003282983) (lf 783720897659125804) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630403) (lf 8855355984270085161004) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1130534357749841932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445854497302812229816) (lf 140751984590862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26941055131661) (lf 963870381587324982) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 1135002771931267118) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 138001997414448) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 882806693040783396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3293509) (lf 127550328799280) (lf 1122313)) (node (lf 64324987297813) (lf 1144052854756982908) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 9372080996614564446262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419363565) (lf 140754334629998) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870385950048390) (lf 3277175) (lf 1153049062452035672) (lf 963870385950048390)) (node (lf 1548459) (lf 9298239969427482083368) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 9372081008709192351820) (lf 843877) (lf 843877)) (node (lf 136905775538359) (lf 1062926485121531916) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005875364007) (lf 1116987276527599660) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 9298276000423524368428) (lf 15369543813) (lf 15369543813)) (node (lf 16577847527) (lf 138005219033102) (lf 16577847527) (lf 16577847527)) (node (lf 141304224719037) (lf 1062930883168043028) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 130303739125901) (lf 117653516083264) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 918833285130879028) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 138004682702958) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326223) (lf 8560181053094384680996) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p43827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aaa959c7ed10ce223490252b1a01215f4957cfe3255b46b4955c1051f254aa61ab857108e20e32953c73b20294a9692f816aa54710f424d52a182063dc294fc4870971497e92f882ca53b115c808529b8e464a6624584b8a52f20048085295820e3dc2949c36d2523457c4425263921a498a947c8b310554a363ab9014a443488443b528b824605b4930816b054e404c10a92898afe1e7c90a92878a5a196a942c03906d5121624284d4a50749fc2d25281871649fe8eb88cca4fb01dc7dc80791ff615d479180030002492a93dc00303163f8c0d88fcf1f72492c79152798a2a142493bc21f02d549d61aa854506d949ce3f6927190ce22341c5526f8f3e4052936c357071149ae38c864f0a6549a621e8496a4cf1a542ac8532a4cb0d54486803924c721e41b65261855a490292fc86711aa168292ec3a1079a169429d8feca4b700dc0198eeaa4b315c423b838ca41b013c0148099241a0c3a92bc8b30fd54956038809085ab161403a839e85a70b4c18182d48e9b15343a685cea4a715343a785cea4a3019404a8014a483048c920524f8096493603a8090a497048c10e816b249302ec923c829248b23f43fd524389120e7a920c56900d605b2400c6950e721c72152c8e310010a8615282fd054148fe1c88492a2bb01ec8ae523d8c8e1e928b7c34522dd48ee38291a68def159429c86910b3e233448588fb0ded48e6094805102a148de1f784208c53033c07346258c521484312483791da20da91ac5670b4948ce2ae8158a463113c26a522f8d2a48b62ac86d2a4570cfc1a18188a4530cf416652278a3e148432d522590ce2352911c555229948864858883071504e6090803d03da04e238fc76b0ed21eea38dc71b0a521c7a840d0812106197c83f521f825648762c38188a43724a4432c2f910ea219290cc2b3242f248c42bc90710ad48562bf879f0e31484e38c871705961252908c43f0d39483e44288f1921a23c2842d08520fd483614380e6a41704b40e8802ea4131e7c32d51e980c647a2903c0250a6548162ba838b86ae0e2a901c35700de0e3209ec547027a1abc40fc81f11eb238c47a520184d60c3a8ffc12b0b0614ca8fec8c30fc547b61d791eca3f706bc2c180730309206e042881b23f324343f251f791a2210647e8840a3eb168c8f9c16b23e3230c466489f9166227a8f7c90b107947b68f191e5010947ae8eb8898a3d30d5c1c591e7810a220c8f2c90b0fc5421e1e383ad1a7142168428725210d1a66299876d0d3213528f1c35702462094441816d0dca0e328f0c5770b95477e17c8869123e216a48ac12122ae04f2488c33306951f5e48887d7116e13da482c9150e5a1f663ec8904a3bb092c0ae9032a3b70d541b551d99032475e4858882a3ab048409c46978eda1a5a8e9c3550a760ee41b551d1a2ca207234bc69709a9473e29d83bd0b494736367878aa3970d1c3d551bda37a13da8e4c4e506e210528e3c76b0e2a1ea28cdc3332335471636586b90a65470e3b386df0f29470619185f90eed46fe27c91bd869e46ee45e88bf10e146e63b484e70d821e3a33bc4df0bde19da3c6c7690f161e3434a85530a6546de094804b0ab60a4c0da81568f9300543e487c6a36b1dac37d87a8a36713e43cd91b1923a22d2403c907100d46be1a287aca35b04ac16081b1030d46ae33385630b4d46a629e8138a34f0d043d351a5890e0e7a8d1c273061d46862728416a33f1b243b0519d84d60b3a8cdc319069d466648588cca32f033c07f47ad8ed61eb28cac43d09a9464e06b80fea323139426a48dd921623723e8c7d111ed463e6bd84d4a31b157402c8380a31722cc43f5189921a206a411c0d1061d1f563ea8822a30f45441b648ab91c622aa8c2c77b0f81460e1f78414a303155c311517f8ed606242c185870f5945f62c38186a2f704ac0c45179828208228bbc52d0da545d60e7823ca2e713942325171a2b213e28b7c76b0cb21eaa8b6c12b0b1206228b5c7af195145a621e846aa2cf21ec8b2c8fd0fe5458e67687b119e1236647e88d8a2c31da43c6515f921a21e28aec589030d228e48f88a2a2b7203c45b4835922620d28acd119116d229e45f88a6914b1f64452515790fe22cc4105155909e241c4085153839e44c23d3c76b0f4d454643c890d119d2ea619a833b1751453e353831f0ee945362ec8620a297213c4838914a293073c11c45d3839e186c0a1820a8ba3174428f85d2a28f0d4c48c51458142179489f48eb8afe1c623edc7db11d544a61909128a2872474487513b863a44ea8a0c12d025e0c3a89fc1cf041d44f63b4832b0c3a1e3a33cc5990cf1446e3b2911aa2771d9427186a70ee944e6198911ca26f447c1a6513590d6203e489880ea267447c1a55131827e44be1938208909b244c426512d86c20d8c26a512b81b61a7c233512989c617c43bb512784d644960e78327061d448e2718114a243036c085511fa23221aa3f0c7e1114611f25ccc33306622e6288ec2610565446e27187749187242c41248738fba0d423efc7df10e51f163e288c30a3920ee476883a9073247c41c48e9887a119a33bc6770eee23a488cc9131221247648f891ca22f02841075115864e082a889c34f0fbb247448f886886a71f7440a435186a60bac1a8511189ba0c5c08a44fd87e2104a27dc4fd097613ea887c33106a1) (q (ReplayFast.packedGroup 6 0xd5c161901324b24bde442890d10f24ace95b92b28fe713fc1c5446d82063e4a1c4c3891d32402c23692f70fe54c46095915ca527048c0628eeb1e46025410e8067249205ba3f9c57b07ae3f8c0dd92ff0b9e3fb429a854b06aa40340488031008e3bac201836d10f623f43f9929303d63f3a949c0ad012a3c8a236d00b25ee4a4a234c469099211b2963c09526214a4e7fd83891d32402c7f192931f264b247dc81bb0aea01bc09182e7054e3f3c791821d258d4a4e0dd835700da4a4c1ef900908e603147758fcf1e46025498b8fb90aea0874985838ca62f01b41ab812b0afa061c0c282c3042a404c9859258a52701b40dd835701220074018804d0092011c7f68f711dd6032c7e78f2326263ee42be81870b9e0b0c29a90132526496298ac1eb20194c4e037812306ae025410e92510f8e24343fc80baa6234c2c954530f86ae209c48688792566116401f8feca61b0e2c985c0bf2613491444352a790f2243403792a6a3df47bc41252bda57a403a983c57d03664bf61ee92fca60b0b1407f52e18af606c497f8fed0a824b848065303899e124a96dc35d00a64b6a97dc88b25f61be295bc45908b64adc7f652f3851a0ba2978c2c505cd0a1e17482e7067e0a34143830ea5df0fbc21152e78baa17ea972c54f0b95490e2bd835f07a6490a96fc357055a4964965928fa51e222a96dc41107014b562a792f0a5a70d541b651a586be15e41e991a4a57315b41c5444f921a21e493a4389a0160e2497b844f25724bca963c16f24e349c441652b9889e062c29a857d0b96173c7f191ad1f264ae47f6854125a6403295cc3d924f5113e97b844ea56f151480852b58df614ca93cc0632551113e29a850709fe49e422792b520124adc93c844f0af64b9a95bcfb900c24bba95ac57b07a64b92227c4ff1ff64ad42be85791f724b1c22752b59ff649e495a92b9089e4b9c7dc52b59ff64ae48048fe3256a0b9c03184ff256e13fc93952b989fe4b1a93cc50709fe403429f854120223fb493c92ff08ae402496a806125723ee296ad2db0fd622cc41592b925aa3ee295cc1b11fc549e680685411fda14fc8088ffb24f215f42bc8fb908ae113a93cc063201a15047f6853f2022115c80492b10fda219c44692a920261a5493c52b1810a041408380311fc63e4c7b882950c5149e628284ff0fda1fac43388b3111a20ac1c692b908de11cc9588fb88713402c1c492f724f24b7c2be92f2a6032434462851ca5f722cc48052df8a96062c96f52af8256061a93cd2f724f11f463e8887e91f7242c47d5279a5e649e497d92aea5ff15ec1e792fd8a9e173a97dd2790af60d7c806818b07a60e7c2e785d10e9a122424385250a9e40447c990131fda1a4402f835525f6061497952fb8cba0854325900f25f317542b5863911be239c4868867118a1ffc28e8011802202fc79152f7a5a23f8a97ac003017d49e67fd818b1fc649e4979cfb9255b064c7e752a7910a481293cc06306ae04ac2be91ad030e3e4c161901324b22214486887924f249ee0829008a4f30d5c961810125663dc21c4d00b071249ec953900924f23f8c3a1901325e615ec9565279a54e40242bd927920263f8c97092f39f72048c030857325df4b6c3f588b310564b52970c54b25c149e695390090af6152c9778fb900c24b6c3f287ed0fd6243443388b310f2239c41592d71fda0f3c2e4865d0cfa403c7e7856f24f2087c31c52f1879e1722977c57b02563f8c0d892e98586061a953c57b07a64bb42a592e4a4f7402c9748fb924f64bb4953844ea5db1d647f1527b9ff615d40318fe325c64b0c804844f256a49ec17352eb88de0a9c07f52e9a01615f49748fe30eb246b49559008a5d3402c2be838925cf152c9708fe2a5cb4b4c2e452e38aea47a2970c1b125bf4b4c2e552dd8916465a969c68320294ac638e82cb1f250e26805900d07124ac480492d31f72018496d87eb116620ac3f2890d10f24b7403081230af60d7c1cf92df202615cc96ad2d502d54b7e24892aaa5bb0f3c7f692d786aa4b5a96dc57b06be36c40428107006200e492d8f711fda0f3c2a78381073e10f422f92d9881a135296bc03906d94b56791821d1f9d4b4e80692b1255f40242bd92aea5a31d5480a52cf83ae0c3a8fcd1f910f14b3601c9274a56315ec1af83d3073e12242438f932026017c96287ed0fd6219c45988e710564ac47dc81230ae60ab40b652b18af60d7c1e9839f090e404c9588fe30eb206c456c52b182561c8c7f181b1030a174410a865d0c96403c2ea856b0c710e26806900b1ff64ac41c4900aa597048c2ba816ca59315f48d6526fa4de403a1c4d2c30712404c2b891e8a56711641b68fec87134acc7dc8063258602143f6886711ce22343a0838905863f8a963d2c323d10e262be812b06ae062410a8fcf202a4b1c2b6900f0f3e1c6c2378388a58f0d5c1c6846f0e361e443cf900f0baa198c31b52b380c64b0c9598084a58700e401a92c2a58b0214080803925873dc4960c4591fd94afe01a91e8a57b1a0480a52bb843a05aa95cc357024615d40b6838d054e11bc38e52b1a0123f8c9558ffb25623ee42278743058a0b9c2ba806325664ade93d8084889f3fec2ba81232012018c80992a91116220c459890b10561f8c0b68085054e0ab408380391f263dc47f680cf01fe113c24952b5858a) (ReplayFast.packedGroup 6 0x168c8c3c3550072461a93dce9902023dc402f800d0b1a4694921c45907c9469625c9225001a3fec2b38357076a4692912c039258146be006856706ae0ed425c91a588de4bdc1c6500b801a0f347f6853b0742159492e85a30e4a19743368667202a4044806900f11bf154c2ec88db8ef6187a462c7ed244a168a224d2250fd90b9632c91ae802319b42d1400da0163f8c9688fcf05ca0e847f1800d1d32112403a900b03764c6c7b892ff1fda0d542bd88db258a0242006c00d255a402c224857b06be0b941d08db100223e4c03c839f2486123480483bf1fda153c8d24011918a0034156901324f62314153800d00c2048c80584490af60b941d084870e3a1c6c79185230b9219743238fcf0022403c10e856f02d5231622482e520163f3c46f854f1fda0efc80488c51f2646b603c9242918b0b948058fcf11be153c7f683bf20120d542a5900d0a9a404429a800d00c2048c2248db11e4608740b38827121a23140808f7108aa46b480985730d2214742ea900f083a112e22584d4a35b112480588df0a9e3fb417283bf20120e8494f48dfa01611242bd835f05ca0e846d888df20120efc7f681051f2601e41cf848d234b4af494a48df801a048c03088df202615cc0b68827121a231417283a1201611242bd85c9234a01e47c981011ee2116c22c90111fda1a442a2835526294696006812300c2237c809857302da20b443388e705ca0e8480584490af6172432e835f1b620e7c92184831f2604047b8845509aa1074791900f043a4a4a46fc2e50742402c224857b0b9219743fd8f9324f60034030812300224b640b347fb86be01e4248839e802320a447e87fb104a242c41e8827121a21e40068061201611248d292c30042005c03c8f931e46087405f8259002602540ed81011dd63dc422c92b701723fb41fc836e801b3ee47f1900b089215ec17283a1036201ec8d68f9325f23a6400687592012024402492a0801b4be474c8fe3201611242bd82e5074206c4929901100f604ac0c382c320261a440c28215260e17442e792e11fda1974325854b06aa403c806856b0baa18e446f88e7121a219c46287ff0a3a003400852f99fc6402c968844900f6402c2bd8fe3235a3e4c02f82e5074206c492990110256061c16190130d22061410a92ff0ba2173c9708fed0cba192c2a58355201e4be480652ed89ca119a96cc21d1e454af602b838108be4ca28d9c4ed23654a4e96c86388893402c7fd83572526016c2248723257a3a6403880731f263ee42ba8fe30eb21d0c3a790092026404423982ad0d221be499588fea57b11247fd82e520160ecc976900888934a4c02d8ffb06ae402c2248e9900e201cc7c98fb91e46048c2ba92bd0aee15e48079013045611dc1569320a57b3f3c2248e991fc6402c1728ffb03760e842e7854b201a17449498f2300e63ee402d92bd043a15d498e88e710ce1ffc061531d8baa198c31c53158a3a4b6680a86810d064c72224d29300b6005c0138ffb05ca0e848058db107660ea48048fed0a9e0e042728449262a15842be85771f72403c0918fcf0326087c0b5882911fa3c8c3fd80bf012a4b6477553159ff60b941d48fed076640249498027002e402c2a783a108920e04272805b1b62173c2e4818b0cba3f8c0d88fcf1f7215d4791821d25762094485883d04b21354206840b262a3baa949cffb05ca0e8480592931fc61d649995321a64205ba99bc04d0366024299ac5450d594a4e7fd82e50742402c7f19293266740241d983a51d323fb40dd9331809a0242995c8e311120e3a987c90b0fed238647e88e0a5270d5c17283a120163f3c99581bb263602447b8804d008e3fb477588db0ac215f47dc82e7054e4a4a46dc2e50742402c2e8865d0b9e14d42a5900d03d6100c987887f1166236c2fd85d525794cbe04a80baa6573a6480582e507420ea47f6854f26564cb602980c6a6570d746d8838109ca1124994c3ef09a94c9e8f78258a64b11647b8932382023e4a990c82d10ce22341c7531b80920242989c639105a219c473530f8a9e3fb429a804306dd4bee10e816b105223f43fd80bf012a4c4a962c0471dd5216e48f885b05f1106e272841a87130e8404842e5a0160e24172807900ea3e4c74c8fe3258a1d6493d52c59e4601d474c80791f2601ec7dc805b24f63f3c1e981230af6064c10e92c50fd622cc41592bb02ce15cc2b782a72026403c243871b0e3a191c29185c8a5ab16f4299527d8af64b52172c38900b6402c7fd8fe324fa01c40398f931f720b942ba87230eb21d0c3a790092026404423992a90d220ab497d42e580e63ee47918fcf043a016c0388f930aea048c0dd8357261e4024239838d110a222c48688b310f220ac0b782a7055a0b94809857925fa3fb40818f71052a404493a803f26270314775530f80e63ee47918fcf043a016c0388f930aea048c0dd80c51dd64c4c7b892b7261e05bc98bc2a705cd4c4e065803b262549f680583891ff64c5c7dc85751d324c6c93e8fcea63f0c9c151527d9e46016c0c992bb104a242c3f1927d01094c7680785d520194aee091819325754c6e74c8f93020a402496193171ff63ee402d92ad010a15d41ab87ed0fd6219c459888d10560e3407792caa62f3a6403b8f93262e49ea98cd30b25714c5e03b8f931fc606c47fd805b25861d640808f7105ce))) (q (ReplayFast.packedGroup 6 0x403a95bc09b035e36c4979846d08494836990888b1166234c04d81af001a3fec2b38db1256e167c80a875725e611b480786671f9d11b60d78073025647ec2c18233046a48320c3c09b1f7201cc095800d1ff6159c7f181af2642222c45988d3267e402423681870b06403c80a82e70e9640447e785390cce167a99fcfb9001a496c2cf8fcf267b40543ab865d013606bc039812b001a36c43368667201a403c8fd8583046608d40c382bb061e1e0c3e0532181364c8c80981af00e604ac7fd835724b23e4c16081870302160c990900ea4b7496c006532380e606bc0c4528b801a159c0ca91f50b46403c32e932325154bae433882c8023065400852dd81360034038845b20221c9480982c525b9220e0918357104a220c0b692eb07194cee2c18186a67306547e7520d830e0aec1874637801a48548078fcf0246159c1ab81950cce087c8fa816b0a0220b4433888d11ce0e349068636a3e7065409191ab043e47ca906c46f24194b6609192d8a6670fbc20b521d8afe48728fac123043e199c8fa532ba3e2168a992c04d07b64952991c00d24e3159c93852d9a5b205aa236c2c108d94c8610a8f232572221c92280c2a563010c95891cea63b47c42d2517d82560b2c8be5315a4fe168a983c4cf09354be610a80bea5ef1d5c17352e98df2140c2cf52e1842a030a968c2c30e8a0b9a0c4c12b03114b163ab84b886db0d5429d836ca53b4a747f652c3a26a0d228c2c357230948c622f9230a567048c115816aa563233c956c3550a76498a955c03901094a36091816ca4b714e492d525d8ace49ca92dd0110a76115c7f6409b81363f3a90ec79f0e2d48363c8871aa3cb01dc09582cb24393a66446800d0fd7159c1c5409b9d3200340cf809b07924974237928d1ff63f8c90691e524b63ee42b487eb1e46492c0018084a4b74a54955520d9fc63a6404d925d08de4a347fd835f001a0f240cf858d1b620704095807b020a3e4c24882c1202645b42b28729042a041c7b880cf02363c8c02e92ad010a00c492d802f241a0a3431452ad801a1fb43f18867121623543fb91cf01763fb40498057005d4a7e28085a2a51b00341e4819f06ae159c031838d1116220c459890b11a61f8c93b92b1202149de29c872b246949760068e9901360f240cf925d1fc64a348f281051f2601e494a8fb90ad249dc416886711aa041c7b89197058a404c39491cf0b4a3fb429c929d88c2404294ac12b253949de93b800ca51b3f8c92e800d1d32026c2c681c100f604147c982c1232e4a5293bd29b1e4549760068e99013612742c683e91fc649740e0800d033e0f2456984a315a9497694a81051f2601dc1609196a30b11cc1c6409ba012026c9468fe2a01716242c08fb9201e21fe09192768137026c8048e99001a21fc1e08fed20161224992500ba01221fc1d084b890ff026c8048e9910fe3dc480584892645402e74c9009230a026c43f8f711fc6479401a800d033e04047c984b925e2404c8058084a3cb018494f812b1f71402e3f287ed121a219c43c88d5201521fe04d9009230a3a64006819f1fc621fc243848920263e4c2b2805f250a2b648f2925ca50b00343929011244b0a54174487fa0123f8c04d91851d3200340cf887f1f2601e406780ff054e0b041628fb92026048c2b4806102da209c416890d10ce21e446a900b15b2116c3929010a01700340cf83cd20163fb41fc83550a764a1243fc05f10fe3ee4006819f244a1fac04251e5a55a0f347f647eb801a15a43f588b31056479294fc06100be3ee47c9929d8582457294dc56925754a0629d85630cce168a04dd0091d3200340cf8ffb076a026c7f187450ea2404c80892812535479695d8f2281373a647fd8063001a0ed42b38357230a067c04d8fb91fc64794237838d111622cc4159317259547967f18ffb001a3a641da9185033e16348f28f9309720f94978901325024a7494dc5390e4a48d2940c063001a0ed4921c5672501026e8c28fe301363e4c8d2c2c105cd026e7fd8e9900c6026c0808f71096246920c4c58725d1026e7f18ffb1d3200342c691e51f26026c0c483e4a3cb3a64006858d02023dc492184b8a35f176c26a5185801a16340e3928d001a16340e381c11d32067c8c28f9300ee0b048d7835f0b1212248b6839f042a0e841e68f231fda017401c80c3010a47943fb51af801a16340e391851f26070474c8ffb01360f9425881898136018c00683b5058201dc0958db101fe00a400d80cf01aa3dc494d87ed0fc6046c433890b1e4622343fb92b9201e160c0c482150176025477582e3224a12161b880b88137018c00683b50ace0d5c03b812b097211bc1c6888312161f8c94d8f71019e018c6d88455090a44b48d7803124b6026c017529b80c600341da819f006a021293dd29b20254616006858d038e070474c819f00be04047b8927b00f6162494f83a1079a3fb429d887f090e404c2b292ad24ba168c392865d0cda4054808918520194ab601c800d033e4a86469929391661fac042487f80f6162494f83cd1fda00e400683a1033e4a4c809800d0aca0f347f683550742116c959901110fe1c9445988d324b94a4e095800d033e0b0c38d921d0cb2403c2b1866725254a7e1af800d033e36c422a839f090e120c80984d50aca1074807866708b24a4c1e08feca527003422c92b71fda) (q (ReplayFast.packedGroup 6 0x22cc21d47cf91661f3a445c8b311151fd645987f4912b23b444a489191da2242417c8ed105d223e483888e909f241c427485d92262172422c9131089224e4898892898f247c2634853923e214a3e6c8e30f99228647188fe913b23f444e47f1921a1fc2421c90b10851f0e48587c28a3b232c28e486391921472430c8c70a39131e45684c690bf22c4263485d915e131a21dc8a108750be643182f89093217c17c484790c20be2422c85d05f109a642382689087210c1344833909209a23e6c84504d1073641981cc802b1f3400a47cb8f9600523e1c7c300291f3e3e780148fa71f4c00a4fcf80d24ae27dcc06f25950b561af82d49f270ecc93c4f71825648aa791c12924653bae09591fa9d331db490841398a8604e24a4c76b2479239e03792048d3b1db434e41d9825a07623d2c76b0f491ea63b587a88f571dac3d54185825606120c1c12b03050566094815882af04a40ab41538252054a0aac12902a9060609581808bc71dbc2f1478b8ed21e2a3c4c7690f111e1e3b48786873f0d7c1cf4277825e09da0a8c12902a11e3e3b4878e91bf0c9488d438186ba0e0243cc07722f91fee2c287fa904b01dc96448018682471a28ac76b2395123603d916c870f0d748c6436b89d244f2109c06900de3c62008c309060a0b3a006c00d1ff600440348f228137159c1ab9283070d003604d8213001a1c8c400900907aa239a006c09b042600344728fe282db4c3c43b400d9f72003499c800d013612341e88fed07aa40247dc8569239e23344858825001a15a4091836b02da019c791448d9f72003499c8213091a402492d848912911236006856904263c8c0338e99091a14547f683bd239e233c486887911be3f3c001924a9d333c8c033800d0ad20d7c04d821300e20e7c4a485811f9e1404807821d0cce4c4c80548e7891212e228ac06711ce00342b481231f9e087428a92a49b630ef495849498136084c038835f073e1604807800d0ad23c8c0338fcf032a199c92f900a92071efc36087bc91cf026c0068db10a7214ec808845d1fd923960d792949003084c00687290e563f8c809901109221614162880091bf0db400647f78ad2048c98e816c86d70a9c04d83d11fda0f5480483a1001a0e441c9836b0e521cac7f1929720250dae0068569054e026c109807101fe033c7b88453256221dc0ae890b0fee3c8c0b080c284270dac7f1420d841a0bfc10947c78996108a22ec04d06be15641c0845d089a4ca228cc64b0d11145604d804d06be00346d8866d0cce40348078555083a46441c0436b81362394039812b1f26003499181af2026159446f90091d3200441b5835f0b1245741ea8185054e4c6c048839f042a3f3c7b88031009a011c2378f23267a032c7f68eeb012a0d5405f87f90ffe243443387c711ce240c92885150a3218e437c900f0b3a192c4a44e999d323e4a46fcf9311be3a660328f2291bf026c47281af00e63e4c00881031ee24c6c1d083d111bd23967c98fb91f9e2394791465f8cbe167a472c00d032a026c035856902464bea46fcfed0136004403a8fe3035e03147758f23012a00fc006853b06aa04ac2c48185042a02ec93187f8905b192c346445380860db21b5cf93013600440068db124b6061c80985651fc60dac3918725202a4044229900f105a3ee47e788d5832a47d2229c3d500ea0d7c2c0839f0906107422984d4905b061c03a812b035e16240c282e505d21b3c3dd436b813600440c3901324b600341b593390c6f159498e926086d7026c0068011030e404c2b283d500ea3ee409581af0b1206140488215008e3bac7918095017e1ffc43388d5267d061e1ea835f090e0b52008c00d1ff6061c416801107420ec41d390091fda115c808872524f5004641681870e463fec04d800d1fc6004480487290e56404c808901526460b1434a86371f7100467e7882d030e3f8c96e8f7124b600347fd856706ae23948098725202a404422b8fed00863a647dc819523ea478c807890b10ee23341b580110b460fe4806865d11bd46962ec861e9d3320b40c38fe301361c8c0d791a491cb496c7f1882d030e1c8c0068ffb0ace026c991848b058a3ee438d819523ea49ba416c187001a3fec2b3835701363e4c74c8f710196040c7f19009105a0e9c2ce8fed08ae4044392901326463ee409180c51e463bac01d92510f9e3f3c459882b25b120b67e78f931d323dc4081900924b63f8c06581870e4600347fd856706ae026c6d8882d1f724c8499181af267a22144459013121a22cc39287c711ca404422b82e91fda0a3c021846d201e03147918eeb24a2088c28a86389d333f3c7fd800d1d320ec41d392c120113a667c9800d250a3ee494e882d9ff600340ca81870e46159c1ab8e9910ce20b496580ef071a222c45988d325164052942c1871fc61c8c04d81af26464a148095199809a0f82441c5671106466491a529d8a7214ec94e4187830e3f3a95bc55525b5061e04d800d1ff6061c0ca8567018a3bac791920d812a492a893c33d224d061e0068ffb01363ee4039818707420e9c7f6804d012206bc7f1490181aa03fa40ac81505f222fc431418781363ee40068ffb0ace061c7b88fe326464c84809888b1166234c480920d201211c495b8fcf01364c8c80981af00e604ac00690150e96404429c86910b3e1be433382a72676) (ReplayFast.packedGroup 6 0x4b2e77483ab1dd94b267f083ab1fc93e567ca83ab1f214a6e1f9809ea50b36bc26a4ff99f2e0eb47c847d386120b5a0b3c00d00e21f4c00d8031009a011c0b38ff901fe0a9c942929b25923b6478f8f1b07fe084c4128f1c8427084c78c921111ce15d4443888d113a4bac218824b02dd4b2603492b9259221e42be8185042a030c3fc924522be221c1c584ff0ae23fdc77a83ff23b54b260348ee11f6a4a3c04a80bd25831fe4922915f110e1fce3f991daa5374a143e9801b00e203fc7fc81671ff6011c0268031001a3c847748feb012a0ffc94d857d030a08541b48877261e030295ec54b0cfa173294dcfcd1e423ba404a82a71f6e3f84033821d058a02ec80292450ae64a6a7fcc07102ce3fec3e9804d001a40548fd800d200e0e8c7fc529d9e420e8c78f4167801a1f4c00d804d008e4a7401881671e4e3b6478f83ff23ea4a9643d889d086219c478d51cd8f8621da0b3d28500e21f4c00d80ff054e4a94006804d008e4a740188425246e059c43c82c10b06061410a8fe100d247340618567248a221c1c5416782ce4ac403492b91dc23ed47de809523ea4aee0b680bca57301a44738887248a02f40618095043a3b8a958cfff1f6e06547e6416782ce2b44908928ea54b00343e9801b009a011c942929d00e20e7c804926f0ac203fc19f8423047e0fbc9528f271db23c7c78c8f1b07fe065456852a5a54a4ac49478fc11f62088c5dc52b1a572065410e8ff125623bba95ccfd71f963b8c11592b187fe2ee2952d14f15a248cc947529d80e2496c8d491f3012a0e7c804856124b2019c07f82a7017a4944922821d253720a40b7528f9dc20ffc7da528581161f4a93dd15124ed47c68f89276a47b3f7c1ff8ee4a3e747cc7ff83b91fd546a677783b91dcd45b61e183b71fe13d9e93b853b0086233c6d8d15f25a51f4e038809100e21f4c7fd818b036606ec7d98f1d1f923f842ba821d00ce05ac4149245017e02540628ee48fa701c40068091018a062c8d48db10fa606bc78e8fe71f923f84338856700d2471c1c58723110e227421984ab09723f923e9c18b02ce1f4c7b3923d0e4612e48f647d39f621f4c908916d054e465a91ed28509563d9e7b38f27232719c48e34f67842649ec8ae91c71f791f4e10983571e363ec4771812311ce484404a803b111a0a9c3e980c901fd36c6006835f073e1fec804926f0ac214ac28f81bf247a464c0c5914f24563d9c9478f251e4e3c3c79787290b4e36c4468929b1e3d3d9e7dd8fbd1ece3f1439485a71b6223447da929b913a0e0494bc3f908614a3e0c59233229f3c6c7d88fd71dc6019c8a751a980e202440c580c5001a46a4935926724c6059c1d682131f7a45fc77751a980e20d7c1cf926f0a5646a491ec0cf005e0fdc21151a9801a01c40628091031640241cf8561242606fc28f926f232712e48d482dd2325484e9099247247a019c10e816b1052491405f80951dde0f0c7765285a50a3c9c7908f190ce24a2e8f588e6a50b49ec21988991186475c9428fff11ce3ef2942d2831f6e084c3f5528380ce08742b4816aa4f740443388fbd0aea48ca93cc89d0865227e219889f11a549de29d85a2a4df16041cf526b835e3f9c1d68fe0a4cf3c9c1d68f20a4c73f341d68fd2a4b73c9c1dc8f1ea4b33ef41dc8fb4a4a33f4c1dc8fcaa35312e43a8842309960fbc8d452498ace19c41c591eba3d610ca923cf2507863c9a91ecfbb07863ef2919c067043a05ac92380c2a45719c4334901ea4273f441e18fd2a423239c902d28f1f7147ee3a984b8a2ff087404a85752279059e7908ee9012a3edc7e6821d00ce45fc05f80cf248a03fc41482a702cd47d61ff91d2a3e70eb41d18ff0a3db084c7928fd122ba3eea8f1c06922b9446e88d88e6a39b3c9c8108eef00d215c48e5c0950716221c92280bca38f159c2d388cd11a2475c44e838b086201a41fc8ed907fe100478f8f29238715541c051c18ce219bc80e51a9870211aa8c6c4cf084145fe7e68f211f6e3dbc7748123043a019c01d8095017e1fe4922882902ce05ac153850d01fe03243e4517d837e40248055129a2523f428b6c2131ed23c3c7b3915d91ce15d410e911aa29f0254115913d817e491c0b5500ba0163ff41d69016a25311c47ed511b911a4bac0b55015a02a3ff41d18feea02b0edc1d58feaa02749240b750119f9a19c47ff500f9ee60eb47b7500d91c218e2805c3c307563ffa804c589073d3fee2bd839e9fdb132c2104fe38ae647b248fc35d2579244e2bf926a921b161c909445d87a21172485c067249504f6090813c8cef1d9433b48d58ad22352483c56923e51bde39286f691ff04ac8bf48fd8ede1352476c3b124ed238e02e929a9197018495d48c986ba499a463c06f25bd22fe1ab9258917b04848d448b38eca4702458c769239922be27791c28ef31d943bc4137824204da09dc12102750d9e1aa836686d30d541b4436f86aa0dba0b7c12302dd059e0918166871b0d5c1c6416b824605aa0b4c12302d11e5e3b387968f3b1d9c3ce47998ece1e623cac7670f2922b63b2912890eb1d948a747758eca1dd21c7c357071d1dde3b287768f371d9c3cd4453877a114a40bc875102d202e43a880a90bf22fc42f4897917e22f2433c8bf112d202645f88089067219c41947d390ce1f4a3ffc8670ffd1fb643387ec8877)))) (q (q (ReplayFast.packedGroup 6 0x12441491fb10621d642e885cf0a96192c345483180ca08540068fdf1dca48f404a816d817e05b41b448298afa06cc414925308d120a67b581031fc9143e7c88f8f1dbe01a404a83ff034b4b0405f40bb81d601cc80480f102ce00340d280650a1e0244018804d008e012405d87cb105220c496290230ace19c41c591d7119a12e439187510b3e14e429d8ff4906320c449c901702063dca49cc56707164ab444248319eda040c7f748299fce3b949108fde8f973f4c7e592211dc502ee0328fff1fd63ba47b7835504260ffc04a80cb10ee21ec98787c322ca24e405680bb04863f32287c00d02ce03c407581a500ca01cc804818b035e3f847e4808b018a143c7f391930e4612e2287cfe71fca159c338838b238e221c255927885ab038c06c4213807e47d20d2c07320120694048804d008e4c820d2c1af1f1903ae0758f1b05aa4b647908f1902ce3c4c078800d11ce221c44e8ff91f3e031476c81a5042610c40778255190506961fc83ff071e3c7a075c2d50b1a03c40b3807f10521f2c1ab8069201e3e247cf80c51dc202540d28831101202f43fc9245110e0e2c936850f08e603ac3e4803b021d403e3e580f1201b031495c4f958cba10c23e5c2d525b23edc7e6821d02ce3e44032800d01e220a47f080c51dd202543e580bf261e2264218865d200e1d542e84829831606ec4148fb300d245747e44829a5b206ec7f045a7818a3ba216ac0f102ce00342d38f131e323c9c03585691e3619c40ca82d51e4220a456980ef08e64a3479284b911861c8c97948298b4e059c78c80f11e4e3c6c414800c9f1745441b342d580ea0b52414c1950ce215a4789808b010e0b5479088e7110e475c44e88cd086249dc2d183f9269e3c7a16ac1950ad201ac16a926f1e5e3cac930821f11aa20a4280900c8b4f03c40b385a71f1603149a580651f3e4ac495c8fbd1dc2159c8e54f8b8b4e03c40b3800d269601940df818b011603147c58f9524da221c8eb889d119a4ae47de8ee11f62159c99d86711f6a402e21885a307f24d3a7cac47708e647b495c8fc50e8a12e27c5cfff1f6e3f3477485692419242e04a890a8b4f03c40b3800d00ea0b54937839f0ac2169c0488031009a011c0248f8b1f3e4d047ca92c50d1a403c915900aa01f01947e98fb11f963b8c7b4812306aa02548fa80cb23993e567ca900f1906093c1248b4f1776073c11d500f9fa2040c7b44f9f9f36403a7cacf95202606547cf5013a02e11d48104f959fa211d47ed4f8b9f2e3e247ca81951f15403e56980ef1575169e03a839f0ac249bc0788167001a062c7ca85a7037e03148a7922b258a1a34805ccc701de3e6c62945a7801a03c403a926f073e15840c585a7018a453c91592331f7a3b847da928f24ee00fc8a891d29f3f3eec23a8fc49f370cfc08e45a7801a059c078807524de0e7c2b08f9500ca147c16a804d07020fe4062914f245610c444c889d118623447cc8fbb1f7a3f1439485a69f3308740b54f959f2e3e247cc8067045619940b5882911862384466929f0c7103c600680f11f2a3c640399009253a4cdc9334f9582ce03c47898f95001a3e6c7cf80f11e393fe60dd8f1c9f37499c793925b00ea0b549378569009a115c7978f2b01223cb415687250cca062c29c925f248103c67ca800d01e201cc8048f9b036602440268f9f26913e6e0788073201200348f9804d24d60242078cf9501e23e6c7cfc75909713e762ba821d20253e6e7d9800d1f2a3e6c078816723f603147cf8f9d26920d5c8fd84591fba048c032821d1dca3dac04a80cb00764cfc05f4f9da3f6401a3e5c3f907fe3fac1c7c04d0a9e0e020b7c64b084903c67cd8f9502ce00348f98ff900ca402c091901522fa03147ce92632562025410e8357017e49144438829071e05bc07887cb00761164807517da02a00340b38ff900ca03147ce920d24c540562b485751ffd402e7db83ad1f793e7677783ad1dd13e6e7ca8167001a01d416a8ffb24de0e7c2b08f9b00ca3e74048804d008e49648d48095201608ac9aa902107723fda805d01f07723fca7cec00d02ce3e5403a82d51ff649bc1cf85611f36019428f818b018a3e7492891a9012a492c92c4f9d809a4bbc1c04f9ba67a3e5c7c48f9d1f32013422b80670cca08ac0488f9b031614e4392925f02d53e56006900b1f2a491c79292d907563c82805d015009a01cc80480910366402a7cac00d202a059c8be921320163e542a781bb00ca03149a292cb012a4d4c96483ab1f76406c2ba821d08ee02fc984838ea593153c9a980651f6e0874964900526ab0ab480953538af21d0c2e752c98ac215cc2e787432009484e80a804d00ea3fec1cf80910ac2062c0629212a2fb00349649015009a01d47fd917d01214d460219274a69f14d41c0534d871649fc2d4534b9f12019c7c88f971f1606548ae53499fc20e8c7ef53478d0217229a2cfd107563f329a1c12b0b064abc017827101b14d067f38fb3032a3f2299fd2450f954cf67cb83b91f1d4cee01f856723ea4a441c6533988ca4ca62678414a44300fc8fa856724414c8676f8f971f223e3c2b38069007e48848fa531d88e611d4802516d913a21ea80ad01500ea3fec8b68fef0772405a97dc3810ab2119a979c8cd0b5316a427f85a6a5bf3b7c2398eeca5bb404421852db8aaa4cca96cc0751ff5) (q (ReplayFast.packedGroup 6 0xb1c187803f07fe0da443d900722ca1e0c05681db0c41141e7f784731f1d14061b780bb074218e41c180691ee24c8c062850120423bbc2b880950716221c92280bf042a3bac2124501801a18e403480bb0742159c1c58887248a22148af8f7106de01cc0d780c507063cc428083db26421f2c28385a71dd608547df80bf00064b4a2d3c0690ace0e2c442915f0b4e3b9c77892d300063e322d3c0690ace0e2c442915f012a084c7c68ff28a0f031428385390a763fd422d8f6c8a03003403483a10ace0e2c4439245035e031499187fd0b4e140447080951f1a02fc45082151dd5238677687291de9228681387292031140603485670716475c46688891142221c4709245264606bc039859f0a02140c7948ee30b063bac9578215054e02fc04a8ef525be1be2771c0690716221c9228ef1012a02f22d3c0690ace0e2c8eb88cd11122284443924500e63f442d391291fb63b8c2cf80950a0602fc37c8215054e06023fec6710ffa3b8c775809525f13dc631c8069001a02ec1d08f7107b63e5c7f88fc31f8a03147774fc3801a02ec1d0836f00e618e47b883db1f2e3f4c7f880692456160c7e14fc5807e0ffc3f9489b89ee217445b47f38862226c44c915f23ae1fca7e1c08f018a0614777821502db025401f816c9f7b02540b6c3ff02d93e5e03485670716221c44e8f971f7a10c27e0c5011e513ef6062923c9f2f19c47e44f718c7201a41b7807301760e847b890171fa6023c0628eef012a3e3480f8583030a4abc10a80bf248a221c93692a908e640841658f969f1b01a47e7822326153dc631c80bb00d20dbc03983a10ace0e2c44392451ee2160c04780c5030a085405f80951dc93dc61c184248ffb19c43328fd68fe309ac14d463981760e840068639093a0f547c687f1018a3ba410983ff10f6227496e4639801a18e47b88fff1ffa40441b780c51dd2025405d83a1084a4c8c80287290aca06bc03985831dd64abc10a82a705823e44032931d017e1ff498788a1119a4ba27b8c63906de01cc2c481af252a3dc27b7c2731d3118e67f0836f1f3e4c440398589030a0cf410a80bb07a20d7c09583a1001a02340628f6f1b6a3fc47e98eef007e0ffc80a901d0c72107411986590c96027c0178271061e408c3c187bc8c73407c9158431113622648af88dd23b6140427f86389edf02ec1d0800d1f7a19c47ef923d229e3b9244fc5a91ede227a7dfcf8f1dce01949974fbd842a3f2c7718213018221da7dbc1d70a653ed626784229ee33dc408e40c3a2a216a2060d30f0017030c00580c09f13233c2cf4f3185824b840c04f29844618e278cc5270c3d236e14782e88bc3178404c81d88fe31fc47ff83df1ff91fc61ea83d7202d169e3948fc926463f6a229c45322a2167a1b7c36f1e32003405d8f9f0fe23c8478d83a111b63ca479383dd0b4e3c7a795c4ab2005169e4738887113a10c41ff85a69e530e8446d819511ce48448eb82a7119a16a478e872305cd236e338866f0cd23c9c7948f311e56471c3aa8f1c8fe33c6c1d083d707a23c9c78f8569032a19c493b88cf22be084c2d3c0c51db10dbe05d83a1001a169c0348fb71f620dbc7dd83df07b63ef42b3838b110a221c3f89245113a236a1b7c00d1f6e3ec42d380691f3e02ec1d08fbf1f1211cc9368885110e1fc4922889d06de0f7446dc0c511b53b86364846291b73ed4770928f012a00fc21880ad048e02fa1b7c0bb0742169c0068fb707063ef47e388db0e521cac7e2836f1f85236e7d88fbd11b602540628ee09f7f0e840628ee1012a3efc1ee8fbd11b61c8c7d9872925e23f127dfcee100d23ed401f8fe491b701a42b386710716221c8eb9245113a233405f84311ff2167c11183f91f7e14d429c8fc11f8e17647e1867f11b53ede05d83a1201a169e05d83a1001a169c7d88fb707ae0f447de80c51f6a19c49478ee1229f10c48b68212a02b150404a803f03d6404e056916723b5400e2518d089edf128c57645a7801a02ec7cf90131ede0f747f58fcd0742169c7b9c21d00ce472a7b7cfcd07423ffc9589011202a453c9418723118623342d192770a723e348018fe10e520ba41738f73052a0b147b781032695404e1d083d707a203140339013239a15a40ca86712506492c4618095119a49dc77351cd843a019c7f88eef2397025401f83ff017e1fe4987915f0fe222648ed80ad086213fc128924aa027019c7e58ee320263f4a8e3c5770a9619f42e5514fa562453a49cc1951271453e7e689391ffd3db68af806906ae3db477380cb012a453c3e451a987fa474a8c9d16d08613e368c983d51f19464e7fe83d11fdd45f61f78412a2bb0d04187514f842600ec7b65013812a4aec109500f901e44427fcc5370cd6167a15ec2bd01fd3f9604a8fe49fcf131c4064fe587fe3f9443b83689fcb4c3c05e46378a7618da7cfc08f01753e361ed8fea86df0dbc2124f7380ce40148ae8fda9e5b4a0c33891f092734a0c33888c325e520a61c5866526290dbe34a87352439059e46680f1a3ae239a075c3ef239102ee006816701e203ac039900901763c4c790806d10620244018804d008e012478f8ed907fe24e4793857d10521d3478e8f2d26461514797836f252222fa49cc06d244120c60d78f1c817700340b380f101d601cc80480bb03660244018804d008e15f40c282150a1e) (ReplayFast.packedGroup 6 0x20644618f991ec1032e33883ad0b45010e87d8f0d00864274065850108da02441d083d507b60f7c87390db220e19c42b382a488db032c786909d009a012c86d9025041a079c2364501a13a016c03a807321ce416c8bf8f608197427478680432186032c02683db0122016c03a807321ce416c7b08195012a441c7ce8759262d032e84e8f0d08ba3ebc86d8355007e0ffc2808f61012a0194065807500e6439c82d83a31ee5032e22e8faf1e1a427498d80911f0e012c06590250242079c3e187ef01591406021909d07420f541ef90e7220e01b433887f288bb3c34021909d08ba4c9486d850107420f7c87d910707fe084c33891928a1f227421845019e1a010c22e932521b6427492a804b204a083477181e721f611b61ff841b15151176861909d031606d40dd81af204a441c82d853d0712206446192831ec10e2601e81e723a9080622d910a82db156c0ab4043a186010c880845d204a05b41c4905b0522239445f416d8712416c49c910700863bbc87d83d121b6143c22e9025009639dc0a881db02da1a247b090c308da08042808f0c8a0f09648fb85a88713010c77783d11272441c1c4850682db010c77783d121b6440422e90250a1e012c0ab855b221624e4883872b0a3e054484e90fb0ce20e2403a8e770722227c0ca90c320b6239498881851f5e0aec15f8215039e3d84032830f040205b47864eef808601d4287845d204a012c0484b4f864e44fa49cc50f008601d422e902500960f5c04843898a1e010c03a845d204a012c1c4450f88ba40940da90c280871174812910121ce24e488383b1018a010c0c581ab20b63d848f1909c8087143c22e902500963c340218157064e2d3a021d10121ce24e488383b10ace010c22e9025009615742ad90db221600fc93a887723ae032492a8fae969f143c89f910121ce24e488383b100861174812804b213a3ba482d8b4f1ec13ba60398090969f065410e8a9a9273439c8808939075643ea49ccf6121f6117481281b9009615440ab850f0086439c09480c500d20c9c84e8f0d041e025418481d31f1a44242bb85cd0b9e19747e290db06ba14cc3648e988a1f010c873845d204a012c880909d018a3d8487d8f0d00d20eac2879107037215440aa450f8ace19c41c58fc5110e436c44e9297070d010e8738939011e022422e9025009639dc1f088a10aa2416c0ab90c31272436c1d0845d204a46dc148910b1f0e1514021850e9273023c1d0845d204a012c84e8e770aba0f740ab8155220e0c9c2b38f6100d20e2c44588d3018a24e47868195012a430c82d8f8d08da442249cc45d204a4404476910b236e430a418d189119e168a22ed0fb213a20c47d78ee31ec23ba40989101169e0314786820d03ce117487383ab23c6416c77783dd12713bbe84e8ee300e2013404881b31273128c25591070a7a026a22ed101018a01c4026909d1cee0f4404884a909562d5422e905b1272441c775838e88bb23940d9845d0ec12d3e5a7806700d2416c77890e6969f2d3c7798eef220d3bce880909d078619c4924843321ce2264461928320b63bc647290c29ddf0e3c27283ef018a105a418c0c510612d3e84e83a107a20f748739249220d20c67b08ee90262440484e8f0d041a079c777883121f62d3c03a804d220242748618461221602440dd81af220e416c1e1872b12712d3e074910121ce126423983ab169d3bbe84e8f0d03ce04c410680e91dd244041e883dd011e439c24c910708e6066c5464eeb89ca4cca774d0db008a1524880909d018a3d8487d8f0d076e079c1ff809520253b9e44087d502753b960b385a29dc7066c0c6910720b620948614edf8ce243ea76dc20102a13b662bb934691c315248ea915725a522fe4188fae914315f42a892af030a055c8938154911315740ab483182063e1a3fec305041d1f2e2ae81548c73012c0a845a788b2436a287d2a725a5141e87d90db0a0e3d84287909c8ae30114969450f8ad23cb2283c1952139140601f809507fe084c8b380ac88ab15a40cb816a889715d4037821f22350dbe2b383ad0716221c8eb889d119a402a1b4c58322f50a9693d8212834b0cfc16840f388aa112a064c06d230902ee0d2836f01760e842808f210a0e3c4c036883106d23c94239850f26463cbc45f8889054a10946b380730b0611b495782a702063c3c024828d01ce0324079450f834a3c721b4c1a501760f6c78f83df1e4e00341d083688a0f06941b78f9f0a0201cc2128583255e0b0478e4501834a02ec1d0800d07ae0f447938f1f06d3031476c83ff254a084a0d2c36f0a0206cc03980c50afa061410a80bb07ba0f5c1ef83a1001a0da403485710a0e143c776809507fe00fc0d2450f80e606cc2be8185042a031428380690a1e4b7c76f926d110a221c8af9245017e040c0018edb24ea3bcc772874f2449143e0348095007e02fc287924508e6221c936450780d2141c7df930924d915c61b48069001a0dbc28081b300e603142be8185042a02ec1ee83df0742209443c85a71dda406c04a85712619169e2d38ee500d205b22d3c0691dce4b1c7fb436986de140405d83dd07ae3fac0d98073018a3ba401f800d07fe02542be8185042a0e8421282331f9a4054800867d0bb20da47c880651f790da62a581b300e603141eb8ee907ba3fac6d7857d030a4abc19e83a1001a))) (q (ReplayFast.packedGroup 6 0x1ac82d8e770a9e43ec2d388e721ce22fc20692308467024c035905b1ec2010c76b8233220e065c2b48461221614e41b6910107921cac79484490b490db622c80928467010c76b80330126015c035905b08b2440411990e70aea0ecc8f4818f0a024092119c54f0126015c45f83ef0126153c02b845f117e028420b40938126430a068c05102a9024e7c380431dae3bcc0218ed702023d84068910700863b5c01a805d00d6416c0cb8483010a15a495f90e701261f948af8faf00f2122493783cd06d903460218ed7006a01ac82d8f6100ba0344812818f1dde439c2ba909d1f3220ac92b87ef0109034684e81b70aa2024c2bb80431dae00d4035905b1ec201740c98eef020e439c88085750eb2232c2e7882b07424a4a035c0431dae034488390c3104a3ebc22e80d1220e430c412909d00863b5c15d9025033201ac11990da8577015479742339f5e010c76b8459020a4402035c09300d6034488390c30466442c2a38f3100863b5c7b0805d0fe60aea76dc5490ae1114602880c6846715340d8874f23c1034611980930b0611440218ed701a23bd2414c07705824aba068c2330126160c068845180ee4abc16090c281a3120c11980431dae3d8484e805d1f5e03444148451006200dc01c90251112436a228c0431dae3d8402e909d00d608cc2418faf01a220a40cf80850fca462476d902508a23dcc45e8f0d03b63b7c86d80431dae067c073802921f602e4338837115ad3b7e24180431dae3d8402e909d033e02143f28edb204a457c068910b0a7215c276dc48300863b5c7b0805d213a067c04287e522be08cc7d780d11052442c29c805502ae157496990da9053442c29c80431dae067c13c8edf0fca462476d813b10513b6e0218edb1dad3b7e0218ed7010a3b6e01b88299db64092068c0d1052a430a068cf61213a08cc14c902508a20344073445180863b5c0cf804f00ae3c3486d8f730782208492b8f28853301542ad829902ad034611980930b06008c0688185255e08d4168829505d21d2c88642338906010c76b8f6100ba42740cf82331e42436a119c0930466439c03d80431dae3d8484e805d1cee114424180431dae067c793808524ae234c76f88289e4f010c7c68ed68467010c76b83b50ace3d8402e92731f1d01ae0218ed71ec2017432e806b031608cc7b890e7057e3c9a7b8cf71012639dc03d8f9108a344041e69009083a11448ca4f919ee2120c0c5865d00863b5c7c7925711a620a62d4872b221611844144f8f8316010c76b80851f1b00dc793cf2720493dce29e83889ee3062c0218ed721b60f04790c0390a760aee0428db10fc908ce119809280d73d8484e809300d608ce8838681221901ae0218ed7033e1974049858300ba39dc86182bb03064c4495782350466439c0118017057e4094035830f050a09dc29181568577430c0218ed7033e1974049864b05753b8e435834c8a43210412c406b80863b5c02e82bf204a01ac7908f0c857f159c1da8ee285770aec15f80930b06010c76b805d030a008400b807b21ce0ed42b38521204a3b8e01b853d1189148673b85211e423c340358ee29e43159c0218ed7076a3c82290c15102aa0a2c29081d9061d3db629e85630cce20c41c44f2980660174042436d86da436a49cc1a92529237601985630cca231646280848907010c46e8ed68403120c26a40938126441c0218ed7040223761e390fa8403080449c80431dae3d8402e80851ec2442404991070ac624e43f1925711ba234c84e86671f82168a793c1a921853c7611584549dc707ec1874201a1f6024c883803100863b5c01b90250072436c01a8f8708c2442c29c820121ce44242b189390cca168c468889d08620fe41c383cd220204147d790c310ff033c14880e68403442404991070ac624e40218ed70706018c8f48031007200d486d8f8721f619943f3836f0a7208041f44829820e3e1a3f3c5631051169e0218ed7078a0eec2d39100817f15bc43f4093a13a24e488480431dae3d8402e822321863cc477188c323ae4c3c793905b0afa06c405f8093012a3c3479490e700f64c440c282bf047a073c7b6804f01720fe487d86691e3a0214218889d0fcd3db67b090c300863b5c884909d1dc6230c793905b104a3bd2771d0c31e62010c76b805d12721f8c04287f380863b5c3f990e71dde3e1c45090db08b23b8c88048a18086228476b4f3180863b5c0188037006a40947c38f2f836e1544796c29102ad3ca63f98fce9e4f15bc4654f258a92476a2b6c56d1e4300cc8f44f1f84d60b4278ec0431dae0e841dd83af078a436c873910125fe01ec2598ffa9e2715bc030822b010a3c3e8fe816a927311b449c910700863b5c84e81930332416c8619025104a015477ac45d1f5d3bce08391009de315ec3ac83d30b9d3bbe0218ed70202041c7d791ad22013b8e1e290fa91430eec87d45018316010c76b8e770aa2055c76d8faf0a0201dc4504edb80863b5c08090c305223e1a49cc0431dae067c84e48bf879e0e0244fc589030911b60218ed708da40940cc909c8fe7010c76b87ef875e43ea236c0431dae430c2368501a0b6064c84e446d8316010c76b909d033e441c2a8882502ae3ebc148845d82023e1a035c28b1db5010e06280430316430c0d7905b213a11747d7806b0376441c2b481b5204a3c3401e81e7117a) (q (ReplayFast.packedGroup 6 0x4dde27684f6a5b74b6c20a501f868e1eb480f9196a6eb22cc9b9c7c122dd4dc627584dd09ed4dbe32487b30a294db607e8f9aa6d724743cb82ab10b54da618282fb04154d9e1268910a6cb13dc8d8d1b10f314d8e19e87eea6c30d1c3d4535fa37613e29aec6c30f114d6e3238514a6b30c2417e813f04153d861938f6105394d5e19382df027e3d847d7535589c6045a9a7c6530e021e929a5c117102e246c3bb53498c9a14ca9a3c5e50d154ad638092b4a68b0d1c28a87a90c824ad28cbc34702390566028820502b1102e205840f09a90ade2a9928e856b0adc17982b488ab018422a4f45a2be3b6a32fc5370cbd3cee22e83d7071e3a3e27283ef23293a2e03891969d133a24745819f032e3cca745cf4503263cea744ce891d160654747533f895a12ac2538cc4a67b121c38d533b8aca1c942d2533784fe04ea99ac06f0fcd4cae1b883ea9b6301146d8416ba65605aa997c53b077a23528abc54922ad3b9e2a480451dcd4c8605b861ea23701bc88d5157808a455a773d27504fe3b9a98ec0c503794c5e022854923a9481e0139206a2af476c8ab91d4a23715d488d4ef183623bc298ac06111a94c3601992a4a61717643cf867f0cb545c68b88776a5e7014497952b98a961d5495c5309882202e2983c71505ad4be63e89334a5e7155c1028154a5d3013c05c52e38a92011440dc81b23a94b8601c92a4a5bf063c042513d845615bc89e516da2da476a96ec537032e168a96cc4e3064a1dda965c7510971227e03d889ea59321ac1a452c7906e21ba960c07508414afe10e8a828adb0ebc2b652bb843e4c9c05f4483808a1524241915723b514867b9852110394ae634185caa5631ebc3c552ad8c9608e2952c19325c54a7e3348430a53b1acc34e51e7841218928bbd1770c4147468e880ac9f27018c8f38f92857f018c15f4f7383363dca94bc0570c514a4e031838ca51f17648ff43e786ba0d7c1f352878aca1ca42d2527b8296082293cc6c10f1549ce3ea851ca4db0f643ac85ce922b24548ed526b809a01242325267a326476a931c0630cda14dc0cf83b50ace231292fd1db23f2021280ac4032029496e03f80c6a4b3088c12c52518afa06128f7c21f0ade018412c91ef02d5492e1af8426a31f087c8c7524986be10828fed1fd0109491e1e883cf0381491604781c0889f113c3f24831833620c445e523d855608ba458c4e7065222c20a9c29302a5183605581168c0318043068532a45715542a98462a44b136c89b8776a4431c2c07e849682df0e440b7521b86620abc1a6921390ae21b2908c76f0bbf177c26a520d825a04ac11b51fb89ba3e328fbc0e523eb1b2423444fd81ee03ec01741f98c2213a421e84b106e207e423184fd23892176276876709ba21728f9c1d5047947c630585ff0a651aee35d86cd0a6547b62768ef5236213da8f0c4eb09da328a77ac3391de90bbe8ad84f883f316b41cb83e083e707e417781f2a39b4c1c21351cb868e1efa869d0d31d9e0ea486f51c782e208ea8dbc39b0849452e18a8245229546162ad8158a2ff196411d423f8e061ea211dc23f060a08ea8b3c64b0479453e3d98703129122ce38182e489e7136427988b2a297072c0fa513382e20b4a894c649221b0d143d5510b869644263ee8798a20f161c0c1510189b621d287dc44501b1439e12381cb0be602ac0fa50dba6221092861c7fb20120b3a7cbc0db1f2d42762949286a0b7137c3bb503383ba0a02813c90511bd409603b8180a04318c43cb501f8ff6109277ac4ed1de9406e0e5824703e9406626f88b2a027192c21150118d861e2a806c3f7013d402e3e78862a00f1c3c38990058c1e180c2994fc389de3f0a801c3350f311a1e315858d0d0d3b5e76b847c9fef02cc7fb5001839e19641a2823c9fff04fc14d4ffd8c621e6a7fbc0af005d3fd609f81bc9fe709ac14f472f8daa16343974ff1a2661dd27f7c34b1fd7447c3bb4fe588ce133c20b486790ce10127f0d2170f313f7e2c181829f9b24743cd4fcb831e40ca7e2c7df12113f0e36f87989f830c9427185e50eed3efe3bd820a9f5f04fc14e4f9f887a12527cec3990a653e5e34f829e9f2305741584f8f8c264582279c919112e13ca794c7670de209847944f8d81c204527c3c261063e1a9c43a80e122960a0a7b8c2a31ec30c241054f318986101a797c7d912453ca690d879c9e4f1bc43cc4f2181de0aca786c3391deb1b843cc4ef384c2216a777c27d03ed3b7e2be8182917f22fc0844ed7914e249a73bc6d50f31219e433891891c70d9420248bf901e2012450c20903a6187a423c4630fe7015c8e1415180aa05423f7c171046d169e2a881528a03054c0a8851f002e0612241c549071111b62a8845f8096055222ec3d725b110362a7891e86db034c017423390360e22049c7230b5101ae2b4806108aa4a341308337046220ec423404380863b5c035905b012608cc0c7846d00aa4092119c36d00863b5c7b0805d0466436c01c80850fc6230c035905b081a3e6484e440d86da010c76b8f6100ba08cc86d8039010a1f948af84ff25a50db611988a121b508ce049805708da08cc22c91008467024c87d85a70466024c02b80431dae3d8402e8085020a00dc7d790c310fe4092119c06b20b6010c76b8f610fc6230c119910711c64272119c7e323ae08cc786809300ae) (ReplayFast.packedGroup 6 0x53262ab914ca81f0cec41c940ea98f02842f291a0a98b0cd41a7500b82ca058c80553ab866e247442993ab10b523a625988e8a9873a3c5b354c18e0a0b42a5fd11f11bd52f61fe8f248cf7165c33d54bb8d8e1adc9c954b98b0a1c62a5bc353124d52d62e1868ea9674fec0f74779902e1de2a58c4230c8614cc3008559082552be32087a6a95b072c40a54a389a21334232548381d2042a7e9c57729053f2e89a834c9d5f1934a514e959d2a3f4c7e58eae9d2b3a540cb819d1f614ef607c80f5277950a63b493610a2a15fca1454ab830240aa810c33720413ac6758903d031e3f7274ace9503223a7aa54c0e926f151ae193814b28d5529e2c1865aa94b1eac3d4864d275d528e32986baa9430c9c36686190f11527e0cf8193208552761929122a9370e4c212549988861bf435b93e4a92f4014a4ad3dd0a65524e28a93b129231cfc3e0548f98e61b7c633548d874e3b125a7c325169d522e0389196a7af0c949eb5473814251ca9a5c32509c64d2a3bcc91b0ef152263408424a90f1b2414e54858b5e14caa41c5790f5952061c8841e9d53203c9aa4e9d9d3a3aa2a3fc91d0f2d51f60ae9044a8f715e438c542b8c5650aa9a4d34f26921eaaa3cc33b1f8522fe19288bf224551de144830ea8eb214c406547386a64d52a38c26b0e0a0b3aa23d44728df01c407f546d8afe427438c546b808e0822a34c6d50f39487e0e381bf00e6487a1b4c07306d1519e3829360a8cb097c151546389de3ff2a30c0e9232d517e0e7945ca24b0d0c892538f8c1e4e3aa2ec34322cd516e38580fd05a151661a087152881515e1a09424893312cc24c54539fbe514aa2ac4df08021dda8e6c07723991266883848d030201dc24c5453891a109274ece9d03223b52a28c3470f665092a1dc26b2826449c3b6943aa89f0cc41a653d7a246237c06d93d6a89b03bc37882b49fcb13947f2544b89ca23a2116c22d05ee0abaa24d44701fd207e40f86ac91ff0d1c47f544784da033c14d5423a84631d2a22c3190ee9510e38a87aca883191c3d6543f8c261ed49ae50218dc240829d5d3ab0f2d50f60ae81a0a87709ac893833d0ede4e62a1cc6c9054150de2bf8720a86b04fc10654338d8e051c15054318c2a08329a2c5150c764d12964d14b062a20d4964542f8aae0a8aa16c1d727b950ae36a87aca25b0e441f1477d8efa44b435d5429a25a1e32a13d02b1dbe41a2a12c6470f55508e57c815d17bd508636a93b0a83f05c4167541da74e24a2a0dc3910849506632592eea82f04bc9ed4b4fa232203c27193550eee02842f28b4ea82b1dbc0e9830ea8270c9c0a686c7053950463158422a81f4dac117540d8c561a22a05c14d0d8e0a82a04c7b32475501e2e1813f037d50162718776a7570bdc11382b0a6e74eac9b9540384da44929ffc4e3064a4ffc08a54018d8e1d829ffd14711bd4ff68a593fb906e204a9fcc07703094fde0a693c6a76f13949db53f586e2106a9f9c7cb08d14fc62ec820aa7df0c9c1848289041123fe47f807702394fb6077810aa7d702849aa53e982ba40aa7dbc30905fe3eda9f3c30905fe0a729f2c26f0d394be697c9350a7c70a7414f805502a925e64ba89790a654f864048870a7bf17c45ae53dd87ea178a9edc26d005d4f66363875ca74313941b893a108c54f5e34f82a2a75f1c4c9d753d589ca104a9e9c4cf083d4f462c2871c9f6f45047db830e86e70dcc29953cb86664f2a9e7c0e902b60ad2803d13506a124263238341200e1eb2405c80b12114f3609f81c0a7970cc45cf53c984de0c3a9e3c3770da2157a9e2c5230a3e1c729cbd39705454f0e187914103a614ca925c36124954ece19393b2a78301dc47f53bf829a08329ded12d241500a601480fea77701cc0c053b985ee08ba9dbc37108254ed60a5820ca767082c142c285061d4ec61a387ac8cab195429953af8e1e14ca9d6c69f273712dc9cd53ab8e0a0b929d4c331226d4e9e3ef834ca74b19242e28688a7470cfc1875359864e04fc9ac82a2a743133c209505b8bde416a9cfc147038d4e763e5815500960faa1b9c3730abd4e6e1b88468a73314cc384817f059d4e5e18482108e131bfc3848532a72b097c14f53938c7a190c29941a584d606929c8c13f038d4e3e193814d271b073c105538b8c7e19142994233833208ca46ec3c711b946ce3b391b2a66b0eb499a513d80ce44f296ec56925b9489618c92249f270ecc7c9531980d24c623f3c3ad0fcd032e2b380ca854b0ee41524ffd86763ff296dc3ef25b5197e2b1865ea67714e499d53378a8e4cda936c54f24d93e3618e8f8c9f5f0c9c7d74f6d83363db215fc19d057d3c760308f1c91b71d2c46d48e1808a238215ec0d505793e660338f9888770d6c21d4843824e210a134c12704d120ce09388328f9b049c3e641cd824a07329c4c3210c193c9e19c8f26a6bb0ca49ae5355864a4d52792c0451e494c2e2bf930a82a7156c0a952cd877e4b32941c195250505662ab81588f9701643e5446d837211b21c7c3dd071d402603d90089e47016479153878daa03a424b538589b210b427c460d89c218329c1c4e1258618329c0c4e1069a44d4306537f89ba0c7425584f722b647ea9bec387256e08227cbc32509c6203c88c81151f2e237a914c17124513c9e2778f26a6f713bc19a86df22120d429bcc3430239))))) (q (q (q (ReplayFast.packedGroup 6 0x13ce21484f2ac2b11ac34486d10c4d584e26d9444ac230e1c1498468ac1f136c26c8c96a7a31eb49e493d0ac1b45049edd3db061d582e44b84f8ac13447c1a850538446087482956078456423ab02c15d207d580e265841e9fe30c647f85601a0fa3ab41dd9074abff12a45ab55fda2324062afdcefb03da3f42158c331056157e62548b08abef419c820821f21793dee7d48ead02023deaafac89709f557ce2558730abe3163434455ef848a419a23cc4eb08f11b1625184ab193d00a601080288d6b1ad436255ed87de02dc8d0467b885619eaaf5d389226a5362889c33522263f0aab4c4e72ad157a68898ffcab3b0d0cace460d815617cc30655e78486579a164c2c90239579e0e5822e82ff05fc32b823aa80b0c94407911926aa501405095a4a2873ff48a1905aabcb138ca9b88aca29b152c8a655e38ab61b4aaf0c38108d1577e16e801085930b24187543385be50ca90bc34728ce08fc07f42c98592485a0abc1570046148c13b55dd8c321afc3c4550185f61e2a90bc0d50d3609da7c8c3390de2540490b8f90abb704cc56353b982ba4ee47c8558d923a22baaa2d58d2a8957668898f269e5f3cbc3984f2983963ca2aebc2e920e557561959278aba70ce4a8055d1818a3a52ae7c22b207957361719072ab970c4c141555b8686556aae4c0fd26f115ce2b785730f2d4eae3b393aaab8f03ec1cd807cab8b0c4c1a755c386321ddaae0c3fd1979563618f958c8d33161434c55bf8daa1cb2adec1cb063621127a3c51f0aae3d1aaddc3f50c4556e641a884504fa07c2a8fd14d0bb2560a9efd3df19e22dd42f98d16a7bf547c2f793deaa3f547c5b855b7a00e3e32909d44f24260ad2adac2610662513c90982b0ab670cac18755b185ba0b3aa42c5b9290956be2ab861eab5b0d04ad0864d0f5956ae3038619275d569e1a3876b2282569c8b055818e065602ad4c7050f59569e3039428ab4b179410653ed894e4fb2428c31d1096214442d83532b4712fc7c6427b81c20c74aa08281097e09ea40acf8d066e098440a5541863a0384aa08f8cab4314cc9d786530f59567e02780e6ab3b513caad8868ab370cd4a874447888e1a7290cc3392a021bc40779218a437098490d559986864832acbc76d04ea0c3aacac62b0f29564e0e79362a657171c25b932aab230c4cabd550189de5402ac7c629092d5636130957eab170e441f45123a246237c06d9564ab130c7c82d55879f963e32351c6a326015616094812b037d49e62739278aabb0bdc12f955caafb1b84abe55838a3e196aaacc0ef2ab156062599268aaff1d9c37093aaaafb51b4852557b866a0d32abcc869123a3f0aabbc331066a31daabad56f256955ce2058462aadf13a4ab75185837e46140e242418c560902ab8c6950e314f3e9bc93cf2a2d55be30b86bf0f0d510e1a09442aadb15ec299556b89d2184499955698d821e1a9fdc7b126b521263d794668c1b406c9fd860c84f7213c42441ef84f607baab3c5c7038948a69149362aacb1a7c4745229861248a2ab1c64b238d5586a6b8810aabf1ecca334f29866e18c42778f28a30b012c8c2555d859e056c117554daa9a552a008c17100224d8aaadc85310b607249bc80e9046e056c15754c39e4e530aaacc3390de2486479341dd83ba0be28bbc55322ed555e0708282aaab0bfca2e42c7858e08daaa9c271061d554607088beaa9f545426791c8aa9b205c48d913aaa97138c7c65549a4260d22aa3c86b289d451619284e3101e44648a25387896610f49c35545921e21d28a2d355228a1ddaaa1cf27184953de1a194f6911301644445541902254fe4278280aa7b03bc5e8553b8a9a1b4aa9cc1c910b545568aa8282aa6f24641a98f8c8d8b1b14299477989c60c943bc935482db01440b6436386c60d74231548f80a2013c14d46b18f6244a2355c6ab291e31da355c6ab1a3a1b9468346ab8dc21bc468145038d62140c3555535862a07c232ac64f0ca954ce48e9002aa6303e48cb54cd865253343c7552f8652007c35d952d853e015414e552b8e364322a94c3290d9e549e273878ea2e70df40729172aa4b139420c84cf08d5548e40b88a8a7c34f840865521a7620b148cb551f8bf233b2a8ec3ef0cb2108aa8dc5510a9a0a82a8cc3911f3d2026404810caa2f192c11d50dba1b608ea296c52d0a4e1c72a8ac37122e5544e2a98620aa23053c150550fa83a1e6aa86c1d52019542e096812b047154260be823aaa0f0fd48ca5505a0d63f240f68ef8aa0705d411d55018de21e72a5bd4b70f3553fe13586c70d6e4e62967c76f259d53f632886570a6553ee2a585cb0a4e1882a7cc0f901ea00baa7bd37929de53d603b8236a9e708ec8f9817d005d4f263b693c8a9e3013c02882a0a9df08f411b8583255d4ac619486c3256153b62729194a9d749dc7a2cf45119d53a61a387ad29cf465c2488424a9cb171434654e3894e326a790c6e51e41538621e846b08ce12c495b54df888a1352a6ec2ab1089536e3ee94d9862a0d3aa6bc80702153e76211842507ea3e72a2dc33f28b528ee51b8a3b005d0346a6b80d10535535e14d855b053d535619f82cea9a70fd421154d180f203faa58c3ef084618f4a5853a384d64e8aa67c8cf0b41533614e855727c53d1e0df81c700e645ea78dcf4703da3c6aa65c4e90c221e3a0fad3fb03e9) (q (ReplayFast.packedGroup 6 0x59047fb80e32cb9180e145867f0c9618ac0688acf16022aa418c967b06663b8a1cec01f073a0a2cb40439d803e0a2c3be801f018e02bc059828b064e1a24301860f040a07fc1ce87baa73f0cc4912439d884a59dc1ce86c92cc13e9682992332c5a3e92754c3270c06183c0ff839c803f4f8c33f9529003d12162798fcc86db4e4c223802e803f4f8c32580c7003e1a040e38145273e0714aff867f05161eec9e3965b096e5952068c4ed1f9a13dc19a833b116e3aa45da401fa7c60a2c3dd80c7003e192c2f080a101a2190c340867f0c564f1cb2f835f083a16dc26e8a9309e63f3424e83eb0f96121401594bb2cc20a841b68301246113ce19a833b153103469f186810c9652dc44f85b7083a031c050828b0f7619fc26e84f315265a3418182fb060e034491893d4ad1b18ac321968d0d0204743fd919ead1b1274b3a8fcd065e0472549cacf15262c045549355048a44d48cd4fcd89da3f3427b567589120e7a279d3e30d02192c44f85b706be0a2c3dd80c7003e02843158021017249bc015936d297612ccb3a8761023a1b5418182fb065e59843e584f32c0224843cb84a915b9580626e9247901e491a9b2c4a9158113ce26e84f326ca2b745498aa9048a5802a5bd3e305161eec063801f278f48dca5b842086db00ac9e493c727250d8e364836323ee3b841b68468ad172b0424f8ac4ac5f1b241bc962f08cd5a1e19a833306622e9aa78c4a9191513ce5678acd150e2b0456184ed09e54f8e21293e306be031c211968907ea0074a7886bb0ef615ec34453e3a5de0a2c3dd93e30846031c1fa96892d0e189a9f1d2ef27c558fe1af812b2c7d581e25584a316d5414e829960720615a269778423296f0fdc05c52498642045a4a0cc8d093e328a00fc01f003a52eca78493da96e045a49bc93d128210a449b436186c24922b26c3212c99481e30a95ec873b0d7cb0693c9073a481a010c021002e02e2b43c6c729e14f8e34487470e7616d42d584251f6a031c1af93e327ca53c417f80b927ba00ac2995685a7122cb2b41cfcb022d5a063be86130d1159fe22b829eacfb451c80c567b901e4d540508327041e0c247cb51179f2e4d541849116acf34024212566fa1d2173a3bec3270d0652247da96772c820d7c2bd966f0efa1eeab37c5b50e761d1cb37567789a6108a3bec6810ef95976193964129765972b3ac35f0ff652ec3b0439f80f20e7ab39c5890a654f8e2e1873b0e8e4f949f1567190f2124ab2ec3272c823d8414f814d2cb959b6363966cacdf4f94a4b566d829a157aa4bc53303a6525ab16ca9f01de2a5a3bec613064e15ec211964109960fd43be4ea5ac5a3b440ca8ea4acd753e408e5615899e132cb0a846a9f6f51741868fb6acd3133c2658466accf0ca43c7560bac16249a8d8d1b109f159561f483e70d121464a5d863d23fe59542464fcd9f9a22d2b32c4ed2005598e1fb8420acc30c0c17d829cacbf3f7c0c2833f01f20472b2ec26f2725596e246936d20111df6194877d0f1d423e2768335237d41d611d908f1d5a41d48458f4320620f0411581971535596627d895ba3760d4249bc9372ca2256ab20c1292c81595e25b83e8acab1bfc3b056539d2a0a146f28d31032e3702b28c33523655866b0c8ddaac9f134c20f564d864a2d22b25d5290f753db61e38f6c85ab110416a563384de58ca9c0c321270159263dd96478c2654a2b0ccd33033e37ea2dbc5b72c31591627684f8ac870c5c08b5641825a082aa62c319298952562ab8626a7c716ac2da87470d064f8c0978309292958fe2c48600ac7b15342a8829cac5b064c0cf90509fc30b7c3dd42b99fc20ae2b11d1590ee9587e02c961ea6cb13b49b284f706760ce445b8f9717494e0e190824f2705492e00e801f1d6b0ca435d878e921313b49b245b7a93e16dc0ca8ea08b6f527c75a428b8c8e16dc145808f203d0a2e323901f0c8e108c1fb83f50996133c212924b25de1ec42e2828b0d120facb169001121158868f28492abff04a409581c2a48f045c9aa83212bfd242609f8909091a491a874c12921d158561c382a0a91f0e0400e8532a893523c05c45b78c8e108c1fb83f50996133c21292ef0b6e0a2c323901e85171ec43d983d307aa1a2406393b128920c9c0ff828aa893585407280b88b6f1ecc3d885b6a7b748944a99623134d16de323842307ee0fd426584cf084a4bbc925876b068e4ec480f91970b0a0e541c892f10b6e1a249ed922b0c4e0c9c48494488b6f16dc97f845d08ca031c071962101fd58ee05a802e85ab09b416a56218ed609ac1a087ad0e1e4ebc9e19620ac7314942978626ac6f155c22f561185225842b1ac6d1053958ce35e8e98ac6312ac25184a9199158be071802eac5b0fac1b883770c4d58ae2a78462ac530c9c14f4909864e24229e1c3272785589e4988245125d589664a9389168d43a609581bca1bb203c9c44ecda1ba43a41da8ecca7b704a42ab93db0c4d588e1248e949ee30c9c7b85621803a02e29edc32703fa052c9ed49098ed60d048a08908a7a3012415147a186320d32145d15d0f42121c9e8428585160a128aec76b04d6457274dd6211d3606440ce8ea49d373a6c0cb8fbaac43405c768818f20a1587e193805300ae4e5ab0ec5630b45586e18482ff054558668158eab032e41a2b0bc3312bd558561e683d32c29) (ReplayFast.packedGroup 6 0x1b6042818b00d915160308419832602121c4c1051f59061602a846880db041443c8fac807f1cec3a19073077e1d0c39b873b218e42b42a28741218204d42bc90b9018a3c141ff836710ee21ec44091d7113a1f541c48419007e42c41eb8f950b9900fe01f8511208a21e403981851f5a08547a7806d1f7914462ba9202883311bc22e90b108e63eb443c88e720890e260c581b907123fa21dfc7430e7642b43a090b32181034e39d87410e864304069854f0e861cec8614135a3f6034e06985bd0a9616ec39d81352ad22b6a09ac73b0e8615447f4873b0e6e1d0c2a8854f01a60efc09a813301a6153c2a585350e861cdc39d8723218e42b486292d310f621f446c88f50d5214442fe83fd21710efe29a8723218e42b47f480450a061f4496940d38e761d0c2a8854b0a9e0efc06990ad218a3fa42f785f122ad034e1df873b0e821cdc3a185bb0aa2152c2a788ab01a6095483940d397fa431c8628fe90bde09fc6408f8524621394231841901a6567a455c2790a6a42b48628fe90bde17c402289148ee74b0c88844af866a13bc88494c4877f0efc2dd85b50ee6321a1dfc4af0e6e1d0c2a882a10e7616ec2a785bd0e82430485690c300920efa3b9c73b0e821d0c2dd85b50b7a43043b98ad709522bd23b9c7410a9e12bc8fb87370e86154439d854b0b7616d42de95691d6643042bc90ad06320a8406d83bf0ee6513c89a949c8ee71dcc629870b198d0efe1d283bf2162493475d47738ee622ac38284a518a522ae2528cda8ee711bc29186d50f220cd42778721200609ac4949413053a1f7c855834b2162093c1d28b52895f1d042a785b50b7612bc608873b0e8642ea257c73b0e821cdc3a185bb0aa216d42a5854f0b7a55a475991fb15ae321c863923121820c7c36a90ad218a1dcc9258fe9026a49d443e88ab095e4d94629870519b60cd42779247a83a400a257c6d50e46491c257936b89da582c801536586620c7cac351fb8e761d043a1854f2177430485690b3876e42e2855c2fb05fa1fec80482cc9d6716f42a7854b0b6a16ec3a1874119b22bfc04193651d6642ac85d90b323f633da859c3fd21654d962548d16a66f036c234524ba7aa0edcae0524799b61c0c6635231899e132c23150eb895243aa8fdc0c5083546c627691b0a35f13942315171a0121c2c98850c39d760efc8565075895613ea824c327027e4e5a7f5d22b0c3e1dbc8d74fe384c255627dbc25329b13e9619a8f5109f13d6e18c93771ea34e9c4604f39920a511278bc31904a617c47f594d89d5b1b0cb334ea98c222a4a746c7af2ad24d8430295749d130d34580d5f510e12a4e3da95689283185c365878e926f0c4c1a6488389d6128427b477d863a045231bc33b1211178616d947089e70b7ca034447868645d21f3c3172c990e7619595dc872b010499b4373863a47ea13ac275088d0db6328942c80d7065c03542bd80de220a0fdc33926d503460378fe28133136c8b8402180f2430a00fc01f0516008419380c7016602bc04c82db0f76184cb20833f06c259aa04cc021018e02bc0598327003e0a2c1b081fb013219fc34096412c921d2c39f80d107d20e54a0b93f706d90346145801f0042031c050945f03f602643158681016e19fcb2487b505be13747ef80d1064e0d8405780b32c221374b20820b060a047427e848509ba53c49b291e112823a2474a9405124222dc3cd84f9175208842148baa81a303441ce82bc86c740c40cb908a857b121456740998516007c01081fb06c2517c06380af016602dc19396810efa10943e38fb52cee108c3dd8689091a3aa41fa87230e960b7c39f85e50c1e08140ff832f02364f9424b82bd1dc24df4a4d8395200a4f6c04c42bd8bca10942468e9b057a14cc2b0949b256e41d47d28e8d1eb63d4c7a88f391e2e3d741e38636857b4f6c49a41fb8eae592204cd62f094627f2010c01f018e02643da875703f619fc97784230f8e5a24010963907ee014c1b141fb803e02643aa87570e7e0b6c16f874b0f6a031c050828b0a321a2431586430c7a3f7c0fd82bd06060bec183832f0bc20a8c02793c7083a0dcc91883ea86e70dcc54984ed0f36580449043739d2a3ab4a788b0109b60f9a15ec0c7014207ec1b0811d0bc213cc1f4958b07d601e401480ff057a014c05c802d088e0dca279c0c7014224dc549936509da13cc18b950e926f031c0508e891d2a3ab4a788b0109b624da756c249049e57e2580cb4b04862eda49bc3e7066a0884301c339172d178614893f2890b5a1c03e43e789da1e6c923892083f707ec1cecea521163ab40cb903083f713742428a928133031c00f828b0f761c7c19481fb067e4e8c08e80990582545c0ec85e129a507ee14587bb018e007c17381fb0d021a0c2d784230f8e5a241fa924a83f7007c173828b0f760ca41b080c703f619fc3bd860b084a5a24027805105460704181826f0b123edc24641fb8516592a03ec3172d05009e0cd818d2091007e00f9647003e0e743409391064e19fcb20863d0c86192c315828b018e1eec05084dd07ce009cb2e94bb01b63d840a681fb2cbe571c29985b727920cbc08d807d072a180cb458113062e3f2a301c0d116022bccb3d88b726e10f9e00f80c7016e1374050828b0f760e7434093910c86192c33f862b030a16dc301849d27c60f9c49b53e3864e))) (q (ReplayFast.packedGroup 6 0x2fc04988c3119a20ac92b8e6f03163cee79d9151078e0f0470651518ad2168c8a88ddd0ce238328a8c0612555024e7378093078e1f9e6f092831ae5104629c8e4e817f1db43b482930ea2578a049ce6f2236062c3b68769012602fc14995e30e96389401c8410817f02fc0c5911b1cde024c3f392831add02fe0c5911b1cde024c3f380bf119e457c79d92d6817f3cec0c58061017e15a494682a70b46169433887231c9e4cec8a880390a8a49943f251518eda1dac71088eb1c311f9e2b48061251a0a9c3b6876b1bba00e429d84111bd645442d2933b0e461cac6f68de30e324cf43f38ddea2a314ec8c344118a761db43b482932bc61c8c96991511155024e737911b03161dbc269876d099a1da4094835d0aba024c2088f1d0d3237b499d8deb0526578c3a58dee9e3b104485580611bbe1f9c6bd8dea8fcf14e499d8ded0afe37a43f38de09af7118422b8d89020e378a208d0ab00c223348eb84111bd216043f58dde88233c746b540939cde062c04984108893168c22485448823018405f92831af505663f1925723ae234c28885a908de1c8c38d40939cde4a0c855818b00c2446c3b687690afe507492e84191afe490c8f1933b082250b40ac8d5901263582a16c76d0ed2392c73a80938ce2024caf144118aba1dbc3b48293027e39d46b084110c4d490e7378061248650768558581250635c2a03c2932bc5478e33692dc9eb716047184e6fa23606dc6f28dcd1c923d6c3b7830d09a61db418384cd0ed204a411b8d772cee10841b0821d0b0242ac2998e150aae156c0a38e6b22fa39bc1fe8bcb179a1a9c5c44f5ba2360b7c0db8dcd030e34fc6f2818b23c6385401c8f5b25c215141af81871a7e01840c5876f0eda04a43f287e322be230c05f8e6d0b0214cc29a92d6a5c30eec7244f5b9a7e38546e68de51c623d6c97051e39e4637349f98e311bca39241d791e31aed4fde33192baa7e742ac2c08e6d03b601846f292bb0cd239229f1c7bd0eb94f6e3b6876b0e2e1c6423782a724094f1e36f8e86a40b481428853a78ede1db41af956ca72f0ed40319242a6fb14ec1e092d6a6531dbc26984cd1c42382c1af86989a9700cc01a8d4a9f7b1c947de90baa237446c6f890ab265237ec2d985af26cb06e4703511b830e07140c38d3326ca37cc1d48dc30316376c88d857726f9446e6ed8dc30316446c9bec44b1bfd446e0c5911b0d02381a88dc76f0ed6196c10a911aa6cb1dbc3b6812906be4ca46fd85512ad94ca60c391918b1a0712884c4571bf138b67168e111cba160485550c78e46473c69e4f85890e1c82485ce25075235220dcc7690ed61eda0d5c6f11c05061e0da8f85037206ac0c3890b0b0a42ac5f9d3651c220ee4723490ba18e061e0c39108835746440dc8f85036a06ac48590c717e637cc1d38df097e7134424d845708b2380c180830b053e0c1c1668dc31b3a37cc6c682ad08ee03845f950c7a18e37ca485d1911f0a0e8426880751216125c9945365877a0f0c706490ba32206e47c281b50356062c03a835f00960c34269830b09a204a4062809f005e036422c92df1c4237146ee8d551ade159448552df877237d28c8cf85074201c48c892df09124ca69379676a5bf06d46fc8f85036a06e4925c3c31be9480e3948e02a3f72de45f18245195946460dc8f85036a44228b6d16d075a0ee4705516d9c520e9c70651099be60eb46fa50c7876237e20dcc1b9036a37ea7c2c1b503723e146fd50c3899a13447ca4f85835606d47c28ddb1186370c9418d6ca1771ca46fc4f85836a3e146ed50b39bd219946f050ad8cca377c2c08de89f0b23340da81ab0372062c7c28dfaa1571dbc3b6812906ba157429943678a7e0ff41b34f958ab6118a7c2c76f09a613340948f8506be3eb42ae86991f293ef622b8e009f5b370c6f885691f5a49da7c2cf851f7a37cc6f8853b019637d27dec76f0eda04a41ae855d0a6615fc7cacf951c061ca42d48fad8ce237d27cacdf91c06115c99d8e009f0b37cc6ff844b1b853d6e7188e15075234fa79dc53b0a72387221ac3fd0a8245b421a4eed80ce065410e816a9d6707a47764915885a17bc04c48cb8a760e9c91a48ab8ad2169243cc5770d0217323e8d32908d505ae2b4816a858f0c241634737a6ee17f68dd944e8b7b0cd426d8f5a88e718c48d94389864617c404c423387de46420b6c29302d904d6038931a807f04d401f87430e761d0486083a104663aec1d990b10ff60e22119ce071e7642c41d590b8826b00fc3a1873b04663aec09a8fad08e6062c0d99073208a381c79d90b123c63d3a2ddc2a711863ee2239c07107ba4cc209ac73b0e86381c01f82331d763cec85881350e8243041ee838f07f201342bc84730b76173432e809100e641142888887113a10c485c45bb88e6062c0d99073208a15d4288888d25d63e647a743bfa0e608747a742338e821cec3a190c1071200fc3a1873b046642c41e787fa84671cec3a1806304660efc8224233807e1d0c39b873b218e04d443c85c70b8606b48398fe90a8e00dc1198f0500a64adc85c8381218a19bc0f480b716a50efe3a1873b077e22344734419806610621dfc57525d63d3c465907280db00dc96f403f8e761d0c83990ad0e82430439b90c7007e3aec96688810fda00e41df8545208a01b4031805f21623eb43fd85c710f1) (q (ReplayFast.packedGroup 6 0x5252285d1e31c1a100c34f84cd09a2394c285875708c5142e5b081eb1bc105568638e29030e39247068da3035a024c97980512472392c0aa82790ab6393c8f18df50522364c9a892f90a1621f434888f51ca2394c281873f0bde17c45b0450b8a764d4497c915f0a163e228f1c7250e5639446fa8d991c8d054e04981531be946ae3b787690cfa187a8d4c7570f71446e3358cbc95fb35dc6b581951ad125463b787692b5d01a603487ea929b15dcb2745b18d02593a2d6c5ad129a16c457e45ad8b8216b44a88532a213528c05f8df4a18f134c1c18420a10f47fc20f4fbda3fe593a7c2c44b1ce53cb63ab871e9d031db43b5858705861c6202ac0551e5939ee73887251d09384670884d1099a118a708c0930532528a2d8c5b10a65368e04984d3099a105497984129b3f421c69d83b51c5106b60d6859189a610820d6c3a1035a10442c84aa3843e2a8a208c093249d06b60d68187082238546bdc187025215745138dcd01261f2c6f2819327e53586356859391de23cc3e29165002602b2208c1ad078e0f242088d610b26065c70681290aba289c6e44d618e4635846bd87251f7a3a047274d7b86be04a4266876f09a6157434c8e509ac31c8c3b6876b1c22232c6bd8e2091971c8c3928df11d0238722cac35f0ede134c26681291c32157434c84571cfa1c9473d4593825238342ae90ab144e16046e48e4d215615842c985a10cce37822c9c8cd11861f9a208c1ad1c1a024c4448411052644222c8c1ad030e0e840498d3f1a6a1f2c44483871196165429b85390b22164c6a08d450c2a1b2457e48cb825206b469a855d144e34bc85585811a860d7c266876f09a61a646a381871a7e34ec85585610126222413c83c30cca34f422b8d450e4a1a4435688f1119e16840ca8d3089ff199c0ca8067257506b60d683b907820e84049924f1a7506b6049818725c234fc1d0924e830f04a42a893a682931db43b585851f09024e0c38093035a05244658589215613fc6b092e11a7d35861e08d6089ff34d470a83c71c1905260498149035237d20a4d0c7012606a40d6818b025213fc88d88cb0b12289c85585350292051c8d48d9f0cd6168c467915f230e37c26cfce151b4600e41fe805f24bd363e33585a3119e457c8c38d8f0202367a8d4c18b0c5237ec6f88d8d0cd63d9a465c8cb012606a46f95187807246a288dc0930352446c2ab8dfca237232c04981a9025237cc513c76f0eda0d7cb3944ffa18e232c04981a9035a1dbc3b681290ac242ac27f8a271c6239ac1af85570a65289e04981ad0352232c86385612156061c09484ff22361dbc3b685631bfa155c299835f07ca38dc513867f1c85446e465876f09a61334094911b0ce215946ef8ded1bce0d7c2ab8698a237232c04981ad0eda37947188e6b0cd20d7c2ab928f1cd913fe27f866f0cd6379227fcdf109fe00e41fe9266a18f024c0d481871a65232e04981a9030e232c6994e6f88b259fa465c093035a232c0d48dfa9ba719c43328de89197024c46590ab0b0e1dbc3b6855d06ba47fc1da856700c606a40c58ddb1bfe380c3338fbd2699232e1da856700c6024c0d4818b1be239bc6e988ca9cdf00e4950450f8eda1dac2874dd3a4ee1c8c32e93648a1f161c38b4093830e062c88d8e6f01263704697850f1b8a030c6e390c7119e457c6e950c78a76032c6e44dd3812639bc0c38d2f0a1e4df46e240c38782030c6e580bf1ba636646ea887f267536663b6876b0e8a35ea061c35f07821dbc26984cd025236646ea86990aae156c6e78dd30cda4b3439580c29e77233c2d44d99878214ec943887f919e457c9be450f830e024c697911b1b8239bc0c58f3b1b8e372402cd0ab0b023744333835d02521574266876f09a61a646ea83c700b2372c05f83cd1ba60e1c99d83f90a1e234202cc059020a041c6cc887f1b093cee02c8187012634bc88d8dc11cde06dc0c5838300c610641f48dc90ce20dba20ccdc9017e374c29c83b500c6032c4699257010a00d422c8d848127024c0c38d311cde106446688c3250634aa716c76d0ed652e220cc1872236024c6988e6f0ad2062c3b784d3099a04a420c8d3506ba1574716872310563a046a285390e4a168c6a38699210e34ea740c76d0ed2501a716c093030e34c4737818b1c5a20ac2d44e2d8126061c88d8d311cde15a40c5882b0b4214e46a280bf1a760f0c69e482b8ce234ea20cc187012639bc2b4818b0a7610646a2882b0b4a35861dc8d3a9057062c4158d3d0eda1dac39187251a8e35246b083a71a7235ee2c284870e2d35860c587690ed649dc32e87b890571cac8e74419812639bc2b4911b030e062c3b687690526578c05f90c6812739bc0498419076a018493844198126230c466882b24ae209c8af8e6f0ad2446c0c5876d0ed210646b083651cc20a4caf18d7b08c21c8c3a58e811c8e38b41e391aa9d03041c6cb4e61a15615741ae876f09a6133409490ad0a7210446f58e3b1cc20f1c33886990b521ca47404d619ac23cea8a8ce1d0e5638426b0c76d0ed20a4caf1874b26fa389220cc0931186233441592571cde15a488d818b025202fc8a8835d0aba42ac85680610a6e14e42088deb1c7639d41e38419079a4adc6b050ada30e0f1c2d186712159461e3b784d3099a37847148e4f0d3216047288e4d0e4a199c2d05151a236) (ReplayFast.packedGroup 6 0x54e6f481931ba10526003855d06ba1db409493930d1100e601c807f0bca001c85581531af605b44a683e90291096e030819327ed05b633786611bca15dc6f44169830e25320a9c03900fe179400390ab0b1a19ac0a4839307d10526003855d035a024c26984cd09a20e1c56b84172c3205b402a92ec818701542334039800e00e41e68590817f01fc18683072c32067cb2940398bca001c04987cb09a613341c380b7082d001e09485910186289c29a8149030e02fc00381ad02a638546f2803907fa476c337919282a704a42c880c3144e156c29a8093113e08549888149030e02fc03f80071b4606b43b4876b0cd6054c1fe918722be233c0b48deb04b658641618ded0aca1c942cf425b95a24cec1f58ded1b32376a0b4d18722be233c43d884107fa00e4335819f04b62ba457385a9086a12ac2de41539be2001c05f8ddd033e052433581290b22030c51385350126227c10a9311035a24e41618e21119615942838d8f03b605a2061c1490b22061c05f8007035a054c335853701863774224cdc5054b3bb46b740c3800e05240d680bf0b22061c0a9866b230e457c46792dd1b82067c0618fac82a738546f28dcd007215041fe815323b505262c88187017e001c0d681491c2e39ac01c853b054a373c6f3835f832e15a43388448854b0524094876d0ede16441af85511ce61604299855b1cea02fc70b8039030e39ac0d68093054a35e402e80850fca495c8af88d3259a4cec72c804325a237f22a8c1490b22024c18683070c5615446e7823d113d15460a48e170b22061c735853b017e06b403088d51bcd05260a48591030e0d7c05f80071b4606b4049876d02524bcc2ab895110fa401451385810aa20ffc6ad8d5f1aa2353c29d93148aa304a42c88557144e061c05f90c7035a385437c93291bba37144658061120d05262c88da301260c3418381290292385c37c85570c56289c6ee82a50472371410f8a9c829316440c3835f017e368c0d6876d025200e40a48e6b0aae254443e9005144e37942b085811b9a39b41eac21f00c9052605f803900fe16440c3800707aa0fac6d181ad01261dac29d91d310ee457c46188cf054a2ba40a4895115fa1974b0e41498a760a942c880bf035a15446e7856900c222ac94682a70dc205240214551854a16440d68129144e156c73a933b008636646fe43d59b4606b40498ad1054b0a942c88187017e04a46f28de7032e155c5138dc0854b16440c3835f017e368c3b68129033e064c7358dcd12a221f42c49004817f001c6d190c7025202fc2a881871c160a941ea8e3307fa593c3b7876d0aee14cc52086811c850f5686381871b4625443418e42854b431c05f81871bbe001c6d1865d0cde254471940bf8b22001c6d180930252197c05f83d51a8234d4979855712a22bf46948a271a6219742b182a51a5d0f561ea8e1095fb0d7c0038da301261dbc3b6812925e6155c4a88a270a6619742b085811abe37a46e882a5832a0a9237cc35f0ede1db40948e171c32155c2c0853287ab01d4025809315f902fe32f835f000e368c0d680930ede0c343b68307099a13440948e6b1c2a34fc97985571ab6289c2998de507fe37342c08e6d0472087c5dc83d51bf602fc231465f835a197c37c8da11c2a35dc0628de5202a356a6d0c0750096024c6d08e1915fa04a43b6876f06be160486185329b43012c0498d93025236848618a269b43001c1fe866b0bca0d7c6d180930ede1db426684d1025236842c085330ab6118c03a84cd09a20f5498d846a86cf0d9c395915f119e3fe26d0cdd11bd21a240ca8ae29b2701d457ec3d501211be632f85e506be001c6d181ad01261dbc3b681291a7e350c69a85370cd616041fe85330ab6351434c86f91f163fe237ccd3f0ad215946978d4700f60624b0c8ad115c62b941f5873d0d1d1a66392872b1a8e34f46cc8d328cbf197c69880070cbe34d41fe86610c5617946d180930d122bf232fc0070cc218ac2f28da3035a024c32f86990d121be41fe8afd95c618ac1868307047a227c5e4822315f91be629b86610c560c34183823d1ade227c7768dc48d33001c6d181ad0d32156c330862b0bca13342688ddd0d120ff465e83d508c51a6600386610c5617941af8da3035a1dbc3b681290a66377434483fd072632f232fc0070cc2179470a83fd1bca18ac6d181ad099a13443448cbd07aa3e540d68da3197a18ac04983070252289c9ce8dcd2292087c5e4450b8eaa172a14cc19700c205aa148c72b1c0102fe0498299017d05a6148815082ab085410f889f1a5d054e8fc854480cb064c0308f0f0a89001e86381ad01261dbc18684d30eda0c1c26687690ed604a46d18e291c1a0d7c0c38e4902a6001c72585570c3e401451386991bc215842c08dc9047239447268195043e4a045548a9b119a0e5c4618a9f0de205a2003cdf5218e38a40c38e4902aa393c8f18e0d0a7606b4049850b1b924c4403d8939054e0b0c6d08e510d2215940038e4d1bc235cc33680650b3e233446988fb24ae1be4237847524de391c1ea8d3b0072067c04240078aca1a4429d83550baa197c467915f2602001c969450ba18e38a470681871c9214ec0d68de10cda3bb46b9415581260a6488440bf817e528a0a9d0c71c52061c7248da302aa356443e8e4b0a16054c727450b8a1637d243ec76f0ed2)))) (q (q (ReplayFast.packedGroup 6 0x451e1b080b12c7544de127825516bd44d61b08557251d44ce1278350a213036c88850dd8fbe435618b944ea18f22c4861d6470f7d42ee26e90ada6ee42ae8dd9028a0bf369423b8e86a0a31d4c3dd5043868608f271dc70b1c7540a618b957a8573098415c501589da3ff2808c4ab110d11ce19d84729fff3d24ae790a09ff3170c3464fbd81b604527d9ce9d031e067482c4f8fa6823e3c0cd818d20853eb62e0868c8faf1f5c3bb4f95800e00340f48de09f0b0c347c24ebd875a0f1c75e4ea7833206340cd8ea69f27001c1044e979f663f240c98e969f1f40ac0c890689f130cd403e4ed58f6a49e222dc45b0535256e4ad84f69d973f7481181951f8d3b0e19c91b2910f221c1b9481b9d863b2c1d38ed481e303c440c881a8cf3092c33c4f85800e082a089c0db0142044a78ec32920213c2617793889dcb0c840f581168c1b0c843064ebf885a46ca73ec6c9266d39be189944f1ccb21ac730c80f06e513d626e84f49c770b748994e378a2a1cf49d84e11876a3afa3a0c7530e824d826eac8951175368e14594249b43437445b4d958f62515a11fc347047d13d627a8d91a2b60dca6c7d0292146063482f4d8584c255026bdc0e10215359619586130f1135461958f8e9a9704cc1278fc89a8f092c74a4afd8c264e324a6c33512992a8e3618a9d86520a7a520c26b068253024a8c69f2b7d253618995792af524e689a8114920f43542018f0891cf0c64a2748d5862e232e199834c91930b7c09f82a0910f456c27d487d866a242243dce250746394a2f0c3410bc120ae0cd818d20a1206e0f493168fc73f440f6908c8df30314106465f863217f62fe84fa8bf70f04a4645bb9fda11aa241c483293916b613583271ffd167eb3e93888b3b09348cd459589c6219c96c455d864a1546407911928aa4d52284c3ff07fa4d2a241d14725b1114e34f80db27fd112e3b58e8e886b02849a5441f8e9e1b4a20cc0c51e0e00340f3907c882315941de853b0e52114a1f5c5d90bba08f21eac51f0a4e188a1c9c66f1f3214242fd438b80e64c6a1aec05d078e021215dc063006e206a149c53d0b4506b68748934830f0c8c2f884db0eed05a61ff848282cf0e8c95394bc82ab14f40cd80ca81871764ac1861e8127024c57b8d150b363342049c09315ea165c56a40938b32167466740398b0a2322003c0391bea055404980071112157426684d10526030a0acc707092505560aa8093000e2224180830b1cdd055679680391ca5054e85d92031cc90526192913725b102fe05f8dda81a30b6c8cf40bf832a370a02cc06f0d224aa490786ac807300e42c8800707a2104201cc0070aba024c068814900aa054c01c8d7b000e42ac2b081ad1c6236442bb857d006a377c71b83d51b8d00e60a98093000e15740a4805511120a4c06890ab0ac21f2c0ed835d035a1dbc3b68129007238ec6c88539006a377c0cf867106be42b46e388d123fe210471b92591ae100e609480070aba289c2c681530292024c44480bf007201646e04039800e42ac2c08dd3012622240a981290aba289c2c680bf02920a4c06880390ac21f2c0ed8365035a01841c9808524ae234c73085a30b5214e42ca92bb1bd5054e04980071112052414980d10f96076c855855d035a04a469c8d45030e289c2c08d311a7e34bc6e98d430d3206540aa8506829334cc0688007215605242c48df28293034401c80931bfa4bcc6f98007215615840d6858102ce376c6ff83d51b8503461c1876f000e0d743b6855d1f7a001c85580d1029234c441586691a7e15dc6a1414981a200e40d68093029219c433481591ce637440a992f3261a0faa0acc007215606b404985771cd63734979930d1ab505260688039000e42ac2b08093111206b46f392f31aa200cc0a48de5017e47a20a4c65d0ed21dac6ed8def0eaa1eda068c007215606b40a4815901a237946e08ddb11ce0aec4438d89113a041c2188de307f205a2068c1ad000e42ac0a481590072158404980d10aee39ac6e692f30326059c8f440d180c6001c8558561035a03446e68dd10716370c44382bb113a361494f810707f2372c0b4c3d9070d034601c80072156157404987cb035a1dbc3b681290326112c7398e6d25e615e41f58e7d006603442d683870c2a2b5a0acc383129a34fa0a4c1ad029205646988d2f1a86065422541598b1a0e0c00390ab0b1600e40498889035a1dac03180bf02d20564042803307d64bcc7c28de682b31f8c2dd815887d735442258d5e82d300e40498dcf1ba24bcc2b68d4e8293163401c80072156024c444857f029202fc0b48dcf1b82375497981671f26372c20c8dc282d3024c00388890b1a02fc0318383007206b41c9816923fa3c720b4c063035a05a42a24393800e1574049803502ce4bcc6ca80551bf905a60d6925c82cf001c2ae80930066352c02a8d528293001c855857f012622240d68d311a5e351c0ca8d33052635140b3933a8073001c85585610aba06b404984d30252179401c814902d234fc698866b0a6e0e4c69c841f0b0634bc0ca8ee4872734c469f830d060e289c2c08d2f0d12350c11c8195154505a604980070f9617941868301041e05a42c8416d9ad235941568d7e82d3024c00387cb07a202dc1c34149800e05a485540398bca00e400390ab0292061c2c086888293001c855894d0291) (q (ReplayFast.packedGroup 6 0x1db43b585790e2d0af60ce8e7100be390c0698e0708e239a4729964f074615dc9368e2481e311bc412850f20bd034e0ce8e7100be390c703876b01a611bc1de80f11bae06c42878add278e2b62078c3611c0e017c721819d1ce2034c1de876f0eda1dac15e8e7f0aee37bc0788533074e28b21dec7430eb23a1c2388e68874f11bc3b6876b0e2e4f1c51440f1800e36fc2a7854b1c4a03c473c42bd80be18acb2740d380be593c1b083a7033a39c402f8e431c0e001c6df876f0eda13442bb82bd1276494c2998e850a6a153c7128ee71b2e36c444285111bae20941c5849b01a63a0215ec007057a36fa1d3c19d1ce2017c7218e07000e36fc56982bd836206ec6eb8d491bde144401b888d0fda15120cec05f1c86001c6df853d057a39a41d8819d1d0e11c439483bd0135067670380071b7e0e9c0c8819d1bae4c8c6a443a788ea39fc02f8e43057a39a470385711d02375c02f8e4308ea39fc0038dbf0a7a0e9a2b8c3b10ace001c6df853d0e46169446691d71f9e360223ac05f1c860af473483b10ace381c0038dbf0eda1dac26884751bae160c2b8890d05864c8c39c87211a923a14237819d252649fc476457186c21dbc02f8e43057a39a423a8dd70b0604ac1d8858d09a23a1c24984710e52332435a875a88eb0ec40038dbf0a7a064403784751d0e4a1c93f92a888eb01bc0038dbf03220ec42b3853d0afe4f6c39188ab0fee233415391d711d50af602f8e4308ea381c15e87451d02375c1de80071b7e14f402f8e4327b615fc73f83a7a66a394a15ec05f1c860af46a483b5000e36fc01b8e87077a159c29e858d06ae04843b4876b074e375c9cb9235052639ec36d865d054e15c47dc92051cf2209c97586df0db2462428e8ce10bd622f236dc05f1c860ed40038dbf006e159c29e876b0e9a222c37286db252647648ea488ba40a1b7c62c46db83b6163473d8723076a001c6df80370ace14f41ab81210ed21b9436d9293110a222c8c4930111a604ec2f5829304f239e432e91768e9b1da43b58ce10dc2315a2b8c0071b7e1dbc3b4951303b6115c4708e24874f017c7218def06c20ed42b380071b7e14f42c6876d074e48d41498e7b0cce19b473f82b71cf10e9e1da80071b7e018c01b92a0857b3a1c1de8e07061a0c1c1d38071057a06bc16094ef27750af602f8e431bae381c1de8def0ae20af4712874d1ca50af603880071b7e14f42c684571d0a39ec99d82bd119e033c8c48a1f1b2d15c602f84751c850e9e743805f1c8613446d2849b08ee0e9c6eb88c708eb0eb472943a780be390c70381af00e62b4c04883a7009a38921dec00708ea36fa02fc0071b7e017c1de8e7108eb066c6f743bd80be46a40c58e07099a13442bd925308d61334268926d08cd017e70383bd1cd2017c23a8e710af646b422c926d1b4a365c0dd81011a9111d602f83bd1cd215c47438e07000e36fc2c6853d0aca11d46cb8a1f2312233c72984571cf616843388dee943f001c6df80410eda1da409d839504f23a143a8922c88eb017c1de84591cd1017e50f8d4908ea001c6df8e250a9201141de8e691bde31ac73891ad1b4a017c04292e30fca07a48af8e7923b60fe41de8e691c0e1d642bd876f0ed2152c2e48ef12356189c32e8dd71cfe076c95d4c6b943e35247298def08ea001c6df8e250a9201141de8e690ae23a1c2b2835f0ce249dc6eb88d32012495c244808500be369250fc4751c4a394c6f7874d800e36fc0b491f888eb389423a8e710772394a290c21f0a4111d671284751a920eec72944758af60ef47348e07099a134403a81bb26361d3423543bd88ea38941de83b71ca50ef61b085711d0e11d41de8e710af61dbc3b68c6b143e14ca635c49d099a13442a68462877b001c6df8e250aca1ca41de8f45239d11d67b9857b1ce238b42b88f730b1215ec23a80071b7e39c429e92431d0d11d67438e710e52375c24e8307061613446d2849705ae11d41568c6b0206483c3ad4f73893a15c474380071b7e13447b98e710a7a490494388cd1186493c6d2849724c240246eb524f8ae23a1c7b98e71000e36fc29e924124874a1c46688c3248635240038dbf1d0e39c429e9287119e462401b813b04f2041c94b8d96a487381c4728dd71bde4a0c6c052419ee638b47384f7386c2381c3b7876d0a9e14cc50f8f7325fe06ec72983c51a913dce25489450b8637bcacc8a5f140209344cd4a1f9276287c6f784ab1452170c51189f32b3209344c745719c0e36642c287fb1cd236942b88e71007e3dcc92092fe9ee739a47038f73248306ec0828d489ee713342688f72a4734bfc7b9d25308c515c67038d991cd215c4716c3c31ca515c670392391a924c8c6eb80071b7e064429e85711156233c8c48f731bdd15c60038dbf1c0e48e46a493231bae064429e87fb1b4a366473487230e5638b474282a72482040c4138d9722be11842b88e24a4731fec6d28e071b320414734520f88c2365a22dc0070eda0c043b4830b08b654ea901c76d0ed651ea7b9cf7323f147f61b0812b0ede1db41d883a51ce238942be854f0a6547e60628d62a3d30eac72948eb8afe1db43b588eb0e4211bc1c683b1007e39c28e9c4591b2d46a66f7818b000e36fc0cc818d1a920e2c6eb518786120bfc14d45218336079c290515b812a4c628a4c7690ed646a20f9c13303e5) (ReplayFast.packedGroup 6 0x974696819b077a350c15b8d45084236c434c8f3a877b001c696819b0779097602f80430376067c02f806d054a0ee433885e50ede0c3418387690ed6097456b8cd919b659dca5387ef18a60ce4224c149190d10ce16e917a877b14ec0789280854b0ee4338800709a607041528da703362b5c33f8422854b0ee429d8671000e0c34183819515ae19fc11c8a9b043e36e46a1804506bd06ee33881bb05490d9e1e3803706bd0a966e280071b5a14f41528bf32292097633f96768377001c6d681bb03ce355412e80c51a69097609580071b5a066c33882bf1c16289c2a980071b5a00dc1e38f2d22a216a4469925706ba35ba0ddc361000e36b429e819b0ce21db43b4876b03760d9c69a83c7006e0d7c15f88bd1b8a382c40e9189025616245138841113a233c802855304ba16a466c8cdb0866387439585bc86cf0c341808007037608241b38e19077a371427f8d6e877b0d84023830b09a204ac0d7838b00e6495406c8ff686cf0d841868301000e082402384d10cfe0e941b38583035e20a41c58073015e4d0a1d2c7690ed602dc0614367861a0c1c11b41bb800e36b40cd8671037634d41b3830d060e2d4c544867f035e38646e28239043e2c220ddc0071b5a0f1c01b8b53117a19fc8c48e19119e158c149404380da017c003830d09a60c0426687690ed6082c20980431c1a36b470a8e170ce204842a181e9033606ec2af874b074a2d5c5ac8b4d12d62a245aa85e9077a070469a8e81006e388445e85650dae49ca1dec1af08910e961b38e14837738540dd83679e5a2fca0ddc3611c2a001c6d68e1703d2150c7068671061a0c04105876f0eda2d4c34491ff0891010e26684d3082601b402f8007008615040dd855f074a0ef43368367001a393c7ca80450336067445e916d2312478ca67436786c20ef433680070ede1db41fe83b9197a067450b86891b7614cc1b3857f1b6636f43ab8725197d0ef61b08007061a0c04105876f0eda36d472481e907fa19bc5a68b5f12da0e8c3448f5b0a650e961b084cd09a6104c003830d0602082c3b7876d0ac214cc1d28db51c9207a41fe896c874b04ac2b28569077a37241fe8a168377017c0368043099a134c2098007061a0c04105874b074a06ec2b28569077a11d41fe8b4d03d236f47408da688eb39447408dc8877b0ee48b68bf31b3239421d2c05f000e0c34180820b00da36d472481e907fa2d3412dc3b71e5a395a0ddc4cd09a6104c003830d0602082c0dd83b922da0f040068f951a7601140cd88bd00ea2064461825b080635640238d7301223e640d78dc884b73e5454581af1ae63e646e441bb8cda1504003819d001a0ff45a681eb1a9a06ec0cf80c51a5906ee7c585a2833b19b42a0804503d220c2021c0071c9636dc73586710a92066c1dc81bb0e9606742b2856900863a046e741bb86c239ac003876f0eda157c0dd85610ad214cc0958dce8377001ca758db6833b49dc078cdb1119d034e0f58d4c80db017c03681b10eaa1744340967680db017c3b7830d060e1dac0ce806d0af61a0411b865a80db15ec3aa84cd09a23cb491c8f2d000e0c3418083070ed21dac0dd80d30472082c23a806d1a8639747268e7301e20f143378969077a2d4a036c007074a01b46d98dcb1a7a096c72c43a5800e00346e48e4b03d2087c33183a480db001c334806d1a5e34b46a0821f03d20e96588895d077901b60c58007078a0e946e78db7043e15bc0308f0f00d90e9633484d3099a143c9d3854f0b72104cae083a48a1f001c4b4898f03d2087c6d344758376062c0038de31b8237846d48de91a620f1401b8f131ad50ef62dc93a6874b001c6e28e171a6a36b470c825b83d2096a0b3cdc11bc2379c0b38ddc857b001c6e08da9031e34c20cec05f0eaa1da43b5964f0d021ee2080c5b10ba103c60038db903d239ca069c7550d061ee202fc19d1ce2381c02f80d32352062c0038dbf099a13446f7818d1bae15f4929846a80bf034c0c5819d1ce2381c0038dbf00be49b42be8dd7031a37ba02fc36100be390c0ce8e7101a6062c703854f26a63a1c8d48d97000e36fc3b7876d09a239a4249847101e2286c299857d1bae063c6a4804d24aa040c6d240f19cd2017c8f48e4281a70674738805f1c86381c26880d301e21d0c3ac83bd092639a42a283b3074a352471281bb009a4952078c0d300be390c07885711c0e017c721819d1ce2034c287819d1ce2381c02f8e4301a621ec2a7876b09a24d4c74382bd1b4a126c23b8af281e3034c0ce8e7100be390c70384d101e215e490183a7058a125408086d881e3034c02f8e4309a203c4249849b020221ec15ed3250579040602f8e4301a606742888e7081e33a1c07880d3033a39c402f8e431c0e11d46d285451cd21b6c0dd8d49121604048e946db9c0e017c721819d1ce2034c0788e8708ea1514734830706162bbc3708abd05ae15f436cd26d10f515166d28e87060e0c2c1d991fd1a92375c16b81bb055a2af223ac0f101a60674738805f1c86381c4128dd70a8a2bbc3708fb9104e462423a8571a3d239a223ac0d300be390c43d800708ea36fa2a2c19d1ce2017c72185119c0e143e0dd82bd9a920ebc72940f181a60674738805f1c86381c0038dbf08de03c46eb83a71d0e11c437882bd1cd23ee40dd88271216462423ac45708b23a141ca8d96874f))) (q (ReplayFast.packedGroup 6 0x14a032d5fd10d5014eb2780071b5204846f48de50ac614f4029812b0ed2289c02e818b035e0a4c69888cf2312019401b813b1bba15642aa8deb1bce1a242ea8cd9144a1a8a032c0071b5221fc149405d80f64024268929503120d9a029c0531bca37841dc8ddc80a737946f08043078e0f0c6988de3009a06bc6c940439bca37841d68dde8067014c02f876f008601743b485550c4219fc019806500ea593a032c04300660134048806500bd034e271807c80cb3cb418384cd09a2047438f874b05be18a42334053808600cc02f8053009a01fc02e84d3060e13343b4811d1e5a0314074841700ca034c5ab80db117d067e0cd818d1b99014e01984d32582017c036804300a600ca0b6cd73075a35c20aacdcd1b8e0eb46e4405380a61642069c4cd09a24bea029c04d0122014c0c581af01a63924735866f0a8607a46e68d77043a019c12c883f107a462498792f523a9034e0d780d31b920f0c7968dca81a7014c0d7818b00ba1dbc18683070ed60c2c11b96770b0249bc32d865d01a6055410e8d73078635d43ab8d9908ae12246bf8d7d05ae05b43928b3682ab0d843b7876d12ba14cc2ac81551ae635f41e18d750eae366458987251afd0556993928281a706ec0f483c31e5a3962065c4d3099a134410e918e80a7013400384d3099a134400691c11b6a36dc29b8053250a01d406583c31b66366422b80911b7a36ec0c581af0aca1c946d385a1119a230c7cc8d66819713442698007099a36d4029928500ea36dc29b800d238202440d782c280a7001c029818b032a3ba46d34053800e00341d68db70a6e032c46691d700d2359a019c04300ba01b402f80070066014c0698155001a47046da8db71a5a36bc0cf806324c600c41b74155800e1dac0f28d9f03362d6454481c102aa233c466918923ae22f400080370fd634e20aac19b02aa392c714866d0ace0a4a0aac19b0ce205542d482930e461b747408e3e83cb39247358d3f1c62150c0cc83af0575034e02e876f0ed21554310867f2c9d014e02e80070ede1da40298555256e188432e867f01a600346da8d2d1b5e35346dc819f0ad9034e0f38d5b1a520afc6ab4053800e06ec11c80531b6e39ac7198671057d014e11c806500a6001c0f4866f1b6a36bc0cf806306dd00ce021806d00be001c01980d3047207946da81e91cd508e60038d2d03d235020f2c05f00da010c01980d3037619c4003819f078e0a946db853d006e07941af8dcf04720f1c56b8dcf000e36dc01b853d00be1dbc186876b2cee35e4a53835d1e5a4d8c3f29257190e3964629918911a64a1cada813a84731624804807b09a208e434443679e5a125a152c1bb078e067c33880070a6e07a415282c39b4e3bb46b342a58376001c3b4812b00f6162451385591b760a9439187251d0236f2152c5a911a2227421885f919b22b6c66e8519086506ee7ca8e4a81a700cc00381bb01a600347258d3b033614f401b866d117a20648c488c3119e1f9c6e4812b144e156472791e30b4215941de40d38376001c02e8033054a34b40cd82c30b1201ec06942c39a56001c1868307038208dc95f8d2e81a70d84b3b876f0eda47fc2ac8d450d32034c0038d2d033619c410a85190a0e2de41e187571a790a96338800709a20f1c0cf8a8916a60704344807b2012162411cc64b22f63cb416182c1092d06ee0638033000e36d47248e6b1a7e19bc2a18199006e475440c881d118623644208259042a08e41fc92e71cda16046bb8393037508e602983810a3e35dc10a821d0377373403d80d3913e45ec16e871e80cb001c03280d31b6d01960f481e71ab900ce02e80070ede1db43b48555256e1884313865d0cfe58fc0e081bb006600346ac8e4d0a423722019c30d060e08e40328195006501960038d2f1b4e37447b68d4e8067001c2b482a506ce34b46dc8d4d078e087c019806486cf14f40f383671a510a965448a83078e087c6a141bb800e36d469f8d5b1cda373475381e723dd0176003830d0602082495b8f84808701b400381bb1b6a392470a804303b60a9469f83bb03324b8c02e8d76854b0c34180800704b70314104404380da06ec70a8e4900be096c03681bb00be010c79680071b6a066469f818b031a37341c594a2808701b40dd8e15000e36d42a480450086017c3b7876d099a1da42688f2d054a189c1fc8f2511021f5409d827908c61d2c36942a5899a134491541bb8086017c0dd8007001a066cb3b8e0d000e00343b787690ed619fc1528d3b07820e940ed86252a3e544c1fc82151c9e3c9443b915f1186233c22a933b077b394439f8474874b0f0433f8007001a01143b787690ed6455c45e83f9103220848c480c30c3e230c8c588cf042a154c22a8e4f259a4cec723875708e90a96023825d800e0c342698301099a1da41d241bb8086017c003830d09a60c04266876903760974152867f008e0e9620a91e6808f0c3418384d1008e0e942c88237201206bc99188e51b26125a1d2c7690ed60e94a8f42a58772001c1de8db90336031415243bd8ce2001c1de84ff031606546d3838b2646360c6de84111e5a36ca27fc563077219c426684d109fe3cb423144ff800e1db43b4874b0aa61b4c14a8f671b050ef62b183b90ce2066ca7542a5800e36e40b48d5e84bb0d8402f806d008606ec1dc853b0ce2001c269876d054a) (q (ReplayFast.packedGroup 6 0x3c61b0812b0ede134c3b68559144e421a04dc0530066001c3b683010ed20c2c04d855908c20a6c369409b806606b4003830b06020a74609818900ae01b4183811d0316163409a961880af014c01980370256026c5138559035a01b411c800706160c0414e858d01e21d84609818900ae1344ac7900881e301b40198053006e04ac04d8a270ab208e407881ad0ff604ac5138555020206ac46791891b3a04146fe8d33027206720d5c5a91bfa19b46ed409b806604041b0806d0a7a00cc01b8169035a1db43b7812b00a606ac2ac85330b0e03c47018df308e2026a0d5c36100da14f4019803702d203c402981ad0256056c2c680070ede1db4180876b0616134414e81ab0aaa14cc2b085870b4a124c3b088cd19922b6466f8c1323ae13bc0bc8df3019231542388339057106ae0198dfd000e0c2c1808033053a01b429e803702d203c402981ad035637cc0c48567246a015c46691d7019218a46ce41ab800e0c2c1808033053a01b401b8169035a163460987610daa06ac7c28b1c83571dac0d68c1703d2303c5fe84ed066a536c80140f1806637e2029c1ad006e01b40198053020237c40b48df301e2066c6ed41698eda1dac2688723121a054a078c53d01e248d2029c033000e36ac01b81ad00da00cc6f88ddb0336014c6ed819b1bea05a40cec0c51aa5014e6ed858d000e134c0e3889f1bea19c48098ad6806f01b401981ab006e37e41e48d32806f01b401981ab033a014c6ed80071b5634cc6e1803706be37d20e1c319275251120cec06d0b1a00cc00381ab038602fc185830700be067456c8735059e2aec34f8ac10ed22b6c18c825da752237a0cec06d0066001c0d5876b0ed2017c180830b0e46054c11c8259033a1ee212cc461053648ba11cc2911bf1067632e8153000e37e46d58ddb1a66370c6f8853d053215a4030932f033a08546ff930b1bf906ee48c835306e506ce26d8ff0835700cc003806d0b1a06fc05f807f06021da418581ab01d201c409a829b012201345f98adb2aa22ab20d5c033000e01b42c681bf017e0c1c3b4876b06160b340d68abb15b62b740d58ad515821b54b328319035f24a43ef944e835b00cc0d6806c83571dac56e830706160b3455d84d1092e06ac56941ada49637e20b5c16b035a2c7c2f78b24835b17e42f88c1c82d7308459485f3187104060038daa80db01b4019805f000e1dbc18684d30eda0c04266876902d608e40d981010ea606e4341820b035a376c0d78d330376062422c84131bea096412e83bb1be109763b48ad915b62a2435381e91ce909660038dad1b6e0eec1fe8ad08377001c186830104162ab454281bb07760ebc12c81e91b5a4bfc6d742599c2e4bfc71941ad86c243a4a4241018ed21db402f8033047206cc26684d1020258ac0d641af84ba34ca0d6c76d0ede06bc003830d06020c1c43c8293025614aca8585cd0d06082c6ed81ad04b2097469641adac4e06b2149c76d0ede06bc43c93a72c9d097600381991b5506be1b090e9035d04063b4876d00be00cc11c81b3099a1344b158361000e1dbc3b6810084730d84003876f0eda0c04185829d2c7a1d1c080c239274e14cc2be8101037a1742080c5af020108e6295966e83671d1ca9d4189800e36ac700827f1b1905ae1b0806d0066017c3b7876d099a134411c829302d604ac2be81b30a6604d42a7846482d7017c019823905260c341808007018a08243b784d30eda0c1c2668769061613440b582cf0e7609743408ed90ba21494b1e818884bb017c11c8033052605ac1858307059e1fecb27416782ce377a0b5c4d30ed21dac0b5825d0f6d05ae0b580710ed21dac26882a50036007407f8493274e16d43de42a580e202442e187bc8527031400384d30602133418584d10ea606e422d8683053a105c1c7846b009218a211cc05f09a608e43a981b904bb1a0421142398066017c26983070616134411c873b02d60e9c16684950366227c80985d084b306346e1423989a2125c22e859083cb1a0c310418986c206240d7c5b325a906261b0953b08c6153c1c785330b5e188420b416b8e76480a036c0331bf501ae321858a80bb001c0cd81951b4d011e8ef834a80670624035805f00da00cc023805d000e37046f08da91bd235ac6e9853d032208ac033816a831300cc0368de480d701b40198de5006601b403581891bc20f0c6f141899bc2010c1dc8d991bba37b422b87251bd501ae023803300da01ac02f4121ab7a21aa035c05d000e37046f08da90ad206446e983c3077214f42d08de31bba233c22b91891bd60e5422c8d8880bb37946f0805d078601aa02ec05d1bc101ae7968de280bb1c7c6f280071b5214f46e081910ad218ac391874b0e7e16946f58ded119e23348c488c3072a49846c48d9b00ba012409a82df0c5101764699257119a230c46791891bca001c6d4853d1b8206443b187691a62070401b845515b60d7445e813b03960c8c0354053800e14f429c8dba808f00cc036805f00a637947968361008e1db43b791ff0a6a37846f184d31ad6048402e842082430f0c0038da9031606bc698803706ba495c46985a9250e1c8c7408dec808f0d840038da91bc21db43b791ff09a619743358de7056e15542108d6b1bd6377412e83b9008a011c02e8d310316113c1ae4053806601b402990b31bc9014e02f806d0066) (ReplayFast.packedGroup 6 0x1b6c4b3824d12f51b6e122824714091aee8388fa7055a40aa266c62b1ffe088c10f8f3c857b398449041e98d7626ea0f2c5250a621da436984cd09a20074094802b1b7e37bc0f381e91ac639e4984846a82cf14ac29285cf0ed214bc09581291b520af46f792fd07ae07940b3419f853a114c14d405d825604a402e8de51b5206446e0405d825604a402e819f1b691b6609581291b1d1b5e3cd866109f11aee3538a42832b3eec0ca90168d6b04ac0948eca8d5304ac094901d20ae0634849418f9d56063c81546a389c654dc96c46558c3a0cacb20460182560094016812f29aa03fa2f1c9b5140a56244fc45d7a80a551a26bc3310666262a154c5e50a75089e378911c842f04ac097833f01fa1c2c16b4211a052274a0e6c5c32b09025e36088e8808f04b409485e3012e26d4198804722821da46d589cf09c6052403e85e5014207b41088960808f025c2f189b5005a0074073834713a60d0c4c4831702361d9c198812b039a03bc4e084b3042e040c7bb80471e21085e19890411e9a011e1548046839b1d9c198812b1f463c5410e822504560d240fd8868808f089410e8046812f0984016801d0bc6039c391812b025a04bc0948601061e0cbc1a380e1063a362c7b58f770caa085c34c84ff205212ec434886b123a216c407884d0f321e6c08895cb0dd2089c2eb81e1012e151c35488f50399085e32a8fe3025603847bb8d8b063a09844fe8217101a212c7c6828309ae559210bc32f10b60d0c10b898c8cab0cbc32a8a130d330c74ac3465589ba29b2300c0e11b19085e11282171e7d178e0978129290d17364e785f1139516ce3df91608b6303844b045af8e021bec0808a92899717fc3d582fb060a458426585e28b5306b48d345a58e221e922d1c1410379168632487ac8b2305c48ce419d847a067411b458984d6449c3b680071f0a05b414e4587872248da2bcd561293915c6199856d848a57aa2a4c335066631ec2a48ba08acf09144884559894613da222c44501ee125a2a7c7110e1a00e22a4cc71232e312407484dd062e152408b8811101e159c40388b722de157c634855918f21f04255810b01b60384273841517ed15261a28c710142159c1b98bf70a92153c59a456798e2465c0748811101e201c45b855f18d2156463c84ab0acb496c086455f89464dc22acd16f0f5e4dd22a7c0ab2a3a317a2a4c1cf064e4f2429945458cb2539c1724543866a3f0c3ee90288a8313749bb453b86323fba226c4e912821da4119843f07de108c91b853b077a11343c7453b87de108c91b83bd27a914de1c884948a4f073c2934533839e45d4293c237227e44d410445218bca54a228cc317127240a2288c80f2232448a287c467252e118a283cdd5080913fe19a84fd862611d6271958688e3203c88c949d22561dd222ec6a71e71116e329864d0071080e0fe8203061d11562bc869b0071113e3d49141035510ce8c6923e882b1b3ca70952882ab149c16d826b0a52147c0aa40438afe45842ec8042882715dc95e43bd8bb2160401c43a7a4f22a4c17d91b50f4e190408043a58d2a1cd438e439587ea1934211436186c23a321c9c361291d0e2e1b093c286df0d84a4b436786c23ad21afc361282d0d761b0960c863f0d8435a430b86c256aa183c36129f10b0e1b095a0857f0d84ad642bb86c253ca15cc36129fd0ade1b094fc854b0d8432a429986c23aba149c36129610a461b08f9c84b30d849c9424186c24d2211cc361294907e61b0934483730d84a1d41ad86c24eba0d5c361256906761b0928e82db0d8415b416986c240120aac3612731054e1b0938a82730d84384413586c213f2080c36123e103c61b081f881970d8430040bf86c21aea04dc3611fed01b61b0891280d30d84905405f86c247fa029c3612389010e1b0878c80730d84299402f86c200ba01bc3ad23d601a2019c0f1013600e401b806d0b1a00cc02f8007061a1db418381bf046e014c05f80431b8235a41118dd1243a121c0aa40438b1a1db40658d6b045637a490e84870085032e3b6821d01964874243816c817f1b54019806d007202fc01b849d000e0c043b4876b06162aa45538aa50202096414e8a950d4e04d2080c03300da040404d41359542136c276890909ee0bacb114101a5be37c2029c30d060e08dc003858d037e02fc24e87690ed60c2c167805308ae370c6ed810115422aa45538aa5152e136c8f64101843a35bc1dc8d7280a70c1c1868237000e16340df80bf00a62a946ed8dc3043a35b2078c03300da00e405f8037093a163402f8007061a0c0418387690ed60c2c39e8749059e0a740df82371b8635b46ed821d15522a9c5508a95152e2a6426d831f0e6d026e01c806d0b1a00cc00381bf006601b401c80bf15aa1dac019806d007202fc56e876915b600dc24e83070616136c27684f7116a247404d86d5059e2aec8f68f2715b212cc569409b8ed600cc0368039017e2b742768037093a1da456d84db09ee22d448e830d060e18dc3ca82411535015e26d84ed0fad014e70087251c0500e6019803700be16448048053096600e2029c58920120c2c1839675090e0b44246830d047900e61859009090e0c1c2c4967505a2123432581b8806f01b4019876f006e04ac029805702a608e401c816880af015c0c58053006e01b42c68033013603c43b091710b21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c4391810f0da60b64147827d141a275c16784e31402284c2e4c4ab23d909f618b82cf04fa513c435911911be29a453f8265895642ea0f2c4a70dca1cb2087c723023e1a7c023812b025e04a4acc81e512ce28044c684ab04ca0b6419f89b506e6038440888070fb2042c08780e900fe0b5c39781c083cb1c8c08f804703ca0b3c1a3828f0efe1ea417182f9858a04720f2c047023e0794acc8769003a04b4016812f04fa0b6419f80e7061e1dfc17c89751336271c12280e11f050be639587a684fb2784255871683cb1c8c15386cf05c5047e17c811f03ca1cac00e802d025256644ba89c701ce266c0708333048a072c7b48d871f020d2413e91de83cb047c17c85cd008e04a416c959912ea27844cd93cb062a09140e583512bd621a44358a37101e0794534876502924d5442d85e503da17dc7ee41e58ed20ca445891412996472a08fc1e50ed21edc1949141065e04bc09482a301b60b3c02382d9023e0be42e48315069a403c43547b78b9a011c17182f90e56047cacc87a78e9a13749b6888309ad1d3645b88c1101e1f7c1a6833306e626222d8c33f025604bc07e930689af27044b88997048a56da0f2c5cd008e007401684d705c6039c196833f059e45043dd8d9703ca16c226bd599023e0be42e6804705b2135c18b834d10e2225c435880f025e04a426e911100fa220c06d82a306021d344c089710956489427d8401087a08cc4b6474d869a21c444b84dd110601f4435880f27021d340a48a551d1e291a3a6c4dd02523b940f68fdd0f820a2c3dd45f7825604a47d8853105563f6c90a8f1b04563f5a08fc2f90b9a011c095811f025e04a44bf892d062a566453189a309ba09140e58333069221a4435880f2232444408b837301b6037c06e80a3139a0b6415189e9065229e43b29225288a216c2fb85eb03da1a4c3a647959f06428c13f8fdc8f1b136c27b4763949a270452a84db0d4e511217cc5cd008e0be44b346db8456088c81742f9941204ac09781292b3228044c684ab04ca0b6419f89b506e6038440888070fb2043c085807f01d2070416b858d0daa57ca132c4dd141212ac4eb82e323da284c3b582cf065228341328353112e4e2436d89f884cb1d9426e91ed14261dac19b81cb064224ac095811f0252246417c92d92032099c13285f70bd627e436d88b7101e04549248ee50076028c0f6874da0163ec236dc8831d1e27f22e6c04705be0b742e68967136a275c500831b04c20dcc1a99599131a072c19b82f90ece1d9450986db14191cae189831512c1173602382df05ba17344b189611cde25d2310c4dd0d3117362e680470db60b7c16e86210b861ed434786110e561d34095812d065e08dcb43474d862a0d349c0886b101e1ca2395c01d004a00b40159577270228ea310c3150c4256644e389e114da55dc4cd893704c21d9c0e591de8db7009401687af242e465a310c3152b325a1c36d834d10d221ac40783731362274c4e5871f131117360168047003a0b7c073852f0a4a04a419682cf0e5618843de95990db6428c7c18fdd213e09fc2e6472b808e0b7c19682cf0e6a04ac096812f0252170c0e080c5011e00cc187832f0e551cd64e38a6909fe29b2395c315069a21ac407872b06e6273a395c315069a21ac88c880f244a40642f28eeb0e530dcc4dd471f8ece072c318940e8e171d149b0470986e248c48e445c992c6261419883170dc20d3428c8869083312eca9942cf8ed60d1c8a042cd9ed23b740f68f7e82cb0d14095812d2559011e8748165008e023c4f94047808e059416690e92b0a062c2958525025604b404780c50b920b3c1228709131d0b3e095812920563be4a828f3f012a19f489e906c859b43a4047896882cb011cac2858d0a561494095812d074217240b2896712fe12b416686d5062e18041978333046e2572166c97521761aec4c24165a1d2031403f9585025604b409782cd01d2059418a811b046e1c2c1678419095a0434403886d06a20914a27898a88330c544d18a63048a0ccc25484188e1703a42958525074217242c6812b02521b5438f824525321c2c53184a91fa23bec7a181ed20a619f4846471f9346266c25695f310160432385c4ad20cd10669f0834882cb0b3487495850316282425683a10a5614942e4812b025a04a408d8a01046e13744c6870b0ff6059407e84b9083210a491b89f882cb2824256852b025614c438e89d70916419c8208f4d02ca48ca385c12b025e0b3c4eb91ed14261aee9d8868126c10b3609582cd05a61aec50489d7095a465c5008a130dbb13748f646bb8dba12b409582d3025a465c38b86bb048a1c24385471793de42ec4f0470b933642ec4d646dd82560b4c09689e90d76091438489a2859b04ac09786dd067e0b32300c60106991b762958531232e1c62300cfc50e61011eac2812b025a170c38595850b8e1b7401987530e76170c874812b025a1c5c30087290e3e046c023823706221cac8328735085e10b47478a168e6b04ac500899b279625d488781cb10d6376481594dd20e11cae5118a5f0952419a394d5850dba1cec2e185c70e2e085c300471f825227944b189db13c210bc25484188e2f04ac16986bb0e2e276c4f0842f20c91c5e09582d30d76279236ed5850b861b72385c6db0e130d0c11b46ddab3241cc36dc6db12ba2634129899e8db7) (q (ReplayFast.packedGroup 6 0x517c07d80f711b2011ca8b823d23e600bc0ba830903ae0c7c213869d00720dfc3e38462884f0c7c25987fb0dfa109c470803891b34de4ae4843d09662364a8b48e186fe48c246cd3112ce1234e274878e91a31a342ec868e919f1b7c7e184a71e5d23360a5835e918f170c0e2804b037d0ff61fe94bd0cc2464a461c6c90ebd1d6e27386c10f6a2a4c30585ff0f161d6c17e85ab1d3200e2119c43f046522fe26d86a7120a21d245ec54d0a961e1a455c01b002e03fa44ec32304a658243bb488d89da566a445cab715f62bcc108c21106e51626444841a8a6717bc9a5418990821dbc19e9175039e08dc3b6805f0a960c042998189018a58620c4c33d241a0c043b6853322ea073c11b884102da17942c4888126c60622442c30726f1062605088850312013c08e4885a6962ad2440c33d039e08dc0be876906562204aa9809a91030cac3b4833d039e468c2994589864e16222d7c7030f5e0d143d443a78f5e16bc1d342bb867a0aea15cc2db057121fe16794288fdb09143f64203800e080a20ac4e7082917ee1dc85fa858f0c0c16344cb8f62132a22ac12f08a921ee33e914c812f139c04b45a1868a1682027c04f0c5121e616d8a40909713a44a0484186023e1241fc3312b3920c618d95b8904f0c9489148258246402a410c33727712076179955c90171d9ca0747f786363ca215dd50b05750ae619e82b88fdb0ccc96441fb8ece07ea1b7c25906dd1f76189921a85870d0416147d78a963d1a3dcc01d2a5d06e616d81b8850b001c142477f8656569a11cc341047107e63d981f88e53153c3d44537887a12c429b46558f5e49e22f1cf5109ed11d6195877e85af02dca184207899a3d8c10e905c821f56643eb812d0252081cb20820d222a0cac087898d2c820cac5068129025a44540f484e3041a02849aa8817123621d450480b70bc60b5c19b833b13ae557c50942d7825208340509641065628349aa8817123604b488a80b70bc607a427188751412237c34f9405116e0b5c500852f0a561494095801d005a14c409480e70abe27f421e84b308d20e4c2e0868f1f1e1cfc91f42d7940214bc2958525025600740168531025224d416b85c30966039c0e08469011e0e4a087c1e90142043c19980b70fcd043e09489a713361f7427193551316205c087891b10ea268a103d5990fae04b409485e5040e1fb417d832f0412028439484750caa1ee43db89928e5304b409482090142179430986150f6e1ca23f6c5e5025a04bc3f787ed08e91fbe3b495b288eb1f54188832703d21fbc199824d08ea29ca3f7c9a7133606ec96c47ed8bca04b409486130c2a1ca43f689a713364d2c96c80a1123208241a983270fdd1fb6309812d062e0ccc12487ed14d2254c3db834d014221ac898880f0fdf0dcc0f447ed86661ce62f281488e5304b400e8025005a00ac523899314764d2c96c82490142246449f835322621ca2103c5e52b321f5c3f680a1040e4d2c5064207840e04b409787690caa184c18789f9140a0cbc27082cf14021ce475f8a128fdb17943eb812d025208241958327141a1a8c4da47eb868a0c3a3f3c01d004a00b4015807d0f6e137451d47dd862e175a3ebc967008e24bc124959912b91f562978525025a04a410493212c8100f601e91d123a91ee61268a3d0f6f138403e46b582561ad40c6c18d207a064484c418d831a066c82c450b8a56149428547a7825604a474b818d03323a823bfc6132c810bbe27682ee8ec70cac57e4751862e1dca156c12b207a3eac8528fff055a262a3a6c4cf083a124a219c39108651d1e19a833313591ce6502898d0c62284a39ac32905c51cbe18b84e1022907a60f489b48e5713ac19284db069e1dcc7f891bd237e21ac06d869f093a127c407911908d224ec9aa837128aa24fa16bc129280a22dc16b87178252501443587a085af157c4fe410f83d2085c08784ff06e62964108c80f116e157a087c217067e07a4095812f0e0a0b3c08782d7065a03a410888c11cca137418b8129069a0d441799405100a03842af9541021206644a14211902e0dca0f4c129138e273c0f48211116e23043ef902913a60b3ca02832c842308442af8217138108464d8833109ba0c5c20f944f029201f434f886b10e21794050880f112e444406d821113761394a9283710a2226e44e085bd893e4dc2108c3170252167c2eb896083d3271c4e784dd062e273410885bd13620cc486a807d10d221ac438891d2232225c77a888313a61d8c3b584ab09f6515474781e88b7b27344e389cf025212ac2de89d30b6227041679371065a501445b421189ba0c5cb0989191236225c3ef8883289e27044d885b1042117de498894b06663c5a2e6c2532c1222b22c8c12f02524c7a26bc2d90b210a3e2f295ec84fb4564441425d8eae1d4cac2411f8e8e1d2cac2410f825604bc1a095b0808f047c087804704ba25fc3678a09139a0c54acc8a6313460dcc19982452585097602386c1023d011e08f804704ba149429882d905ba1b4a12ec047023e1a7c087827d062e0a3c16f8a7904ba27a220fd4bf06990a3e023811f0d3e043c13e83170a4a04ac29881290da6107c19687390ea207040479599059e1cd4019874d2282046c93484dd0abe135a13eca0912ce283416f82dd0642138c4da89d71f1a03841309154821f047c34f80470a4a) (ReplayFast.packedGroup 6 0x1640958e95004a03240c5805d05d2031432e801d01220e8401582a7008204b49d1936d11b60ca405d82870f7624343c8879f0cfe0a540f68efd0dee3c02087c0410f6a00ac06482db03b6011402e833f065900ae02c80c9008a062c17380410e7e1d543ab812b003a009401681291d2a024401582fb02ca0472015c04502520104064818b05ce1d540958e95004a031408f801d01221ecc395810f0f6a1d2c3ab82e10a5e149409782a301b600ac38486268057043c064804503160b9c020811f0f6a0f9c012801d02521d540958e9501220a549fa89690ee600aa087c0450316032417380410eaa0b84095812d0252076c193810f2ba2082208fc045008203240c582e70eaa0b84095812d0252047c74a818f064e096a0c7c2ad00820324022818b05ce1d540c7823d0256047c4ae897b12c60a340ae90370cca40ba156c0450316010406482e7031e1cfc170852f0a4a076c9d882ad2a524bbc31142ad8f7a010214ac045025604a43548fd5032240d208fc11f021d063e02080c9008a062c1738755025604a414a810f031d0a5602080c9008a062c1738755025604a408f818f9d2a5664012804503160074048804101920b9c39f87570a5e14ac016865b232e059621980fe823f047c02240c98082011409581291f1e03243408165021e047e08f82511409032611e80c902cb04ac02281291f1e010414a875302ca062c00e8025031e419c7e4902b20e202441ee83d7074241848318edb00de4a449544295825601140948f8f0082062c29585250b960a54340823c82cb04ac02281291f1e01040c5852b0a4a14c439d85cb0d020a540b2950b067a1c6214ac0c9008a062c0c7812b02523e3c29585250b9e0f741d080410b961a043418fc920d6419483683fd20c1032608f80c8851b011409591dc850f011409581291fb240e40c8909684bb0114095812920fe00340c8902e839b011409581291ed23dd40c88f7c823f0114127810e819301144c68243021d01060208059808a043c12782430e2d01068398041008a062c09680591bde0a1a02cc041003a00b402c82db01cd0166020804503160b8414a82790e4601140c5812b004a04a47ee903d0d6a3ac401f86d90a8e1d6498d83d7214a42441d0805920f500ae2978525003a00ac31380b91226259c4b68efe808f040c0838e92808301140c5812b003a00940948f831fba1ad48398eb10082011c391874f0e861b64852827f0a8e1a4435688f7231602441d083dd24ea41da023c045025604a475890730d6a40f47ee818b0a561494012802d0b9e4bf41d083df07ae41dc848907b1db601bc2ba887723ae03241c692a91f5611bc98290a4808b047c49885f7008e14bc295812d0a6204bcacc81cd008a11d419587ef059e0cfc08d865b0e320ab2022c1cd023e24c42fb8047003a00b402287d5064e039c1468f82808b24c40e6811f1bde17dc023812905ae01147c1825d051b04a47ee85250a621b4c49a81e884bb17dc023801d025a0094094802b222a0c9c898835d0b221794050832f0d3e1de43f38a0c808b07344988129023e3f7400e85f70e8e149402382d7070241dc02281db0a5604b4016853101ce09e488a8327226224cc16c82950bca0b3c050871921464d2c85286910279073608f801d005a0c043e087bb04ba0734167828d01cd0c062fb8047025a04bc23a91cb0fdd097608f85f7008e149400e853102521f043dd874705ae0b3c1c083270da6073417185b1258a11a20e6c5f7008e04ac09481bf037a1a0c37c411f926217dc023852f0a4a04ac00e812d004a00b409781290b8e44c4106820901ce0bec1958301037e073430f9073023e1cec3de825d2b62465c20788e901fd0c062fb812d008e171c898812904120cac0f4801d005a039c10689310a4a04ac3ca81c1011e0c0430a838104ba3c0c844853d07fe41da12ec5f7025a011c2e39131003a00b4073825d023e11a2180c1290bee0074016812d008e171c89880e704120cac0f4879505ba0c04106852f0a4a009430f83f90a7a1ef48cb8e8f01fd14f649885f7008e076c09490991e063f747a4853d12751e5649881290eaa1d3c3ca493584fe428a2e3c5f7008e1494095801d005a04a406280b7037a070416f85c70eb21d3c07395e0926717dc0968047226204ac094931c926317dc02381db021d24be38193b08e8f04ac09485c524891cae39595990e8d1cae509833b0e2f56644c645f7926a250c4a9894509ba1cac4ab959912620ccc34c8717126624bc2fb828b85164d6a395c943126a25144a9833509da1c5c4b8872a928724d4acc83171262251419984dd0d3224cc19482cf12ae13b42f185190956128c06d894f012e250a49fc0e11ef11cae2718717125e167c49f83191fe21cac3b991bd0d3e250c06d849d289525d61a7940510d525c64978935048a5664498496d941a17e44fc496994d225d42fc8a3692c3138cadb494b86520ba24a0c0ab27fa4e2249dc095007924e6271853a925b17bc0a4492b896210ca489c967015627e2196c32d228124363dd952105cd242e26f853a920b3ecc74e8fc7032e408a476c64725dd23ae3538ff091cb0c9c8ae48e189b614ea46cc86d093a535a3d3c3430fdd063e09581291d2e1e9c0c747fb82864e32213c43d09660e640ac423d825608ea0bac64b087a12cc1a1937902de))) (q (ReplayFast.packedGroup 6 0x139c37c878514c20b244e48a03062e115c52787e713c6129c1a6886d100e1f6439991970b3203a44a3810b05b2036c15c47e788ae293c86a886d0fb207923c2c7b12a025092164ca03062e115c52782c90cb22674199824d26ce21b43ec84a72b6e0a9439984e10142165c51c80eb14410b261478a6b0df21f9c3c283410f5a1b5427382c910ce28e430b837b22f9219e22b8a4f06b60d5c2709197094e03a47c6952308fd1f9e501876b0f06278c19882330a5e28e23c1c3410e1e1eb2164c279051e29ac3c283410202059c0b282c90f1e0bfc9ee42c9851e29ac3b587830bba0b223c2c2790e46115c1ab93b10e3a161417190ae8df30a3c5358a030d961ae410b878514c21be44ce910d0ef60db40b389e30662111ca8e88748f0b0a3c9fd8a6a8df30a3c5358a030d961ae410b831708ae293c9b3886d0fb20d1c3d686d5094e1cb222bc86727620a3c53584570d96115c10b828f0d7229aa22bc62b14060c5c433878508ae085c221869d04e6278c37c944e88af1e1422b828f14d6280c3d88a6110ce1f9c18b93672a4e21ac2f286190c2e20d44bb8a390156406a43bc44327c91e96129824d04aa25dc4ce9153128d1be643787db051e29ac22b8a030f6229843d78a6510ce139c3c785e50df209343f346f9887a1be433a4785851e29ac19489c908ae1e14501843d232e03a407e89e30a1e0cc449b80e111b1115e43387a905f61e941478a6b0ed60d541ab843d09ce1e2c8b084d50d961ae411c8457260521d64bb93811471132e31d84ca90cf1c544f1828f14d6280c19884e7087a1c443b58e8f14724e044bb832b0f2a00b40fc882b8c321e3a3cac3f511f9103e1bd821725dd0a3e501840f147254744ce833309c623b45308f17049a25dc147853a881f103c4ce90010b3e25da207ca0309c60ccc2078a6528a229842f7824d0a75103e50183330f2a293c1a387710e461b4c36a8a03064a0d6c1ab9197094e03a4207834c8f2b0d1c3b887230da6138c3ca881f8c8e539a3f3c2e513391f5648e83668f2b29845018a6b0bde14ec126937513391d6e277959a8e9f017408e474b89ce1b04958850e86cf0e443cd87990c561b541b347478f3e010a283c35506b21364216850727091cae2518a528e5317c444e4719a376239a38bc9c92c8e25da37cc597144212c491f45a58c82169237bc4b10e991136126825308991b668ca83dd89620f7236bce8f13791b4e3d487ad0c8e1f021e0c42d07811ad63b4843d0d8246e425995728d5313ec44788b88bef4d84245849121c50ef61aa8359077a570a22bc45721a116c61ad835909ee16c445a82f1098d09f626d827d10e9171e1aa835b06b2388c44d45b186b60d642f182f5113516a616d82b88b23057415a457b86b60d643b384ef098d153e1f8802a8a7b52742718fe68a631a2c359809a8a5f138434c440f881e11fa1e0c35506b20f02295ca5b13864ac45294525866a1a62285c253200e4e22224c5ef089111d618b92c31f19116e34c89d4889b2654800896e88930d541ac842b0b2910d64c88a2f200225aa207c8a710e10ff6435902887830c6426f83c087bf0fdc02e43dd86aa0d5c1c883f71f3e43341bc805c87af0bb479043c18bde219c82d429986e20a6434f93a12462179421a91c8877b245c1d4c89508110e9e06d86cf2cd10e3630e95ec86df4e244b94367a60652021b0c08f26550cb6381923e863f281c185c5ef25b106564158194860f1af401543018af61092167c4ab2cb10b0e12a8350857f0afc86c83a921c90afe1e083b521a10ae61358a9c856f526436480bb26ad0ab67c6947522390a9618980e11f96044204cc32501310a6627293ff11be036c48c947326710a5632386130d150a4e2248cd8852309acb14428d90e2225c434891d066a13b426d86d711c10a1e2f7890a8277207c09d401d803a1d6a13fc01d074d097600e888084b700743944259803a2212120c01d089908f600e85a8847300741de4217803a116a0fcc01d0a9d010e00e804282ab00740aa41e9803a451a0e6c01d06c106e600e836e835b00741b341ab803a0c7a0c7c01d061505a600e830682cf00741614165803a0afa0a9c01d057104e600e82b6826b0074152412d803a0a62095c01d052504a600e8290823f007412c410f803a0902080c01d047103c600e81f8819700740dc40c9803a06b205fc01d035502ee00e8168813700740a9406d803a04e202ec01d0269016600e810080a700740784045803a032a020c01d017d00e600e809a805f0074036402d803a014a015c01d00710096017801d80b200ac0648041008a062c295812d0252007428592b90eaa1a04174911502ce4e8c194890c803b0094022818b003a04a402c812b1d2a024402e802b01920104016810f04ba0cfc9b691410176236c143811f05b6039c0e6827f2736271c4dd842d1395047e0648041008a062c4a587c0821f0324020810f023e01643a582870f6a00ac16d8045025204ac74a801d005a07a407381cd042e09fc05d412f8bca503208fc045025201640958e950192062c17480c5023e04bc1a88966825f0324022818b05d204a402c812b1d2a0174062811f0a5e1494298852b12f225fc255807f008221b4403810d01d204bc19491970f7504be064804503160ba4015812d2745047e0968129225d043e08780450252) (q (ReplayFast.packedGroup 6 0x26ca0d9c00907fa29f414784ab07fa0ea452d843d039a06cc00485df14f90ea60e683fd142a002453e828f09ba12842d841cd87fa073452581b30ed23a3c3c241cd8366139c3b483fd051e07343c29195075213c421483dd145d0ea61fe8a15062e002453e828f26da12ac2fe89f0839b06cc00483fd14fa0a3c1d4952926fe27520d9c3fd150206cc52583fd142a0a3c1e08a770b3e261c18b800914fa1374a2f89af066612ac1a6807d244a21c420095f4836700243dd83fd15020d5c24f8e8f00660e44721400980120ff40d98a5b0f0a073453b828f09ba0d6c1ac84a311361d9454087b50c3906ce1fe8009039a29dc50a8317051e05d425989af06660f2c3b980db012e06cc54043cb87fa002450a81cd14ee05d44d78333084e0a3c26e82450492261c4ac82b708b506ce21e83fd142a0c5c14784dd06ae0d3c29d81b310d61a7c407846925da045c525859f0802261ca02907907220e1a0e6c3fd0012285418b828f09ba07344d7824d06660d3c3b9886b10e2036c4078897022e02841e5878514b64e1416485bd14961274aa78a2e87970ff40048a15062e0a3c04b8a81078214442728a4a839b0ff40049379039a2a043b484e70d820f2c52587a50f0a10f42598097232a143c07283de87971da41fe8a15051e3a3c1b5878514b6261c12984a305930c5c14784dd06b60d6444d82f5237907361fe8a15051e0f04525849f00273a3c2c38032801351440e683cb00120a3c16493b11c6e1c0c38280130a26146c28b84eb13fd0b260e683cb00120b24ac080fd0892146e50388e713cd1126ac080fd096610f40e683cb00121dac747832d0a2e27ec22489f48a2f0a3c47383c113b90b260e683cb00120a3c32c851309d627fc1648a508a2707341e583250eca0a3c26e835b06b2226c263849d0946243c0098a5120b628ca0e6c76b06aa0d5c3d7956904fe139c42481cd0a2a08fc3bf85d90c461554868841d09aa465c286c44129a10f2e0048a0f21aa27b438293b10796519c3d98a748797283c18b865926ce26a218fc80d116a243c9aa945509f1004e004828f002613ac4ff945114a25474164c59d1331004e1928765051e13741ad8359098e0b24406890f01b64d5446f877701421a7c2f28fe4801321ac407828f063e444406d8871112e21bc448872309ba0d541ab855f1f1a00240098703087a12cc04b85ff27622744a4c86c9042e4bb41969433149228ac4aa842d0952166c1e5401387fa295c273852a801321ac407828f09ba3e3443888970abe0c7cb2191190e46146c28b80090a1a141428988df0d5a51440098a51078222b42c940138a1a1c8c28b828f10e2225c2af83fd0a0a21ac40784dd1f1a446446f86ad11de23ec37a930f06b20d6c4348765098e004c0078703096602f47ae84f11ead0c7e438889710d64464407828f0abe27fcac0823f087a12cc3a587b3141e0c7c41384e513f51aa6147835506ae165c21786a907951f9e1aa83570722085c1bb90d0893f0ff452d8785051e13741ad83590eca0b2444d885f01b6128424f891914fa28bc9d688de8bbf139c1fe8769051e13741ad835909ee226c9bf88b705e2275440781152a521b3c06d83a908d6102c52545079d1e292212dc43d09ce1da43c391610d960bec12d85df0f550ea61fe828f0bca0ea42838a768f4b0ff414785070be617944c3832b23710ff614784ed09ba0d6c1ac885d116e1d9c44d849d12420ff42af84ab095227fc50589f5087a48844ec833906cd0ff6147835b06b221741fe4785851e13ac2768a5a87530a3c26e835506b2179430983a88e2f139c016878686df0dbc51946fd84e64a721d4c98701560ea49c4461d851e13741aa8359150229dc2738a9311623aa46a885e513aa292c4c3837301560ea61d488128bff453c53a453d803a182c2ff83bd8e0e1bf4015428f94060a3c5378335077a28e4272853d14d6138c7c4814901421794999457b83aa05a229eca03051e29bc814853d0976280c1478a6f066a21a448e879b0c560ef49778a388a7b1da41de8a3914060a3c53783350d322724a9486110c3a29844bb8fb710d23a3c2bd8a4e877b280c18b828f14de0cd41a6853d051e29bc501833509c2298434c89c9077a29ac45887bf062e21a4435857b101e293c08a86f981b6025a1dec28f14de280c19a84e10d3227242f783bd0a7602843d2453d89c2280c18b828f14de14f4535859f09fe25dc4e483270df221a4435857b101e4464a028a4f022e1ddc0a580a10bca083c18281d10e9d1be61478a6f2052280a29ec4e114060a3c537853d101e21ac37c897701563e2237cca03051e29bc19a9647126e272229ec4e11f1a4e2438b447b8bca2a4a22bc0a12ad50b261ad83590a790a3e1478a6b0592299413f8a6114061954195897704a607344248a392c2e278a164c28f14d6280c37c89e3062e0b2445487df06a20d34199899d0d620974530825312ed0b261478a6b0592280c22b8a4f094e465c0748347062e0d6c1ab847f08f61b5439284bb0f524ec43d8862b05ca29844ce9367049a0ccc43784750fb6272429086748df3280c198831708ae293c1a6886911461b941ad8357094e03bc23f42c9851e29ac2738a030df21e1453082c913921f9c1478a6b06521dac1998331133a278c9d182e526f2075413582c52a5a05a23f3c28f14d6) (ReplayFast.packedGroup 6 0x1faa412c68f0f3e1a2240fc0db2906465a3e9c20d041e06a43e9452980d2083a13bc2770a524aba30dd4a90215182630d86090055206e00394769033434c2fd8e1121951f9e19a86038676180a04fc0fb00ba01a404f47cf981632d48808cb68f8b49a43e291b8857f0afc40d47c986f646ba3e2c6190c0e0ef23e1d18d0f851a76221869c8f87125424d849d0daa21f23d2c613227d1e1605d81b90b6a59b2157c15d055d1dfe36a959504751dce1b98c288edb461c7df82a08e9704fc898820d0ef64f9a395c02d2cd11a5e270847481ab035411b412b87de1a5c0954725873a02fa37dc17903711bd6b238c0083df20d41898333039607bcade45078c32181c015440f8666141a119c76b0466103a36cd453209d1b5e28d859a8d53136c27c915920311a1640791168c3b0cd41988c6e8bff14fc2fec6ad11ea161a2e9c343039e0c9c9e485d30055177e3b691a28b8f1db411945bd8b622062004c0091049005600480148b6300243e1459b8012218a2c9c00926011476004851c8b0f0024430452b80121f1228dc0090f9d145e00487c88a270474288c1d102d1141e1988b9c8a0b0cdc88e44a1a7224f3416c88fe893f18acacd40ffa806449c07f448786661a6223cc5c3233d11765b5859f19cd116e8ac9074889b0dc425c966888930dcc61343558f660d5221ac26b1f2d10165c5954d17a90ff62e08cb887bf22b488f8fb687bb0574124902a87b717e44a043cb8bca0a7409881f6878312ec26186cf2a5211a42f288e2821f1ebc1ce810e851b0ca42f2877b0519043e3d486fb021d067e193813f04d6067a1d4c335049a57a21b7c13f28090d6e43588e681ab03541ad412f89b6015c0978fcc86db093419991be86b701dc07f4099864a026484786632ca10d662e08ffa86af09341a843559292191c37d934f017606e42da868485e30c640d78f0c85931844a94428f89c620344878ee525b10a3615181312a6908b614694c4839b36849c241b38632093433b400f90a620e4198824902ba08b2004c00f051e12ac0e68009001e12740d983470ed610f4164871105e229ec273919507ea0fdc01681f90e9e0dfc23142f1859200240e681b30ed63a3c5228a0b051e0f0440f8a7085930734007849d03660d1c3b580090da64ec4273874d23290736004828f0e56003e0d98009051e13741ad835706b2003c50581cd14a613ac9b8889b059222d43b288a314f611e49fd86d514e20b9412689a4839b00240078a0b051e073453882f1148a10b427d88c126da1f7c86a89ea85e3112c0d941cd8012003c505831703661dac14784dd27f6516453d89eb06620d3403e8e8f10d621c45229119112e515427d400f83660d1c004828f001e1b4c36a82f1141e07346d188bf136d073614781cd09d60bc44ff800f036600241ab87c10bee465a178c28f039a13ac0d9800f00120d1c36986d509ba0bc422e83551386368c3e08a5122de1aa41e08999143a28cc19983ef07b50d5614784dd0366003c00483470da61b54178845d0e2a0d5427d88c10fbe43541e589b30782368c4f343558366003c00483470da6207c147835508520bc41e081b3001e00241a386d30e1a1f0451287e70a290d560d9800f00120d1c3698715051e137436a82f108ba0c5c3b583cb0dae0cc46d192250c0219ac7478a3e85e30c5c14781cd09d606cc0078009068e1b4c36a876b14ae1c3438a871113da513c198886b10e2180440788970b1a13ec28381b3051e10b49c48a751306191c05d8688839b003c14784dd06b60d6444d876505ea0bc42f18a0e801f003c0e681b30ed60a3c9fd835506da28fca8e836b134225f412282c909d63a3c528436d83664fec1aa828f001e0dbc2758a51062e4db44f3836d289e289443884292be90dbe14784dd0b610d5600781b3051e0ea41aa836f146613ac22682c886df003c1d486a9039a06cc14784dd2a3a0fbc1b5836f059213ac50e899906660f6e8e483d9814201f21b7c24d04a6257a1aac3a9051e13741aa835907f210b427d88b7101e224c20285e5001e073414784dd09ce1e3c195836f09d616c21d4c00f051e0ea41ec842d20210f6614784dd26da0f2c1e6c3310d310ea635481b30ed60a3c1d4842d0dae0ca41b6824114310f2e0d9876b1d1e27721d4c28f001e1aa41fe82cf049a094c1b68434801f06cc147800f09d60ea2007c1b3051e13741ad835911360f2c00793fb140d003e14784dd06b60d6444d82f109ee22dc4078117116a228c1ab86a913ea003c2e38e67079a3902007c6a913ea06cc1aa800f0a0a0d5c1ee8e2b1c120f641ed8e2f1a6e389c392859911ba38f43cf8e3487bb1aa44fa865d036600241aa83dd1c1e49f47228e550cca1c9472d879f1cc50f76147835506b60d5c1e683d31c261c9423c8e1f090e27fa1e5c1cd03660d541ab8e5f1d0638e470d87b1079a281c35489f4839b0a3c26e81cd0b6206cc9fd828f09ba0d6c0e684f7116a228c1ab8a070d961ae4354821713ea4ec41b686d508f227fa0e6c1b3051e13ac0e683a993fe4fec50386a913ea0db60d9876b09ce1b620e6c28f09d606cc26e83a9039a277c36586b90d9e04040b389c30ef60db434c833313310ea618b869f0366513c43687d90e5a1b549d881b30ca6193401641cda6da06cc3b5828f039a4fec747901113ce10b44ee41cd8d9e)))) (q (q (ReplayFast.packedGroup 6 0x89625484fb21e23d4c82388c1044a0aac43246d98db217bc27c84fb098612a4185859512320d941a991f71f1a2ff23ffcc8b09523d4c82390ef1e0e221c04a80670a0602f43ff88f88db322dc88c830a84430064b07936d12ce1eec110833b236618ac7ac8425091a08ac82742218f7632dc64c88a9189e32d427d898f044222dc407911926aa527446f92d90152029406d80dd0d3e1a9435085e50bd24d6400486d892cf00641a391970da6123c24582010f82257c25484ab191232546598cad126617bc7f590fc92bb0dfc046912c84034d6c323882b203d006600c820112ba4db4b43896692bb2574100801926da5a1c4c184ed09ba25c24c1cbeb12d30c5c4be495d803225a44ae497989da25c685584f892d30ccc4b3c317069a21ac407897892bb4db400c820112ba0ccc26e831712fa224467e8571170125769b6820100320ccc26e83170d3225f44ae88912c8e30f24aec333062e25f426e86990f7e22c461b847318792246b28908f0c56087c1118425091a3cda100c89126da4fec440801904020c5c4ae8ba316262f2c198938092bb0b3c4be8331160a094c2a44201a6da1da427389430e224ec43a68201093a227427d888712e22e12448c01927f622049b69197087a250c1fb805d09ce0ccc26e83170d3222444be80db119621c444b84fb093a12a4232846706f21b3c609489186660c5c888875112fa203c126954718f110766278b4b18160cdc0e583211de5006600c841d17562edc26c84ed09f222dc4078983175613645db84ed09f222dc40788b5123a4db47c68b97170e3bd40ac8bb2883b107400c889112ce14f49b682e3131e42e424e84a9095620ac6444891883a006444889670f6a25724b3c4dd12d226349c4860d101e32c445b964491234db420e801912ce263c24e84a909562244644498f89ba13ec45a88b7123a203cb12898b193247b4621498ba7125a1477a8b4a92cf00644c4441d80324db44c5822110ce13744b38887093a10724b3c9671815088617184dd1e9641941108223236622a44438c0a931705644c5498d993211cc649498b8032431a4c4c7bf116110566248473189d0066440801917562ecc83a88b7101e10544c1d389160d10564408bb32022260c5c34019a7f6220400c8415131232548088bfe931313644c384fb095632b43068b46930f22dc4078985a7123e3458d4415a7f622044c2841509f5261624e84a90956322449888b0882b465c0748019110222dc45c880f100e5894255810b01b6105442fd19701d2159200cc347110225b48cb936d013e4f044c182e30032217c27d88b7101e0dcc5f796051555217e24e871110bd260e4b68347013e03943bdc96d068e027c0a5877a8033022c00c477b8656082410683090c320a8c3bd88a6930312cc23c497f864e1a124bec4ab1d1125ee124835092f31be48884977895625ce18b85e292e34374460496fa3f657ac5bc496d868e02cc057874e92d750d41734969968a11cc5a5496788e630124b1c31d04c252b2366c3290d9a1e224afd361232e122c879453d896614f45494891912222c22b3c3150acd19de19182470ced24c61c8893092bb4d74a4c8f1d0c16047c3e349598072083a415c391105652241f04957859e2d824aacb7d0bde2e0a4a9ccf9030e33fa363d4990d8e00aa4a7d51b0b95252e246917b0c86109211cd227047125261f38116892f1cfc3ab849682af055ca7748dd81fa465a24ac48d11ba1252471c8e308d51a1688c8684912310f400f889110560e4434089488093012c024918728d5009e839904503263aea006c02700192526b01926a8d0b3f0434248dd891a58823b7c76f2a0d196e8298f528bb30e44a0d8933231a23722e7c63b0055081e1038ffe8aef1a3434584250a960e441cc85ce832317642bb867d0cb5009e0138190928f154c1514191a05e064483f494583a64fc213bc01b028209da4a1c76909ce465249dc76b09a9027e08e80f70e9e0fdc04f40d986120364034493584de141a2d1c39107d244b47e992e488c312c44984075a38611843c7407180e201d47cf401980321d3c47f85a292670e447f64931884a108498183f50afe48220cac1951fa240c40c8908a9227154c450475f83561d7a486c51f1e31199e840890b21ea199c87c490b8cc619b487b48a191420832481c13f27ce44c23a1c7430d1d23f62468fdf0302441c8e648fb899a46ca476d0911da6064c82a48e9860a44c246ed2110cb5236e10785570411134e26994810065236626d84d91799126e24d873d092922fe1309556915312ac65a48a78a2a4d843868216913b10947f683950ca604b40d688770a0d11e616f847891230e4400f91991055223e0cb88c48f931b443e44885887a124c03c92688f8b05340dc4397895633f20acc4b3293210f4a94836b0a0e0e5c0ac441d91020cac21e886724f210743e24847887a12cc910436b896610f4273832b0d82025c8dc836b108d1e9e0e787a691031ebc11f48758b721a22433c6131525218e6468c0b0952221a430c4b30722170441583e186f20f82415c3912a32598c02e47958656139ca21864d0ca600b43c78f6f0a0d1c4619584e7087a1c3438885070f2a20aa42fc4e7087a125c249850f07321e54016482b805a1e3a20ec7bd1206139c2874201883a080235fc32b0d7e20aa3f5c76b039e) (q (ReplayFast.packedGroup 6 0x22449b6887f0e6a1e7c26c83911266506c8c68d51242218ac321878b083a1d9c30188d9117a2eca46cc4ab1f9922f66258c07168e258cb12441d85c62edc4548b4b2712203420e84b11bed1e2e19480410f1521fe00c87350f3e10a426c87b526da21fc448cc89191a1724620487f896220aa3cfc73500321e563ca8c93085e320437bc3910bb2506c210857f0ded1e56214842d09b2321c658839126da1764a0d8421189215fc3a6849d096a47b46564735a7f600641a3879526c21cd46498429190e0e4408e88a71266108424588bd07ee0f843a74735900214549b08347110210bc2168c95190212ac08e864d1266122c860873510fd1e563cf8c9308521e54643479f885e10b46408795896224c238ac5ef2b8502a69aa92d9015202942f485f50dad197e16d83270869175e16c90b889a74e245a5445b884a123436d865e884f0c647a842ab8bde2382110cc4d20322cb20d9c327280a1c6434241858e2a1e52038c79f294207e200cc22100324db403888d9030a06cc22d82ab0b3e2c5c2138b04855708849b68071003223640c281b30556116e5e7842717350aae110936d00e2006446c818503665a1c155845b063225f434c88910bae2e9cb28862b09a6506c20645d786324db4b4388e70f6e175c43880a1112e031c27c84fb009613b4254809f1786046c29b489186321eec5d18b912172175c38cc13f05cd0aae1558bcf09da026222dcbe71742109e276935f11cd0aaeb43892c836725e45f64185a6da06a40c281b305560cc45cd859f16090aae1558b0b07be2f22155c59f125a2c420d9c185063206a41a388d926da25b404f81b3125e0aac1988b9b1742416c48c822506a63e345c242ab836623641558699044a2e22155c699125a08945c741b3863206cc1988b9b17462e8422d905a83670c644be8be311f22f2a0c2c34711b24db45d28bcd062e0cc49c0897d0d321edc58a8be9172602844978225013d01c61108071030a06cc9b6831909b60aac448833312fa0adc21385670ae221c444b886109f612a466144279676239c430887111f62d6215bcb810b3e33f2155c4db0e322574276847309f246ec15b41b3830a01c4110936d0032137418b8891170615c467f418580e24db4110801909ba0c5c0d482ab030a08fc497862b03660adc438889709f61274254893116a6167c65e42b78ace239c59a41b38666167478b81b310e2225c27d849d095224c45a64185866625f4465886b223206144b78cf485570c5c199897d0352080411f834d10d621c4407889709f61274254893119824e245ab420199f615c45bf41a9868e0aaa0c2c24d030e416c4ab407184420ccc9b6801909ba080415b831912fa257c44881a9087a109c25984950cee2184019840d0c7a19fc0d5818500e20d34438889709f612a434c8c1683530c649b687bb18fa06a433b495f89ba4db438c895d09da13e446087df11a925764ae8c7b11ce21c444b84fb0952209c66d495d866609342ce88e110e217bc44b84fb0952209c661471986660c644be895d09da11cc27c871918f1257667e8d2311f317bc91242b78402006426e822106664db415b88f9087a109c25984950cee2184019840d0c5618f433f96510356061434c8071187d23e619987bb1eb24224111965112d2349a15bc20100321374110936d056e23e44bc8d2491f309342398c7f221e21c444b84fb09523384413c4270bb10ade199831712fa349c2398d2080e312cc21382b7003e01c4048418581660614106440d8966109c21e84230f8e0fd40d584632cd210343f986888cbf3d548418425043a123482541a991fa175c0d490b88403006426e822106664db41a3896d013e209c18c897d0402453c381892f0c9a194c21e84b3044a06ac91f81850cbe0934ad288e08cbf1a646088bf70952197a100d197068e1b4c24582010f82229c28a895f0c5612a44ae8cd7036632fa413c34712da027c413914f0e0624bc21e84b3044a48fc47c48fb895257d247cc333062e1a6461c8c15049a12a4580834e904f465c1a386d3091608043e088a712be12a4255895d19b90896259949923ee0dfc10b4185870e0612110c0192c1e08845d58bb526da2e5c1128bb709da3b0c30184f90c5646c445b86e1101e44645d987c7104d08961a3859f160e25b404f822517620aae32394e72881089619285ef0616245448c84c306a6225c2ca8f8d09f641d41b28b87093a47dc5d942218442006411282ab2c1e105447c865b9696167c64c4415ac1e325c65b8b4909da3c22155c2ab044a4db411080192c1e10f42598495082a19dc32d88f989da0cec8d984f90fff18ac45b87858f8e1b664079119104d19de7ac904f043a422232dc4b3084e21844319499003e1e14279807126611056259936d189a32dc19b91b30c562184a78865a855708949b682210032583c4c682ab082a0cdc3de843d0966125433b88fb196119de19284730bde0c2c48a891909860d4c2ca8f8d293a0d9473e8c0a855732dc2398cae844b4db411080192c1e23fc8a7892f0c5608941558625087a12cc19686d90cee167c5a246778cee17bc8758b3c8db332bc3068b48855724bc9b688ff068e25b4155809e844b1c0c64b8c43064a1d9419b843d09660cb41128c808557194c3268703229e1c8c21e84b303560cb43ff87650db231246438325066e) (ReplayFast.packedGroup 6 0x2722eccf8d163d16fe3ea880c8aa33e345c444f18aa213da230c8951e6103ce1fb80f285a70dcc5c74223a112088c7ac407b913e01ec01c900d0412050401242d18c1e4efa139c5b90d1d09c6315934682ef0b44169830904e209cc0bc817708c1123e4438b9288c302ec4ac4433a2322fb45f5901922022c5c3428b94805b00b436d8f41043e3cda206c58327f10f8636880e52a210dfe04580c6865b04fc01c94351226240a11fd389160908769c48b348123080c14e4075a7122cea038c0e91af500c6876907d04463d4a016d083209608747aa4019847e00b4038831709ba01d4284834d10d6203c08a80db0d320064018886126da024427690bb095208946604091805a01c467f8cc3184610f425986d909525264364849508d23fb43e3811f070e0e6c2da943306fe2ba40488e9a806300c401684dd047e01c403a85090d32006403e83e126da0cb21f0c265217612a465f432d81421eec2848cff179e308c91285e5065a50d45b2868f018e09140f6846d1fb90cb66328bcf28a60b9ca3e8ae8806301d411f80710a12006418b834d10d2247421e84b1247e1b54b32803119f908961a6959b09e221aa03ac1a9003300b426e823f00e200649b683e300ea08942df85d909da11842194225803201c411f802d26da0f8c37b8075a6da1374a748395232e194c0748075065a1a64112842f095233dc62f8c1d11ce526443685790056201c06d810d2866020c5714225868e33046068cbd1e2e08945a6896d013d0cb603a9197068e0c5c20687c10da612ac36a848f09224a6430085f71fda3fac1d6911b220501d61c8918d065a1f041f0402d80ea14f40164277802e09da038c3f900e108e684e82388e8f19bc48547378c1e21d239ac31d117d0a5e14b881a8e4b1ebc39242958f620a52196c4b50659089e19c82268dff0cac3d246fd8dfe1bf2395c7b128cd135e19e84d682ab0cf40aa444f8f5e113a20fc317083d0c3618693bc872721049d9422781de089a03ac02d072601d22ecccc3085e33e22dfcbb9085e2f2203ac769087a12cc04b86c109ce250c23183f7123e0dfc3a782fb00e9118621784a918be0c5c39b4433997a0c5c1d443938726209c0164393910200b2149c32b0c261e3a016c02d052601c411f93fb072632fc67e84a921750e4e11f8071005a4fec28484dd062e099434c834d179e308c4359647116254a4407883516ca19fc30591110396091409480db04de0a32016c01900e20a4c20684ab047e00b41c9842f217633e21c9c265198500b64a183f709ce1dbc21e823f00e24db41f18347203e1d3c329802d0866137434c8c1d065203943a3846b27ca0dfc1c9443389ce1dbc00c901f0ca600b44a183f7068e1d3c21e823f00e24db41f1842f1772093426e86990ea2303406d952908d61dec1bf8622881b32fc2178cf487c70ccc1988b9a852708fc038829327f600c467e84dd07c50a4e37b839108c20f82038c43300e2006411f82930a7a51442df84ed0066103418b849e8b7f10a4670936d06b63162149c43300e2136400c842d085208fc5df83330b7e336c2ec829308021eda2ecc6f90a3116fe44082930917100403e443380e212d4430848b0e0610ca245d41b0bb215fc219409d813a0762038c019085208fc038848b035216fc9b68b990e5633741ad8c548e5710a418b84d90a6e0d34276886b0aba33822dfc4d907c64db40188d2706b631f2245c071003210a411f848b27f613649b68b990b7e2f0434c85711826591c5aa45bf84ca168e26c86992702305cb238b58891701c411f93fb09b20f8c9b6968700621a649c08c3d2c8e2e02018c4ab096220ac0184071803210b4214823f00e21f049b6848b18a60d6c66c448ba6da506c39a83e1914e4d841a383910842465c1fb848b00ba0f8404685bf0b4501c626c8019085a10a411f872b19ae2efc199857104ca1a645a98cdb1822407c1ca843d2a521b3c038865327ca141a395c72b26da506c39ad46d12551cae1c884d9003210b411f936d1266506c2a4872b12de1a641958c370e8e22722a4c3310a911cae255839128360c5c8cb80e90ca60e54210834d10da201c08580db09621caa1f1c391066a506c21087c30c560fdc02e8fcd011a127499683e28c07136c301435b8aba0d6a36ec7b109960ca43c5804109921e24305805903f24f92301c3190a6f12ac2f1450986660cd45e7449389ba25ca20ec55d10d508fe00c823f083a124c5d58c81085e12a49b68c93188606a419b8c992c1e325c9b68c4323da325427684f70ffe3f32278c62b0f09124e00c823f083a583c214842d190e06a4646936d175231042e48c890852322c214842d190e06a4646803309da1574490879b0c56103211fc493096a00644308795126208fa249c391083a583c2788bab192e3254255843d0a6e12c407484930daa18dc64c90270af206a434f80db0f8211a41bb88a689e3107400c850903521eec1c8843d0a6e12c407e84930daa00c427888a90956180c3cc8cb30aba2482018c39108420fdc8c6936d0742438ca8c849500ba4154018808d1da64a948484509885a0e443e08caf195a14242cf84ab168a10f429b84b1092603dc07d90d70f2a14543d1803906f2027a2a8c3250aa222da20ec79f0a7a1cd420e8c99192a12ac9b686dd188510763cf853d00321cd421484d926da))) (q (ReplayFast.packedGroup 6 0x203c7c696252c8e301a0bac01902ea136415e827d09560e241cb8883116a22dc48e880f131509f613e82b6857b136415e84ab0712328c44188b7223232dc0d987ce871313b48f684f7116a24746229479172d0af665a827d89b213b415e84f9116a247464f8f27189505d600c817509b209f41c48397110622dc40784d2872f344c2cf8b6e871312ac26c84ed09ee22d445b891d101e4e245a09479160d09f6112855f116e203cb12422588ba343a0bac019067e13640ba8cb5194632dc441827d116e302ca02826b064e001c0a58513061d05d626c84ed044a12ac27b88b5116e22e448e91190fb205d4175833b0f762ed45d687770dbe22bc2f286872be505d627684ab09ee22d448e88b726fe0cfc46c8fc30c561eec65081751801089627684d9057a089419d8bb2857b136436284f119650896276833f09f246cc45b862b101e3e343dd8cb3180e05d6a02826b04061a2a060c869051e5362017c3350662319200cc019068604749b682bd02ea00bc06084dd044a0e242d78c6506621a64611815908c50e269b68389072e0e9c19888b318c90e9e26e88b319fe3c5c5b24397916633e21c4c343023a03ec07b80e926da073c01c823729de056c89888b30f85089615e831700320d0c08e8175005e030427686a908c613b418b84dd2156150427c84a9044a0e24660849f28350e262768317045a19a4acd422589da0c5c19a822519ed0d9e2cd843b10b90af60ba802f003203041b385af19320d0c9b6811d01ee03ec15e846286cf03040ba802f00320d0c9b6811d01ee03ec1cb8c43192e324c276833909660af459f88ad0712243c217891d06ce32021cbd37519310d6e7c68bfe82eb00640ba802e857b310c19c84ed039e45d401c94ef0c5644c43cd82bd17fd00f62e080d0805f00640608397005e00f41ad8545074d0bbea2782ef165d0e9e0608c990f7e33e45b284dd04a656dc4588c2286b700641ad802e807b4db41ad83a6805f00641cb80c10f821e7c017937500790bbe1a682ef06a100f664c8cf919fe17345b2402f8686047407d80f701d24db40ed81cf22ea00e411b94ef02b6062c89882e31e0a3d3c04a87c326c21c340178535028600f47f447c3993231943ee8c228f3f137400c834326da0e5c06084ed0b460c5c354902904ca21ac67a8b6119f644640c346a9893e45d22d1cc950b92310a1cbc0190182168c1a181a926da047464c839718ca03a426e833121aa01f443680a10acb201c2b245a38182168c9b6879f074f13743b484ed0d5213dc24e84ab192a10f427383350d32146426a83a7183d1e7e27687910f76137435484f709562d8464a8cfb06420cd43ff92248d5323043ef86a9095647b48148c428d5323043ef88b7101e40a4b1245bf862a55ea2d1d45f003112d626b8a8a88c33e3460f435b8686047407d80f726da073c01c809f065645e4a7b42ef84a6152212bc55522d103060608545003105be602830b181103f607e8e3a828b05140e340c180320d0c9b6811d02de0304177825708c210b42a48463085a4e045bd835b1669118600c816f05de095c0608343023a4db43cf846108c71da421e84b309ce1b0426a850f08c63ab42aa95ba88c311849c4859f101e349463f886b0f8511864aa8b3b273e2e0a13bc11d01ee03ec01c936d04ed0bbe060816f00324db41778461085210b46248cb1168a321c19c84ed271212d42df4461803205bc17784d90b4632c45a584d30be6073405584611025168e00c816f01820bbc27685a30d52105241ec6c32a591aa626c936d09da13e445b880f2d0a3b0c3158985068647cc3a780e5012d168e26c84f9116e4464354830b16890bbe1a1811d01f603dc9b681cf22ea00e4a77862b22620bbc214842d018e023c64342efa6da13642d185b910c503060b780190686047407d80f726da03041778891085a152441e938116f920f69c0826516f10bbe00c825786864db408e80fb039e095ca77427786561fbc1048277013d095e08e80f701f600e4063808b013d030626c80c105de10b46248cad0b9232c2060c7bf042a076c0e7803929de062c89882e320e63d3c12b80c110791e7e18b88a882df00640ba816e8b73023c06345a389da3b0c27c8d9117dd05be00c8343023a03ec07b936d09b216e445e887f112210a43cf889d117e0cc40b785a2917f05bc62c489d866a4e023cfc3170f3d224626c8891062a22fc44e8c7d01562386198807c917f0c54454c4d909da3e92448c97917022cec18b889090ff00641a1811d01ee03ec2dc88bd26da136443f82ef931e12ac45482ef2c4922f601c86fe8b7300649b687bb28be16e2453c4ed066a14da2dcd45d0c96436c0eb868d0d1616e4313479f8f3e13b419a853702de2d5244ec4ab12fa13ec19888b7101e01d215bc2b71a4d2246198897c90ff10a4325941b11211916322950290eb368c58c4841867a4802415c64b1ff2436a40dc2dd02e2023cab347ff84e2566a3eac8db03391f0e1988fb68f4b10b483a47a39f1a4e2459445778c96436a0d8c64b0aee08ec0d8868c8f3f05bc5ac45778c9615da3cacf8d27122c9a18fc32509b20c7a3c2cf8d27122caa3bdcf8d17f51bde2cf8325122a2de236dc33702ba579a0fad389015607d236cc3230bf21d949c480ab101a204c3bc885b106e3bba2fbc08b0381027627389430ede) (q (ReplayFast.packedGroup 6 0x36c24fcfb508cd11ce86a8b9c88bb25ec1618bd2807b00c400c803d087613b426c902910d621c444b84f9270a1574685445b8a22069201ec3670062006421d84ed09b200f4239902910d221ac438889709f20cd4276891d0f3618ac26c845d085e127c22d855d05be2bc224fc33509da24743cd862b0316157486d8bd688e713640ed84ed205221a4435886f10e2247441788972cca4ddc27c849d0daa136422e842f08e6157423c8af088e7136422e842f042a09e40c582490aba31b4374815d0a321b24a29810701be40e409e81a088bb0cd427684ab0c0647b4636403d866a13b426c803d205221a44358871123a225c3cd937709f218ac255842f05b6116e1938685088e2f5a01ec4ed09b200f44bd824910d221ac438891d112e59949bb84f90daa12ac193842f05b6376c9d181a503a203e407a816900720124063442f8aba343a01ec45b095212ac217826b064e0cd427689212cca1e6c36a862b007a04fc16c8737053a117427986b70df511763dd94e52c6100f624e8aef007a2b4a22dc26526ee22dc217c80f04d60c9c217813f05b2442414d442f864e2bbc57882db0d090d9e018801906ce10bc21dc4d9094642b2217c42f066a13b426c843b184e10b423993852ca22e2c460862b0fbe3edc2238b2088770cd421d886727022c8221dc265185110be19a84d90d310d9e018801906ce105625190ba874f0c4c12781332a6a0bdc140436789b2149418b8367066a30ac2ae8ee286cf0c5c27684d926d613e4b2888b7118215ac40791190fbe56444df8c2b0e5e045c96c88df01ba0fec2f485f50d220d9a1c4c2dd02e2231c9b1857b24510c3636185a8857b1bc476b42b78d9e0ae2148d389161907ce0b8877f2bbd05d612881f28227145c3fc40318062136400c817523c2328c658855f094610b40e688b7117213d45a5880f2232201c605830b064e32dc1488c4f01de26240898343039e4f248ba82370b06141c8dc41138d862edc62782b702262b3c0ae824b057a40948154113827e240c08982a0857b092c7d342b7976e313c16f810d159e020c0ae824b191a12dc81890251f510a463b48327067e09ac15b93a284430b6c36194132a5a01b40b48f1e82eb00c426c801909da05d425184f7116a22dc48e880f22323c9c110968518923e34216847306162fbc5cb8c4d0686073c08e876901fd088619f84d909da128c27b88b72232203c45a891d27123e3411082bd085a0c2c1868415130a1da4194826b274607541488258861b45d412e862b181222bc0658cb2857b30145a2832704ba4514657422189b213b425184f7116e203c7c69389067e4464110842d08e60c2c5c38bb5160e0c9c13587ef056f04740e881690523262416d883c8443136427684f7116e203c9c4833f116a24745d88c05168a51e4193826b195a047416d80f501f23e5c65787ef0d8654b4034417589da136464e842d270a11cc0e688b7175a2d0488c8343061645d4650862b04ba3b0c62240ffa9ea03fa0aacd0b0b3e2da204dc69f03c900c600c8031013613648f0945f02ea157c45a88b7123a203c4c284d31e4e5a1416d826b02aa08843da8f1d26ba132437e80588443203c9c48b492aaa3e5a0bac4d916824e242cf880f194222dc3da84f7093a192c9bc87c71f6a1b04458850e813700c426c80190686478436284f7116e203c7c6817509a6302c0e7809b22e905d626c91e10d8a13dc45b880f27123e3445c87d9116a24741a18175044258944c2898b0dbe3f0c457826b05d618ac08a81172086471c06d80a105fe57cc396858d0d3e0a8c344827dac6e031a110c1cf22ea18ac4578c0701374e3c19393c9013505d664f8c01168247b49c78327039e45d462285df013500c60ba801900620884651855f116e203c43384d284431ed426c82210abe22dc407886711622612110d1e109b22eb419d8867168209f49c484f7101a127448e8e77003900c600c817509b200c41108ca309d6157c25188b5116e22e4429880f2232201c7c68bb71422313c65b84d3181603bc3b2832526aa52743bb9405027e03741fd8acf098e057421c810d056a020437980a8844300640ba803109b20a442af84a3116a22dc48e880f22323c9c7c687e7172e08846268bef1f9a0c9402b855d064e18ac2f2845b0d0a1a243aa8f58852313b400c817500621f9c6508bad0b3e0c7c5a0891d0f321e6c36a862b08461f1c2128fb507ea1234016842919061704a4d84b70d1202ec0d5923108ce09d49f2837901cd09f645b880f27122d02018c4d90062328c65b855f064a196c45b880f22323e34a4e87751816036c34f82db052100c639184d904fa157c25188b5116e247440791191f1a4e240188b4907ce259458380570eea18dc2f485f504471b9c03dc6ed0bf900c60188bb50cbe2e1a018c4ed067e136419d86370f361b54315803105b60c9c13581a5233a03d407c87c7084a00e403d8021018e023418640318c560cec60483250aba088c0189051025d09f6276833f19422eb4192859f063e0cec5a0891d0f3618ac3e384251f6a108c08e83f701ea03e40b4803906b2031c097849d24d505d60ba84d90032478436284f7116a22dc48e880f1f1a09f415b84d32c8e302a15bd38909b23e3415b9479160e591c5c342b7a71213647c686f5168109f626c801902ea478436284f7116e) (ReplayFast.packedGroup 6 0x13ac25184f7116e203c17a88b90fb251441b9818f180e1ec404d8d6485eb0dcc5f7418f89b213ac25184f711721f6440388b72232203c45a885306e62fbc6038b87181203bc9f681e50dca4b649aa86a1021a00d406e86a5056a17a40c7410f89b2300403a82f5102e246c1a3810f28a20c34650440386e630e20c7c0a5001105060c7814087f710b402d417984d60d0416c8178872f09ac36783970545063e00e818f02cf1b3c0b39528831f063c14dc3270ed64e8c1c481d104d60e5c14d82a329261af436882168783446440793d687171dac19393a303a20d041359415072e0a8c35e86d10716032432093b0872f03941b243898ed60c9c9d181d102960d960b4919682f33ebc020871302f246721acc42d06160c942f78919122a0d4c44b84c3293a41d427d859501b6327c24e836523e9063e1a08da282ef2f4c1858bd68283007400c835909b213ac25184f7116e446440781411092519c3d9816e8283128c26c84eb09ee22dc88c88b90fb2203c0a0816f031e05dc60343679ede05920c7c4d909d6128c6c884f682ef05dc34f86cb0d721cb436a816482ef0cac273878f02cf1864303818f1ede059a0b7c4d91f1a05ba0a0c4d909d6128c27b88b90fb222dc4078373180e050419586130f621e244a893608283301c88c880f1812157446f92d9280a4d5434f85e50142100c1b38143028205dc17e81d30daa0324af9863b2be1074e9d88e990c82173a0bbc341041e07440e9816901921f4c0bb436785d22224854435989b2300403a881712360bd4424946719421ecc186d58919390bd63628c9f110e55342168ca1052a327213ecf8d185501d67c68c0080b722e43ec88bb0fb6166433c942b2be500c625185e2803f0c541898b2a803b0074018801900b6007c18b827d0abe22dc460880f0fbe513c03a427d8c3a4e045b740d985b2191491487b902d1007e00e80310032016c00f84d909d6128c27b88b7101e0c5c3c29111022e09ac06d80a101b20ca40a9c6cf2a523fcc15182d904f90366018831709b213ac25184f7116e203c08b80a12222036c00e93890f0a44645c1855d0e2a584c3bb8b7d0d3e100c06c8b1702a60b6c1c482a10f9642a20a9c7bb120e054c2eb87ca82a709acaaa82a281b313ac25182f4803f13645b78397015615c49c4876917b2204c19f889501b209ac19493a3259e07540a984c3023a05a400f8521080d007e214842d199a3434046864b003e05fc3e3878a82a74e2440788b709b2073427b8d0d095622c43da8d1081b34e24407886b0ae22f6426c8c2d2b6e44cc1298af32ac6343202dc4d900b603640a984eb094613dc45b880f064e0c5c08b80a1061a25cc1979687039e54a49e487d4861b0c5c27b88b7064e178c1989687228a31fa17ac4f711821f7c465415389b20364193861d18de0c5ca27807d10d621c4050880f1126446444b911101b60bd4689877702a6179489f8bd885eb591c686842d270a062627d849d0781054e18b944f10d6203c88880db10e2225c437882f223213640e1855d0eee1a7c4be84fb0bca344408393571ee22bcc09882492879036606c84eb094613dc45b880f12e60cc43bd40d98c3a054a02dc4d906b2062427584a309ee22dc407805b2222036c18690c680b7136427584a309ee10bc45b880f04d60c9c18b81170142016c054826b17da0d9c554405b862e136427584a309ee22dc4078117014210bc135832701522fb402d82db1f2d02a619381cf1f26449202dc32709b213ac25184f7116e10bc46087df062e203c08b834d05ea0cbc88880dd01b622e43ec911917da26ac2198beb2c261ddca0286a107f6052c142889b03a210dc0b480d900b602a4371858f2be510be199897286cf0b647cb418984d60cfc1b38bd9039e44948219363046e062408e858310510d9e18b833306ce344c1108d1112fa10b4b238d0c844309ac19f87ef03a20c9ca0a822086cf0cfc1b384290aba3334435811d12f603d407c8af3007216e21b3c333062e09ac193897d1a220b6c3648f971f5e21ac4bd8af286b30d641b3835909b213ac25184f7116e203c21788c10fbe564c44582c328be0dcc61d442f86e62e521b3c4d9185a2f647c6881704ba246c689958928be34321acc4d90666054c148c4eb094625ca0a9c69918590076018843b003904be5888715162900f63e68586803b00f41b380310032054c27684f510d621c44078897270a0d6426c84f510e2225c9bb84ab093a0cd42768869123a1e6c31596650daa13e4435880f025e0a442179389003910be217847921b504be26c84f510e2225c9bb84ab093a21a448e96650daa04bc2b8801d803a2daa27ac5bf09e34354598415386ce00c400c815289a70b6ca6644c7848a072c146415389da054c814886b10e2203c44b938506b34e245b44153866a13640a9902910d621c4407889726ee4e04888960701b60c3219ec7b51161054e19a84ed09b20c5c453812f063e0cf481485e32b3621a44358871093a18ac48e88972cca13e436a842f05b6459ca84842503ae0d640a98760863f2c342cf8bd6825f13b426c812f10d621c4407889709f24e242ae8b6c825f136418b88a7066a13b42b3897b16d62db4546831f0b8624740979665093a1b5423c403d86ce00c401e833509da42ec24e902910d221ac48e880f0f3618ac36784e72222))))) (q (q (q (ReplayFast.packedGroup 6 0x624275855f116e230440791190fbe4e247c6944f034204bc8b7937922fe1f041658874825f13640978da31605068618b84d9066614dc10086f71b461e520c4c3470da60c5c1128189063e45bc32c87c102f24f1429690db203e189c9d24189866615c41a6897d083a2db20bcc5a10c9208ec1659196805b009c00e8019005a05e426c84a309d613dc45c8807116e203cb2180a110bd05e617a900109b20684216834702862f548089075059e05e45c54143885a1364199824d02860c5c3a8836d069e036c43588711126225c0c441a1a0020a547958bd3062e0ccc03e834d232e028443680e90ac905de1958176831f0cac0c740d5868e03548cb419386620f5ca27418f8d9e09ac1c482a282f3230412a87df02f100ae1a3876b005505e61958473153e05de135941502f1050e18b834d12fa21ac4078772805b009c00e84d9003200b40a1817709d6128c27b88b71182203c3ef818f032606840dd82c320022a9c88882df027e036ca1c41bba0022f920d0c4d909d6128c27b88c10fbe25ec1ab832709ee22dc4078aff2c86444416f813f0142036ca0588a08327136427584a309ee23043ef88b7101e1f048b7819317ca0b0c86a9643154e2e9405082d902021b44481419389b20ccc0c9842d062e0db20c9c9771a41063e26c84f7116e203c201830d085a4dcc1c5417783b613646859001085a0c5c5eb919706660934074869912fa0d3c3a88c2b1a1e21a4437887101b6037c429882f112e13ec364810706c6232447f8c6d15e201040ae81a1209a099c09e414380320074013802d09b20c640bb84eb0946245427b88b7118244643ef961311ce1a7c0a1818f032640041b18ba0831f0c9c4738319122a1f048b7827d17420e2413583c08287136427584a309ee22dc88c96130d3e23043ef88e7101e0c6448a900105a60ccc4bd89370c062acc5fb8c37280a1c140a1836682ef006400e8027005a40040c781bb052205dc48d87df08e60cb63648362852340040c784d904fa21ac438880f2232225cb0995c30e2a1a7c2f283630aba590c88888ff18d213ec05080db020e1274254943508d259a46638aed02ba10841e88ea28377007400c8027232e0d1c0169001031e0c9c36981bb08ba09f42398a9f01f203d4162832c84fb0ccc3d041bb89b221ac4389119112e1c54795855d09f5063e0c7886b04fa05dc0dd8b8a84fb0ccc2ce8937184d00b626c802d04fa0a2c80084d909d6128c27b88b7101e3e341488333172509f6800828b17ae121c615402d805a514414590010c8e4ec436a84d909d6128c27b88b72232570c2f288b90fb2203c7c6827d172257c4af9402d8c8e40041aa828b09b24ec48cb91e5080a0ccc016848b24490e2e18b836d091d0d8e47282db07124f9a1acc32727450c3646087df116e203c18b8f8d289e2fe2157c6c911910a7e199893685231364148427d89d6128c0c9c4f70666109a0c7c4d9101e4464224871504f901d6014919680b703bc2824027804e007400c8075031e136427584a309ee22dc407938903260ca426c84eb094613dc45c8807116e224c40788b51146195436784e7116254a4b1287b10bca2d14216805b2d0a03bc9f686e501b611f4262843711c5016e45887b1168a54a43678329068e1dac13593a30bba188c2ab829d072e0b640ea8a8700b62c1a0c9c4d909d6128c27b88b7101e4e2427583e70516064a0c7c34709b22d049c480ab1026203c44a88b71b46063a0dec7b11161064e5a489151689050621286d507061202087c17122fd01d6013801d09b200640a0810f09b201d45a08813101e02ac44a88b727f6063e64e842d270a05be2f98f30821f1364087814189d6128c4c384f6821f2d042cf8ca081ff1e8c7c6816b25b1026e1c4838a80830cdc15740278282026c00e8019037a009c8cb83470ed601040e780fe80830d1c087832711fe010409f82df031d043e193876b0f5e4d741ce8607089d010647f84d9061a13ac25184f7116e22e488c880728c2043c086807f008216dc3a0906703264102087cacd06162b22020c07f00824d843a288ec808301fc3ab87551d4a0d8a013c01d068e1dac00c80270057073c07f9196804f006436281bd003a0d1c19384d911fe009c0b784eb09ee22e4403810f027e5184086810b00fe036c2508fd3053e2514020802b1ee10a7e1a38fd3276214541d2852d278a1154151410f89b213ac27b88b90fb2201c45a885305ce0a7c077810f15322b2c19b93ed03ca3c8406d869f2729043e086810b00fe036c087429f98922e5c62583fb157105be3628347064e2eb464e8c9f085a41d402d88b9158a201c09f919701d2042c08680db00fe128436795291fa600ae49a82a2804f007447f80190d8a06f426c87c126c2145429693c50afe00ac30f86950d36465c074830d09d613dc45b88b9100e009c09f91211ee1009e19382e702de0a7c7458026861b32741ac8ca0837b0a2c00e418fa88e06f20b7c1b31599043e2db8fd3129d026e0a0801d00321364087809b09d6128c0e7834509ee22dc4079119088e19248cb823702de01dc48087ee8137136408784eb094613dc45b880f2232026c0b7818f05eb1ebcaea418f8136136427584a309ee22dc40782f501de22e43ec880711fe0d1c171810d00fe0dcc6028c07170e10b4372805b2be64644555409b89b2) (q (ReplayFast.packedGroup 6 0x1ec4265851526c2190438780c900b21b320ddc76b06524e8c0e4826b191e0a2c67281bb06a221ac40788352a521b3c458911101b60a34151838916b506ee1a0825504a62b7c0bb8b5a82d700bc003801d0032212426e816b09d6009c45b88c1101e1f7c1ad84611f1a0c5c01e853706662e243588c1d0586094c55795930bb105ae26e8c8f1832339c34c837301c212ac1998811178a201c30d40d18c8208f2017c4dd00320074003802f004e23043ef84eb0ed605ac0f881bb19ee325c161831715ce034467d803d26ce094c5e6912716c50346382832d09ae03420ddc8b90fb222dc88c880f25b206ec0c381e30e4600f43e08ee526c22d7c36a866d2be5078e45b911925b2203c9aa88c10fbe078c5af8b610b3a0b0c38284b51615061e6498187167d07c60b5828b000d06ee1358389064e0f020b5c4dd00320074003802f004e22dc4078f8d11821f7c88c8bff1842570c0dd8c1d02d6167416185512b262aba0ddc4dd00320074003802f004e22dc4078f8d17fe0c5c275955f08c214dc19981790aa100be26e802f18320a2c6728c8f19d21ca414d8b5a807b12ac4ad402f991e33a434c954d0666339c5e2936f26e5001e00e8019000e33ac27584a3193200f40178492807b007401e8007003233ac0dd8cf9193213742af8317116e230440787df022a3e3416180db18462ba40a1c3290d9e050a0ddccf91932128c2758cff06321e3445b88c122321f7c4a9944f0b3a0b0c5b28c65179e564c57441538dd61bcc6b04007800e054c00e80190376128c0e690bb1885073625184ed06721bc40f884bd121106ee6478c5b066a13b426e85c921760c5c28c869919ce1274acd80db183218ac36184e7093d054e0a981bb000e1da401e833f0132007426e8027116e230440787df20520d6a0ddc007007a007400c87bf1162137401381cd0375054e0038769007a007400c8c8f09ba0cd4132869919ce306419f8099865209ac9d182db005b54a436785dd053a080c8c0400789ba006400e803d0132009c45a891d1e4e23043ef88b72232203c251802d000e310c10e8c5e805b33dc64b8f8d2222099419a8fb70586308406d8cfb16c60abc5734007a232203c0169015030e08741ad8bab167e09ac8938327000e0f02016cc93062e099427f81532c2633d460e8b5f0d3e00b204ccce519d213b46478335013208b43378148843b0cd411695c30cc63f320f8cf2701de0af20e6c1cd0946009c43e88c10dbe1f7cac88c1e839b30646738313114d03465b18567179900f626e8019003a00f40688769062e07342518027116e230440788350fbe44447c6944f01b642ec6118c65065254a4b2386cf04d64e8c2f28b6505720a8c0e482d9026207c41278ae884030adc63041cd99d60cd4132869919ce0cf460c40d1862e03442758027116e230440791190fbe590c7c6944f082a33fc6118c652b86073467e81a116ca078e0f58350839b513c632826b014214dc1a8850903d602a45b241a18d9200b2068ca3119d633a4276833504ca13fc0688c5b11ce070cacd814910d214fc2ea891d2cca1ba437785fc81a3099467384ff18321b2419a802d16b6030448e96650daa054c24e84a907fa03420a9c33509da46f49bb8057116e203c772403d89ba054c0d0801d004e22dc407803d0f6a22c41ad403d8342009c45b9119101e22d448e88c102a6128c00e81cd04f227dc64c8c971e4e0c94a4e935525b2237c62180dd0a7e1a7c19f8189005a0bfc59f81e30bd600f48b38baa807b1d9c19d863710ca1b9c376803c839b068401388b7101e00741ad4153803a06840e6820106521da401388b5116e24744078c99192a168c7e1947904d60bac5d59125022a045c06d80a102a5080601388b5116e247488c8c990f76325464b88af04e24b620e6c027037722dc407835a8343007400c8c8e83130b6c21a416f900e35ea0b6c64b2a2e3eb4b3c4165a24211aa0aad23b0bc2103443c414181c2558203ac5150c7644a49b083470ed61a5434d8d6500ea0c3a097c3250bf2072c0fa407580ea076207fc64b057501b62e182dd0d1a1a3c468860b00da1d74359816d230900b6193833f05b609ac7f9952d053a5054a09829700da116a013c4eb0ab1007607f802d004e007426c8019062e04bc3d7827f22de519c0a084eb0abe22dc460880f0fbe4e24a278b35160a10b41b64141881e1a649c088b1164104be013831701fe00b400e84d9003204bc27584a30abe22d445b88c11146203c3ef93891f1a1cbca2780db11aa4fec0aa937905ca1964074814082ab08fc5818b1106520b0c3678a8302870b647f9412f862e13649fd9197025e050c9c480ab102620444078895100e1f6443588b7289e05540b2842d02de07320b2c2e50daa03a46848f2b18d21cc408782cb058a04341a8858d293e2bb20aacbd50f4a2f4a0a1cb6b161a2da4172842d12fa0cc48bf82cb166104be0a1857116d103fe0c4802d004e0c5c00e84d90032055427584a30abe22dc460880f22321f7c9c48f8d0e5e513c06d834728a203fc0b2812f26e62cd448a8b3882cb513c26c833312f646f4126821d15221c143648f6f286605920aac31709b251440aa81a1063e4dcc0dd886b289e13c42cf8c6c8377203c88c93890e2a2db20d0c3330ae209341558b6c831300b4013801d00320d1c369831709b2) (ReplayFast.packedGroup 6 0xa0e1a58911042f0cd45f041ef8ed207820f6d5771f6d07861f7811d09aa14348c641dd8466460a0ecd2ef246e08e41cd8070832b31dc1d48b9e8287203c9248111097e07ba096c84d101e04540888281050612fc0f681e1106103f6274876907de4bbc91b94df073607a496d8217088624ea06ac6050c2e0322038c1e9266500b60168b71062a4e24407886b00e2513c6384099862a03840ee4071805a03545b883f9025a346419a8769067e01c404c8c2e80e34e24407886b1022201c9c1856715ea2f6c16e881b01fa333c6809229094a01c2096d389101e21ac4098837101a214c05583150f5e2124096936118e2152468086d501de0acc88e9383185e2bd436182df05d504b62d7856717b503ce0e58567258e54d2016c0d50a1613840798b77066a1a64591802d1666435428c886901b6247404b8f2716cd00b619483f90ed209ac9d182db067e00b2079c7af109222049b08b3316ce1b5419880ef055a050a06ac0f301aa31c4198833c81ab03cc2858b33066203543df819481ab03cc2858b3306620fe41a3831709c2435434c886b1646203ca9484e706521b3c08a80db025a0c7c58783eb0c46155c2aa82a322d20c2406a412d8a1613841fc831716e603cc59990d510d6203c08a80db06621a6459195290bca1b3c43787db10d2214c33d8b51065204b41ca8b670c463c842ab9464825b0e541a3811d072253a449984210ca604b40d683f70a96155402e808d07c903ce07981d90a16227468c41d981e61efc5bb8335032b138434c814391622c8a079c0f316e2345427093891022203c9b69197100e21ac68080e906a2129c127802b02162bd461780db028503ce1fc850b09c22dcc1a08769023a4db40748b67094e00ac591832904d6457445895290d9e00b41ea85dd05b20b0497892b90c462a3c172855703b20a8c0798194867b4e045b8431f849a09145b8430f861209bc0ce430d8d6231da177c6b118690bae12f82f706520f2c3c442d38c56410a167c133157d0af63d885a50db90aee19a95d885732f6c5b88c2f024231c215bc6f90ef9077627080ab24922044427835304c20a040ee95ea855f18c412690a0852f1ebc14b42ab8c4654a214dc3412b510a5e1a2910d0f52193c392429189c22d0c13a93890c1a17cc4098baf112a1964a0d8c850856101c1f68942825b1934096821703f221da13ec255049a2a820e8c1d1201906ee2cc81ba84eb02ac5a141939fa6064c2e54125824a049c42d4271a712204c41b83210ed217cc2858ac704a205d40fa8c0303920ca44204265864a13bc8a1423faafe21a211ec42b0b2e19ca11ac5b50c1e1a3a116c33304920d2a112c32508e1087609f91311206114c8c34201815652cc9c4412186660984090856683e3556c40641c389c2590a0ddc675080219e20b9c1cf02e608d4acb803883270cac30c854d0f1d063e2708518830f0cac30c87fa82a744c406293cc82830c5c037408591420c244a340758d4e107a037c4ef075100d612495490b2100be9b080750e3900ae0a08f8c804f06ec0138329000e19540158035004e1dc40dd8279003a00ba031c4bd0fc100be07784a309d6157c45a88b91182214c45188070fb21f7c86a8c950dca07949f684812be611f415a810d01be018c0cb8539076a10e404286af11ea1fa2015c03509d606ec0138329005e001c00e801918860c5c26e855f11821f7c32a88b118c21ec429b82ef00560f8a01ac1bb004e0ca40178007003a006462d84dd191e0cc418b807d289e02844368655100e339c255885e804f01bc26e8035003a009c46087df031e054c86a8c9682a703bc01388c10fbe22dc88c880f116a214c39181bb04f2001c00e801911ce27dc9aa949d25b2237c05080df0bca14fca288c93030e17c42f3802b286a2eac56181530b21063e00e802f00de137401388c10fbe22dc88c880f094613ac6318c432b8606ec0178007003a0064249820106a101be26e8035005e001c00e801919d2316c64783190662070ca27834700fa1a7c43580a1101e045406d806f093a12a4234966919720ddc1ca811d0842108c05f94d104ea085a037cc5b0632513c01ec86d100e217a01ac1bb005e001c00e801903e200f407784dd004e23043ef88b90fb2201c45b9119116a228c42984a309d6042c0868035031e07940c986e5192e27dc24095f3056a4b6435086a500dd063e0c78c94807b007401784dd0032001c0dd81f1004e22dc88c880f094613ac6318c4318c2570c249803d04030f8c772802b165d07c66748c5b19ce323c19288e7066221b41a3814912fa1f6414586d319ca1b5433595f280df15d403783b5032e021446287e50bce164a0ddc02f003a00640f884a309d608440dd41f198b6137460c83cd191d06ee5f88bff031f0cc424941358d3e1b2c35c872d026a5082068c51f01a105ae36a881c805f001c00e8019005e05ac0f1876b06524e8c1358849068213740dd84eb0946157c45b88c1101e1f7c0f883172222036c100803d0a6e0ccc10e82c304a6063c54582d90059087619493a304d62f24892802d226e0b645714201854e080467a82d905862b920f8c8b7101e13740f1876b06524e8c13581f1167e0c8408a80db2a521b3c2ee942f0c4507c60f18c931092325445c87d9100e09ac1948341071205dc56185990e661a7c40f82a283c7))) (q (ReplayFast.packedGroup 6 0x472031c0e10216018c015402d80220c5c19a802d17ba30c45b982450ace57ac4358cef01a3115c0a1402d866a0c5c008834d10d224747e1802d01934db45b3402d866a0d34434891d1f8600b49b68bd0805b0cd41a68869123a3f0c122936d184a57ac152845719c5007e008801f005a3474036c7b500d9007e008802d19562f845bb8c35003e0ccc122856710d60384af5814319e60284308841b27ea3c8c66a82cd095a11643f140bf97c22ddc65582450666007c61a80110ace21acaf5814319e6028430895051e46106a016c7b1099603449b0870f019201641394011802200b465240818642439a008c02d00222d0a021cbe118ee057457d40118ed2010c05f801109d20e2a008c02d010232ac05f8c47008600446489389101a24749bc8f2703da326a05fc043005a004406a876906524e8c0ea81d7039209ac19085f303ea09440bf8259158e0b643dc4081808654740168011192202fc13a829105ca02049e2852d055502060878270808700b40088baf0c1a09046484011805a1da4008804301023244274838b005a0044021808101ab0354648408198060c6c0408c4704c202fc6558767067207c49c440bf8ee245ac8b740818be6300c424936d195609d464d938909de2034409891d106e05d40f98ac6808700440168c0306362ebc12381cb0c1a32442748043188e098419b835b10a2248439a869f010232ac3b386310fee216c64d880d056e12ec3ce84b3087a1b542879268810313a43b8916b26c255bc3c38605017d010e0168011175e183464884e910920db2008c02d1806329c00882e9158e09440998599051900460168c0300220b8c021817126da08ec64d862b09ce0ddc6538c9101024e24655958d1019010e00882e3005a2ebc12b84e906da13a405382e2802300b4601876901fa04b4274951d19561efc0088c471fc63a3c64d401182e24d8c008823b05fe010a031c063100504b61a1802d194e32442f9812d0f7e43141f582750c463c142a58557018a071a096d19701d21384015829129c503f60168baf048e03f43df907281fb00b46018baf04ae03841238ca7063604d46238261066e04b440293ed01fa326a15cc4e116b90a3683485a71f9105ae3b3891d1072216c0b5879685074e245704257805a1834648409d894e00aa040cc910be609d49c4860d10262ebc41b810f02ea2b1a016c02d010233b45b88257013a31c468c84e9050630bc19490d510d224744588f270f7e1ad4680428398e23464130816503bf0cd43b3831520520a9443481df10b50276040809d005a03546764257813a0204016951d19d907be18a944f03bb21a4435886d10a6213440381dc82cb0cc418a833c813b02040168ced09d202740b28d190ece0bac15c4165810202746388b7117b6072c18f8333062a00b467684e90ed2159c434886b10da214c41a835b100e30bc9589529116234542f2828d2296340405094ed07e6465c12b805c813b02040168ced09d20db4040802d026a33b2040c02d0ed202045ae809d02ca2ccca8e8b7721aa21a448e94c283bb1cd489c87271af5059604e802d01022d7406ac4e906ed0276016808116ba13a418b8b0f063e027406a82eb164503565bb8b0f050621a448e8ffd097656da04ec081013a00b45ae80fd03dd02760408b0f063e00b45ae84e906da2c3c18b809d16460ca4a9486cf109603541b3409d866613a407095c510d6203c08880a103b902060168081013a05941b184e90ed20e2e1a18e8f03c10d8eabb8253062e317467983570576338c9bc81ed9162118c3df4165813a0204129802d232e03a4a8e83170ed23174198835706920ca4434886b10da214c41a880709ce54a445886cf0caa33bc0f68ce3087a13542ed86232456155424e816483db0cc479082f7051902760408317005a02741b184e903da0bae11c82ea86c7094c62e8bc719e61c7c434828283db4f2c12981ed10d6203c1ab84e906c602841ae43638222492407084bb186a0ea45c6435da66608e69778239246d07be274834703dd095e27486cf01ca0df43e8409d813a13a4040876901fa0d1c0f0409d868e02049e58253062e00b462e8bc703960d5c2b3832910d221ac4368853106a201c8cb9529116219542f28cef0fda02841468ce301f61b3ca9484e706521da404e876f201a0d7431180e504ad0a369f68f2101b6097c1464081805a0204274836306ef4db49bc83ef084603e407a923703d249bca86918306ea0962131c4a504c50d8e016808109d20d8c1b6c33f023a0fbc21180f901ea48dc0f4823926650d8e01681350101098e2538cd084830ca4120413589d2029e19f811d01f203d40f481dc8103094c18b8a3506c62f1c9b68ce3026a33cc19a84ef0a865364677886926f22474074879b200607cc317862d0dce2b8427386c10102306c13584d28103094ca6c886d100e21ac426883501c204b41528109074e098c05180a7010217b436b4135a6da338c1298849232e33bc07484a706a221ac43684e7106a201c3ec8d7b021604d460d80db2cce0ca4135915d11620724146436386c633cc1d484ef26da338a1b1c84919de4d9c435886d11ba20d44038ce3094e465c0748d7b0216306c06d826b2a52131c458435b81c2098409643579836317419ec0e12b8a098419e435381b60a3219ec12d10d50bae1948ead0b65) (q (ReplayFast.packedGroup 6 0x3092036cb8d17ea30bc18b93cb049a0d24435880f0386029439780df01ba21a448e82e31862408461a88ff138a3cfc8158067022602f202cc011013a219c04e803d00220bd403683132796026402c83a909761a6204ec09d0022139c14986cb00a6184c064c1b9023e0c04344409d807a0b8c04e803d2796026402c824d0f7e573204ec4e7279601641898099049a244443688070022465c074809d087a24ec38893b10e9a12746bd409d915618a449f403d807a0044309832b067e047407c80f50072083410780c7009601a201ec03d013a32945d78c0319220384270877d101a24749b694631935027601e83350132027402cc059178d0276126835110d224747fe9463097656dc08c409999da14bc617403d807a02644248caa81330044195865500db33cc61a8be100da346202cc52f171900f601e8cab194e300c648834126da047464d80e909c2027201ec011007a02bc059805906ca347202cc011007a028404c82a500b20ccc0c28be08133306c5c683330f6d00f601e8d1519de30c45ee806d8666093434b403da6da0c5c02c8c2f186a2e346129367094e00f202cc31700b213846768cf3178e338c9b38341094e047443680e902dd016634c832f06662f4408e84a701d200aa029c4e70d720a4a017c24d045d007e14a80118022007c164801f0652004476a802f1686004400f81bd00a62ddc5b9833516ba1da427085430f6e14645b380a101b6139c3679529087a11ac23384d50c1612c4b0a838106fe0b9a029c02f16862dcc008801f037a2ddc2a180c8805f004401787b5003e0ca493c402f803e22c40298011003e00bc6558c91194e01b462383390dc201649c4801f09c209d440688131022247444a87d90f321e5c261862b2836108c3e38425190a0fd41cc84ad035a1cc42f284070772102202cccab194e311c37083390e36326c27784a72ab203bc79388cf04be248c2c686cf2a523a6442b88a50cfe0164a26848102b60e0c2c5406da6da014c008801f0ed20ca49d181c9192209d40178cab194e326c2538ca70dbe0c849c4880d1026204448e88370fb222bca3c862b175e471c56387310b1a1a242f281f5033607da017c7b103c600ba029c01f00a622c2017c3290a2a0af4320802e80a701b419a809901a20c540368335069a21a4429801101aa1b8406c93cf00a5036618a8335069a21a448e80d50dc2400c25d886b106a203c00f81cb048a55fc12f811506a654a204cc06d066a4db404c80d1a70233ba04cc335062a0d34434886b123a203c7e1938919c501b600887b1003e0ca43b4806d021e0cbcabb8333101e09ac9d18be110d64b3c0ea8351049e036457d406d8f624e046794053a7022f1a016c4e701a1007e00f8011005a2d0c5918b330662014c29e827f1d522d9c5bb8b5d0de203bc036405396862ccc1988b2316e64fec5bb95910dc221a420c8698805b007c008802d18062fd402987b50a7a09fc75492791526309461a8c1b05fe17949c48941101a2e3448e82d32ba5014e6018bf506621da461880530a864e046128e8f1835014e5fa8331062a30d41778135171a1794308824512820d5a016c02d003e311c00880530a7a09fc7548c9b1956324437880ef067201b627082ac80a700b4070801f188e098418d801105c6329c02986b1068632ac3b383390dc20474074911d10aa04b41ad405381c2311c130831b00222ebc0e5833704f604c40998ac700a632ac3b3885b101a03f40888c910142079c308950480a71ec49b08515026a19f490f402d803e004402987b50a7a09fc754927915261b04abb82fd05f60bfc305802d04c203840b2824500da08dc0ce815b1d321b541588855101e568c096406daaee2f843b3806c805b55dc6338c7718ba13bc9c4802d101a410c48e819d0c5651a474c40538636014c198826101c2059404c8767025a3b8a04cc05301320d0c35883310636347408e80e903ba0d32068c61100e102661308165048a2f740ef8be103de54f43d884cb26c2026430581f880a731cc07080d10d620d0c186957701aa2534ac88c6710da014c08e880718a203a4256810a81a30c6c9e58b9f048a159caf5886b01a2317209ac7b109964d8428a857f0e2d04b618d884d20662112087d38919e503569c08c5c81331ec412d406d805a02640908bc6805b2e7c2b68c5c803f01b45a18c03003e2b1c099831b002200b406a813519224e2413a84e11026550441b82f708f607da06ac0d500db004401686b1021e2ddc096806c826b1ed427486112ade14c43c3406dab9201b2087c011005a043c096c7b526da05b2087c011005a1ac40878c351862150c08cd36d1849043e00f82e9002200b4358936d021e093c6a58151127d043e57b8afb0a862baa016c02d18062d0c00f8ac702662ebc12181cb063600441008c911d5200b406ac011194e3654655936d01a900b600f8011005a1cac08c8b0f16ee0cec0874119805a007c05f80110e5604d47548119025904d661a83352bd63aa460d412dab8a159c10b411990d6213441a880f00220a0c54985e501c20e9a087cb23161e2a3c12484751d520ae205fc24f048a2a82016c02d003e0ba405f8d950021007e00f9563002103f613a84e10231035619f80d480db2c8c5b9894d16cd007e008806d067e007c0168ca726da03566018c9b09de1b7c253806301d2) (ReplayFast.packedGroup 6 0x4de4977825900f249bca6880d7019e545202cc7c107f2085402c8f5f1e1639a4879923726f201e497780d9001649bc26487f9261e0e848af88990862038c881841b0cd60f3c87f40e39cd2102c43d90d7042643fa02cc0592c61015e13c801d00ae029e1a181cf064e111c05b93c90a4d015e085801909720dc42728279003a0d0c91b937900f203ac0f480e301ae11ac8be83eb2a25006613c801d0686006408e80fb01ee07a4053874f00ae09e400e801903d2044c053848906fe0392089c1cf064e49ea072c1e9022600cca7684e500e203941be83f12a2645a2089c3750022106ca7d83e48217009c3b48279003a039e27480d986ee0e2a053c1d52535015e21e9172805b148c28f8720803b029c01680d9170e00745d8811301ce040c5db84e500ae2c1c05b835c80af2ed419285f100ae004c08540e7865213a436192b101cd044e26e8bb309ca040c5db85c906da2e5a088c11309a9007600e8baa81b3043c01680a705162e1a016c02d01b2029c081801d17fd00b606c80a71816043c19d84ed000e00b460484db022100b606c80a7000e302c0878c05202a249c44b855f005a3002096c3ef276d036606c812b8206009a04cc0fd03d2026208cc4e5101e4464a4e935511be4b6406d80a10d3e179420b8113899e044a08ac1472c69044e272844d08d5043e083800681b3043c01384e906520364175410f800e029c083810f067613b426e811189ca08e4977835d2bda18ac05083e71279043e08392ef246e160404492ef196232dc5a585f126960284036402d89d21da41f7923729be0e6c01681d8813302649b093b10c8219fc02986bd1edd029e0138013014e041c27284dd06ba0db405084848217127425184a917ae0a645dd4107a5de041632183ef0b8e047c022837b27a9040e22580a7868e1dac27280a703c103f607a82d481cf08e446940d989d204aca654091a5de024491b40d5862e2234068c62b25dd03261198468806313ac198831909b600c205ec0b70c2a162416b409d89c611d204cc7130e1e01140294097851a3f242c686390a0216da048c581011357b42e3860880db0fbc27291a12446460a02cc37123920fc420d95130e1101560af822f0ac6068a029c41b23420dec2a740478a2a4ec439d87c0803f3b3c76683b11d890046046808900490006008838d0001000e131933f1a050006008832b0ed2007c00081cf20860d0c9e48527046e500c01c807726f1000600f88b100b2004400f8053044250fc02886c30f5e139c0ac8001000601543ab8467088201b404c809103024eec03b8f7b008e3d940828e9081233dd48188103020e3e84a378e9e80db2b1c57d809715d50156361872304f21dc455180c904be010c04c955915d5000e6238c7118ee319c18b84ef03290006008801f00a60564a9484e70d7e1ebc02c8221287e0144361872304f2076c3b880db00da024404c80c90eae1d5439f8055013a3ec479990392076140c34888ef027a4c3c000800301790326837902b0a0612340c191070afa06049dd807711de418c2b0907120d23aac7d391d708ee0ed4949409d891a3f7c9dd809d2cae1fca04ed3d31dc10266021815d175e2f4404bc317057502466238c5d031e31da036cac715c2063c57d4053803e014c458406981664ed2029c011003e591c00f86cf00b2014403482e70f7e472c00888ff2056139c0c9906901260e8400f952900a609bc283812304f21dc4837806d040a0a2477c8f790a7200ec79f809500ce0244315822b22b64ec42c2906281230b9c028906d25120374838851b0d2223dc357406d80b21efc03488ff00a20b9c81591cb0022007c195876d053a3d849f787810142064c7c78f3f158e2a8457082290f6d01a63df801102ce007a02cc011003e0cac3b4813f00d21b0c16f88c927ce5984411805880d3007c4588011003e591c008801f00da0cac3df91cb11fe54a403481ff279202440a940698d9e04fc195913106120a8c07280e300d2522c06340919fa6141a036c33f02ee430a02cc8b12a521b3c3a58faf007209bc043850702f63fd2029c32b0d9e0244a94405180a209f45ed824915e901465d78ca504962b1a01ec01701cd007e00f8051180600440e78053188e00f46558fe30686326c13b823680a3004400f80590dfe1d8c028825d039e0cac82183430f4e18fc11b815702e6061c02f4059803e004402c829700a601b404c8c1b186a138486a851910d2036c48e80972a850266008801f00b20a5c029806d039e0d0c11b815b29521f72036d57700d90166008801f039e014c17180592aee1efc0368343013208dc6188c3504ee150c612409984c20c4c702883e80db2fd42978c5c80b300f400f405384ba004201ed0010021007e01e8053175e324402c84e11806311c008861304c20cdc195801f19561d9c070831d2a820454098880d2a72082a02cc053007a311c02c8baf00da32ac6018261194a18c490c8c9b0022209c1b5406d85ea004202cc03d00a62ebc6488c47194a13846538c0301c20c741308337022a2034408891d10a6213c27390211e421cd46558c9b0d3e10f48cb80e90a1e12740154053807a016460d806d183613840088613003e30d47c480a109ce014c10682930ab60322036cbf5171a4f2c008832b185e093418b834910d6203c39780db00da195404b8c350576)))) (q (q (ReplayFast.packedGroup 6 0xeb4768435b803e03941e183ab1d9103961e383c501c906063e085e10f79007e00f8ecd07920ecc86f4033806606021a9c353103217ec75e43578f5a52443d5435390320d4c1dd83a31d910d4e76083af219d0d2616b82110c4a090c81a434580020aaa19ec6df06570cd4923406380c612ec01542858ed60e24b0d83588127024c109824d056d091e0a3824d056105160a2818283b3092caf28212828b095c27f82128127091c12981c6806700040ce8033012605bc1a1814502da073c11b815b04de138c1428177232e03a41958293224e564c0b881d904aa56da195d0d50fba21ac5a78170850b073c0198001033a0cac14990d509fe21aca028171050a25fa195c001033a449c15dc4ff02e1051613780010b9a0672049c26f0002024c1498145049a00040ce84e301260a4c19b853b0bde040c0ba414584de0934000819d064a138c19b81771fde0aec2f78283002605d2049c19d0126051413784e30666167478b886b0cbe05b20a2c17104de0934199809c812706740b9809302e244ec48d87df028a09ba049c093066609ba049c26b033a1974049826f064a4d9c1ef886b1f2e0c9c0b64093842a0b6402880930ba21f0484c412b82560a242a18200825704ac0f9c001044104ae09581af86320a241148189835e3c9a095c4e30ee2084419a818902560a24277879b03e618ac0f792ef04aa0b5c29d412b8f2204aa0c4c2db06320cd4490892903121f7c17f859d069e095415b936306550a0613080e105010cae4bf81ee86534064190c01304e10c7e188810304e10c6e188827086274bbc13843118b3e084a187c5c5038902ae270859f0156051c470828c861b0a8c14a88e704e10c1e87d80248603088410988e70451040619387f1029a0402003d49d000d04061a086d30e261c3c08081b90f810bf6000897f028d0bd686a886b0aba42e2177c1c702ba0a42175c7470cce19a4338910485d307342f781d4800f1cbc1514003800e000a028c00700a102fe00380be8087001c0214001800e000213ac00704e900de00380368127001c04942d7800e4f7a16ac0072aed0b4e0039422859f001c9e542cd800e4a2a164c00722c50af60038c668573001c53342b7800e2c3a158c00717bd0ab60038a5c8557001c68b42a5800e346a151c00719e10a760038cee8537001c51a4299800e2e7a14bc00717e90a560038c5c8527001c6284291800e311a146c00718e90a260038b668507001c662427f800e338a13ec007193509ee0038d0084ef001c6824273800e341a138c007192109be0038c8484c7001c652425d800e329a12dc0071389095e0038b2284a3001c60d424f800e3092125c007180509060038c2e8477001c6184239800e30ca119c007186908a60038b328443001c5ba4217800e2d72109c007168508460038b708403001c5b941ff800e2baa0fcc007156107d60038aa083df001c54741ed800e2afa0f3c007158d078e0038af883c3001c57d41df800e2b820eec00715e907660038ad483af001c57b41d5800e2f1a0e8c00717a107360038bda838f001c5d741c3800e2f720dec00719d906b60038c708347001c68a419d800e334a0cdc007195506560038d188327001c679418f800e347a0c3c0071a3906160038be08307001c5bb4181800e333a0bbc00719a905d60038cba82e7001c6684171800e303a0b7c007177905b60038b5082cf059c10640d3866a034a0b3d1a50a9607020a3c00719510456368826b05b2051c08a82a106223ef20b2c54b2349055e0ae903482ab001ca028c32825b0bec3fe412b800e2d9c587946316ed043e815931120c503ae050853281ab001c5a195db180502de315949280af13bc8014027800e009a018c0070d55009e1678b32803b073c19380a9119a082200cc3f706bd001e00c803100ae0c94013801d000e4bbc315888d09ca004c1bb8c01039a2fba018c01d00ae001c0958c0b004e059c09580270062055c5fd405780ae009c00e810f01aa302202bc007004e00740958057187d007605b8027003a127425184a90532004c0958ccd09fe320a05bc027021e00740039419004e128c25584a9016e004c66540b786e6204c41b80270026009c6878d0b06c22bc409680eb0bca028405b817516d9043e01384e90ed20364003401d89ba001ca54802a800f04ac0038165021e00740098155175a0cd43104165821e04ac0aa800700262f62087c1650256043a0b2c12b000e059419d801d09ba08441b98699101a247480a80131939059600e815502ca399414f4165825605940034167802630b20b2c01319450556108801c80bf1ecc3828341281205542f091b50c76170c9ec805e82bf192cb3c951682b31c04a57415789ca0dda0a9c7590d1d054628a829b0f8100be315802e81e70914079407189ca01c2017c333005d04d616e8134828b0c4c9b341138166044a0a1c01d171904f605781d08277151c09d4139abf607ac7594135868a1c14a0f413383961b62058c345064e1fac19381cf016e083c46d830e8033009c13c801d003213942e380d90162134401984b70f91042e3ab870a81cf1cfc3a140e5875e4382071c04b27a102d60458144816304e497740a78096114203cc6d10d7a04e202cd52d07c20c1a02bc76901cd00660138279003a5064013810b003209e400e80a700ae016405a80b1246e) (q (ReplayFast.packedGroup 6 0xc944879143123a1e5c36a813d0202120c9a584b301b60284934804700b900be048801d001600bc005801d012201e4199805b0016138c8cd853b10d6179440780692c860284096809e80b70034048801d0016016c18c8079005e0ccc143819300de09fa017c65d005d01e632e824d005f0ba4017405b838e09c40cd826504f9011e193806902960214104400d8016003400e804700160074048800d00ee138c02d82cf07b20c9c00e805b11fe0034167800b06320244000865d286a083c02881c91fde0d2c17485ef10d20a540ef883927d2057405b822e80b700341a3876b01220074005805b00ee01a4289835880ef1974271802f05d217bc12680c280b7003400e800b008f1794017400d8122007400580010cba09c42f7807700f200340a891a50aa6120c06d80e1050a092a006c34700020a4447f800d040607f42ab91a50a2a4ec41ab80470f821b54381827d25b2243c429805b04da44c40f3919728de16da02dc1c700b6092a006c8ff068e0004006808906ae011c0df4089801a23fc000890d068e059c8d2813d023a522c047808b0aaa154c012809f01ae033c1cf85ba801b23fc1488271038e00040f3805102ba3bdc04491a502ca155481683ff001902261a38357008e3e3a03cc077068e0074000865d015e02cc102836511fe01e41ab80471f1e06fc0f34079840a0244000865d003a071c0b280c50382351c0f3407780ee002c04880ea80ef0834005809104e217bc00e865d038e120c070824b286a0e240f38051052223fc0ab402f89c60c643bb84830056246c06d87df0b3a4354161829903ea0b642d6402b89c60c643bb8483123603843ef859d02850076015801d00f2002c01784e300ee064c08985ef0d4608ca03bc01d001601e401584e3088e195c11e402f888e195c044402b803a0364000865d00f2002c0c1802b035e004c017402b830657240958144803b01e40cd802b05220ce406c8213088e0d0c0e782370b06002c19284e30eca4de409e865129ee01dc054824b0ba60074075c0eb04e102a613081f11f1900ae06c8213088e0d0c0e782370b06002c27180010cba01e43de817d26f2194407480f5058e0b2c16080390152092c015954d093a1d7c12e40d980161734005859f115a09c4487891d00f2066c27280d906ee0a4206ccf27002609f203cc0790015030eadb825080f3000432e93732a3a400416b802f04e209d49a5402f8cba0b5c27195c312361f7c186850b0601002e0008147005e002c8cb831705ca058c8bf400b805e0d0c0008147031e4de407483170016094c12a822103c6111c0e795930c5608dc146815b0fba566c11c84bb0225002e0008147005e063c19a865d0f7a085409b87231bde3d2400587f911e2030c151850b0a5e088411c8503088e01e485140c389ca0362017c001028e030c0c78317232e03a41588333048e04dc32e834f10d221ac41c8853101e040c00382a301b60384285823904421b2419688c9051a23fc0f182d327d20104a4982f7005d030e00081470cba091c3c887bd056218c4850909d0282061c18b828d1bde04dc83981bb0daa43541d4886910d63a3c25d836b1016203c259926901863e3411081c902360e4c11c41bb866621cc3cb4187851a1e4413b94370de242920a0c001028e4db40a08276826f00040a3865d054a1f0409b818f030e0ac412382af03764db49bd82768377063c152957d0519061e1a18001026e063c1528147062e150c814827710d24db408e8853051a03a4370832b227212ec1b38113047104de000865d0f82145432c813682c703a436a815b0596484c146413780021974123818700021f048399361068e0be4000814705620ccc1a8886b101e21a4429883903b61f0483985150c564d8436a82b9051a23fc17382e3104240f409f827902c63f7408180070546037c06e87b7026e02942de41878002051c110850b06d90406000818702020d9c18f41878002061c12e819b037613bc109827d06524db44878291123a0ce437087970c5602ac1894187830e000432e8367065e09340c2833509de05240e8801305d1061e00084bb06c6111c32b8259030e08f627f81130479096622386570976044caa6823c82274de41a181cf046e01dc09e8113003a096405082d500f908f61198089066a24b412841bb820204f412e819b09de09f40dd81c706861d3caa68113049506ee9b682912042248488c830b06410406000865d0f8245bc9b085150afe18ac080825d038e0c9404482710bde416c9a5891701421f6c11e826f018e023c0f3805103750406000865d0f8214549b0857f232e45bc197824d038655340a1808905d2052424182cf01b60b14080432f8cba1f04839836f065e0b3c19a8333023a0b149b0818486df19743e09073063212ec7f7834b0bca17bc434886b123a57b414e88eb04a20dbc174837103250dbe8cb936106de4bc21b8c4ef204209fc9b6829486cf0d9c1b880930cba12ec1b98729063212ec15b8183066613bc7f7828906eb004c16b437381260d44394886b22320c2c081821686e30d9c04982b104420ccc18a856710d20dac0c7938106db040c151436b8e3e13bc146936d04ed0d9e32e87c109760c5c1b182a5044245bc129850b031e444c151801304ed0d8e32e87c10e5245bc0a2818302560cd41b0c01306bf0b5c0a4435d86b6) (ReplayFast.packedGroup 6 0x1ac131805d032901ce16d806d89fe0902035c263232e0d1418c800101d20b14160936103021f0412082dd03ba138caa584fd2b6e0384aa8881105e60664a9f406584c60aac39187c12a9a090407e805d032a20040a893612a6209ec36a84a7204e1a7c8cb80e90af2036c14282a1042253242cf8071037901762a1936d04f5016e7f1829080970a44793819a808f002413e401f803e0d6c072835d1d8d00be84986612129006e2b792b2802f004c0e3833b0335004e19a83330309003616784fc80130024000800b26da006c00b800d068a0a3411c81a90082004c00cc52f0545004ea0c920705620484110400d801a005c00d800909fa004a00bc01b26da002c2a481a905a9004e0058251020e0902006c01b06324db4004800109be00340d482d500260a5ca27804700fa05244358257014217940aa813d018e04b4025874e8027006c004800d26da06a416a852e801b4db400582410a9214ba004c001002e004c004936d001a4dd4167800b06c20d1200bc1a90011004e004936d068e002c0d4811d027a006c1a2805d0a9205242f280688013002c00d936d05aa002409e8013032a0d1406981490142179409680648027002409e936d00360004a2f9207003200bc09f804d0f76004c00b820700b606449b4806580d21d3a02dc13f279a17dc06288e90e9d005e00087bb240e517c09e936d00360b54246894b084a46347f6801701f6021c0bd84950e9e4a8c06393692ae20284a70845903220afc3db8174809b170c16f84f3272201cc4a5402f8012481ca2f936d003623f40179499009a16ac1cc870700d5013609e8327037202ec0a6820b00d20c143a7402f80021eec009806505ce0efa00cc009240e517c005936d003600041d0839110c21eec009801911fa01941738677059a42c200cc08f0b8a12c4ac5401380021eec16a82990562075400c814905ea02842f2896a8013004c9b6801b05aa002c000800906be0d12004c00926da006c16a802f0aee0adc0ea80bf2bd500be004936d00360b54000802f018e022c02682b1056e075400c814903d657aa026c3432a1a1d3a017c0090036000405080190686459c32591f306120bfca2482df1fc206c200cc18501a60ac2004c001003601049b682d504f201b4037801900b6000418b800b009a21a4435891d10b6203c88c8573024652749aa92d911be033406f853f0d26002411488330bd61472004c12303f618cc295800911ae028c05292e68033006c9b6806d05aa01bc000831700160bdc0e5822904220c0400c886903de00bc9d582010daa2602037c00b00020d140f982452bd6041c151406d85aa002c0c18195048a57ac083819280b7006c9b6805b00020c5c026886b2232004c27194450eee14fc16b869300020134435886910722474093821505aa09e4036862b0c6a18cc8db8587129623d435687230f76081a036c80f26aa028410a8797045e092412280c7045207bc10b80870dc215744a5820105be40fa02dc001062e010416a885b10d201362b3830080831d9c3b2818e80330854000801b062e4db416a818b0492057447e822d10d2247441c885300ca006436d822f03060bdc3cb93870081006600d8001062e4db4116886d100e21bc417886b101e21a44298215031623f40ae800b0c564bbc00380db0692013402d91b70032108a02dc62b009a46dc21183f700ba0c1a026c00126da062c00d815d042a23f4032862b293204a42da82490016053c02d80e90b223a5403f804d0212069c08684112059016e08e830305f6016a032c7bb05ce411202dc4250732108c1fa8fb529321b1c094952d01c616d40a784971209011e18a8065069900be4738319047d00ae0ea93e9052900760ae81428037002c1318001028e00bc00d82130b3e0414138401b8016098c017863d003a006c1cd80fb2546463424d82350779006e09e800b04c600bc321936d003a00ac0e38861052245ec00d8039004a031c045804b03ce08340ae867f082606347e3401b827a002c131802f0c8618ac0008147064a00340cd936d05220ce400d80f70e9e0c0c17d830521f6036c241949d27fe179440688110d3e082c48e884f02621e5c14086d504961a743e2402fa6da007401581c70016098c000814725de108c21287c7236e3ed41fb848d005e081c023811d06060bec182805b21f6036c24185e50d121d4c39d844480b700e401280c700960822023c0f70912017401c926b018d00be13880010622051a015c00b04c600040a3864b088e506418d401da6da0a440058263000200340cd825d0f761b8400e864b26f206c421284912191007600e8001028e138c006819b04ba4db414881c72a8a092c00582630dc21eec19c802b0f2e248417e8719280900ae31584cd236e252a00ec00b04c600040a381070635003600581a904c5002e015800b001a084c2f88323003a071c000865d115a245c41b901b01020284138806d25dd00ae00584e3008e0ccc017802b003a003404980010cba14ec78b82d70256040c0c140478016007400685cd056d00be00585cd00160034271801d056e0ccc04980010cba0dd429d402b801600bc00e800d03b217c4015402f803a0034049800b04ae2584109400d801a0244005801d00ee09c412585ef0d45003602d80010cba0034048801d001600bc0e3827103360cec2f7830b0c62))) (q (q (ReplayFast.packedGroup 6 0x18042c68824807709ac35d81d3210a0454041401580e254c402f80150b3e02640ea401589c61d949b68279054e0ccc1ed81cb048a159c434886b1146049442d880f293a4d5401d80dd014601d414e805504fe3fc40a4849d0d4a1a842f588330f9a147400a86e3070a03b404040758ace21ac9b6811880e354c400082210562091419995eb01320a8a022c09b042603f4a988001028e191c9d887830e26167c138804500e1017e16d805e806709c4019829c80c7092c7c3825c80b3070c02c81428037175400d856f04564c4a02ac03303b61dc401481d5048a159c29d8ff110d61a7c4078949000e028406d8469001209fc0ed84a702721f2c2dc83868067085c05c8033052a015419883190e460d340d9886a80ab0cc402a4033817202ec019805580ea0942019c217017200cc10b80b90052075405f832704f2138c05d82a706321d9414d89111fe214ec434886b10de1a9435085e51072203c417806300fa527409880a101be037410781c910b6015413487cd0fea161c05685d5012a08c205fc249006700cc0ef40bb866600a40ea40b980020a8a01ac00b0069021644f8edf2776021205bc001028e0ac42b882208163097413e8fc3033502be0c1859f032502ae0778097021902a61098271025e071a052c24b047601bc1194021895a008204fc3c50041025e252802081270eac010408f811e0c3a033c0011fc1006e033801a811b1ecc0ac408b867605aa01ec18b012d008e011803c81130edc0104083817e0adc12481ee805f0bac333802f0cce1994335909a804b022c043802480f3129c0864059aa9a0ac2014c00900524de2027c083004100b60169400803f0fa400f80208053002c0078029058e03d40bc80012832192c223945d01fe108ca8b842507ee3ed40bf87c702be0fd417f8379011a0b0402c80c7009e01e423281ab07a61eec41640298016003c01488ab02be002c00794190c96111c2bb80b90b71016e125827d00b6066a018c0312a5502161f283530041020624084c108fd01e6974846a80e713942718325101e4464112811725b2133ca634021804209ba019c2d9033d0086039802102ee2374039802102ee00cc0bc816f066600040ce84e300fa0284039802102ee00cc0bc816f066600040ce8319069a21ac27e814902e2179404d807702da0f6c0ba4073804205dc000819d05260cc486a84fd09c60524435817100fa1794050803300e601dc0ba80ab02da25fc168943501e20b9a03bc41b02320dec0784073835200ca010c009004101ae19a831909fa052420f82f1065601acacd402180e600040ce833506320a0c277832b2b361bc43158293067e00040ce811d084a13f4010826b02e101ce039829321aa21a448e8f2700120a0a039c001033a01cc0b982db057501ce2a1936d050501be277833c80db002c007406b8d22175437785fe80cb09d4138405d806a1dc43dd800900b9018e192897480c30a440cd86e104b90176018871b2149015e18c83230425013618e83170495009e0138296806b00041468147001e015c004827701de4d6c0c785430de20a9401a823904c2018c90c84a50c563eb40ce40358a860a9414686f1062e03bc198882b056200d40f1804d00dd015e0078057031e06a40078057031e1ecc152828d028e0cc413b831701de1b94253944f24261804031886d02b616342b48239100e1f649f6810d03ca036c06f807f00c2065c34f8539118a078c1d081c109720714064961080af0a340a3800904ee13bc378955905da0caa028c009049d003e131834500a206b419884fd068a000402881ad04c60cc418c805d001209ec077800f03461f04372944f094e4304271841f00fa484c43686010af212e4352803b0ad2201c7a783a1021a019c447400f848200041a282630632002413d805700a206b41988723001e107c0a4869f0bca4d5c08182d680bb0174004827a80bb0904000834504c60c6402b876b00a206b4077846f0662138c02e8723094e1f041738149083e01f42bc85e50d3e0284a49936101b641242bf871d05ae10fc272811080bb09040d182df001f077402881ad01de09041a282630632138c02b876b06620ab44738149083e01f4434886b0a7e214c407949d01be037402e86eb0de61ab447788f30a5645942f585e9015a08440de80950162003c0e6405d84820d1418c8051035a0cc415682b5006a0acc0b081cd04be099c89286ad042223bc05185b080af01440d6826303120652028c057039a01441208263066613f41a2405780ba015c028824104c600041a2806b00ca0b1c07481a309fa138c09a955105e656dcaa0819903b9015e0ca805104c601b41a24051868a098c135805d00ee068ca2d827b00a2073406582110b3e06f402b83352a3a065202bc263068a01dc0d1826b00ba516c13d8051039a032c108859f037a01cca8e826b00ba516c13d819509de03443cd405184c609ac02e833300e6014436a870500ae0652028c2630666085419f834509c6000402e81a5233a03e403c805127f249447f885830d3e05449f1407980ba0cfc8ce815b034a03e407a826306660d1403c82110b3e030412281cb037a20e4068822e80f300e410e4073868a248448e807280ef000402e806480e73e5c0608327042101ae1208263068a13fc8cb819480bb098c0358195068a017403981a280bb) (ReplayFast.packedGroup 6 0x6e0048003000a00d40038013037e04fc02b813103160034005802900460a2413e82bd03a209cc4738245039603cc434902b1e7e006c4054023800600140038013037e04fc0e2807f0016003c047800d005200b401182910532009c114402d833606140c18027812e57ba011cf271246201c0554007802600340148003002e001401a83250046005400e8f8f0b6e0024003802d12fe2484435834d0095007600e800903fd008e24693bb003d00760028035064a000c006802903da079c0f08f270de2248401d897f0031004e005800f002600a40028edf002a000c0068035007e007434080310046410485f95f7217a048c01380428063003400280350052419481f90b5006242da011c00b001e000c0098029000a3b7c00a85c1003a1a0401f800d006a024c04f808900463a8475b8eab1d7200c60918043043e009e3c981c700d60a62011c00b001e000c00980150b820074341803f0b5658cc011838f018a014a011d1f7249a429a00ec03f11850056006800500020092009c00d0016003c00280010b860092006c00300160a2c0074007800a00a413e82bd03a20f740ff40038016003c0028029000e000c2e18013002a003447f83470f660234078810b0bee52d446881ab0aaa11a43149196801b001401a800d0522092c0cd954b101a214c1138046801b001401a800d04b608cc14b806b09de0142006c029000a003401a4015800a00a4003803509c604c400e82cf002606d403e80a1018d004e003800b001e000c2e18013000a00a400a802f06d206fc098868f0f66005c01a84e3009a00741a684fd10d208cc14b891d1e4e014200ec2911b0a092a00ac007000a002c0078003006a00a42f287d701e2005c0a4848301c2092a009c0070016003c00185c3038a002c0078007000600a400288ff002e170c246801f006a138c06380a100fa0052001c0050052000402c80070016003c171801311fe023c0d484b90006191cafb4013800200141718024800f001401a80290002138c011800700b2004c12480630521004e00981f8800f0074005800f017a00a40008355002e009c0fc800703cd009e00e80290016003c1aa8017000a02f4011803509c60c943b28027038e0a44125819b102a098410d8f9104fa1264002803509c60074005800f017a00a40118017004e0a4412581c70eca0c9440a821905de0b8479a40278002092400381428047009c005800f003a02f4002803500520b84832803106aa005c01980e1013a3de41778023295500ce1258251083a0d42018c00505c200d427180290002016401988ff20560bbc0ae82cf08ea0a5a013c005006a00a40fc81ed03ea0cdc04e81e6803b00a400c800500160b848328027007a00740879427006e3cfa013c03103f100760148019000a00d427180d5004e0b3c23a801d03f100c6002803509c60c943b2802903de07b40fa81cb102900963dd800900610056259805a802755340eb4005802a0012008c009016100160048029002e001400087bb0022066c139818f062e13f400980a48023002c0078001004a004412e82a509fa004c11d402584fa09dc27e8013049d004600085431f86233c0a389210b1a446496c85e50d1d00160008011000a01140148025008200e400981448083088412282b0804b00a400b8045000a00440008025044257ac15140258052005c0228005002200040208847013a02bc0128938808b041c0364005802201b400080410e460a9c0a380450052005c0838213038e072c271805700ca09c405492490bf2090c40688130ef2216c41b869303ee151c09d86ad000a210c477404580da041c00081470022084c1388029002e04cc0e340118002068402285e50022092c351814680230004008400781c2001c407886b126d011602280b3014e0832022cf9b027a05a201dc4ef066a442a019c7bb2bad00be344802f001d00b631c846d005a117a00cc083038e084c12181e68027004400a8041062e0cfc0048029002608840c78277056202dc03782450ace072c15182a510d24bbc16d862b0115004e0148013067e047407a80f909c600640a480af067e047407c80f509c60064014800904f217940128083006600e62cf824503a900ce16c806d067e047407c8009062e0a24277806f0402170c05a868902d218ac1fb879b08422484937880f27d616e2012c4e3062e0d3c7f8803b10d214fc0928025042e0a242f4806f044612ba012c317069e21a409284e31fe214fc2cf85eb039609fc42d806f095e1a4c03d401980520024977923703d249bc06385b907a2020c154841a80230cfc00a8009003209ac193813d0052047400980f901ea05a401c8069018e179401280110092038c16d92cb02921eec00180332121006600a8045031e08e419a80910031011619f8015027a00a408e801301f203d40b48039014e1ce4106403b83aa57ac15b4033856209240f140158052005403680330002051c158823906664d6c32e852f020e0b22019c06d2abe0054019824b2a9a0972019c06d2abe00ccaa5954d101e070c435829e806701b4aaf84e3002a01341a0814304760ccc03e834d014221b446e8807049e0474074925b00f10056036800100be026c1f3804526da01c42718015056e08041448333094e0d340a4841f00fa21ac2f2869f014201dc019855d069a21ac407803b0daa)) (q (ReplayFast.packedGroup 4 0xc940068029002e0d34435880f293a036ca199633023d0046000800b001e170c34785e5001300340148017000a00d496c8149121e247400d4001800a0034000800900220092004c00505ce0052003c005006a001c00884e3064a003401480170026006c1a6807d10d60284004818503c2010c12480730326157481793bb018d00260028035000e00440068029002e0c94009801b069a21ac407949d01b6107c34f801f00120af4b3494110eb5007e0028035064a0d3443580291e4e00240ff81d104920574039945304fe1574817401b800a0a440cd8f27008d004e0028035000e004419282e7001a00a400b80030016003c49089231252203c88c88570fbe52749aa88df25b20d3406d80a10d3e179414881e705de066c073944d04fa1114442807308d20194193961f0a5100460068029002e000c005800f000a00d416f806700ba0c9400981b70b8a00444908929123a50143ef828f069a084a008c0130b1a001401a84e3064a002c006805d0052005c00780110bca1a2c315801b069a01f443581eb280a0804114818300421b84300401b833601843cb4011801a00a400b8005006a05240084013801a00a400b800b001e001401a868d0d1e18ac2f292d90292243c0cd806128fd001e005800f000a00a400980070036123400f80871295) (ReplayFast.packedGroup 3 0x500520034003849d0002004400181c70522066c0f3815d096609f4a2680ef096e21640278808800700140088001006a138c192800d0052005c00380030016003c004807d069a107c2f2886b0d3e203ca4e80db002a25fc0094015a5ee054a009c0290022006405085e5000a000c00e82a120ca1f2c2008085083600aa008c0010016003c2e1800305be001401a8325001a00a400b80070eca00443a4873d001217949ab802f0c56004c0e382910036084c4908925123a072c41d828f108a48f483840138016003c00085c3002200242f2802f000e000c39e8005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43827 : (runProg 6 (evenMask 217) (s43827,get4 s43827 0) p43827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h79 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s43827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,Z7534,(R u1 Z3 1)⟩,⟨Z1138,(R (R Z4534 u96 96) u112 112),Z1138,Z1138⟩,⟨Z1940,(R Z5602 u96 96),Z1940,Z1940⟩,⟨Z2763,(R Z6524 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z149 12),Z3641,(R (R Z7662 u88 88) u104 104),(R u12 Z149 12)⟩,⟨(R Z1328 u28 28),Z4731,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2214,(R Z5708 u96 96),Z2214,Z2214⟩,⟨Z2871,Z6704,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z567 12),Z3856,Z7825,(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),Z5417,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),(R Z5853 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3030,(R Z6980 u88 88),Z3030,Z3030⟩⟩,⟨⟨Z983,Z4362,Z983,Z983⟩,⟨Z1761,Z5507,Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R (R Z6168 u64 64) u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3198,(R Z7235 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3495,Z7555,(R u65 Z24 65)⟩,⟨Z1156,(R Z4571 u112 112),Z1156,Z1156⟩,⟨(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),Z5623,(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111)⟩,⟨Z2782,Z6564,Z2782,Z2782⟩⟩,⟨⟨Z247,Z3704,(R (R Z7684 u64 64) u88 88),Z247⟩,⟨Z1357,(R Z5335 u112 112),Z1357,Z1357⟩,⟨Z2248,(R Z5741 u96 96),Z2248,Z2248⟩,⟨Z2947,(R Z6807 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3882,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5437,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2507 113),Z5869,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3051,(R Z7086 u71 71),Z3051,Z3051⟩⟩,⟨⟨(R Z1010 u28 28),Z4407,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨Z2650,(R Z6264 u104 104),Z2650,Z2650⟩,⟨Z3244,(R Z7320 u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7581 u28 28),(R u1 Z43 1)⟩,⟨(R Z1200 u71 71),Z4608,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5653 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2818,(R Z6599 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z3764,(R (R Z7717 u28 28) u64 64),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1394,(R Z5363 u96 96),Z1394,Z1394⟩,⟨(R u45 Z2302 45),Z5759,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u106 Z2984 106),Z6842,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z921,Z4280,Z921,Z921⟩,⟨(R u93 Z1592 93),(R Z5458 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6012,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3086,(R (R (R Z7110 u71 71) u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z1038 u88 88),Z4446,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨Z2671,(R Z6404 u88 88),Z2671,Z2671⟩,⟨(R (R Z3316 u96 96) u112 112),Z7497,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R (R Z7633 u28 28) u88 88),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R Z4695 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2182 106),Z5677,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2843,Z6644,Z2843,Z2843⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3821,Z7776,(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5385 u112 112),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5788,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3006,Z6946,Z3006,Z3006⟩⟩,⟨⟨Z944,Z4318,Z944,Z944⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6092,Z2575,Z2575⟩,⟨Z3102,(R Z7165 u71 71),Z3102,Z3102⟩⟩,⟨⟨Z1101,(R Z4494 u112 112),Z1101,Z1101⟩,⟨(R Z1865 u104 104),(R Z5580 u112 112),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3341,(R Z7513 u28 28),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R Z7539 u104 104),(R u1 Z7 1)⟩,⟨(R Z1142 u88 88),(R Z4542 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,(R Z5606 u96 96),Z1949,Z1949⟩,⟨Z2770,Z6535,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z174 72),Z3647,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u72 Z174 72)⟩,⟨Z1341,Z5317,Z1341,Z1341⟩,⟨Z2224,(R Z5714 u96 96),Z2224,Z2224⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6735 u71 71),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3864,Z7844,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),Z5421,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),Z5857,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3034,(R (R Z7015 u64 64) u104 104),Z3034,Z3034⟩⟩,⟨⟨Z988,Z4370,Z988,Z988⟩,⟨(R Z1787 u39 39),Z5512,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6188 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3206,Z7307,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R Z7565 u64 64),(R u65 Z28 65)⟩,⟨Z1165,Z4578,Z1165,Z1165⟩,⟨Z2041,Z5640,Z2041,Z2041⟩,⟨Z2786,(R Z6572 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u14 Z265 14),Z3724,(R (R Z7689 u28 28) u104 104),(R u14 Z265 14)⟩,⟨Z1374,Z5339,Z1374,Z1374⟩,⟨(R u12 Z2260 12),(R (R Z5745 u96 96) u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2967 u42 42),(R Z6817 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3886,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z5956,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3060,(R Z7090 u71 71),Z3060,Z3060⟩⟩,⟨⟨Z1017,Z4415,Z1017,Z1017⟩,⟨Z1822,(R Z5532 u96 96),Z1822,Z1822⟩,⟨Z2654,(R Z6356 u88 88),Z2654,Z2654⟩,⟨(R Z3260 u111 111),(R Z7336 u88 88),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R Z7606 u104 104),(R u65 Z63 65)⟩,⟨Z1206,Z4615,Z1206,Z1206⟩,⟨(R u106 Z2164 106),(R Z5659 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2822,(R Z6608 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z406,Z3773,(R (R Z7732 u28 28) u64 64),Z406⟩,⟨Z1402,(R Z5369 u96 96),Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z5776,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2988 106),Z6850,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z925,Z4297,Z925,Z925⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5462 u96 96),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2532 49),(R Z6028 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3090,(R (R (R Z7117 u64 64) u71 71) u88 88),Z3090,Z3090⟩⟩,⟨⟨Z1042,(R Z4451 u112 112),Z1042,Z1042⟩,⟨Z1838,Z5555,Z1838,Z1838⟩,⟨Z2675,(R Z6420 u104 104),Z2675,Z2675⟩,⟨Z3320,(R (R Z7501 u28 28) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R (R Z7637 u28 28) u88 88),(R u1 Z101 1)⟩,⟨Z1278,(R Z4702 u112 112),Z1278,Z1278⟩,⟨(R u106 Z2186 106),Z5694,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2850,(R Z6652 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z512,Z3827,(R Z7797 u104 104),Z512⟩,⟨(R (R Z1465 u76 76) u96 96),Z5389,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 Z2363 109),Z5805,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3012,Z6950,Z3012,Z3012⟩⟩,⟨⟨Z958,Z4330,Z958,Z958⟩,⟨(R Z1734 u42 42),Z5495,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2579 49),(R Z6120 u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7203 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1108,Z4502,Z1108,Z1108⟩,⟨(R Z1869 u104 104),Z5584,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2742,(R Z6480 u88 88),Z2742,Z2742⟩,⟨Z3355,(R (R Z7521 u28 28) u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3454,(R Z7543 u104 104),(R u1 Z13 1)⟩,⟨Z1146,(R Z4549 u96 96),Z1146,Z1146⟩,⟨Z1969,Z5613,Z1969,Z1969⟩,⟨Z2774,Z6544,Z2774,Z2774⟩⟩,⟨⟨(R Z191 u76 76),Z3656,(R (R Z7672 u64 64) u88 88),(R Z191 u76 76)⟩,⟨Z1347,Z5323,Z1347,Z1347⟩,⟨Z2235,(R (R Z5720 u96 96) u112 112),Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R Z6752 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3874,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1500,Z5427,Z1500,Z1500⟩,⟨(R u49 Z2499 49),Z5861,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3042,(R (R Z7042 u28 28) u71 71),Z3042,Z3042⟩⟩,⟨⟨Z993,Z4383,Z993,Z993⟩,⟨(R u103 Z1796 103),Z5518,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2640,Z6200,Z2640,Z2640⟩,⟨Z3211,Z7311,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3514,(R Z7571 u88 88),Z35⟩,⟨Z1172,Z4597,Z1172,Z1172⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5644 u112 112),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z6580,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z277 72),Z3739,(R (R Z7704 u28 28) u64 64),(R u72 Z277 72)⟩,⟨(R Z1382 u28 28),(R Z5347 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2270 106),(R Z5749 u96 96),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z2972 u42 42),(R (R Z6828 u64 64) u88 88),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z883,Z4258,Z883,Z883⟩,⟨(R u29 Z1554 29),Z5448,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R Z5984 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7094 u64 64) u71 71),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1024,Z4422,Z1024,Z1024⟩,⟨Z1826,(R Z5538 u96 96),Z1826,Z1826⟩,⟨Z2662,(R Z6372 u104 104),Z2662,Z2662⟩,⟨Z3292,(R Z7489 u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,Z7612,(R u65 Z67 65)⟩,⟨Z1214,Z4679,Z1214,Z1214⟩,⟨(R u106 Z2173 106),(R Z5667 u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u103 Z2829 103),(R Z6624 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,(R Z7740 u64 64),(R u65 Z440 65)⟩,⟨Z1409,Z5373,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z5780 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2992 106),Z6863,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z930,Z4304,Z930,Z930⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5468 u112 112),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6056 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3094,(R Z7130 u71 71),Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1076 93),Z4463,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5572 u112 112),Z1848,Z1848⟩,⟨Z2679,Z6436,Z2679,Z2679⟩,⟨Z3326,(R Z7505 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7641 u28 28) u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z4711,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z5698 u112 112),Z2197,Z2197⟩,⟨Z2859,(R Z6672 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z528,Z3843,(R Z7801 u104 104),Z528⟩,⟨(R u29 Z1472 29),Z5406,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2440,(R Z5809 u112 112),Z2440,Z2440⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨Z967,Z4346,Z967,Z967⟩,⟨(R u106 Z1749 106),(R Z5499 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2589 49),(R Z6136 u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3158,(R Z7207 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z1117,Z4511,Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z5589,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,(R Z6496 u28 28),Z2749,Z2749⟩,⟨Z3373,Z7525,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7548,(R u65 Z20 65)⟩,⟨Z1151,Z4555,Z1151,Z1151⟩,⟨Z1975,Z5619,Z1975,Z1975⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z3689,(R (R Z7677 u64 64) u88 88),(R u65 Z226 65)⟩,⟨Z1353,(R Z5329 u96 96),Z1353,Z1353⟩,⟨(R Z2240 u111 111),(R Z5724 u96 96),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u113 Z2933 113),(R Z6798 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3878,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1504 29),Z5431,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2503 49),(R Z5865 u112 112),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3047,(R Z7082 u71 71),Z3047,Z3047⟩⟩,⟨⟨Z1001,Z4399,Z1001,Z1001⟩,⟨(R u103 Z1808 103),Z5522,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,⟨(R Z3234 u64 64),Z7316,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z7575 u88 88),(R u1 Z39 1)⟩,⟨(R Z1196 u88 88),(R Z4603 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2095 45),Z5648,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2810 u39 39),Z6591,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z298 u78 78),Z3760,(R (R (R Z7711 u28 28) u64 64) u104 104),(R Z298 u78 78)⟩,⟨Z1386,(R Z5352 u96 96),Z1386,Z1386⟩,⟨(R (R Z2293 u76 76) u112 112),Z5755,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u106 Z2978 106),(R Z6837 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z906,Z4273,Z906,Z906⟩,⟨(R u29 Z1566 29),Z5452,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3082,(R Z7100 u71 71),Z3082,Z3082⟩⟩,⟨⟨Z1031,Z4430,Z1031,Z1031⟩,⟨Z1830,Z5542,Z1830,Z1830⟩,⟨Z2667,Z6388,Z2667,Z2667⟩,⟨(R Z3312 u96 96),(R Z7493 u104 104),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨(R Z1224 u8 8),Z4690,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u106 Z2177 106),Z5671,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u103 Z2833 103),Z6636,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z455 u77 77),Z3813,(R Z7758 u64 64),(R Z455 u77 77)⟩,⟨Z1441,Z5379,Z1441,Z1441⟩,⟨(R u45 Z2331 45),Z5784,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3002,(R Z6887 u71 71),Z3002,Z3002⟩⟩,⟨⟨Z934,Z4311,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5472,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6072 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3098,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3098,Z3098⟩⟩,⟨⟨Z1091,(R Z4471 u96 96),Z1091,Z1091⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R Z6451 u28 28) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3333,(R Z7509 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R (R Z7652 u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1307,Z4722,Z1307,Z1307⟩,⟨Z2210,Z5702,Z2210,Z2210⟩,⟨(R Z2865 u64 64),(R Z6688 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u79 Z555 79),Z3849,(R Z7808 u104 104),(R u79 Z555 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5410 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5813,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3023,(R (R Z6971 u28 28) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z971,(R Z4352 u112 112),Z971,Z971⟩,⟨(R u106 Z1753 106),Z5503,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2603 113),(R Z6152 u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3183,(R (R Z7227 u28 28) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z1121,(R Z4518 u96 96),Z1121,Z1121⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨Z2754,(R Z6508 u28 28),Z2754,Z2754⟩,⟨Z3384,(R Z7530 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,Z7536,(R u1 Z4 1)⟩,⟨Z1139,(R (R Z4535 u96 96) u112 112),Z1139,Z1139⟩,⟨Z1943,(R (R Z5603 u96 96) u112 112),Z1943,Z1943⟩,⟨Z2764,(R Z6528 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z161 12),Z3642,(R (R Z7663 u88 88) u104 104),(R u12 Z161 12)⟩,⟨(R Z1330 u28 28),Z5313,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2217,(R Z5711 u96 96),Z2217,Z2217⟩,⟨Z2877,(R Z6707 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z569 12),Z3857,(R Z7826 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),Z5418,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z5854 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3031,(R (R Z6981 u64 64) u88 88),Z3031,Z3031⟩⟩,⟨⟨Z984,Z4363,Z984,Z984⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6180,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3199,(R (R Z7237 u64 64) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3496,(R Z7556 u64 64),(R u65 Z25 65)⟩,⟨Z1158,Z4574,Z1158,Z1158⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z5624,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111)⟩,⟨Z2783,(R Z6567 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u14 Z255 14),Z3716,(R (R Z7686 u64 64) u88 88),(R u14 Z255 14)⟩,⟨Z1358,Z5336,Z1358,Z1358⟩,⟨(R u12 Z2249 12),(R Z5742 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2953,(R Z6810 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3883,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5438 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z5870,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3052,(R (R Z7087 u71 71) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z1011 u28 28),Z4410,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1819,Z5529,Z1819,Z1819⟩,⟨Z2651,Z6272,Z2651,Z2651⟩,⟨Z3255,(R Z7321 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7582 u28 28),(R u1 Z44 1)⟩,⟨Z1202,Z4610,Z1202,Z1202⟩,⟨(R u109 Z2121 109),(R Z5654 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2819 103),(R Z6600 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z3765,(R Z7725 u28 28),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1395,(R Z5364 u96 96),Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z5760,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,(R Z6847 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z922,Z4290,Z922,Z922⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5459 u96 96) u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2529 49),Z6016,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3087,(R (R Z7111 u71 71) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z1039,Z4447,Z1039,Z1039⟩,⟨Z1835,Z5550,Z1835,Z1835⟩,⟨Z2672,(R Z6408 u28 28),Z2672,Z2672⟩,⟨Z3317,Z7498,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7634 u28 28) u88 88),(R u1 Z92 1)⟩,⟨(R u29 Z1260 29),(R Z4698 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2183 106),Z5678,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2844,Z6647,Z2844,Z2844⟩⟩,⟨⟨(R u106 Z495 106),Z3823,(R Z7781 u64 64),(R u106 Z495 106)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5386,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5802 u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3007,(R Z6947 u88 88),Z3007,Z3007⟩⟩,⟨⟨Z953,Z4322,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6100 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3105,(R (R Z7169 u64 64) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z1105,(R Z4495 u112 112),Z1105,Z1105⟩,⟨(R Z1866 u104 104),Z5581,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2731,(R Z6468 u88 88),Z2731,Z2731⟩,⟨Z3351,(R (R Z7514 u28 28) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R Z7540 u104 104),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),(R Z4543 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,(R Z5607 u96 96),Z1956,Z1956⟩,⟨Z2771,Z6536,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z179 72),Z3649,(R Z7667 u88 88),(R u72 Z179 72)⟩,⟨Z1344,Z5318,Z1344,Z1344⟩,⟨Z2225,(R Z5715 u96 96),Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6736 u71 71) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3866,Z7846,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),Z5858,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3035,(R Z7021 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z989,Z4374,Z989,Z989⟩,⟨(R Z1788 u39 39),Z5515,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R Z6191 u28 28),Z2626,Z2626⟩,⟨Z3207,(R Z7308 u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R (R Z7567 u28 28) u88 88),(R u65 Z29 65)⟩,⟨Z1167,Z4583,Z1167,Z1167⟩,⟨Z2042,Z5641,Z2042,Z2042⟩,⟨Z2787,Z6575,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z267 14),Z3729,(R Z7690 u28 28),(R u14 Z267 14)⟩,⟨Z1375,(R Z5341 u96 96),Z1375,Z1375⟩,⟨(R u12 Z2261 12),(R (R Z5746 u96 96) u112 112),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2969 u42 42),(R (R Z6818 u28 28) u88 88),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3931 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z5442,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z5960 u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3066,(R Z7091 u71 71),Z3066,Z3066⟩⟩,⟨⟨Z1018,Z4417,Z1018,Z1018⟩,⟨Z1823,(R Z5533 u96 96),Z1823,Z1823⟩,⟨Z2659,(R Z6360 u28 28),Z2659,Z2659⟩,⟨(R Z3261 u111 111),(R (R Z7342 u64 64) u88 88),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R Z7608 u104 104),(R u65 Z64 65)⟩,⟨Z1208,Z4619,Z1208,Z1208⟩,⟨(R u106 Z2166 106),(R Z5660 u96 96),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2823 103),(R Z6612 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R Z7733 u104 104),(R u1 Z408 1)⟩,⟨Z1406,(R Z5370 u96 96),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2989 106),(R Z6855 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z926,Z4298,Z926,Z926⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5463 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z6036,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3091,(R (R (R Z7120 u28 28) u71 71) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u29 Z1044 29),Z4454,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,Z5556,Z1839,Z1839⟩,⟨Z2676,Z6424,Z2676,Z2676⟩,⟨Z3321,(R Z7502 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R (R Z7638 u28 28) u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R Z4703 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2187 106),Z5695,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2852,Z6656,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z516 12),Z3829,(R Z7798 u104 104),(R u12 Z516 12)⟩,⟨(R u29 Z1468 29),(R Z5403 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z5806,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3015,(R Z6951 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z959,Z4331,Z959,Z959⟩,⟨Z1735,Z5496,Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R (R Z6124 u71 71) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7204 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1111,Z4503,Z1111,Z1111⟩,⟨(R Z1870 u104 104),Z5585,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2743,(R Z6484 u88 88),Z2743,Z2743⟩,⟨Z3357,Z7522,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3455,(R Z7544 u104 104),(R u1 Z14 1)⟩,⟨(R Z1147 u88 88),(R Z4550 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u104 104),Z5614,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z6547,Z2775,Z2775⟩⟩,⟨⟨Z194,Z3672,(R Z7673 u88 88),Z194⟩,⟨Z1348,Z5326,Z1348,Z1348⟩,⟨(R Z2236 u111 111),(R Z5721 u96 96),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u49 Z2902 49),(R Z6767 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3875,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z5428,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2500 49),Z5862,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3043,(R Z7054 u71 71),Z3043,Z3043⟩⟩,⟨⟨Z995,Z4386,Z995,Z995⟩,⟨(R u103 Z1797 103),Z5519,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2642,(R Z6204 u104 104),Z2642,Z2642⟩,⟨Z3228,(R Z7312 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R Z7572 u88 88),(R u1 Z36 1)⟩,⟨Z1187,Z4599,Z1187,Z1187⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5645 u112 112),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2802,Z6584,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z285 72),Z3756,(R (R Z7705 u28 28) u104 104),(R u72 Z285 72)⟩,⟨(R Z1383 u28 28),Z5348,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2271 106),(R Z5750 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2973,(R Z6832 u28 28),Z2973,Z2973⟩⟩,⟨⟨Z894,Z4262,Z894,Z894⟩,⟨(R u29 Z1555 29),(R Z5449 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R Z5988 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7095 u71 71) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1025,Z4423,Z1025,Z1025⟩,⟨Z1827,(R Z5539 u96 96),Z1827,Z1827⟩,⟨Z2663,Z6376,Z2663,Z2663⟩,⟨Z3295,(R Z7490 u28 28),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7614,(R u65 Z68 65)⟩,⟨Z1216,Z4683,Z1216,Z1216⟩,⟨(R u106 Z2174 106),Z5668,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2830 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R Z7742 u104 104),(R u65 Z441 65)⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z5781 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2994,(R Z6868 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z931,Z4306,Z931,Z931⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5469,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6060 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3095,(R (R Z7145 u71 71) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u93 Z1077 93),Z4466,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5573,Z1852,Z1852⟩,⟨Z2680,Z6440,Z2680,Z2680⟩,⟨Z3327,(R Z7506 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z4714,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R Z5699 u112 112),Z2198,Z2198⟩,⟨(R Z2861 u64 64),Z6676,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z538 u15 15),Z3845,(R (R Z7802 u64 64) u104 104),(R Z538 u15 15)⟩,⟨(R u29 Z1473 29),Z5407,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2456 u64 64),(R Z5810 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3019,Z6956,Z3019,Z3019⟩⟩,⟨⟨Z968,Z4347,Z968,Z968⟩,⟨Z1750,(R Z5500 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2590 49),(R (R Z6140 u71 71) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3175,Z7209,Z3175,Z3175⟩⟩,⟨⟨Z1118,(R Z4514 u96 96),Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z5592,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,(R Z6500 u28 28),Z2750,Z2750⟩,⟨Z3375,Z7527,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7550,(R u65 Z21 65)⟩,⟨Z1152,Z4566,Z1152,Z1152⟩,⟨(R Z1976 u104 104),(R Z5620 u112 112),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2779,Z6559,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R Z7678 u88 88),(R u65 Z227 65)⟩,⟨Z1354,Z5330,Z1354,Z1354⟩,⟨(R Z2241 u111 111),(R (R Z5738 u96 96) u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u113 Z2934 113),Z6799,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3879,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1505 29),(R Z5432 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2504 49),(R Z5866 u112 112),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3048,(R (R Z7083 u71 71) u88 88),Z3048,Z3048⟩⟩,⟨⟨Z1002,(R Z4402 u112 112),Z1002,Z1002⟩,⟨(R u103 Z1809 103),Z5523,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2647,(R Z6248 u88 88),Z2647,Z2647⟩,⟨(R Z3235 u64 64),Z7317,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R Z7576 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4604 u112 112),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z2107 u42 42),Z5649,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2815,Z6592,Z2815,Z2815⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3761,(R Z7713 u28 28),(R (R Z321 u8 8) u15 15)⟩,⟨Z1388,Z5353,Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z5756 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,(R (R Z6838 u28 28) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z907,Z4274,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5453,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R Z6000 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3083,(R Z7101 u71 71),Z3083,Z3083⟩⟩,⟨⟨Z1035,Z4434,Z1035,Z1035⟩,⟨Z1831,Z5545,Z1831,Z1831⟩,⟨Z2668,Z6392,Z2668,Z2668⟩,⟨(R (R Z3313 u96 96) u112 112),Z7494,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7625,Z88⟩,⟨(R Z1226 u8 8),Z4691,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u106 Z2178 106),Z5674,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2835,Z6639,Z2835,Z2835⟩⟩,⟨⟨Z459,Z3816,Z7761,Z459⟩,⟨Z1443,Z5380,Z1443,Z1443⟩,⟨(R u45 Z2332 45),Z5785,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3003,Z6903,Z3003,Z3003⟩⟩,⟨⟨Z936,Z4312,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6080,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3099,(R Z7152 u71 71),Z3099,Z3099⟩⟩,⟨⟨Z1095,Z4474,Z1095,Z1095⟩,⟨Z1859,(R Z5577 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3335,(R Z7510 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R Z7659 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1315,Z4723,Z1315,Z1315⟩,⟨Z2211,Z5704,Z2211,Z2211⟩,⟨(R Z2866 u64 64),Z6692,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u79 Z556 79),Z3850,(R Z7810 u104 104),(R u79 Z556 79)⟩,⟨(R u93 Z1484 93),(R Z5411 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5814,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3026,(R Z6975 u88 88),Z3026,Z3026⟩⟩,⟨⟨Z972,Z4354,Z972,Z972⟩,⟨(R u106 Z1755 106),Z5504,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2604 113),(R Z6156 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3195,(R Z7231 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z1127,(R Z4519 u96 96),Z1127,Z1127⟩,⟨Z1934,Z5597,Z1934,Z1934⟩,⟨Z2757,(R Z6512 u28 28),Z2757,Z2757⟩,⟨Z3385,(R Z7531 u104 104),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7537,(R u1 Z5 1)⟩,⟨Z1140,(R Z4538 u96 96),Z1140,Z1140⟩,⟨Z1945,(R Z5604 u96 96),Z1945,Z1945⟩,⟨Z2768,(R (R Z6531 u28 28) u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z164 u8 8),Z3644,(R (R Z7664 u88 88) u104 104),(R Z164 u8 8)⟩,⟨Z1335,Z5314,Z1335,Z1335⟩,⟨Z2219,(R (R Z5712 u96 96) u112 112),Z2219,Z2219⟩,⟨(R Z2887 u104 104),(R Z6708 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z574 12),Z3860,Z7833,(R u12 Z574 12)⟩,⟨(R u93 Z1490 93),Z5419,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),(R Z5855 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3032,(R (R Z6991 u28 28) u64 64),Z3032,Z3032⟩⟩,⟨⟨Z985,Z4366,Z985,Z985⟩,⟨Z1785,Z5509,Z1785,Z1785⟩,⟨(R u113 Z2615 113),Z6184,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3200,(R (R Z7247 u28 28) u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,Z7559,(R u65 Z26 65)⟩,⟨Z1160,Z4575,Z1160,Z1160⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R Z5638 u112 112),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111)⟩,⟨Z2784,(R Z6568 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u14 Z256 14),Z3719,(R (R Z7687 u64 64) u88 88),(R u14 Z256 14)⟩,⟨Z1359,Z5337,Z1359,Z1359⟩,⟨(R u12 Z2251 12),(R (R Z5743 u96 96) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2957,Z6811,Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3884,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5439,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2510 113),Z5871,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3054,(R Z7088 u71 71),Z3054,Z3054⟩⟩,⟨⟨(R Z1013 u28 28),Z4411,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1820,Z5530,Z1820,Z1820⟩,⟨Z2652,(R Z6292 u64 64),Z2652,Z2652⟩,⟨(R Z3258 u111 111),Z7325,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R (R Z7587 u28 28) u64 64),(R u1 Z45 1)⟩,⟨Z1203,Z4611,Z1203,Z1203⟩,⟨(R u109 Z2122 109),(R Z5657 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R Z6603 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3767,(R (R Z7726 u28 28) u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1396,(R Z5367 u96 96),Z1396,Z1396⟩,⟨(R u45 Z2306 45),(R Z5774 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2986 106),(R Z6848 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z923,(R Z4294 u112 112),Z923,Z923⟩,⟨(R u93 Z1594 93),(R Z5460 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6020,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3088,(R (R Z7112 u71 71) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4449 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,Z5553,Z1836,Z1836⟩,⟨Z2673,Z6412,Z2673,Z2673⟩,⟨Z3318,Z7499,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1266 29),(R Z4699 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2184 106),Z5679,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2846,Z6648,Z2846,Z2846⟩⟩,⟨⟨(R u106 Z505 106),Z3824,(R Z7786 u64 64),(R u106 Z505 106)⟩,⟨(R Z1463 u76 76),Z5387,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5803,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3009,(R Z6948 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z954,(R Z4325 u96 96),Z954,Z954⟩,⟨Z1712,Z5480,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z6108 u71 71),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7176 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1106,Z4498,Z1106,Z1106⟩,⟨(R Z1867 u104 104),Z5582,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2734,(R Z6472 u88 88),Z2734,Z2734⟩,⟨Z3352,(R Z7515 u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3451,(R Z7541 u104 104),(R u1 Z10 1)⟩,⟨(R Z1144 u88 88),(R Z4546 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,Z5608,Z1957,Z1957⟩,⟨Z2772,(R Z6540 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z180 72),Z3651,(R Z7668 u88 88),(R u72 Z180 72)⟩,⟨Z1345,Z5321,Z1345,Z1345⟩,⟨Z2230,(R Z5716 u96 96),Z2230,Z2230⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6741 u71 71),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3868,(R Z7848 u64 64),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),Z5859,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3037,Z7029,Z3037,Z3037⟩⟩,⟨⟨Z990,(R Z4378 u96 96),Z990,Z990⟩,⟨Z1789,(R Z5516 u112 112),Z1789,Z1789⟩,⟨Z2628,(R Z6192 u28 28),Z2628,Z2628⟩,⟨Z3208,(R Z7309 u28 28),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7568 u88 88),(R u65 Z31 65)⟩,⟨Z1169,Z4586,Z1169,Z1169⟩,⟨Z2044,Z5642,Z2044,Z2044⟩,⟨Z2789,Z6576,Z2789,Z2789⟩⟩,⟨⟨(R Z270 u8 8),Z3733,(R (R Z7696 u28 28) u64 64),(R Z270 u8 8)⟩,⟨Z1380,Z5342,Z1380,Z1380⟩,⟨(R u12 Z2262 12),(R Z5747 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2970 u42 42),(R Z6822 u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3963,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5443 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2515 113),Z5976,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7092 u71 71),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1019,Z4418,Z1019,Z1019⟩,⟨Z1824,(R Z5536 u96 96),Z1824,Z1824⟩,⟨Z2660,Z6364,Z2660,Z2660⟩,⟨(R Z3263 u111 111),(R (R Z7352 u28 28) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R Z7609 u104 104),(R u65 Z65 65)⟩,⟨Z1210,(R Z4674 u112 112),Z1210,Z1210⟩,⟨(R u106 Z2170 106),(R Z5661 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u103 Z2827 103),(R Z6616 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,Z7734,(R u1 Z414 1)⟩,⟨Z1407,(R Z5371 u96 96),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,(R Z6856 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z927,Z4300,Z927,Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5464,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z6048,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3092,(R (R Z7121 u28 28) u71 71),Z3092,Z3092⟩⟩,⟨⟨Z1065,Z4458,Z1065,Z1065⟩,⟨Z1846,Z5557,Z1846,Z1846⟩,⟨Z2677,Z6428,Z2677,Z2677⟩,⟨Z3323,(R Z7503 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R (R Z7639 u28 28) u88 88),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R Z4706 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2188 106),Z5696,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z521 12),Z3830,(R Z7799 u104 104),(R u12 Z521 12)⟩,⟨(R u29 Z1469 29),Z5404,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),(R Z5807 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3016,Z6952,Z3016,Z3016⟩⟩,⟨⟨Z960,Z4334,Z960,Z960⟩,⟨(R Z1736 u42 42),Z5497,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2587 49),(R (R Z6128 u28 28) u71 71),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7205,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1114,Z4507,Z1114,Z1114⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2747,(R Z6488 u88 88),Z2747,Z2747⟩,⟨Z3359,(R Z7523 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R Z7545 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z1148,(R Z4551 u96 96),Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z5615,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,Z6548,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z7674 u88 88),(R u1 Z195 1)⟩,⟨Z1349,Z5327,Z1349,Z1349⟩,⟨(R Z2237 u111 111),(R Z5722 u96 96),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u113 Z2921 113),(R Z6794 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3876,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z5429,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2501 49),(R Z5863 u112 112),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3044,(R (R Z7057 u28 28) u71 71),Z3044,Z3044⟩⟩,⟨⟨Z996,Z4387,Z996,Z996⟩,⟨(R u103 Z1798 103),Z5520,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2644,Z6216,Z2644,Z2644⟩,⟨(R Z3232 u64 64),Z7313,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7573 u88 88),(R u1 Z37 1)⟩,⟨Z1192,(R Z4601 u112 112),Z1192,Z1192⟩,⟨(R Z2056 u8 8),(R Z5646 u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2805,Z6587,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z286 72),Z3758,(R (R Z7708 u28 28) u104 104),(R u72 Z286 72)⟩,⟨(R Z1384 u28 28),Z5350,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2276,(R Z5751 u96 96),Z2276,Z2276⟩,⟨(R u106 Z2975 106),(R Z6833 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z897,(R Z4270 u96 96),Z897,Z897⟩,⟨(R u29 Z1557 29),Z5450,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z5992,Z2522,Z2522⟩,⟨Z3079,(R (R Z7096 u28 28) u71 71),Z3079,Z3079⟩⟩,⟨⟨Z1029,(R Z4426 u96 96),Z1029,Z1029⟩,⟨Z1828,(R Z5540 u96 96),Z1828,Z1828⟩,⟨Z2665,Z6380,Z2665,Z2665⟩,⟨Z3301,Z7491,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R Z7617 u64 64),(R u65 Z69 65)⟩,⟨Z1219,Z4686,Z1219,Z1219⟩,⟨(R u106 Z2175 106),Z5669,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2831,Z6631,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R (R Z7747 u64 64) u104 104),(R u65 Z446 65)⟩,⟨Z1411,(R Z5377 u112 112),Z1411,Z1411⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5782 u112 112),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z2999,(R Z6873 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z932,Z4307,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5470,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6064,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3096,(R (R Z7148 u71 71) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u93 Z1082 93),Z4467,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5574,Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6444,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3328,(R Z7507 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7645 u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z4715,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z5700 u112 112),Z2199,Z2199⟩,⟨(R Z2862 u64 64),Z6680,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u79 Z550 79),Z3847,(R Z7803 u104 104),(R u79 Z550 79)⟩,⟨(R u29 Z1476 29),(R Z5408 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2457 u16 16),Z5811,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3020,Z6957,Z3020,Z3020⟩⟩,⟨⟨Z969,(R Z4350 u112 112),Z969,Z969⟩,⟨Z1751,(R Z5501 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R Z6144 u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3181 u64 64),(R Z7215 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1119,(R Z4515 u96 96),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5593 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2751,(R (R Z6504 u28 28) u104 104),Z2751,Z2751⟩,⟨Z3378,Z7528,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7552,(R u65 Z22 65)⟩,⟨Z1154,Z4567,Z1154,Z1154⟩,⟨(R u103 Z2015 103),Z5621,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R Z7680 u88 88),(R u65 Z239 65)⟩,⟨Z1355,Z5331,Z1355,Z1355⟩,⟨Z2242,(R Z5739 u96 96),Z2242,Z2242⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),Z3880,(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5433,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2505 49),(R Z5867 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3049,(R (R Z7084 u28 28) u71 71),Z3049,Z3049⟩⟩,⟨⟨Z1005,(R Z4403 u112 112),Z1005,Z1005⟩,⟨(R u103 Z1810 103),Z5526,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2648,(R Z6252 u28 28),Z2648,Z2648⟩,⟨Z3237,Z7318,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R (R Z7577 u64 64) u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1198 u71 71) u88 88),Z4606,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5651,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2816 103),Z6595,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z3762,(R Z7714 u28 28),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨(R u45 Z2298 45),Z5757,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),Z6839,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z908,Z4276,Z908,Z908⟩,⟨(R u93 Z1590 93),(R Z5454 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6004,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3084,(R (R Z7106 u64 64) u71 71),Z3084,Z3084⟩⟩,⟨⟨(R Z1036 u88 88),Z4435,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,(R Z5546 u112 112),Z1832,Z1832⟩,⟨Z2669,Z6396,Z2669,Z2669⟩,⟨(R (R Z3314 u96 96) u112 112),Z7495,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7629 u64 64),(R u1 Z89 1)⟩,⟨(R Z1227 u8 8),(R Z4693 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u106 Z2179 106),(R Z5675 u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2840,Z6640,Z2840,Z2840⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3818,(R Z7769 u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1448,Z5381,Z1448,Z1448⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5786,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3004,(R Z6905 u88 88),Z3004,Z3004⟩⟩,⟨⟨Z941,Z4314,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3100,(R Z7156 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z1096,Z4479,Z1096,Z1096⟩,⟨Z1860,(R Z5578 u112 112),Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z6456 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3337,(R (R Z7511 u64 64) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3637,(R (R Z7660 u88 88) u104 104),(R Z139 u71 71)⟩,⟨Z1316,Z4727,Z1316,Z1316⟩,⟨Z2212,Z5706,Z2212,Z2212⟩,⟨Z2867,Z6696,Z2867,Z2867⟩⟩,⟨⟨(R u79 Z557 79),Z3854,(R (R Z7811 u64 64) u104 104),(R u79 Z557 79)⟩,⟨(R u93 Z1485 93),Z5412,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5815,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3028,(R Z6976 u88 88),Z3028,Z3028⟩⟩,⟨⟨Z979,Z4355,Z979,Z979⟩,⟨(R u106 Z1756 106),Z5505,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2605 113),(R Z6160 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3196,(R Z7232 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z1128,(R Z4530 u96 96),Z1128,Z1128⟩,⟨Z1936,(R Z5598 u96 96),Z1936,Z1936⟩,⟨Z2759,(R Z6516 u28 28),Z2759,Z2759⟩,⟨Z3386,Z7532,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R Z7538 u64 64),(R u1 Z6 1)⟩,⟨Z1141,(R Z4539 u96 96),Z1141,Z1141⟩,⟨Z1948,(R Z5605 u96 96),Z1948,Z1948⟩,⟨Z2769,(R (R Z6532 u28 28) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z173 72),Z3645,(R (R Z7665 u88 88) u104 104),(R u72 Z173 72)⟩,⟨Z1336,(R Z5316 u96 96),Z1336,Z1336⟩,⟨Z2223,(R Z5713 u96 96),Z2223,Z2223⟩,⟨(R Z2888 u88 88),(R Z6712 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z580 12),Z3861,Z7835,(R u12 Z580 12)⟩,⟨(R u93 Z1492 93),(R Z5420 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R Z5856 u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3033,(R Z7009 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z986,Z4367,Z986,Z986⟩,⟨(R Z1786 u39 39),(R Z5510 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6187 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3205,Z7285,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,Z7562,(R u65 Z27 65)⟩,⟨Z1161,Z4576,Z1161,Z1161⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),Z5639,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,⟨Z2785,(R Z6571 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z264 14),Z3722,(R Z7688 u28 28),(R u14 Z264 14)⟩,⟨Z1360,Z5338,Z1360,Z1360⟩,⟨(R u12 Z2252 12),(R (R Z5744 u96 96) u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2959,Z6812,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3885,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5440,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z5872,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3055,(R Z7089 u71 71),Z3055,Z3055⟩⟩,⟨⟨(R Z1014 u28 28),Z4414,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨Z2653,Z6352,Z2653,Z2653⟩,⟨Z3259,(R (R Z7332 u28 28) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R Z7605 u104 104),(R u65 Z62 65)⟩,⟨Z1205,Z4614,Z1205,Z1205⟩,⟨(R u109 Z2128 109),(R (R Z5658 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2821 103),(R Z6604 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R (R u72 (R Z402 u71 71) 72) u88 88) u104 104),Z3771,(R (R Z7731 u28 28) u64 64),(R (R (R u72 (R Z402 u71 71) 72) u88 88) u104 104)⟩,⟨Z1400,(R (R Z5368 u96 96) u112 112),Z1400,Z1400⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5775,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2987,Z6849,Z2987,Z2987⟩⟩,⟨⟨Z924,(R Z4295 u112 112),Z924,Z924⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5461 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2531 49),Z6024,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3089,(R (R Z7113 u71 71) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4450 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,(R Z5554 u112 112),Z1837,Z1837⟩,⟨Z2674,Z6416,Z2674,Z2674⟩,⟨Z3319,(R Z7500 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7636 u28 28) u88 88),(R u1 Z100 1)⟩,⟨(R u29 Z1267 29),(R Z4701 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2185 106),(R Z5693 u112 112),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2847,(R Z6651 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3825,Z7789,(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u96 96),Z5388,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5804,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3011,Z6949,Z3011,Z3011⟩⟩,⟨⟨Z957,(R Z4326 u96 96),Z957,Z957⟩,⟨(R Z1733 u42 42),(R Z5494 u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2578 49),(R Z6116 u71 71),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7202,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1107,Z4499,Z1107,Z1107⟩,⟨Z1868,Z5583,Z1868,Z1868⟩,⟨Z2736,(R Z6476 u88 88),Z2736,Z2736⟩,⟨Z3353,(R Z7516 u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R Z7542 u104 104),(R u1 Z11 1)⟩,⟨(R Z1145 u88 88),(R Z4547 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,(R Z5612 u112 112),Z1967,Z1967⟩,⟨Z2773,Z6543,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z186 72),Z3654,(R Z7669 u88 88),(R u72 Z186 72)⟩,⟨Z1346,(R Z5322 u112 112),Z1346,Z1346⟩,⟨Z2231,(R Z5719 u96 96),Z2231,Z2231⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6742 u71 71),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3873,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5426 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2498 49),Z5860,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3038,(R Z7039 u71 71),Z3038,Z3038⟩⟩,⟨⟨Z992,Z4382,Z992,Z992⟩,⟨(R Z1791 u39 39),Z5517,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2637,Z6196,Z2637,Z2637⟩,⟨Z3209,Z7310,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R (R Z7570 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z1170,Z4587,Z1170,Z1170⟩,⟨Z2047,(R Z5643 u112 112),Z2047,Z2047⟩,⟨Z2792,Z6579,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z276 72),Z3735,(R Z7702 u28 28),(R u72 Z276 72)⟩,⟨(R Z1381 u28 28),Z5343,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2263 u42 42),(R Z5748 u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z2971 u42 42),(R Z6823 u88 88),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4254,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z5980,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3076 u28 28),(R Z7093 u71 71),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z1023,Z4419,Z1023,Z1023⟩,⟨Z1825,(R (R Z5537 u96 96) u112 112),Z1825,Z1825⟩,⟨Z2661,Z6368,Z2661,Z2661⟩,⟨Z3291,Z7390,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z7611 u64 64) u104 104),(R u65 Z66 65)⟩,⟨Z1212,(R Z4675 u112 112),Z1212,Z1212⟩,⟨(R u106 Z2171 106),(R Z5662 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2828,(R Z6620 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7735,(R u65 Z434 65)⟩,⟨Z1408,(R Z5372 u96 96),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z5779 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u106 Z2991 106),(R Z6857 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z929,Z4302,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),Z5467,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6052,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3093,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1070 93),Z4462,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5558,Z1847,Z1847⟩,⟨Z2678,Z6432,Z2678,Z2678⟩,⟨Z3325,(R (R Z7504 u88 88) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R (R Z7640 u28 28) u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R Z4707 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨Z2856,Z6664,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z522 12),Z3842,(R Z7800 u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),Z5405,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R Z5808 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3017,Z6953,Z3017,Z3017⟩⟩,⟨⟨Z962,Z4335,Z962,Z962⟩,⟨(R Z1737 u42 42),Z5498,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2588 49),(R Z6132 u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7206,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1116,Z4510,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5587 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2748,(R (R Z6492 u64 64) u88 88),Z2748,Z2748⟩,⟨Z3372,Z7524,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7546,(R u65 Z19 65)⟩,⟨Z1149,Z4554,Z1149,Z1149⟩,⟨(R Z1974 u104 104),Z5616,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,Z6552,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z200 1),Z3677,(R Z7675 u88 88),(R u1 Z200 1)⟩,⟨Z1350,Z5328,Z1350,Z1350⟩,⟨(R Z2238 u111 111),(R Z5723 u96 96),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u113 Z2927 113),(R Z6795 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3877,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5430,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2502 49),(R Z5864 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3046,(R Z7061 u71 71),Z3046,Z3046⟩⟩,⟨⟨Z999,Z4398,Z999,Z999⟩,⟨Z1799,(R Z5521 u96 96),Z1799,Z1799⟩,⟨Z2645,(R Z6232 u64 64),Z2645,Z2645⟩,⟨(R Z3233 u64 64),Z7314,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7574 u88 88),(R u1 Z38 1)⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z4602 u112 112),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨Z2809,Z6588,Z2809,Z2809⟩⟩,⟨⟨(R u72 Z289 72),Z3759,(R (R Z7710 u28 28) u104 104),(R u72 Z289 72)⟩,⟨(R Z1385 u28 28),Z5351,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2282 106),(R Z5752 u96 96),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2976,(R Z6835 u28 28),Z2976,Z2976⟩⟩,⟨⟨Z904,(R Z4272 u96 96),Z904,Z904⟩,⟨(R u29 Z1564 29),Z5451,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z5995,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3080,(R (R Z7099 u71 71) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z1030,(R Z4427 u96 96),Z1030,Z1030⟩,⟨Z1829,(R Z5541 u96 96),Z1829,Z1829⟩,⟨Z2666,Z6384,Z2666,Z2666⟩,⟨(R Z3311 u112 112),Z7492,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7618,(R u65 Z70 65)⟩,⟨(R Z1222 u8 8),Z4687,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2176 106),Z5670,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u103 Z2832 103),Z6632,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R Z7753 u64 64),(R u65 Z447 65)⟩,⟨Z1412,Z5378,Z1412,Z1412⟩,⟨Z2329,Z5783,Z2329,Z2329⟩,⟨Z3000,Z6876,Z3000,Z3000⟩⟩,⟨⟨Z933,Z4310,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3097,(R (R Z7150 u71 71) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4470 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5575,Z1854,Z1854⟩,⟨(R u49 Z2694 49),(R Z6448 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3331,(R Z7508 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R Z7651 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1304,Z4719,Z1304,Z1304⟩,⟨Z2209,(R Z5701 u112 112),Z2209,Z2209⟩,⟨(R Z2864 u64 64),Z6684,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u79 Z551 79),Z3848,(R Z7804 u104 104),(R u79 Z551 79)⟩,⟨(R u29 Z1477 29),(R Z5409 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5812,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3021,(R Z6959 u88 88),Z3021,Z3021⟩⟩,⟨⟨Z970,(R Z4351 u112 112),Z970,Z970⟩,⟨(R u106 Z1752 106),(R Z5502 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2602 113),(R Z6148 u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3182 u64 64),(R Z7216 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1120,(R Z4517 u96 96),Z1120,Z1120⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5594,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2752,(R Z6507 u28 28),Z2752,Z2752⟩,⟨Z3382,Z7529,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7553,(R u65 Z23 65)⟩,⟨Z1155,(R Z4570 u112 112),Z1155,Z1155⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5622,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2781,Z6563,Z2781,Z2781⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),Z3694,(R (R Z7681 u64 64) u88 88),(R (R Z244 u71 71) u77 77)⟩,⟨Z1356,Z5334,Z1356,Z1356⟩,⟨Z2247,(R Z5740 u96 96),Z2247,Z2247⟩,⟨Z2946,(R Z6806 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z830,Z3881,Z830,Z830⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R Z5868 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3050,(R Z7085 u71 71),Z3050,Z3050⟩⟩,⟨⟨Z1008,Z4406,Z1008,Z1008⟩,⟨Z1815,(R Z5527 u112 112),Z1815,Z1815⟩,⟨Z2649,Z6256,Z2649,Z2649⟩,⟨Z3242,(R Z7319 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R Z7580 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4607,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5652,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2817,Z6596,Z2817,Z2817⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3763,(R Z7716 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1391,(R Z5358 u112 112),Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z5758,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R Z6840 u104 104),Z2983,Z2983⟩⟩,⟨⟨Z920,Z4278,Z920,Z920⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5455 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2527 49),Z6008,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3085,(R (R (R Z7107 u28 28) u71 71) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z1037 u88 88),Z4445,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨Z2670,(R Z6400 u64 64),Z2670,Z2670⟩,⟨(R (R Z3315 u96 96) u112 112),Z7496,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R Z7631 u64 64),(R u1 Z90 1)⟩,⟨Z1254,(R Z4694 u112 112),Z1254,Z1254⟩,⟨(R u106 Z2180 106),Z5676,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2841,Z6643,Z2841,Z2841⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3820,(R Z7770 u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1454,Z5384,Z1454,Z1454⟩,⟨(R u45 Z2337 45),Z5787,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3005,Z6918,Z3005,Z3005⟩⟩,⟨⟨Z943,Z4315,Z943,Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5477,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6088,Z2574,Z2574⟩,⟨Z3101,(R (R Z7157 u64 64) u71 71),Z3101,Z3101⟩⟩,⟨⟨Z1098,Z4491,Z1098,Z1098⟩,⟨Z1864,(R Z5579 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R Z6460 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3339,(R Z7512 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R (R Z7661 u88 88) u104 104),Z141⟩,⟨Z1327,Z4730,Z1327,Z1327⟩,⟨Z2213,Z5707,Z2213,Z2213⟩,⟨Z2868,(R Z6700 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z562 u76 76),Z3855,(R Z7822 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5413,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z5816,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3029,(R Z6977 u88 88),Z3029,Z3029⟩⟩,⟨⟨Z980,Z4358,Z980,Z980⟩,⟨(R u106 Z1758 106),Z5506,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2612 113),(R Z6164 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3197,(R Z7233 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z1131,(R Z4531 u96 96),Z1131,Z1131⟩,⟨Z1937,(R Z5599 u96 96),Z1937,Z1937⟩,⟨Z2762,(R Z6520 u28 28),Z2762,Z2762⟩,⟨Z3390,Z7533,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43827 ok43827)
