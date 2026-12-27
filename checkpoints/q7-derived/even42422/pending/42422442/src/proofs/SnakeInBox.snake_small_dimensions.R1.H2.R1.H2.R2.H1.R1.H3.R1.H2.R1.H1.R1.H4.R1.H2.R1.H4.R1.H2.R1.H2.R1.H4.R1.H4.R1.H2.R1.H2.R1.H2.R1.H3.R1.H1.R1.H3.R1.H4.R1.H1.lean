import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s28730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 7674737355146901635140) (lf 57349)) (node (lf 125905692565637) (lf 9371756720948718764056) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 7896125303430559924288) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9002758780282980319240) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 3244399) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 7084369465202851627036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921925) (lf 1107970729612066824) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218402152620) (lf 101164599672846) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29138736029715) (lf 783715955963707422) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857884217955877012) (lf 112160789856286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 16845668388) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 8265042160611307880494) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130531062973005892) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 9076843010646034153510) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 129756331606096) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 7822338305145354944536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 112163608428616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 9445561702846107680776) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 3408255) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971407) (lf 7822338307344378200092) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 1044920335097200652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 738671705970737172) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 878297596391964716) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 6715425585324827770924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 936839992360697894) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 9445561718239270469668) (lf 17114783959) (lf 17114783959))) (node (node (lf 253979) (lf 15033983072) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 7084369478396991160372) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 13959913552) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1044942872669356080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 7046733833) (lf 7084261378811794538524) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 131955623329876) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 6051207673089068548108) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215997189164187654) (lf 819738699561877528) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 62126769446957) (lf 6420241643651337650206) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071971074081079438) (lf 1130538755930636302) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 70926084186217) (lf 129752305074196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 8855301941074556616748) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951430) (lf 107762541953072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248886969) (lf 9445831934216913190948) (lf 17248886969) (lf 17248886969))) (node (node (lf 86441664369572064459407374) (lf 8855139800492854706200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695248) (lf 17181925504) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3277077) (lf 16509747248) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 8855211860285916020764) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 1130494775062216712) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 108861046964236) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026924169) (lf 878297595318222876) (lf 14026924169) (lf 14026924169)) (node (lf 64325255864341) (lf 7379517371482252951582) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712333) (lf 82466593529878) (lf 1712333) (lf 1712333)) (node (lf 141303419363561) (lf 1153003976569258006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 882806692436803640) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 8707691956389057855526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092313) (lf 7527046284777389129752) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 9371846809433940754486) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 7674521149379438624776) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 8707746009480191049784) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 8707800059272789360708) (lf 1106053)) (node (lf 1026915284114751620) (lf 8855256894083166552088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 882780298319101960) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033287691) (lf 3457393) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 108861181181966) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801187861) (lf 819741998096760862) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 8855401012569777553438) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130533259848810532) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 828752495148138532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3825410057) (lf 13690830915) (lf 3825410057) (lf 3825410057)) (node (lf 1466523) (lf 8855355985369596788782) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130534361507938372) (lf 6241755165) (lf 6241755165)) (node (lf 141303419248833) (lf 882806686598234160) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8781713142954398154832) (lf 1409392645)) (node (lf 7046750245) (lf 116558433779736) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 8855446071655795523656) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 114358336749576) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260774) (lf 7896161312436369653788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 1071941932861472780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 8560027921910960783380) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 900814494413422636) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 7896017206044386557996) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1044926383417786406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 8707755005684329529380) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 7896071253637961613364) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1130531063778312272) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 1044943972181000240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 7046897673) (lf 7895918118056491204636) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453641) (lf 131955757547606) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 90169349013516) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171595) (lf 918841536568459288) (lf 1171595) (lf 1171595)) (node (lf 12282405043) (lf 94568603549726) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 891797948303196180) (lf 1712209) (lf 1712209)) (node (lf 70926084186161) (lf 7231862349700968775702) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 87421443301523) (lf 819754099167117364) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 8265042159511796252716) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 114359611818032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999036600) (lf 11140464678) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 999903581552459926) (lf 6420178589958019465240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 131953475846196) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1130534363923857512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 1099005860212703280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 7527055294175667142684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 1130504670667014152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358739894408) (lf 878307490923020316) (lf 114358739894408) (lf 114358739894408)) (node (lf 101716973740197) (lf 9371765731446508404766) (lf 101716973740197) (lf 101716973740197)) (node (lf 16175079633) (lf 1044920335768289302) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 8560172038198548529174) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6715326495144419672198) (lf 963875879145463872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 936849887965347896) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 107763280150566) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 6641611576436974796824) (lf 1335331) (lf 1335331)) (node (lf 141300197744825) (lf 117659958689846) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 738665108900970504) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 8560226100085774745656) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 135253084520516) (lf 1597573)) (node (lf 3691372583) (lf 8265006119719660945432) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115941660810297348) (lf 8855401031261475225664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1062924286098276360) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 7822284264148849655836) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 137998104920076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 130851414065166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 900806791725080606) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 91267719888934) (lf 64327135158341) (lf 64327135158341)) (node (lf 1103514964915290292) (lf 1062939679261065252) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 9371900848231422787630) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1044943975603830854) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1044936275599491120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 134155988795496) (lf 4630814725)) (node (lf 3825524745) (lf 123155503644696) (lf 3825524745) (lf 3825524745)) (node (lf 15503794375) (lf 139651399532616) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 135249057988616) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758734477) (lf 878287699444989976) (lf 13758734477) (lf 13758734477)) (node (lf 3288719405) (lf 8855401011470265925660) (lf 3288719405) (lf 3288719405)) (node (lf 14027382927) (lf 137998239137806) (lf 14027382927) (lf 14027382927)) (node (lf 62129856946281) (lf 828743699055116308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309074) (lf 1008900885470511148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 1071947981182058534) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896681) (lf 129753378816036) (lf 16577896681) (lf 16577896681))) (node (node (lf 103914386137229) (lf 6641530511643681980440) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 9371810779537410097204) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1130537660848177232) (lf 14967038111) (lf 14967038111)) (node (lf 3260685) (lf 1044949469739221040) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 9371657643955939688476) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 936825693676109836) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745353871) (lf 10939990040) (lf 11745353871) (lf 11745353871)) (node (lf 16308920467) (lf 95668115193886) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 16845537300) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 747680004737122326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985504407) (lf 1008905283517022260) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 138004279394352) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 1098969576328527910) (lf 2056435) (lf 2056435))) (node (node (lf 4362330141) (lf 8264852997332330070040) (lf 4362330141) (lf 4362330141)) (node (lf 12819292319) (lf 7822284278442500816950) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 76974940848136) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 1153051255569743920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143286557491204) (lf 3228009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 8855220867485170778140) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 1130512367248523272) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057873101) (lf 6125057700878335901710) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 954870333855924252) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 137999715532836) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 127553416003606) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551489900678) (lf 12886237248) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 7379562416274619760686) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1062950677531951160) (lf 1728715) (lf 1728715)) (node (lf 70927023743073) (lf 8560226090190170095654) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368227) (lf 8264925054926368129048) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 9371954895824997842998) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 9002749773083725561864) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 127555697705016) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 127556637229126) (lf 1597575)) (node (lf 819750800901554310) (lf 8265042148516679974936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853765) (lf 123158187999296) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7305739390291907379208) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91277957880799342247591950) (lf 105563585773596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 1130512367516958732) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 6789077440436839301140) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283283) (lf 10940039198) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 7822203208151649861676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544200348022960848916) (lf 882796796832153638) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783987) (lf 7305739405685070168100) (lf 17114783987) (lf 17114783987))) (node (node (lf 828746454143238280) (lf 1080987066810892384) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 1107986671322202160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 140753327095916) (lf 13221568645)) (node (lf 3288637449) (lf 6346391615862070296604) (lf 3288637449) (lf 3288637449)) (node (lf 14430036103) (lf 123158993305676) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 9445777875628221857800) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 783715955561054232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 123155772080156) (lf 7583703087) (lf 7583703087)) (node (lf 14966907023) (lf 1044920335231418382) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7527136367765052981292) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 1130538757541249062) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577798329) (lf 8707908128071660404772) (lf 16577798329) (lf 16577798329))) (node (node (lf 990895282651873420) (lf 7526974227183351070744) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 8855355988668131672116) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 16846258284) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 15570108464) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 698140414741495816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 101164465455116) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480967) (lf 711654507528044572) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 8855247890182446678046) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513271053890756680) (lf 1071941933398343700) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 111225898279995991730552880) (lf 1044917583901753366) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782161559) (lf 864791188510081078) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 8855446056262632734764) (lf 12953526455) (lf 12953526455)) (node (lf 679963) (lf 138004682096688) (lf 679963) (lf 679963)) (node (lf 115457138711704186634747998) (lf 7305739406784581795878) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6510092319) (lf 6641602569237720039448) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 105565330604086) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 6789068426640514777096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 7305793459875714990136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10268778629) (lf 3244397) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1130531058946473992) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 91268994875406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 109961766567966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1130512369127571492) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 747687701318516772) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 918844288233209928) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 936856485035114564) (lf 1663131) (lf 1663131)) (node (lf 17249067249) (lf 129753513033766) (lf 17249067249) (lf 17249067249))) (node (node (lf 3557138469) (lf 7379508360984463310872) (lf 3557138469) (lf 3557138469)) (node (lf 1597507) (lf 8855337980866691924032) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8781695115361749106744) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 108864805060676) (lf 90117)) (node (lf 125906229436549) (lf 7379517368183718068248) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 8855355995265201438784) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9076545756577952743432) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 7822239228152575868956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921869) (lf 1130538755527983112) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855504637150434525356) (lf 7674728318260832927758) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004497941) (lf 810737553727979550) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 8855392005370522796062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 1044925283906158628) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 8707610890496253411364) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677893641) (lf 954875276826345539) (lf 1677893641) (lf 1677893641)) (node (lf 1564827) (lf 8855337970971087274030) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1062957274601717828) (lf 6510321693) (lf 6510321693)) (node (lf 17248952545) (lf 9445777892120896274470) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3227973) (lf 130855843250256) (lf 1089541)) (node (lf 3288653861) (lf 112160387203096) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 7674728314962298044424) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 131404458746023) (lf 8855355975473992138780) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 1130531059214909452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 810742501865848876) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 7379508371979579588652) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1130517866820010022) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 107763145932836) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286299) (lf 16107462768) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 13959651408) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 1062957271447273520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 3825606665) (lf 7379409283991684235292) (lf 3825606665) (lf 3825606665)) (node (lf 57729259987013) (lf 139652204838996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 82472767504396) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997190170861574) (lf 864780748853870616) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7583834161) (lf 7084324430306089467934) (lf 7583834161) (lf 7583834161)) (node (lf 1071978771065159822) (lf 738675560972320788) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129722695761) (lf 9003074038853966594068) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447049751) (lf 1008901984982138926) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 105564659515436) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 138001863180336) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134952) (lf 828753594659766310) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 122608365592719) (lf 85772107743256) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 8855446060660679245876) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 1062977065811017832) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162391) (lf 17180917808) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 94568469331996) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 85221278351368) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 8707754992490189996044) (lf 15906726059) (lf 15906726059))) (node (node (lf 14026907785) (lf 810737553593761820) (lf 14026907785) (lf 14026907785)) (node (lf 64324987297813) (lf 7527091324072197799966) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 85222217875478) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 101165136543766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171532423) (lf 900825489529700416) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 98967723868206) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1130511270958104632) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 9076626837863919976486) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1297071879068287000) (lf 8264916047727113371672) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575993) (lf 112162400469046) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 82472499068936) (lf 1876131) (lf 1876131)) (node (lf 3375401) (lf 108863999754296) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 127556503011396) (lf 1138821)) (node (lf 1026919682161262724) (lf 100065759117336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 891787497708060680) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 9371765730346996776988) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 747682759690207244) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 114358739402766) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 864780749256523806) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1071946881670430756) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 891802890870849572) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 1144026463994478659) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130538759554515012) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758318907584) (lf 891813885987192880) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 9445831958406169002064) (lf 2483134469)) (node (lf 3825606695) (lf 8265105198911463276568) (lf 3825606695) (lf 3825606695)) (node (lf 12027736542807803314182) (lf 123158724870216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 127552476479496) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472325) (lf 94568939282476) (lf 13758472325) (lf 13758472325)) (node (lf 1071952929991475342) (lf 8855392004271011168284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 747682759824424974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 8707601874500905631764) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136348821) (lf 918828892922937388) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 8264952087519248678956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1130531060959739942) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 9076689887159191650340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8265006135112823734324) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 1062963871671484496) (lf 15101321375) (lf 15101321375)) (node (lf 3178765) (lf 1062958370958917680) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606016802824) (lf 8264852999531353325596) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259986953) (lf 139652339056726) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 747674507178983436) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 954852741401444376) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 9371720695450234617886) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1130512368053829652) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 7305649325995941199894) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615582834835) (lf 864790095440904244) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 109962706092076) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1269808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864818872) (lf 1044926379994775590) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 999903581552459918) (lf 7084261376612771282968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 139650057355316) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668560) (lf 1130537662458789992) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391773) (lf 1153049056546455600) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 7822203199355556839452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936859236700815496) (lf 882790748243132424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 13959807116) (lf 900809546141335580) (lf 13959807116) (lf 13959807116)) (node (lf 101716973740181) (lf 7379562407478526738462) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843409) (lf 1130531059885998102) (lf 1843409) (lf 1843409)) (node (lf 141303419314385) (lf 8560181045397803286550) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7895918115861830975622) (lf 1008911880586788928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 16845832248) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 8707745999584586399782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 6715398552731947221016) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 9371909859828724056118) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 8707800052675719594040) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 140750642741316) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8855301930079440338968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 117660629778496) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1098953083654111240) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 7896071240443822080028) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 882790748511567884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194347) (lf 8707908115977032499214) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108257235091) (lf 918841536971112478) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 131951999451166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 137999849750566) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1098968476816900132) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 14362632278) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 8265105211006091182126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130531063107223622) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 1062950674377408560) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 130857722298476) (lf 9463472261)) (node (lf 7046897703) (lf 131951596797976) (lf 7046897703) (lf 7046897703)) (node (lf 13490512007) (lf 8855392030659290234956) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 140746616209416) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 734173610880778264) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 1130512367651176462) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946257) (lf 9932505108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 1008913530458210348) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 1130534359494672422) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577896633) (lf 130852890460196) (lf 16577896633) (lf 16577896633))) (node (node (lf 846763051944411276) (lf 6715317487938654404632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 8265042163909842763828) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 15570526312) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 1062963868517138480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 6420241642551826022428) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 139654083887216) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 9395634188) (lf 16175145189) (lf 16175145189))) (node (node (lf 1302671) (lf 10201096216) (lf 1302671) (lf 1302671)) (node (lf 8929043885775664726162) (lf 7527082316872943042590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791060552) (lf 1044920335634071572) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 70926083956785) (lf 91269531746326) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 118208171548823) (lf 12080930868) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 8265105209906579554348) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007711) (lf 129752774836272) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 1107976775717486630) (lf 2056427) (lf 2056427))) (node (node (lf 6509813789) (lf 8855148807692109463576) (lf 6509813789) (lf 6509813789)) (node (lf 17114325175) (lf 7896071254737473241142) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 6051198663690790535176) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 1153052355081388080) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778631) (lf 3342697) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125901) (lf 95667980976156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249731208) (lf 10402988040) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873069) (lf 738668407435853838) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8855301933377975222302) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1130504672546062372) (lf 15101206733) (lf 15101206733)) (node (lf 1153054011731837136) (lf 129752439291926) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 7527136368864564609070) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1107986673805738040) (lf 2056403) (lf 2056403)) (node (lf 70927023743041) (lf 8707800042780114944038) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1400995) (lf 95667712540696) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 131953610063926) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 9445471630853560107016) (lf 1990851) (lf 1990851)) (node (lf 3440943) (lf 129754720993336) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 129755660517446) (lf 1204363)) (node (lf 1035927981531652258) (lf 8855337958876459368472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907571875973) (lf 131954281152576) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 101164197019656) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 91277957943850287122169870) (lf 9371810766343270563868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 936833944040112140) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 82473304375316) (lf 17114734831) (lf 17114734831))) (node (node (lf 86321931657349) (lf 10603749406) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 8264925065921484406828) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1130511269750145062) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 101166076067876) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165338640520) (lf 1080987068958376032) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 9371954891426951331886) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130537660177088582) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 1153022668266995760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 8781713156148537688168) (lf 10000375941)) (node (lf 7046832165) (lf 6420178592157042720796) (lf 7046832165) (lf 7046832165)) (node (lf 127008023044231) (lf 131955086458956) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 9445795890026731372552) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 810737553325326360) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040648847) (lf 1130531059349127182) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 8707691946493453205524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830433718291) (lf 11543273516) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 1153012774474874918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985321) (lf 9445777891021384646692) (lf 17248985321) (lf 17248985321))) (node (node (lf 1302559) (lf 7822122132363240767512) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 16846274670) (lf 6510338129) (lf 6510338129)) (node (lf 3260687) (lf 15838576688) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 7822194192156302082076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 8707691942095406694412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745353871) (lf 878288799225069596) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 738675561106538518) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 1062931982679670806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488019) (lf 954863187500105782) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 123156845821996) (lf 12416639129) (lf 12416639129)) (node (lf 1007691) (lf 135250333057072) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747966) (lf 7674674288259443916838) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362313753) (lf 6715389545532692463640) (lf 4362313753) (lf 4362313753)) (node (lf 9371810785588483047582) (lf 7896107283534492270646) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581)) (node (lf 3277089) (lf 7674728341350577111096) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13490004101) (lf 3260781) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884109) (lf 7822230220953321111580) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 1062934733338279944) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 828740400520232974) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 10469531676) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7822338308443889827870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 11006148635) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 1008916278633300040) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 8855301942174068244526) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 13154607172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 130853024677926) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274414894044026257412) (lf 8264952076524132401176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 91268592222216) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 9445777902016500924472) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155659) (lf 3359035) (lf 114362363281476) (lf 155659)) (node (lf 810742502000967812) (lf 7527091320773662916632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 112163071557696) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9445480638052814864392) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7896026204447548293148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 1130481581190922252) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218401956012) (lf 107761669537806) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46731190542357) (lf 810734798842003486) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 116558836432926) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1130531060825522212) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 9002758795676143108132) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410069) (lf 1080976073842098252) (lf 3825410069) (lf 3825410069)) (node (lf 2056383) (lf 109962840309806) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (node (lf 17248952513) (lf 9445795906519405789222) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3293509) (lf 8707908152260916215888) (lf 872488965)) (node (lf 3825524773) (lf 9371864807339775852568) (lf 3825524773) (lf 3825524773)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 107761266884616) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3473791) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 112160655638556) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 1062934733606715404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 7305649324896429572116) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 819749701120606252) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 7527082324569524437036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 11141341222) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302683) (lf 16107044931) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7527136372163099492404) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 16846028880) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 1153029265336860720) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 7046897713) (lf 7526983236581629083676) (lf 7046897713) (lf 7046897713)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 738667307924226060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 864774695835664408) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 747682760227078164) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722695729) (lf 6125057705276382412822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84022336846697872777953286) (lf 11678277678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 9371810775139363586092) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951382) (lf 108862053597232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 882796790993518630) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 855771350710796430) (lf 9371648634557661675544) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095056) (lf 1130533264412213352) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277079) (lf 1062977062656868400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 9371720694350722990108) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 137997836484616) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 114358605185036) (lf 16040943819) (lf 16040943819))) (node (node (lf 9530605704) (lf 864780749122306076) (lf 9530605704) (lf 9530605704)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948553) (lf 1130512368188047382) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 7674728322658879438870) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782210711) (lf 918839888039215168) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 7084369475098456277038) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 891813891691561016) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 9445561719338782097446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1297089471254331416) (lf 94568200896536) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575985) (lf 116560447045686) (lf 8657575985) (lf 8657575985)) (node (lf 1925351) (lf 8559964864919107715080) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 8560181064089500958776) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 129755526299716) (lf 1204357)) (node (lf 8412526040113556504708) (lf 7379562404179991855128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 9127198728) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 7379562406379015110684) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 127552879132686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840614172431630340) (lf 878307491057238046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 9371909846634584522782) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1153011673151266852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 11006246948) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 14228414548) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 7896161322331974303790) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 13288824902) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 936849882931986480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 129757942218856) (lf 4630618117)) (node (lf 3288653833) (lf 8855401009271242670104) (lf 3288653833) (lf 3288653833)) (node (lf 98531217821732469624815622) (lf 9371954905720602493000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 129751499767816) (lf 7986798631) (lf 7986798631))) (node (node (lf 11611119757) (lf 734172511369134104) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664260750) (lf 116558702215196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027415751) (lf 1130494775464869902) (lf 14027415751) (lf 14027415751)) (node (lf 9372026984762366017710) (lf 747678905225494548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 918841537910636588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 98967589650476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1062940781927301158) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 114360215797796) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1946329101) (lf 6346382606463792283672) (lf 1946329101) (lf 1946329101)) (node (lf 12684992669) (lf 8855301945472603127860) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1071971070926241872) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 1153030364848504880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 8855148809891132719132) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 131956428636256) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 828739301008605196) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745222791) (lf 1008895936929988632) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 936833944576983060) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153425) (lf 90170020102166) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118207768879251) (lf 900818892459933748) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 8855355984270085161004) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 2056240) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 1062940778772693030) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 7379409281792660979736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 7379562420672666271798) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652176) (lf 1071986464089030764) (lf 140752589652176) (lf 140752589652176)) (node (lf 3440925) (lf 1071986461069115440) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 7895990175650529263644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560226109437932765320) (lf 1130511267736879112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 129751768203276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13959807112) (lf 918841536836894748) (lf 13959807112) (lf 13959807112)) (node (lf 134702322573477) (lf 7527136360068471586846) (lf 134702322573477) (lf 134702322573477)) (node (lf 1974481) (lf 747687708499165220) (lf 1974481) (lf 1974481)) (node (lf 9445818464107210014928) (lf 114359276273686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026205551489900690) (lf 1008913531800387648) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 8855256906177794457646) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1044936279022436408) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 108862791794726) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 7379481339386699038744) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 8855446061760190873654) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (node (lf 3522861) (lf 8781587028970692018232) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 9445804930211334963268) (lf 1204359)) (node (lf 100617059360903) (lf 105563317338136) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 9371909865326282195008) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1152996279987863560) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 8265006121918684200988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 1130511268005314572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 6051207677487115059220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 1008895937332641822) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 139648580960286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 828753601303609382) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 1107975676205858852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84122707067016) (lf 14362001475) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1062958374113345606) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 1071957873766367280) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 134156257230956) (lf 10000343173)) (node (lf 7046750217) (lf 9372026936926361485336) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 116561923440716) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 878288798956634136) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695688749) (lf 9371909845535072895004) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681671) (lf 10403037198) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946225) (lf 1044916484390125588) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957683957892) (lf 1080958479508570156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 8855256905078282829868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1130537658029604902) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001705) (lf 135250937036836) (lf 17249001705) (lf 17249001705))) (node (node (lf 990878240020267148) (lf 7084252369413516525592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 16846225512) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 1071971067906097200) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 6715389547731715719196) (lf 15772000427) (lf 15772000427)) (node (lf 12101424440460528091144) (lf 698134917183275016) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132506789388489) (lf 7231952416195958210572) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1433743) (lf 13087473688) (lf 1433743) (lf 1433743)) (node (lf 1482805) (lf 7896017198347805163550) (lf 1482805) (lf 1482805)) (node (lf 1513271052884082760) (lf 1130531059751780372) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 111225898279995991999184944) (lf 828744798566744086) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 100615582834823) (lf 12080144436) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 117659287601196) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 138004547862576) (lf 778267) (lf 778267)) (node (lf 2089087) (lf 1153012772662280230) (lf 2089087) (lf 2089087))) (node (node (lf 4362330137) (lf 86871619387416) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 8265006136212335362102) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 6124985639985762959368) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 1153055653616320560) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490004103) (lf 3178861) (lf 13490004103) (lf 13490004103)) (node (lf 103915460010125) (lf 9371729701549977747484) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 16845438984) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 90169483231246) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 105563719991326) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 882795697320525860) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731804368) (lf 8707908120375079010326) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 7822284274044454305838) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 891820488761327684) (lf 1728667) (lf 1728667)) (node (lf 70927023611969) (lf 9445669805729839185958) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1466531) (lf 9371729699350954491928) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 139650191573046) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 747672308155727880) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 140749837434936) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 9445804931310846591046) (lf 1335435)) (node (lf 1035923583015338118) (lf 109961363914776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 9372026958916594040896) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8560117987306438590472) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 109961632350236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 10403020812) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 9445408587055846572052) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339658901) (lf 13087522846) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091751) (lf 8855220876281263800364) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 891803996086911014) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 8560118002699601379364) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165338624136) (lf 15033720928) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 131953073193006) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130538759688732742) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 891820483057057840) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 3825508361) (lf 6641539521041959993372) (lf 3825508361) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 139651667968076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 9445804897225986129928) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 810731500307120152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362477613) (lf 9372026939125384740892) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159878) (lf 1062934733740933134) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 70926084202545) (lf 114359142055956) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 7896071249239915102252) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 101165472088112) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985273) (lf 9003074047650059616292) (lf 17248985273) (lf 17248985273))) (node (node (lf 2080563215) (lf 7895909108658213191704) (lf 2080563215) (lf 2080563215)) (node (lf 4228309023) (lf 8265105214304626065460) (lf 4228309023) (lf 4228309023)) (node (lf 6510321745) (lf 16846323828) (lf 6510321745) (lf 6510321745)) (node (lf 3326223) (lf 15972810800) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1130493675550572552) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722761) (lf 774708756574732316) (lf 9597722761) (lf 9597722761)) (node (lf 31339638464533) (lf 9371756724247253647390) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 747682760361295894) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363565) (lf 1071939182068629526) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532435) (lf 1008906383028650038) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 131952938975276) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 138005219033136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634616894) (lf 101166210285606) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509797401) (lf 7084324427007554584600) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9445399573259522048008) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 107764488110136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 8264952078723155656732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 1130533257969762312) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 9529851918) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7896125284738862252062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 11007123492) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 7305658340891777351716) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 13423108168) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 105564793733166) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 16845930564) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 140748629475366) (lf 17249067201) (lf 17249067201))) (node (node (lf 99517413499013) (lf 8855247886883911794712) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9371846814931498893376) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 9003074058645175894072) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8560226106682844512324) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 8264961083723387158552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 9371864829330008408128) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 828737101985349640) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763625100) (lf 8264961085922410414108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 738675560435449868) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 8707745986390446866446) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801155093) (lf 819744752982736926) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508531) (lf 8265105202209998159902) (lf 65424767508531) (lf 65424767508531)) (node (lf 16309215443) (lf 1062939682415673380) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 9445480653445977653284) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759285257) (lf 13691543628) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 9371846805035894243374) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1071964473856475204) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 9445831935316424818726) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 2617548809) (lf 8855392002071987912728) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 117661166649416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 3506559) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 9371864809538799108124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 1130533258238197772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 90169885884436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 7822230229749414133804) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 16845684774) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 8560181053094384680996) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1044949473161969744) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 13288128560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832137) (lf 7822131141761518780444) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874311) (lf 123159664394326) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 878307490654584856) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 85222083657748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084186193) (lf 738672805482364950) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 84023517546404981246148614) (lf 11677491246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 7527172396562072010796) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 138001997414448) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135256306679992) (lf 936839987327270950) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 999886538786652302) (lf 6346391613663047041048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 9371954894725486215220) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 1071984265065775208) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326231) (lf 1071984262045827120) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 6715398554930970476572) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 828747552714588168) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 8560226075896518934540) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358739894408) (lf 864776894858919964) (lf 114358739894408) (lf 114358739894408)) (node (lf 93091568025198314593337380) (lf 100066161770526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712329) (lf 10403102742) (lf 1712329) (lf 1712329)) (node (lf 141303419347177) (lf 107762206408726) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782145159) (lf 918841539252813888) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 7822239238048180518958) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1130512370469748792) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 7674728331454972461094) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089473536049176) (lf 9371720692151699734552) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 96718788228421268288241712) (lf 8265105215404137693238) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 9445408580458776805384) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 114361557975096) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 134153572876356) (lf 1335429)) (node (lf 1368103) (lf 7527136356769936703512) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1044909887320358920) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 7527136358968959959068) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 85221546786828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143666995246) (lf 129751902421006) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 900806791724818462) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 8855446048566051340318) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 91269867372582) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 1044925280483147812) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094462601) (lf 14227767363) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 16845946950) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 12348489776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 130857453863016) (lf 4630683653)) (node (lf 7046832167) (lf 117657945423896) (lf 7046832167) (lf 7046832167)) (node (lf 14430052551) (lf 131954818023496) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 134149546344456) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758603405) (lf 702645109250031640) (lf 13758603405) (lf 13758603405)) (node (lf 1071961176664227982) (lf 9371900838335818137628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730823) (lf 85221681004558) (lf 16040730823) (lf 16040730823)) (node (lf 1974385) (lf 91269397528596) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 963864889196724268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 9371756731943835041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001717) (lf 127554355527716) (lf 17249001717) (lf 17249001717))) (node (node (lf 85837127663780156267462668) (lf 6420169582758764707864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864795044384964764) (lf 105565196386356) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 1098992668690514000) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 13959299120) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 9372026976508780085344) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 891789696731316236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171591) (lf 1008913529116033048) (lf 1171591) (lf 1171591)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 10403086356) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084153393) (lf 8560027923010472411158) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 87421443301511) (lf 954862087988478004) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511056563710617616408) (lf 112161729380396) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761931) (lf 127553751547952) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 1071947978161651750) (lf 2089211) (lf 2089211))) (node (node (lf 2080612377) (lf 7895918115857467949080) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 7527136373262611120182) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1130537662727225452) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 1099008059235991600) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899151881) (lf 3211625) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238059478307602444) (lf 8264925057125391384604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044945627757707400) (lf 891797947497889800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016382146554406048989228) (lf 8707908114877520871436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13959790728) (lf 954852741669879836) (lf 13959790728) (lf 13959790728)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 90170355744804) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731837160) (lf 8560226081394077073430) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026202252887867526) (lf 1080969474624847936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516123) (lf 100067235512366) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1130531062167699512) (lf 1826971) (lf 1826971)) (node (lf 2105473) (lf 114360350015526) (lf 2105473) (lf 2105473))) (node (node (lf 1351843) (lf 7822203197156533583896) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 9445669815625443835960) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 114362497499206) (lf 1335431)) (node (lf 127005875364007) (lf 9371810764144247308312) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 8855446067257749012544) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 7231952413996934955016) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 8855301932278463594524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 891797947766325260) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735783) (lf 675621311187435540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 1008913529518686238) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 7527055302971760164908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 1130504672680280102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798700558169410289718) (lf 1153011673150652452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101165338640532) (lf 14362894422) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 8855446057362144362542) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 1130533262130511942) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260675) (lf 1098979471933243440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 135255768875116) (lf 11074084997)) (node (lf 3825606693) (lf 139648178307096) (lf 3825606693) (lf 3825606693)) (node (lf 15503909063) (lf 117661435084876) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 9076842994153359736840) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 774708756306296856) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 8855446047466539712540) (lf 4362477615) (lf 4362477615)) (node (lf 13624729743) (lf 16845488142) (lf 13624729743) (lf 13624729743)) (node (lf 70926084202601) (lf 1107966880112836628) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957885309060) (lf 1080971124496269356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1107976778201088038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249001657) (lf 140748495257636) (lf 17249001657) (lf 17249001657))) (node (node (lf 990895282651873428) (lf 7379400274593406222360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 7822338320538517733428) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 15838961772) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 1153035862406725680) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 7084324429206577840156) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 698136016694919176) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 7674674273965792755724) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480971) (lf 734173611149213724) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 8264952079822667284510) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271053890756684) (lf 1062934734143586324) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 111225898279995991998988336) (lf 10066722838) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118207768879239) (lf 864791194952532022) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 9371909854331165917228) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 130852286480432) (lf 680011) (lf 680011)) (node (lf 70927023792239) (lf 7231952430489609371686) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 6509813785) (lf 6420241640352802766872) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 8855301946572114755638) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 666607514862911496) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 1153056753127964720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3195245) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884133) (lf 7084360458003596869660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 1044920334828765192) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 8560027918612425900046) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7896107270340352737310) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 891802896575283236) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011597586640) (lf 8781695096670051434518) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1677910037) (lf 1144019866924638272) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 7896071250339426730030) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130512371275055172) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 127554489745446) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 7527172407557188288576) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 8707908139066776682552) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 127557308317776) (lf 1335443)) (node (lf 1035927981061849222) (lf 9371846792941266337816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 139650862661696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 8707691939896383438856) (lf 1892455) (lf 1892455))) (node (node (lf 10537246859) (lf 3383707) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971431) (lf 9371846795140289593372) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 16845471756) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 6125057704176870785044) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525703317) (lf 783720904101576748) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1130512369261789222) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 8707691955289546227748) (lf 17114783975) (lf 17114783975))) (node (node (lf 237595) (lf 15033172035) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 139649654702126) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1153059506604736582) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 13153894448) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 7046897701) (lf 6715326497336932417564) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 6051198665889813790732) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215988393071165446) (lf 819744752580083736) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 7583703085) (lf 139648446742556) (lf 7583703085) (lf 7583703085)) (node (lf 999913480043151502) (lf 1130534357884059662) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856716849) (lf 127553281785876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 1144008874291871788) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 8265006130714777223212) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 138001057775664) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 9445795905419894161444) (lf 16443580601) (lf 16443580601))) (node (node (lf 4228112399) (lf 8264843990133075312664) (lf 4228112399) (lf 4228112399)) (node (lf 8523341879) (lf 8855401024664405458996) (lf 8523341879) (lf 8523341879)) (node (lf 8657838161) (lf 16846340214) (lf 8657838161) (lf 8657838161)) (node (lf 3195157) (lf 16375513136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 8264916049926136627228) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 7674737324360576057356) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026924173) (lf 783715955829489692) (lf 14026924173) (lf 14026924173)) (node (lf 64325255864357) (lf 7084369466302363254814) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 747680009770287126) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107217) (lf 1107967979624464406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782145171) (lf 12215148598) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 9372026947921477763116) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 140747891277872) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186097745982) (lf 8560118003799113007142) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6510092317) (lf 7379472332187444281368) (lf 6510092317) (lf 6510092317)) (node (lf 4362575929) (lf 109963377180726) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 6789077433839769534472) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490135177) (lf 3342701) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763674276) (lf 98966515908636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 1071941932593037320) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 1152999578522746894) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8265060166213724373022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 11006861348) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 91270471270436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410071) (lf 13422362691) (lf 3825410071) (lf 3825410071)) (node (lf 1564851) (lf 9371810776238875213870) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1044942876092203076) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 8707908129171172032550) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 7822338327135587500096) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181)) (node (lf 3473719) (lf 9076870042139403075640) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p28730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d28b0c05b0101423e0f8832b211d08860f88221038944be0f883210c82086a424c1f1225d147644d88488a37147428d441187f6104287bc06503e20cac87b507983e20c7c83c408f811e15ea897c641225d457e309915d8cbe19fa8adc6ab216945160c89144a2b312e42bd453f880a019c29f843c90ef164429246958e52452a262c89910ed109623b857a8253100c3078039084a108c2c881f1043a087c040865b0252131434a87450a4a1b9c2b88505094e028c01046958e761c142fb86950ce21bca262c32b032d1306260856b0989455e30385150e051ed644b87b491032244440515584c6180c246913aa2a706f40614805913e20141b95151879a1dfc1f947c790221f1a8a7c60b0cbe1b6c34145cf8b9e10aa8a6c11d0171452e0f89078a2931ca4199452b83160202293c5270ac214aa8a3c3a504f9451601a8080a2871cd41fa51418e52151a094c4030c1e108c21281130042095c05180c7025144fe2018424a26f1ee441551318b2606d2410c82111320154898482f86f20a9a3e1c8970f852096201803f226d1c5e41788250e2d44f623b84c2a277197433751398bd217ac0105137893e108a89ac159033544ce38c85f6912716cc3b6482590ba224a3ccc799104944c641490e0a25f0c8410f509b831a426a896c0d501d944ae25d80eca25318dc855512783e2087a892c3d9224716dc0e45121a0f620a286ac56b09411f162f686ac8a93101422d90d48a8f151c2b48548828f0fec02984430a5e10b43e281469037100c40d47c58f8a20b2216c62b0a5e10b288fc05901010cd631f805d08790cce199837f06691ee644887b8a23b003400481688f8b220c3e2430389d6431a17fc30306ee0bfa88dc5ad085e150288cc58b222f16942e2507980d241e288ac1530b621512889c11f0b261492888c5b30d361d92841c3d7210505c61cb8399165905b60b8801502d9429e39190a6a21f07bc01e8204a21b11dc25f488b81e604b240ec4f70f06172a344c58b0b891a1634485dd0d091fa644587e88fdb20743f6510b8c3a083228dc51b0af5442632f86ac83970dec1ba85ab0395441e06b802084430f441ea8220a20b03cc0b551038bb6177435651018f0e172a87dc56d097d414614d874d20a11f9e87d87e6913b185444e50ff81e604ca87ec5ad0af53ed67d98fb50d623ec287dc89b114143e60f890f78c82088287ac58d218d17362af85cca1e7169c2e285cd8ac612f22e5c5cd0abe172a878c58f218d203e4548373103a203a877c317112b228c3fec8950ff942161ea90848373068c0dc50ed87921ab2875c5ab0b8943a628186fea1cf07cc1298020a1cb0f241f650e3802e17da870c62f08570ff4215488d9106223286fc37b071a09f286ec1f10c7a17da86dc5a7097d436631e805b0439209e21484be8f4b209c44b87a4a1af015c25f484b912a212a86ac03908491bee2fb87510df615ea869c3b507cd434615c82111e95103e1fd840ea19f225c41349b7951a290c0ea89b69d33060c0be81891d31433602b805d097d432e1fd85ff089a103a864c4770945431e2d385c4a18b03cc09750c38b6e0f643b5486b87a221aa860c5910826128a85ec74f0b5e1cac3b441c9834a072224bc5a92179124e249854f092d42fe2bf85c0a17b1d3c3c090bb879a1daa09bcc19189a1dcc62841318262003409b43f783de00dc30d82f304150fd61fb837507e942e602184208f27142425885428f23001c3c98790a16f411c42f50b587ae1db2859c60f083d42c6308865aa15f07c410e50ab83e242aa856c1f10c860872855c31f043d42a61ad8748a14f0f4c3b350a58662151416485010269428e0f88637043942862c884a6a13f1c3c3a3509d85920cba84dc0f302dd1db63a7876c9007220c401421983e2086284cc40303de0114010449d8c2a1274213488f8b2215ea3dfc8990f7d1e663cc888ea12f187402284228fbf2174412479b8f361f7a049c1a9012542562c6847709ba128a849c4b1095e0ab2848c74f044218f4320876ca11f190410f508d83e20882845c0f302d141062c79040a1130eb40db412988f2024a08bc129022e0082091c113024600820dbc593036d421e2c88522a10b16d40d280db039541ce0d19072a1071d3c2d986ab0ed542060f88643044141fe1d383f2a0fb208c3d7c8910f5d41c60d190708f83220c3e04879912221e283dc899104141e6321821e909b227c42650778f962182429c89b0fcd214643388528f3b1e74428507590a6219c40050738b2a41c61d381b8a0df209442e87dc816f165405b47678e9e1d9a836c821113221ba835c1f91e1d227632f868091131b5c443c89d113e221a3cfc79f111141a61d283eca0cf0d74822506583e607d41c9506384a20a0a175c19505d6066a82ac3b320a91f2e44d87caa0c30e645a5505f902a1fde44d87f6a0bb13fc29a505b859209441d48392a0b30eac08e903ea0af06e40da83ab026541561638316a0a704940ce486b834a05440e4481b8c3210923d1c8a907ce1e3e3d1881a8bb31e3c43585d8a0a31d7c827c8a50feb222c3fa47ef913e1fba826c0f30041412e0d281ca8fa7227c3e95049914e1f6643387d8a08f227c44e504587460fb2821c89d113e204a05bc1a3016e41061d681b88f431e843e841b78346047c0db503f834606da81ec47b0979) (ReplayFast.packedGroup 6 0x1b7434247e1809e454a317cf2508be3cba109c2131ce90c6e1e583f284273bfc44c80510636026c21f862f21c220ac41887b90fc23c3414580c3042606f476642138426030a487c603010a00b4131809d20fa103a44cceff0136243c22f8f24842706ec44c82129c7f08bc7974bdb890e432a57bc5bf09b12b868d084d492233c9422d8f2290e70f4c1c9484586f206e23e3c5fb0d86192a303c615084d0c6e03f809a8277169c34441298b6e412a04dc09b00b604a4040803301d502fe0169190813739d477f809b0252455418d8ecd21c220c43f0862f00a202fc8c587c7060a04ec10944118c0e104204dc09b23323c923e3c7c715ee04f45ed47c7828204fc570409b813639c473b822f1ce5026e8aa831b01361f1c77e81bd1dfe013c870882b0f72030c09dc28b1e1902fe0de918b1399026e18d812922aa3cb402e8081004600e401980352316026c0278845037a2bdc488813b017e02140bb8e3e908b06f44e6409b9d9e3b247208e95010a122404d47bd8f7a21ca3cac7950181135e01c860f08450c6e0948f2d09ae0c6c73a44d7a33e00e48b0431b825246547969155063645b48cf80390c1e108c23f8ecd009e06f478680eb104a3bfc798828b0d96135c2df87411e6d135e06184d70f7a211218dd19f0072088602e8080828f0e9c81f41299cea051c82b812922aa01cc18d86370442449c1ad8f251d9a3c6c78681bd07c22bdc575852f07ea3b1639a8f348637455409490571e4a01447668eff1e1a06f4870828b22c5051e762915520ae016c075918922d606440f8803302ea13048c6863d224e0c1418d8ecd01fa42447928ea71e5e3cd40a38f22a3133c6c8c48f2e921f243c79751a3859603f282bc05d1106219c762cf2f1dfe243e1178f0c8f8f3b3c762822f1d8d04a6796919f1cea1f1c487819102513c760f880208443016c31b8220825303ac0198f2d22da183c2118f1b09824434318856f0252415a780c1f10c7a449c01082cf01f9243e3e380eb00664554796819722da183c89f84230b22463439f85248f8f03ac412803322aa3cb402e833510ce220c8c9843d0c3e1f1c0c8881b0e8d1f1e0ba87c6910b3c0478e47c79d4e3b3477f80f1037a3cbc0278f311e6a3ccc361865d06220a4c34781450f8e221204dc09b232102fe05f890f0f2b1ee43ca51a19086208a04dd07d0135467e44f805d10ce3c8c2268f2e8253016c094519d8b56071a74ace41035a3a528cdc61522cd206e28f881aa333017443351978c6213028cad0571e35462e2da81c68b9f173c2074f278db6196a78cd18b1e313bf67938efd045e3c2a8aad155001a0164448807922a9464e31d843ca2ab455402c8081031e3c6a78ecf1d1df608bc78451918912432a8c7c615084546362b48571097d462e78582451e4d46261228f0ca30f027c01051858b56412a8c1c77b0b9546062c781b4a2db3c942238f2ea2ab01647968081031603ac82b81f1211e220c260863d215e449c144869f0296424444f8e751e4a3c3479a80510c5610ac41587b90182020c01085e10cb609147975091a2de100c01080a308fa108c21084bf0c3215a429250579dfe08ac7864f019e0208cc1228ef8a0ab431c2d391769e033c3c1158f00937f18f4857489f9e4a1104791489b8f0a0fd244cc30502d91f062da83d92095001e3e08006912f28444e881d1137d22460b5816f07a216d482548838c8610f2433c6350879219686385a722d921760d1905684430694110485b83e2424224dc4030935216635a9154885b0ff421641fb83d607ea0d7c19f035d215e19d9054838306840e0421383da084a3adc74d0eb51d863a687608ebb1d343ae47598e9a1d623afc74d0ebd202e433880a9077219c432481190ce20ea3dec8110f791ea640887a88f6721743d94809913620223cbc89b0f2d20de44d883690ab227c42a47f9913e1fe23edc8830fb5210e44888428f5b22643d6478d912e1e322aec8590ab9215642a855c9017216c2ae480990ae15721b9c80906e5201e40583728f2f201c1b940078f2e001a3cac795000d1e363c68006a263068c898517f8b1e43aa19ac4050669442e0f7910aa1b307c486c50e98ea243a2888c74f2221438602a90e0a173100c85c517d879241a285dc74f21751276201849ca167100c85950ab80ca42aa820c63721611dae0d1904081fb069c07e46ff8ea21bfa12dc1f304b51d963a787648ed31d3c3b446698e9e1daa10dc1f1043506ce0d181b2836b068c0da420d83de0832105c1ef0415081e0f78206841307bc104442188061082213c403084d14363a98668887b101421e42d383ea0b4a204c4090a1908160f78204838f06940e341cd834a07320e2c1a50389108e2018422883f100c20f508f80ca423a8adc5b322b514fe31f853ea253019489450bd87a642f2861c74f218542060349080a12f100c84b449b8936108a8bdc38707020cba10ec0210bd208728bcc5010a810a1e0a4802085030a041bc8286a2ef158c261517583e2035410e480d8aba0dcc406885aa2e71ca42a25171807211a28b7c55f22db158c25f48258c2a209282dc3cf20b51f463e88373101b219c406421f80b607c486c863d053e0a8c10f516b80b621223f0c8110fc1087e10f916986360e4a8b3c477094d459632f903ca2c720ac3dc80c2828f03c40a350b58b5e)) (q (ReplayFast.packedGroup 6 0x201e3c28af9034226dc8d591b51432075c4ef89ed14060f0412783f522a20ce41af8a1f13f21d341ce82c70562084414ac373100e1ff43fa829494331e148da91ab15f206844db91ef169228645c08bdd027a0f0412783f522a20ce41af8c2d17661d341ce82c704221e5c3fd8312a46f0e9c8da52358f0a46d2919c77d2105154624a85510b8148c627080eaa45f0e9c1f85073815e41ca916c24f056a09b2915c5a90ef6171a914c4770941489e27680eca44b13b434f80d50985481623e9204a44719e433985f6a4430ee43ae521f868e434a87ac4f321e90d3e1e3834ea43b0354153521b8f0a46f24dbc9b715f148668ac8534a42f0eb405681b3021e046c03990e723b54856279858d0b89482605492088d57094406a86ab07ae0ab2909c76f23a548461a382c307cd483e0e88a9ca41b035482a520b8d1a1d7a904c0a10041481e3bd91d2a40b032404952038ad6129a900c615227d47fe0ec8c2a936f26dc0ec8c2b136e07448f68a9c936f26dc5fd4895912a1d728f7c78323dd47f60928524a3f7186421151f98c7a086a8fbc5a709d217128f6c3ad23d947d634f82a8a3e7141407e51f1844e3d2a066c215019a0a9a8f7c4fd0b9547b62c79152a3d30d8c1f651db815a476a14ac313037a0a528edc1b323da0a0a8e8c3cd0efa0e941b183f0936f26dc8e891e91856074c54e83a507da0e048ed80ad03661b4c8f6c27d023647ae30b820aa3d30d8c4db51e7874a46aa8f2c5010a85478e3c28c2ea3c330ac0e98a9ca3bf13b407751dd886e17da8edcc2b03a62a7408e91d6a3b3084418a51d7815a06ca8eac7852399474e27585caa3a326dc8e7c787239b0d8c1fa51cb824a0bf28e4c58b0605471e0308020a38b1a3444451058bbe44128e0c5a70b8d26de50e8175039e075c4db91c0a38719ec0588282a38330ac8df9153153946fe2c78a9ca37b0d7c1fa51bb879a2bae3be83f2939b019c845488991121d7a4dbc3a5075a26dc57581db03a22732575ca0d039e2baa8dcc5ab10d546de1638211100e1fd414b51b5878e0d641f8519187aa46428d9c38704fd46c62808520a35f0e0413f412b825640fa8d6d1590ec140462069010a3570f241f951a987920ab28d3c58f028d469638a875ca3431e1c8c4519f858e20128ccc39d0b0a025c8cac109035d46460689184a313162c2e3517581a20ab28b6c6370435458e01b8080a2b3214445351559d1a06f47785153815a06e289bc27d04aa19fa882c5ed0cfd41161e38351208943f60208204a1970f140e0875d02721c4c19850918c22081a838c58f20e141f610382050bb60024857505b8b1e06e282bc18b220941363088f35806e0822799cf2b08be05640404f2b88be466278cc05f209903d607a82d29dfb16a43b444118a2a1042269c06109a53b3e40287e504d93b2e371865a9d9300f41044ec58c36081a752c6310cb5126e30e849a99f3010467c4e95a15e416c8934e778082186c17b820a9ce7213c29842a3807e1082085c2a3021539c630e8045084d33fe1e390668ccf199c12d4cfb85e6082a24dc045227d118630784610935206e021881a893700fc24d44b7896e456267cc61115ef0bc410549bf8c12103a488c4610cb52206164833090db18dc1aa821a8f4b1e94038455d90961572416c61b041520a62af8544901b0ea48314803816212923f0c14d01f91ec6308820883c7140487e402b837a021412f802b009e06b404c87ab0f621ed43ed80bd056e078a3e1c5690b891efe89390af0416416c10447bd8c3a082a369c3a507da1a3e1c082828c5f1874104462b806e08122e8c11d0b9f0eac2dec595207d12ae3fd8316894b12942b184aa8b77190c8ba451f8cf61bc226cd0c908ee157c25e44d3854a26fa1a7c35707d900160028e7485b30f1c1f74259805a1224109c4d5108220fc83d90cf0b9d06fe32090ae82170a7c1c9409b84b217da044c5690ae2130a041c86f0c950016109800522d6020c028805b013610fc044863722523cd48578ecd0512042a044c0830112026a085c7e1226e10b2061c56f0af212fa044c0511e5a10a421f84691e5e1894215882b219e210c43687c71e6218540448f370d9a2bda044cf2d0c4a014421590cf10da1f1c798882b1102210c78686d10c9613542e8847f01123ccc32f86dd0cfd0226147868e800b020c79684290426016c04d843f231218dc78d90af000a3c341f084c101123cdc2e583f50da61a7c60b408980a21b8439a8f350c5610ac415884309b2134c365847f1e62021e305915c800b084c02d91890c6e449c18290af079e0a2404d84651e463c6c6808cff19fa33ec04180511e5a10a421f85bb0b7a3c341f0807f09820a7c28f8829105620b43df87b910061f8406180c11d9a06ec0eb81bf03a6000c0028089010e0c94882834f07263a9c1ca810b05b2144c406451f8b7e3cdc028842b0c563b120d8c51f084d05162f2867e8107026c488862f1e1a1ef467c8cf71e5a1b442ff821300b610fc738916b1e56188c325886f10da41ec3da87c3017e391c01984c10c7a436410f912705120c1418f8ecb009e06f405e808300060014865814508fe121c0bb8f291d4a09ec0d880b89ce3191c78c4e418cce023412d47bd9e5a084c04d86430da217fc02d843f048a3c6c83c916b1d9a42bc79a82890c461f843de864a9133) (ReplayFast.packedGroup 6 0x41e48b585451e552486302837b071a0a0c49082471b85248611c8d070c2208b412182071a5a35c431b890f86aa449a43fc0450072341c11c8c7a8c0b24441bd838d050618142b38039006a15e42548c9d04c6243c246887f199d243e01c8d7a813b021404e46058c0a03bc25980e490ff068c62a487d8472340a3efc48d121d19de1c48575109219da3cdc87d0fbe103a33bc6770dfd18161c683830c0a03541564605924218143cd8c5b2522091c85786371a051e6e3028921252208e411d90af0c6e31da302c9210c0a321c11d82231942428c64546058ace15e4488803909520dec1c68283124224f46a980390d6a181467a848d162e2d34146892b19d9181601c823b044618142468d7f21463462302c2230c0a00d435a865d0046068c52c866f169a21fc3cd8079125607ec4f08103198924f6685823b044624f2490c91106f60e341418579034e068c2b381a92132010425489211b0e32a466c848d04c631560d68a58927b34c48518dc69243159c2bc81a9034e42642548911006e008c1bd838d0506248462a822d191642bc31b82471941248635a8263124212343018859162e2d3443e828d0fbe103c4958c5f089e13b4690492ba15e18dc27686f0924331ac1168d19215e18dc1238d7e92230dec1c68283252624441bd838d0506069c1c181a91a8235246a98921055207c449e80209243354c49581a7035224846498dad1b9a0a34696821d83e208726d6c921125615e40d3856f0352122c24692891b5a12f414684051e3a3482944c1a7035213b4273928b0042178c49a842325114a2e201893725131ad46c34c939242069c0d48ca519521ad41468c8b03e20084201893709da324a6a9cd53251632926a4c5790ace35226a9c25f04c6341a6a0c37b071a0a0c2bc85671aa6323c6a08d4989c2129a488c37b071a0a0c2bc81a70ace06a49448d53191e4a346778d41094e12a4201802103e2343c2f585e30452353c37189109a8333bc13281a7035224ac245848d1a923504201802103e2178c687842308c64a5e1138c62a51b0dec1c6828325254a261bd838d05064a2494d8383251a0a9c9468579034e159c0d4929904c6248415c9293251e4a7401089350dc6129c94b529d8af215bc20289370dc612fa949c1a703524a4a94dd28906f60e34141928d0af2159c25984a7252e4a666458223045e321c3d88ca0a52f069c0d482631256324c24590991a424a561118f2ca52708240f785e1004124ae0d381a9125624b40104c93a526122c2438c92a527326c2468d78a5234a44111823918bd4a46676822d18b54a3e947823b045e33b2947cd03044634a2944c37b071a0a0c94681a7035234b4944802103de4a3a944c37b071a0a0c9468d2d25124a3e1118d06a51b15e40d38567035207c401084030bc212a49468ca5251e0824683528f8806360c2f0863d04be24b42448dab0476370c37182390cb6119c63d528d8ace15e420184a9251a098449e528d8bc2100c9468263125a12341048cf4a51b08246434921834e06a4490891f00414a2e1308c86a5131784104467785e6081a338c6710cee17da943c7530cca15ea942c15d02c60082941c59b0e9a067c2c18808841b0bdc106416587a216c40b281c8a50316642cd8c14a4ff0f440a881c4a4fb16c40a981c6a4f716c40a981c886d30f440b081c484df15c42b5854484d709bc1b4826aa4f3137c89e51ff9166076446651e3819e10e42604807878a201a3f9c7f315f2478c8ff8bfaa4ef1c8c1e992758b661da2939c11d05fd49c62af8563244949be6f78f39046a3c0a936c4e12191083630d820c8903155c2408518a4d716b421c84c6a4d30f5c157c7210b5e1da2155c2af07020aaa933c5ad029a1512932c11f226148e61d59238a4c7035434f82aca4c31de43909110a4bf1c848ad525d835e025407352578d3a495a8f0c72b23c1496e09c80bb0381496608f8522a4af0f5c33452558b1e4162929c8a30eb949461f390430eb9478e3f98af917ba478a907c0af0369478e9078bfa936f0f343c083f08fe71fcc4db836323c60fd2927c6410435493628480fca4971fbc3f2522f86c648ba924c5610a890fc61d1835d07e1491e0308218a48b0ad4127866d012e09b2921c24f04220a5a920d14b098148fe77a81bd1d2548f6346906aa3c30564198506b878a168c3af4c218b52171a5c2c2bf20d526de3f98af9136e412461091e106c60e9c8728b84a47711f40494c21a39a1df46105239823a06ca610d1e120e630c41e085a318422d2a8e2c4cf111130866158c210ee219b42678b80a0931e1c8e94ecf8792419a3e2c5e70f892f762c783029767093c7674b81856a47125a4c6fd01e9201e82481c08fe72be43f98787100d27e640287e504d1201e50e81d718551fce4db8af9100e27e450e81d716920e9c3f982b1057e0fcc1e48b8296932e045a447f395f228740eb89f9100e1fcc6148b818b1e47023f9caf9143a075c4fc83a7236a2ecc3f991c117b91fce1d381b9247202541a2813d0fe646ac8e08b80985b0d7c1f847f3877a093c10887f3185948e633680af184130b614b868b0d1a470461691518b6642ea3f9c7f10fe6214c3fe922d06ce0c4a5d9c1d70b1e30aa50fc0650431286630b820694071c8c3b44807900e0e9c4fcca1d15f2073c54e49df84220a561de81a10529))) (q (q (ReplayFast.packedGroup 6 0x30a302c56f0af231ea191c5790ade1814191805700b6017402c8cdd19c608bc64043238c0a069c0d28023006602043d98ca51956339c0b5816906462b02655ca592156336c671823b19d1329613c8cd8990333a463dc913098d2b062b7857508be1502302c605001200cc01148c7834e06a4463460598f6326c6408c7b027215bc2ba80810c0a03745608a5908be150c69280050446352a560c579034e15bc0d481f11581326e2bc856f219929669478a591a9d320663d85790ade185c10482791901259e4b38cae990343340114c7b88c6038c011807500b6017463d861704160bc46404c7ba1be31ec30586e918ff196c2f2c5e50d0131ee0d2928f0fe6353c6878c7b088631fa640c0e30046016c0708383071a0a9c0d18d25199e352c65a8c9d051606b40bb89ae98ff36441148cf698f733d41148d7e98ef186c67d4c6f888a10aa633c0bb097d318e0d381a91935317e01b828498b7074c5764c598c9641b405f4c579abe08b469d4c559aae08b46984bfd9a9e112c6a24be188c601744704b71834e06a40d287f300f601fc01081a3034a2dc447288ad03c223ca5b8cb71170f230c0e7890a96e3076c8ff4ac380d242b240bc7e9102d259e65c822f195524ae4958d0f048e34a2495c22d046a353a487cb8717fa0adc687821117c11a0e1218d14821b008c0048c630d06315c030890f06f60e3408682830f624a42086c90f00461a0c62b806300c2017c62f8c63071a0e0c1158c67122631fc154828d0e720432489c017003218c462d49118c1618c4793490f80461a0c62b806118be318c1178c76821b316462f8c6f0ade0e0c1c4857519020cdc2a5852f06222da2003c00702191a0e05d80e48cef182c32d4023804619dc30284630d0523de3f988e19af636cc2218d8c918f17842f1802088c7185401c846312211a0e4b38d4b158619dc341803711ee259c3028d4b118e19dc0d2807b0fe5231e9478913125642b2341c8f71a9606a40d38021045e178420287b312ce181433b8023071a0dec1c181a501c22dc434184fb09f201fc13e820b11c2243c1f688c7039e076c0ee8af0921f0bc448781ad1939243e4878cc496e308bc12287b3034a02043f98913041631542218d1916e2358262acd1d16e23592489c23b1226110c67b4b7186a6449a341c5ef0bc213ec2778682958707bc0f8928e91ef259c6d948e1871a069c0d183830352185c01b820b0f66008447b82b90586238447482a7208a449a4b3cc7b0c0b18144b384d301d52b060108405097d259e302838d070632f462a49139afe08ec67a48f1880a12f2464c35b02b23292302c6771a96008c1c6837b03460e0c2b381a511e2232413e891312ce0aa462a928f0c161814795845f0cb6445c37383f315860af452981d115812b0e2bc856712822dc45bc8c970996128c5b949679a9623244b349139192352c94789130046352c33b88c906f60e3413e928f0c0a182c0d281a30706159c62a8f2b08be0adc158865b222e1b9c1f98ac2992f069c0d48403007200824b3d28f1227008c32f837b071a232413e860b19ad23b62f88686919323c40d481a7213215e42b384a303de19dc01b802112ce232464e48cf919e23d40e78916919306a40d381ef006e008484c8d7b03460694244844111da244c4bc807f039e23224b3c4050cee0dec0d18383034a325c6ba848911da244c0d681cf03a23324464896703220fb264dc1ef006e0082478cd21193619dc6a581a70346159c2ba81a9045e088c1158da71e5a35a40f79099006e33e41fb80211af233346d785290a2a06b44784cd9806e4a4a66bc6db0d0132f685685bb055932a613e8684994b1ca41984c938e72151262dc60b071215d432f85f70e7e1ce437f46778cee03ba611c6db0cfd19de6a58c5b18f631dc611838d0cee0e0c25882ad045a42b46944c2398b631ec6118d909917090c6b64c2398b631ec63b81a5191635fc2228c229917352c0d381a9213221f263dc0230dd231ec21f84e1190f182c0a2865a98f706946114ac3967e295c0e98ac28f5715e42b784c68cef008c32f86df0f5619dc305868098d736342228d7a8cef008c3d58c5b1a9619dc63b420d8082083233bc65f045a08e41218d291a0635b40f8863d0c2e4a4c33b80110bed1eae0118c5b071a0dec13e87ab0dbe185c63581a9034e42640d284af08de1fca3d5c6310046197c36f837b071a09f430b87ab0cfd31ae0d481a7213210fc2578c6b1d4a31da635c43f18d611147528d9098d710fc7528d7e98b7352c1238c7298ab15e42b784bc9847139c3f94b478cbe4372463c1a3034a22c445a81d1118d2c5e27380ee94b333bc1148d0e93c3139c239493d848233ba3d2c7a5085924ae1c683832125012e026804b00923514687907919c5248612482411a7a2bdc67749118932108a43fc6e70cfd1f7648a81d112d51ece0d381a922711eae26d865a8f1b1d5c61146058af215bc31886350979040622087f281331ba432d40239a9624441bd838d050615e42b38605194a21fc2548d83124231ec01b8d53125601ec6ca8023197a03846d5848908822d1a011cd95006e341c30481eb006a335c1fd80230346021402881ad013201e43d587b3135a1e343ee810103f524ae3028911124231ec01b892b1a0d00ae0bb802a925715bc2ba8223046e08ec6968d711b86) (ReplayFast.packedGroup 6 0x491c7a14d258fd21f3a690c065215d34762cb857a9a33045409380209a2b18bc293485b90b601840944a2b84220d047a149d19456050c4e84d0f82220082685ca0717ce04fc5724d07859a1bfa3ccc799005d340e17d82fd133701041044933926224cc2fb49999332266c2fb4cfd8e4242d2286c47b0a1933ee165802099ef15c425e4cf58552339c1564cef807e11ca04dd06501360e4a676c3b707662b92674c03d0f61339e030912699bb0b341c94cd98726419412a85f691e3101c4784cd7807e109a669c01b02dd333e2d98764999b016c10c42e985d20e4a664c5b707b21db2662c6a70bed32f639191108e4f1c8c8ad471d87a20e4a095c3ab02551a660928526842f17dc34c8217065d0a161c382848d331c7439385f68d271a4c34c85f699730eac81f4cb589ca1bd2657c5ad098532ae217854697030f0c5c0488997c2485a12cc44104b11e9e3b988888a9f119c3d344818a9e1202652c3c324152fae23b8bea9943166482e4c9d87a6478264dc50924cd315e28092588b7701a42dd4c558b46315a4dfc3bf18a920162d38804911b16cc446487d8b1a21f2208c031137d00be0178410992f016482b4c93875a454a095c593025510b6308820a80a7014c2164c8f87964612645c3a7036d036e2da80da836318640d8462f808a18ba26bc46509ad220e0348882990301148854c7f879649ea63dc5ab0b8d31be84b882504f9315e1e2875c98ab167c8d244f18b1a13c42e140db87aa036c0e64bfd8e1e14925f5d19b09452f86056923896e302bc9324ac18e460cc252ccc9f193a15ea402c58d09ba170a187d0470ebe1d6c2aa830f100900a626185630b85001e0428029000d25b606980e692cf16d449ec0d3209522261dc868d05762222495c5b707b21da22b4c55f0ad2248638791fc922f05441e8832c92271a6c861490fa0961fca47bc2a9055a022c8e348f5875246cc17d488d8d4a1c7c3b2487d88ee137425348318e421d12274c4e90b8520ae39087648a37010c28d92008f7316540dc44df89be459a3dbc3d70d3a1d9a3d6c71f22651eae1ec85b721861da434b91328363010c0d847a98b2211dc0f147a78c6e13d432d479180b203cc0c5816e8d07136c88646739b1a35ec2208da08baf02c433f456f8c1631fa22bc6e90cfd0e0e305867e86470064871417983be07644d5410d83a626d2038c5ff081d013622b8499212d012e6db8025821a23d4495804b118e008c034810d11ea012c463802312560184012404b809624f46a7404b848e21f2012c8f50af215bc263865f021a0e242ba892b0c7a0c8c855804b048e08e46c88cb919d2340c1fe804d0c2e231c0118ca100320024012808521ba082c10482f105e6097466986ff02f203c4897828901821edc3dc87ad0f2220ac3d3809d0bae31bc038847f1afe10fc84b404b821a0c8c5fe8ce31a8a353c02582410c4a33bc2158617118e20c40118c8f0f5200240128071124205e46634323864609241238d3c8647322c6a7410d864615e42b7860b111a231c011810d070618cc339868300d201843d5865f0db619dc33f84db097d1eae44688c700460c8c08686730d06018403487aa8ce71ce41c1c673111a231c01180090c16082c191810d0706356c121822d1ae634dc489863706aa245a339c323111a231c086802300ca1a0c489802300ce15e42b7805f098d0e0e673867307120e0c31b83370ade18c43b6888d0c16231c011800904160c8c08686370d060bcc67c863118aa0e341c182a90c6a159c2ba86510e820d7c292920118ae31ac3ab890e8ce72234463802300121ec4305820b00320c8c08681ef0ade0e0c1c485750a8a23dc3a0891305e61da437f85f70ce619dc1aa891718aa315c3ab896700c6349411683111a8a14bc5f54967804610cc0354917871a0e0c03082ad043523de305888d118e008c004820b00320c8c08681ef071a0e0c1c4857506621a0c030821b055a197c2fb87070dfd1a0e47b86831a1d23de11682311a79231e01e88c6911b223447ac32318e5223667e82391a951ece9488d0f252e33ba381c88d0e051e663cc91568c0b05640cb43238f6601cc3d9805d00ae15e42b784c711ea1ecc36f8075064618c433b432391ea0e0c191837b07da1ecc0d281a300ea13ac3f9846300ba016c02b88f712ce245c30281bd02fe27444d581df1395245e6b68d650886358247acc9b0f65231e30b827904111ece1c1832306f60fb42b78567004600cc3d98081087e038c2e281a316e223a448b47b3804600cc46387b3194a15e40d3856f035223d401081f11582296247ac0230af215bc2028be101c612fa474c8e903a2076447a48e991d2074c4b648f7834e06a402c80230066329463d8a5903e2423c64b8021080a23dc2028059034e15bc2ba81a50a8205aa47bc1a500fe23da63dc059004600cc2bc81a70ade069463d816901023ccc2338be1097d31ee02c80230066231c3d985790ade2b0603f865b01c62f8436d84c2922f068c0d2890d11b6077c48b460599ba08ac67143238ade15d40d28323031e181456081f11092325c2a28c7b00fe220c47b4c7b8c6e318e1ad912695830c8c0c7856f0aea2b046318c931e55318e3028ac1080a318c52c4ac18c0a2b045f0c0dd00452b0630285790ade12fc07180228c0b0c8c0d280770fe6015c02e860517c2)) (q (ReplayFast.packedGroup 6 0x2d6a1cfd2f714962b1c5678ae5073e0afc1dd821119be4baa3ffc26921062e5c2d990bb127a2c3c1e083cd0ed21c4c34589f917da426419e82c723b21ffc3fa829716b22bfe1d283f2852f0ac414b49f9a4ee09a61348bc48dab1b54452426998a24c141d39313246e27e498283a7127a41cc8d58b6b15fe2b1c15f826895ff2e640d08bef25da2d6a134cac7159e2b9457f81f9073a490c127866d04d14bb61df82bf073a1d349765237a46e4c124fcc74d260a0e9c49e9073161e46ac0d083c5172e48dc5f682c713f24c4e05681b320fe0e0413e9311850601048f549f9a5de2d641ce82b1049e4b644fc5243857e1a349214297849e0a5a982cab9239a4c12987c1f9057e3a82986c1bd06254bae56392eb15c9492e3178a19221e1292134d24b04d14c2e56381cf13c54c261ac83f4a60f13847965305946224f40e78b10a6074b743fd4a87950e073c503493d8b6a0f2c49e5301858e4b72685d10f21fa06ca4e8c9d11a15315e2c98c56a5ff164c0dc4b0780ca423207cc0f90725274658389d0a13342645cb52fd81664bee08d81b2864f0f646e382af02dd03e619380f88dfb12ec259846885a707d400f801702d60cda07cc0f90dfa0b4a8cac39f0b0e465297cc219199a01940c952f7833e068452552f58ac2446a972c59502364b923d1c7a3137d0a668278298a5e71c3c8e552f182864afa3b0c3bf0ec14bbe0fc8b58a5db1a34975c24f236d4ba61498f54a5cf010413e52e5816a06d2960d2c117894b8e38d85070a814b8638d8725244546ce06c91b300414b7e28480fd071615ea37dc63f0df54b76127839d0f2d4b6e1d3831a8017002c00d813285b7214c3cb82db04d14b6661c8b5b0cda313296bc27d0cbe4b5630b867e9a930f4c6a452d3867e0c5a8cfc3bb233d4b461bb828285cf0b1c17351778abe45da37fc50b0dfd4b3e1df87610e2a050487750118e2a4042966c75105a20e4a3b0c59f0ec14b2e2178470a5931bdc25986eea5830cec5f747498e521d221b8c371058a4b028f4c3cb23d14b1e2ed86aca58b050495f52c3859e0cc242bc71510ad36861e98da097e318d42fb4b6b97e22dac1df8b9aa4eb1df43b442a187a61c8c3be927481230a8404852c1865e083c14b52bf877e1c5487789bea57b09f495dc61705394ae61289063256f09fc01ec03d08594ad638290e8853b00dc1054299853a0db414c52b38e5205648a48ac30a8d4ac6308828099cf18dc67352af8a024452956c6330e591ef602287bc87df0f241f752aba5562e8c1a58a06a5570d1419e89faa5534aa45d1834717a94aa619e8341175520b6141827f007a20b2953c03d00760be2952c39904d133163518cc484db0e6413652a387564a7a950d297006e0be2208c43f08214a7e08e8ec92471369e6d38bd5068a284293cc69f24f14a761198e04a537184430682fea48310bc6d9c5ad1b652c1e0a0813d160d421e92082aa8827104c843529983e607c415446d58f3e1b5294bc2f9251208223b0c7150ec1085e164870d0e0e085a949c11105f905860b0815b00414a4606d91e100ca0a9a66ec75119b94a3e01d803d05fd47868f082ac8ccf18f489340918122199a946c40d1f3d4a2e284857aa3bb130c260847b23b93b269448ec905f1280e1e98a02a5130be430d82fca4cf0f44197471d85921c7224ac811092949667c68f950d723e4265ec76f12251fbe3b78cbc861f0f0c3f7830ea42f017c0b451f1879a47c2133c24f04cd0a6e1e1868d05352fc61dd83c317e121ae2da886aa41708fc7a5520389ca35fa8ffc5730aca148a8f8c77f1a7546ce0a7918a9e1f46cc78791f11c1d47f6284854aa36746cc11a82411df147863549127054d0bb61c382ed04fd471e70a8f55044e3c5a8d9cde9045237d28d2c4271ce200fc13e519b8486091c1168f5e9bf308ac6fc516b81b2462a8b3c5070e361c1c6835157a446454e28685f6a2730b2419651338752049c05981b2a25f411c4df510ba1c631a41228c78a20f157c2b184c6a1c7319469f82491aa1437e21790cd8b5a12f285ac211068a3d0a856c38704f936b66d68e0499ef16b467b509984222fb2836c8a1137d3cce0a88f33122d415e7b28e05047a3c1a799c3310c8242bc03081c49e4f0ea40fe812705f13c768fc924f0ecd3a9615682a70c7a39ee02d91269b9b3ef47dc86b11f75371e391892a9b87167c65243158fde1fe414b8757062932d634d8cb49a831a6c6a04d958b5a0f4c3958d949b6f16548b34db3a31a150a6d7d24f2102086403285469b5b37cc1148e389b571de469d4da79b4e0d045034da786862fba6b6cd6d17dd3686395876c9b2b1a6c3b64d918b5a220a6c3c70f024a0bfa6c1c6390e590a161d4828505f135fe32c84709af318c42fb412987b204a26bac67b05011eae86186910f5533de67b854290b710bc23545b787b216dc42d4d739e8645b47c84d3b8d3634ea6b8c5b324f135b61088b98833305cc0cc4d69885e1302249c40d092535960fa8cfa9ac3054c06d4d5b891a3f6a6abc55f2405354e2be90589a9f1d4c12a839283ff0ea40ff870d05f50c3e18782969a970dfc1ba82fc850f053c1434d498ede1c8c93a412981b204a26a2c70d05fd35063bc90a69a7b05248f940d981b2441a69dc5b30cd134de28091129a63195c696c70d0e8d34a61a282111cf6) (ReplayFast.packedGroup 6 0xfb28edc2c72589472e27190c6a36f0b241a991caa2830b041f34fa186760f9a7cec3d70ecd335e0fc8f2c901f1d34127880f1949018603090a283830f140e048ed99ae130246dcfa108a2112c7ce4207840a081c00485db224d0226276808911b61d0447691df014e02bc91380d3097604ac23884211d221fca476c8db0e821cf427680890de2477c05680a7013e02bc46388ed01da033c8a0421d873608724f8c3bd13e134f60898d3c98f7162c63d431b874a0c6a37fc2d10dfd0e361c6804b0cd60dec14150cb8b46432a8cdc3bb236d23de94c88f6a2a70eb48ed42138882084a8a0d141075634646b28300a29b0efc5b250bb881a3da284cc23b04463dc27dec1a7259923a6992919a91b723a45ac8088916b034c07648b19162236c0ee88b49163074c0eb88b091d323a47de401b803602e27dec4ed01da032406780ef2132101404483ab014e02bc9938d650e761bc47de8ec881131e1427680ed01a60224086490d83ae243284cc4ed01de130406480cf01a61e14044909921761734476810d197234648a0c5e10bde1a1a84cc4ed01de130406780d50de2194c39d90a3213142ee057810ca1334a3c10493449f7b23b468c931e9d234cfc4e58e7d9c4a11347154e179c2e39e4748828d1cf9385e85d8fbd1e91006e00d812e9bfb07844594d8783b24262044c361011134560ac914081130224474c6e1269e489a44ac1250e1e34546c3451f8b7223a210ec3a1168502266fe808909da02c428f867b094a0a0432c819990a6126a044cdfd06c213b410e86e70cb2193432987350e76022406980d5019e42bc44a8e170331225632680d30ca61b9c3c284ed0b5a459c478915306f20eac28685f70ad34c5c98c41998e76196423b836110ce06642e68569112902268bb808901d248a449080ab227d08766fe836109da489c06a80cf019203bc0ce80ab043937f68a68be106c21e1427693610dce4d7432c864d0e7623d406980d5019e42bc84b87f31bfa05e29b0d14d06c213b407680d5019e0324077819d01520876088821d1be94d2609081fd05f145361b084ed01de03b4045819d024245326c3c3611b0d385e1649349213906660068121033115a6092856926aa12f2165c111059523a6474890d03be236a6fccdf91eae08b470b4df9848637e27a2ce091e8a08c47c44b0d8b3616742cc8b0ca6bb0ea437586e726c202249a184050c6a194c39a873b26b94d8637586e109814d7e2d68542a663019c21e4fe58c8617da7d4c03f0845335e657843c893f127c66b4e199c2e110c70c4fa19f4211147d44fdf9fbe11147f2532fa65e4cc29aecd0722af17dc12a9156a6b74cfc9a0ce25268238aa9acce0f1c12110c70553578bb610f29aac5710ac614929a9c47d097d4d461bf837505f54d0e0f79342a69f134c6fa534d9e1e0ba46a88c6521c708d46894f1d9e3a438a9a5c56d0aee12f29a4c3751a054d1e1d190e4a68b4c9499d4709859a1c22885c45120091c760d2871c9e3b442c12182471add37f62658f1c9beb37f46fa4f1d9e3a3dbc1168e28a67f4cfc805844520314d0e0f9827ea683110c713533f88961144801533d8b0215fc5ff533b9f1e383499cc23d1e194cde08e819ca66b185c343533389361292998cfb91c1a09247c751538c9a194c39d86e71a0607d41c39152859714241654e6984c2097c7344619a12e107c85c861905fd4cbe9978243048a38aa997ce1b048e3fc2306c60d0c220bea994d3290841225637384a10c1e44fa18cc3bf112a0c62996c3c707924202995c5830b0215fc55042ed87520bb2994c3ab024e00fc0d9519b9e1a3d241138e0c9bfb466c6fe822f048a37da6fed19b1bfa08ac70e53278756359417e82fb03de3462992d3251bf6088c6f65325847208b477f5323a1ee1502990c423001e17da98fd2a701714c76055802091db178c47647e18c2e3cd2165c2cb0fc143a60b680fc8e131c24874531b8b6633241ec853f039133661d48cd8a633242c0e988e4a62f07640ef88d6a62b160c2bf8aac9ab7356c7f54d0f8076343a62dc1d91483074c54c49cba02e407c2258e2882f305e462d8a8e82f307640ef8a44821b05e4086817913960774520417983c205e2086c1d702194c4e00780b8a60b185420f4cd78c2a335a177c0351a1e0202174c2ef05d121ce3a782c910e54bde0ca82f103354bae97592f7045209046fd52f79bda08d477f52eb9e5e38ac1138f769beb4bac7a18f4b049237d2975d2eb1c1e08cc70352eb846a08c47c852ab85964aaa29ec53d096d4aae08880fca54b11a430a8686a46f160460251d98756068c67dd06519f60e4a85dc28f05163dea7dec2931f791ee605787b8a133075c4614f1d9f5e38342278f9e99bf3eec669ce5304ca3c325f6c3bb23b12dae2c0857f18692d6627680ad01dd2c3e7c78e0d030e3aca57fc5990a61004e0098cd2950f164c6494a6f81a649f24fcc015001204d24f8c5a102860702429c4770162138485047e7a45a1f9c65242d7876a168c3b9874d05820e5c1278ca5114222a442992dd0f1e4a9416b83e68fff0f444b3439f81a61f02134cbc504d20f3483f8269079a2bfc13490830b6642ec49e83cd13f23c743ff87690d160abc8e6816d13a20e7c5438a6f039e27c2543c16d13a21c4c955839f25ee0f0454382c70422476466f87fb25ba)))) (q (q (q (ReplayFast.packedGroup 6 0x15c0268b6880af013401b8057085a1ef40e68df31b250cde0718282839b015c3de8037085a2db402d81cd052636020e6c4431b69015e5b680570ada01342bb84bf16da015c02c805b009a0e3c1be8d2301c633940e68443052618bc23182828527346c1178d42839b01345b6805700b6016469180e300321d4c2bb87510ada07bc0e68d1719d507362b687530aee1d440f781cd1a2e34aa0e6cce5070a0e3c15387530ea215b41c5857303de073465d8cb10c2217dc3198631066e152c6608a4b197d07363a9875103de06f40e6828b052635446ac86111af107361c2838f054e073469a8d50839b0e142b681cd0aca0df40dc8a3b1a6a328c63b81ad05e2335269ac56d0ea615dc3a881ef1a2d33962b2837d03720e141c782a70ada07346598d1f19ca32646a3828b037a28ec4e481ad02fe08bc6658d6719f2364a68bc6111a2e17da691c07316d9345e31884c698ef34ac1158d6e96db00dc026843f071e0df45b684030bc217a41048a9501c60a0c6f980991b692db61c7857718ee2db407180e1012531de01b843f01020e3c1c2838b0ae607bc0108b6d01c6038463b82ef01fa063c0a591e125f235346b5822b1a4d2db621f8037010201342b28573152a1ef4490849a952b35f46c784411b49013621f8db1009a31d443d803700ba0204202838f0aee0e141c5857303de2a5407184af01c20ab40498ac3004231dc17782cb01fa0cd40c784e109da425c5b64c77871e0df4102820b0c2e0a0a54ac43f1b62013463a887b152a10fc6d8804d18ea21ec0f7861d1fe921ee01b805d0102362c1c7837d070a07bc6c0862f0c3a1ef46138549212e2f8462a863b024a02c48e18d2b1b9233546518d5105520a0c14684631b521afc0d68a708e07362c0f7861d18aa1bee695822d1aa101360268d8b1b6236040f7861d18aa34ac21f849b212e1ef437d87031b951bee17986fa8e0715cc380887705e21bee1188d6e809b36c421f8453009a192412482351afa101421487530aee0e442b6856503de0114317861d0f7a309c84b849b04ba315437d82d50c7611fc2878d231a2e34e46998c77227634d443d86f90e0501366d88429087e35f43de849b0e1e01326d8cfe520ae36c28a1cc61045e319282bc1ef1feb31547f7cd4d045e349a7f2cdb108a2102c21f8a951fca017463a4fe59fca00dc63a4fe58bb610f4258861718ea373e202838f0aee0df40f780e30102024c1418021059608126d8cdb51b1707bc3088bf097b7009c5ed4c558ea61d442028fe48bfb121c61d404d8bf617f46e78db1009a366a403cc550b46201a5f8c7530ea210145f84d89891a103a691cd231a36347c0268d2e9ac736d42258c7494970c442978a4a96d331d46c784451af92a566be844d1b49292e1468b68912f043444b8a4b03aa073c54a4a4b95e2076c5254b6d871e0e14154838b065e362c68d8d631a86362418586bb051a2db26f9cd8f088635f2613c7530ea207bc201861d0bed30961308e4887df1e141af83ee88570e9c0d940018882121c301842b0002103a5dac6310dc2196a447c6330cb521661e692748f3716ac1e581c88d9311dc447452b80b200d429546c7a0ae08c41128df2800f03c400343e3844a3d5211ec7390e6a3fd20dfc48d005a1e6c42c412987c604a40df91430c1e182c30887390e621cd43638f8f057e0ae45a18b7d11ea0a0412892b9175e02c41ba8c05099a08f40718fef0d923faa11ec23d21262ed2363c3e3025206fc8a1860b0c221b1c15f8243046e2d0c14080b1180a133479680e31bd91b1e1f181bf2286182c30887390e621cd47868fc326763eec7df86c705be3ebc5d788f501c62d0c1328e52976b3f8c7ee84451c3507ee01881fa87c706fc16187351f861ce40df82c307c63e3a094d1430cae2fec39a87310e72195c30881bf02522ed41a382c3184e1dcc6124c2797be1c8c6184c258e721cd47cd4bb58e6a1cc439c86570c2206fc094834705862ed43bb8f9a976b0d1c5da8c310ee63fd25dacc2b068e1c849158c2b0b1646fc61281091d7230ac78d8c270b520c14977813902862be41ec81c88253178c2f092510ee630c43918bdf176a0d04390872305fe309c9938a1d0222048478d92ef028604a457c532782823c6c977cee3211e1e447ae82271c3549465da8ff505860d045ef87130e521c8c1648c2725de30c40ff859f069a0ee48309250a5df28749398a9d03be30ac8dc87f2a0570d1c1f34bc3a5de2f0a196c37506ee14fc441832c9cb31dd462941bf8e6a1cc439c86570ca6182c307914318364c9c30885e30bc218cc72c834706822f245f982ff26a249cc1648abb03fe40ac0c5913900b606fc17780c7038a4bfe0e88b12a057306c5ae82bd2675396660d9327185e3f7472c8e1b088a4bfc7f14e5998364c9c7fa8ff31fba39640398c3b205631343ba8c530e462fcc8938f5d0422420c5ce5327985e28cc037834d1c363f747f98e59187640ac0f08c4c9cb3121c2468fe701c639628a1c73922854c7e0fc834b1e114c660e98a62847b3cb4714823d1fcd4c5e2228f22a5ff14fc0cd52cd874e4bfa962d2c51bde387c1128dfea58b4b1411e82311e054b1678f82271ec14356121823d1e2140ae27990d49fdf3cb481582df1fdd48a602d90ae8d2b1a5444152278b1646c286ac58d21aa170a8efc3c706b2) (ReplayFast.packedGroup 6 0x1ef2041c64700021ef4001914280e3319463c8c550105015e31c934a809b243c43b402d921e1492001c06d071e0e441c28f1d048e4d32000c1ef000201c462a85f90006362c02b802d009a02746c08d51004e121c20786cb15c102760f7800100e231542fc914b0006362c02b806d005a0134361809d17b641ec43782471e3a0c846ae86230c95027602b82471a8501c602b80011b161bec11a82471a25000e00180011b16015c0f78d511aaa08d430b8c551a25000e0008d8b080a015c01684c914961d440f78247045a37146958d630426190c911400180ae00042a78057000235dc013806d005a1324525804d0ea61d440f786110006365c3018487081e208c43c807104ba02746cc86310bee11ac4bc409d8d6644ea038c0011aee00b40018d97090e015c013804d0c06103c40f861107f61d4c3a881ef21221ec400885f70c6e073468f8d9b04620bcc6b34057805a13245258001009a07bc02b86111b1635dc03880031b2e121c9a587530ea218c42fb8d791309000e0008d8b1aee184401684c9149601343a987510e9e07bc4638d63000632643738d990912367c6bc85f70c66193c3c68d9c80e3000402b8d8b1a8e00b42648a4b0d5e1b2c6b18d9680af015c0008d931a8e175401684c9269600b42648d8880af015c0388db4810708bc630407180e236e420287530ea207bc30b8c550bee18ec041407183de01c46c2861718aa0a4a038c621005a1ae402685ff0c9621bc83d80bf0aee15b42b2857319c9015e02b80711b6a35f47f7809d03de315430d8dbc813b07bc7f78c550c3615cc2b28521005a121c36184c9149636ec02685770ada15942b984d3037e14546688d4d196e1f7c52c809d03220bc465f910e837f2b0c34f8c32813b2bdc6a640839a6608bc6ac4071805a013463c8c6d0d86121c03887c710e2210c26a407198f2189c3118c61190601a44248f1c80af00b402b8c6d090e1acc345866b0992292c3788c3a80af00b4359868b0cd61324525804d1b6a17ec6a686f100ae121c0df807101ba327a038c68b071e0e141568ac317120a3c65640578d661a2c1c7838500ae03741568ac3045e346a02bc66b071e0df41418c950916098c5a6402d80023694016866b00ae020c04e8d9300e231e204ecd8b066e31c2041c0571b4a00b4000804d0ea61d442b2857303de020c6bb8d9307f6180c308809d19f2096466585291b3600bc28a881f039a26442fb41cd8c3e18c431986371b32367468f865d0df207b42ec409d8002359c00082431a8d020e02b8da51b16354411684631a55015e0008d8f00ae36942578dba80af369402b809d0106073212cc7510e210736632846321c502760008d46810700046a38071809a15b41c2845680af3694016866b00ae01c401b805d08ba03840e68dcf26ae0822038c24718e9015e000802d009a17ec6bb81bf1932091c0718c70805b000402682591aee365c30b8d4700ae364c2e98c71006e082c16a802d1b321aec1228d6707ee0bc46cd8083199500b62e98c710fc209744638c99005a015c6c98d47009a1b7c6b1847f00e2208c3d7809d1966134c2eac22f1a3d174e02b854f9b2613161238d4680af351c30b80570dd21314638822d1a3e136c82044c59a8e01341c7838508ce153c5b68d1f1b320aa41468b830d7a08ac6cf87411acd09666c58db5071e0e1412c804d0ada0e142628d13046a115c63244c5809a15b41c2822f048e318422bc45d08ad118e1c7838504b3424c56142138ea64cd2041c5ff005e1e6483d85d50105000600080c188c63692028c515132100066be8463149610a402687530aee1d442b6874f03de34e400086110c6217dc00887b10006014435680d5097d01461c7837d050601442438d7880a3355469a84d31a5e08b406e8c7c80071d4c61140019afa00042438489000637144638ca2800734e46be800109123162000c463149600046b180031b8a35443658c3a8007118c52580011ac634e46be8429009a348c2698821017e207c41190cf1086438426a86c31a5d000669c846304b200044638ca30c4a2084642400184b21abc69c8d7d009a319c6e28d511946000465d84d31a5608b406e8c788003180c02884d50426210441f8003098a41ec86787b5000203042e982b10cdd319e69c825918b3118c21485770ada12fc410c4d310423164689824701ba318262cc235045e03746324821992208bc6464625885215dc2b68c6684b31abc69c8d7d08c610a402685770ada096468b86251b8a34ac301882118ed18966be804d0c4909666be86af04b234e402686170c4a354462c8cbb09a634aa62ccd7d08c6292c2b28573045a08ac63c8d6f07ee243c6e5852919aa145461a46258c4a17fc62c425980a20962656ccbb196208bc6564d898aee15b468b4d798cb225e26b1c75325a934e62148463269534d62148d238aee43ea68bc4d3097d33ae318934a99cb36e44638a58998343749a54cbf815a04c263bc02d1b111c4630d8e7705e647fc3884af7848a35aa487c04115ed118e2738385009a259c3f9445781c2243a19bd04d039b0e3c1be833680af1d4c22b404d809a073461386370f7a10fc24d805708c633e45fecc751ad608c46934b6d8c623b2a525c5770aca128c46384a088c715942b98bfc809b118c02b804d1ac6364a231c04d00ae31d42258d8e839b)) (q (ReplayFast.packedGroup 6 0x99412f8fb28c6719b45c045e9871e17a2008c01103da26822f7cefb1e1208b46f542599e8608a47c840118bde0964008832391aa075c48e40118bde09640088323000d189e1ae83f485b30e8c16c46239e2e187e79d822f1e0d17be2768010863f034418f45e9800209fa0f2c07f01d900462f785e90c3e1ab400881e5210a07b44d084050806139c235846900fe188c312c3a721ca1d048d540118bde17a430f86ad210a0044003c0070fe5004620185e90bde187c356840509ce11ac03f908503da0042310c3a707d9187e0f6861f1341061e0c38e9a8c3f0e7c30f86210c4723540f0890c8c43187c3be83cd20fe22c230fc007073e1fcc202840308b9187648e81d912e9186e1e6877d245d180e1ec82ae8bff3d047ea82231f0d17ee38786988bf302b407545f3881a3e922f0c1f9057a3c22262c4c51fbe38722eac6590101174e27080ee8a9f37546eb82231ba50b661a882d887f30e8c1fc452987b249ea28fc595241d135616483d31581131670c844b08a23f62231cf131e0a08b46f8445d80fe139c235445780fe06721fcc2c906a20bf21fbc22d1c750fbe1e58c2c8723196437b431d80fe4cda178d0b70b8107b68f785a70bde17a4202840709d612fc18e80d523061ab20f2c0071301015611d82231eed01460f28fa6808b3eac78582651c9d00ae1c083ec803316ac2c785c6802322c4467400780a210fc2f485e1080a0064008808100560004105804506c2001c6c68fe30f7e08ac7b640078bc210fc2f480070cb613b421f801100320144040802b008a178410585e906c201542208001080a100c3398fe70f7e08ac7b740558bc200442f480010032100c6bd8fdd0f7e08ac7b44007808a00ac0008011003217a42f08405080623843df8007201608bc7b4400780a2004400c843f08060fbc1c880e101c600ac00085e10bd2101447087bf008a020410582d502ea0fe42218f771cd63a340f6805504563fc40c783f705e23bc48188ebf0a2a001a1f7c0110056000400c85e10bd2100c20288e10f7e011480c822f1ed901162028403008a087e10f8fa68133113480b40458bc210fc2f484050806196c7d384ed008900ae202802b1f4e10fc202802b1e4a004400c8051010217a42028019044608dc7b68c631fc500ae201802b0132087e7dc84431f3d02660158403043e011421f85e10bd2196c028840301c6026427a82811ca63e7c22e8fba843f10fc2f085e90056014410f80e30132337a10fc403008b3ebc2208f9e805710fc2f485e1043e00ac04c8462805701440088019087e100c1c880e101c602042f484571e5e39ac11182371eee3fc489390af031e49fc1ab82890056147c022421f80220064028843f010217a4202840307de1314470839101c6038414084571b6a3cbc11182371eee3fc489390af043e0d4c1ab802b075d13161f7843f0bc22db4231c0110032014421f80810bd2101420184630882227c26a822306b6449c7b444638bd200647968223046e3dbc6318fe687df100c22b83ef08c61314379874109aa110479682371fcd135679182371fb9131627683ee88df097c736446380a2100c378900b1e5e40b407184f504c20a04735845d891a24b21f7c40308ae014421f85e90bc2196c1c883ef01c60a0222bc443081f08ec79143ef9e5e40b481782610d6a24da1c8c391200a110c80f4391888e1104805405180a20e44207823907dd103e201840500a217842f4839118d62da400c80110f7e103c222822d1ed9103e201822d1ed10fbe028840508064c5c792439180a210142018f9f088a3e9a19bc5af0af501462f785e90bc217cc028840508064d02191c4050806196403f846e863f0f54825431d8b4e23c2179c5a70af50a4e1d183ee84b3101420385b501a612fa109c3a307e502fe6fc8f4480a300441918c7318ea38341098ded017e10b46fd8051048f08ac70d4051880638941798cf91c5e149c0288dda8427101471381f7046e4c9470d9127064242ac7188de30a8e14bc4cb41e7806633ba0f2cfc10a5e3b5a0e6c1d703a627020dfc31d22d1030602d9144817f07c42fb832300221efa024c0490f4902f61d391aa813b236c9ac4083a12e02c43174071a0ee1702022c1751d1a02148aa8ef1009e02f43dd87db03ca079c0d683e11d7e06447f8402b80b63a340158081006a01141ba81b2805739ac7dc923900f201c48a982051e5e08dc7f89145031e3afc0158ef080e30de412881b31a1606447978057846e3fc2022c05b1cd63a347dc8037006a3cbc75f81b3046e00ac1bc8ff11de20c7c8f0402d8cbe4b1c33f400180020302001c7bd0e1e126a000c001184e000c31f84c900ad000e0018071008a191c000909f0f79000e0388003000218742b2857307ee00b2038c0030992000430e84030ea61d442a48cc11fde0112026c715206d01160018001008a11946da4045800601c400087bd008a126c02684c90aee15b404e8125010502761be838b0e1e0bf2026c0010936425c001861d0ae60fdc0264083a1ae0202038c0010816116c43d40038002020c03880030e0600046138d930c6e351c1168d1e800701c404184c503de000430e8c550c8e000c038c001010618740f78c711b1601c2041c42909921d4c00084030ea218746608d4d0002309c041809d045a349a04ec429099233ac63c40038006) (ReplayFast.packedGroup 6 0x212439d82dd00fe475432d42dd801e007c0968ec103de061445d82dd05c23cf2619c2311df1308e70382271e852e8675d8ec305be3aaa3eecf4704523ec2012c1f303ea0e949a180250725153e5d0854e8ad315a43ee88f297432e8408488f8974304cc471895103a6077c481893d1295263611c82231c0125f662c88ba929b25340f081dd11c9253647981db12d5153e0f7894d0a9e376a4a6c1f11d5d153e1138ea6826707c4007801f03de2e845df8c2302663154619881d11a2469c4c6897d169a2534037854e931b308c4c6497d820e25f40378dda98b304244564c55801e005c5f8808098672e845df8bf10bd6178c0f8800f002e07bc32d808125d5309e6138e1b030a376a613c18903063ae2611cbbf1843169c8d04bf189f24402477c10311dd2f6e0f88017003e07d40b5926702dd2efe5ee8bbf12e2076c47c4b6d96da269a5dfcba111a12ec62f885e3016e0eb433f934297432e845d84b89a3de17ac2f181f103de2e2403f865b04b12e260ce8303001e007c5c44bb1a39e25c25d0c1f1001e007c4a98ba1237246444af89450606162c2c7898d026a23e408482111d5d2e8648c83030b1e074447c4b898b16163c09a4b838bd6178c0f881ef04b23c247a1865b044e01fc7034b818b4a48525b6c77313452da63bd860294b31c5452c4b4d820a041c4714b47867a0d1c4ab4b2f82b24522596c5a709c6170a52cc2c725a521c602f806722dd1b76000838f0bd209f436e88708d0716b421786828b531dec2d48721147248ac2e5856114b12ca6069918a964b03cc81f4b2387aa271a590c2b321a52bde0628006952b0e9c2c7905b152a40fa570c50902ba1512560c5a70a8e151425785610b852a563cd8991191d297e217935e8f5f094415390630f5e09f252cc4af0a811da62d48781079a1da2525c40d091d28e62d78764938f16ac8c28007039126862c78c20861b13e42e542778d4a1a84024427184e209dc1c94309861a0c247a9407d9dbe0c2c768407780fa01dc0104997a31a446a4c8c08b0076001a4c2d04b13030dd40dc49798cbe18ec02449758772167c8d6853a926f12946408f2c882b1c8c85440b5882a02d4251492d89fe1664299491d829605543e347178b6611ec35084c28a5f014c2978716800f001c78c490f800e4c82486c00719b123de003915691e3001c6b248e1800e33ea46dc00723b123560038d0e85df001c17748cf800e34620b0c00702c122c600391b2850f001c143489f800e4b82444c00722d5085e003821690f7001c6624879800e4772349c0070d25036600380d88137001c04d47ab800e1eaa438c00711ed1eb600387ac9087001c911482b800e4a12091c007024519c60038670822f001c08b47df800e48223edc00711111ea60038f008bef001c8734049800e17da010c0070041009e0138445009119362d7882a8aef00e402e845b087a15243d484228adb00e4210438387061f7c2b6800119e60914678456d87061f7c2b6823b1a7d15b611f838287172eec596866d17910e0e1c187df1a9a00041c58c69046e31721c5c0010472090c679438390861f7c6e0800106fa0e2c1c184dd8e760bea1c1cdc10fbe210c1c1873b06fa15942b984dd0c1e00e426b913f0a4a062c3dc888a89bb001c1c2837d07da1d4443d80010ea60e3c2bb85650e9e13743c586e70dd6194c326827f094221c429585f70fb640fc00e931289bb159418143839b821f7c43d838506fa0fb42b685650e9e0e2c2b9873510f20cc42a2878b0b8a227c6a6838317622e845d487151b7d0e0e4588bbf00020e3c1be84dd05820e0c13f8b28916315cc39d85650a4200041c7837d0e9e13741c1827f1162038c3ed48b196422c8c5978b2720222c921c1c7530705227e27984d6910b00d402c80f302de4464099487b8e7600046b58d0105be36f243cc5730ada151479585770dc21bac25e48719646248c5f88a948fb700043ed8cf1192209946aa486f8c6e39ea424c6e70d01210e3ef80011a0a35bc11b8d50908307b49858a5e907f4b7440a483999e208a468947df8fbe3532407cd010476203a411c7370a891f6e00088230fb63422411c26104be329a410c001071e0df413e88250bd1203e1118d2a8fbf1f7c4078db4903f00041c7857706fa15942518ca8901f000411d8d008fbf1d046e047db84c6322228dc0011a2633c41138c64894f129c28d90c8825304a432d426b83f209aa3e3c00701464c723dfc007014e461a3ddce991bb205dc6ef47b5857a0b0c5a647af800e185c5a3461d8c3a1ebc73284871cb91ebe245848d200918768108e6d091240320f6c1ed147207744e341ed83a6075c4d64011872e4842003c1ed13420044003861c8f4b034493f44c7909620e2203c0d107aa094415640118b6a0042202c3d522e900460088405080e034c263445d89a2100e1788ca4864716c418f4007864624f4202840308ba001a191c1ed064626823ccc67f05010d461e383508f1b166c65247119cfe4ba47e94703815a09f2327c4fb0c9d1bee27684c086a30d4444046e98dd23c4478f82431bdd1ba63748e1f04723e4a374d0d5046e384236fd2c50e823cfc71d82391fa10c8e49e83228d3336b411382411f0509664428259046e08ec1118f5e84b30964112920a8ce70f0c407466f81aa0aaa327c6590de9192e1d3834e8c7f))) (q (q (ReplayFast.packedGroup 6 0x2b862c58b2c8c130d6c59745e98b622b8226ac35509a907ee30481fa8383168c0e0429d8c220a721b8c37d0bd10b6e1ce82da862b0efc18a436b86d60dc2187c74d061d0b5e0d082d6842f0f3c10b48798b5a21e247bc69311ed31b61dd924298d304ac99442e980020ba2619c36125e51d261ad87488f571de43d54bb188ee13846574b698a02297a57bc5ad24f1237e1e6877d055d1e268918af70f810b4e0fa81f105a515e62bc8c3303e207cc5d8878906ea0e941d691f518d122e647188ac8f1307cc0f7827d015a1b7463488e323de15a236ec00f003e1e248d583c90dba2da23c4c8df23aa22e40ee81cf128624043c4831a976315e461985d7176207c40f98375074a4874634c8df1282077c4bd894298cf02c46ba45798af230ca632c37512cd15e62bc82b712e115e61d293430cd6012c6318c650dce07c40f981f503de15e41c983e904b131960f78c6303e2003c00b91d50c461964040932498c70e942eb4c6183e607d43a783cd072525164b882b712891c0e1d687029867008c49382c3056e24d448f88e311fe47bc498c1d912612f6e4bd8970970f0f348764b6d96da25c22ebc5f10bc607cc0f7827d0bae4d0a459c2c725e122b65c388b31159153e007801f0a9d188e0f8862311ae3d541148fca91af088c11d8f82915b235c0ea88ac970f2e1c4724939927225344614bbf83e207bc2f78223047237da012c0250045153e09a854e925f07c40f9892e96d30f240124b4d8ae212d42a04b47968e252c1a08948958307c40f78e451c9608947264997885e265a4ccc35b25651b5636a906a925f0f5c49749878792479c8be8849004925f60fa81ef07520be2169c2d306b60cba48bc1f103ea0d6c48b48f992f626740ef88f892f725f44bd490f8b4a005c00f8b690eca05a456045c3a492170a27bc5f10bd6178c2fa858b2362248c27b890e92fb23e40e8891907ba2efc1b0897d0b4a07bc93d815324fa4d440cd89870e5e151c2a28561096243aa4c3c0e10b9522ce0ed81d1116525f64be88f903a20e7c48c497d92fa261c1a688d0930f25f44c388f89327034c4c6c4eb20a9261e4c381d11231261e8dc895f8682257a4bec3dd177e23e42f885eb0bea25ec1b081d11326269c48c91b9232247bc396895f128a1ab44d187150d1a3ffa4bdc8f903b623424a7c1f106aa2f6c199493f85c6254a49cc94d115a077c4664839834a20e2497c69d0551248e2d285c291c707c40f983d511c523ce2cd875e91df1d34127868d061d232e3ba89a690731d3c1ec906486130c244be88ca86132d34477894e804720e41af83f500460dd441c81f503de0d7c17d81f10e76096203ec8f3061201f476a430986220c247a148f39f320c2476f43e383e207bc78b83e31f3520e601183cb1232008c1e68839134d22ee0f881ef056208440fc8ef89073008c1e4894510721d3445d48eb83f20ac478b48bb8342008c1e383b112a624e4980895e907322842d18133107223440eb899c916f25740eb88be907347348ea876f194a268a3e8c7d12331008e011837d07e620e401188498e82203a41cc02306fa0fb2407c1f103de15e441c8d508af307c40f7880e87d722dc49c42dd86be0fb2011c2dd109222ec01183a3074e0fac2bc866b026631844cc86f710ef003c00b84fb010115e645d802307d64732011c9391176212416e866b0bc6003c0f9801703ea00741c983f30aea159c0d18579004602e407184a106be23ac39e88f300fe21dc89f48f383de068c4758017034a007c1ac816911a223cc1308cc302ee336a479ccc702ee338a475c00f003e064409645ff83e207bc2ff48bb90920fb41d383f50f0a0fd40f781f104b217ac2f1865b0f0e01fc46888f903ba267245bc9a30cda261a424c849117622da46ecc331bd122ee1d383a3117647344a988f90206234245dc00f003e4734096893903e207bc4a981f91d423a7c1168dd2916f0fcc424c1f103e607d40f788490f660e4a424c3eb074e0e8c3b781f103ea07bc12c81330efa1cd41978849033604e445b892311ba2494498893f03a60cf416388ff257e31fc49748b783e207bc4a9895f03f20cf42f74849801e007c0968c2711a10b76025906505ba22dc1f585f10bc607c40f7825910924b1245bd1cd116d118e231898d1ea2089c70948b7874604cc00f83a7001e0e8c09688b7117623ac4a888cd11e607e40818c6691d707c40f781f31e1e0ac447c81d303ba22cc45c88e381a20a9a45dc3a3074e22dc00f800f025a07bc4cc86591176254446688f312f607e4081806f1ba522ee0f788bb03f2238c47588ad00de37b2471c1d303ba24f445948bb9176238a16ec04b20ca0e9c1d182dd07d6318c630c00f002e04cc8e680810cb226664cc8c6111c5266645b801f001e04b42f885eb0bc617d40f78c65119a23cc4cc8103261d22de45b88dc98c7012c83283a3074e0b741f58c6318d2237409991cd116f24c40ee88b698d738fc77f4c6783e207bc6334c6983e2003c00f81ef026647340968c65119a23cc0fc810318cf3a8474f822f1d51319646881dd11f1188e0f881ef0c45318e1f583a70746238c09991cd18c3254445dc1dd117531760f881ef1e723dfc1118fc498b31cd419742dd85ba0fd462ac5f10bc607c40f7825910923c7c7b082231f250b760f881ef04b20fd42f885eb0bc6) (ReplayFast.packedGroup 6 0x960f881ef02d6096400c85f10bc600941828023191a4d0c058887e860b0c1401281f103de05ac12c80190bd6178c0f9801712962e2439d896b061a01fc5da865b12c61b9c375827f124e07e479684cb12ca11dc47680dd01a6137a186c1f103de1ecc2f78bfd08c641945a382df079e251446e4305804a07c40f7816b04b200640fa84dc804b0dd41be802512e105ae1b0816a85eb07c4868416b85a600643b7816b009625c2169c01910920c120b5c0190e8205ac4a580190e7a0b4c0f881ef1e1e0bd40c7830d05c61cdc1ad8ef91d8e3c541888956861b07c40f78f131ea208a47e4430580320fa401242d3803207c40f7819105a505ae00c81f103de05ac169c7411e1d05ae0c7813302d5089e0d981b506ea157c0e4416b965224c2025c2bd0af1006600c91cd05a605ac00c8023074a4d0c335804b18c232340078017003e07bc182899d236a0c3404080e3044e037418d81690796490400243cb83e20152186c2d303e207bc992430580322efc1fa801885a700641fa801906c6006401183a5191a07c40f981ef05a63c3c40780e3004a0c6c38185d7078e1b742e58305061308447a44305916e241a17ac1f103de3a8475682291d690b4e0b5801900460e949a1866b009631841698bbf13390b4e00c8227004607cc0f78703002e07c428d80250796007c1e3816900460e949a18c8d001e1cfc39c865906be209409685270612153c656895a844f003c00b85d482d7006401183a52686097464681f103e607bc2bc8623238e1c0c2eb80dd0dba1b6c388401992e2006415e83e50af100be00781f3002e00743a783d711b500660b58019005e3f0c182872105a604cc1b0890e805f089c0178b6d1f85089e0b5836105e900be0b5802f03e2005c0f782271e1e188c8a2881d1195089e0b58019005e07c40078017003e07bc39f8659228a471c46585a509e213dc097858f09d105ae0f881ef07c6096411381f103de09641f180190bd6178c93089a3061a196a00cc52f00323f0c1b0813306090066297801902d600bc7c78b47023a474c2b4452f82d600bc0f8800f002e07bc29783e304b20c9c2f780810cb217fc4d14327917e0c9c4ab452f805e17ac2f181f1001e005c00f81ef1f860c142ff91451e1e196c3ca852f23ed17fe007801f165a2b84297c58f025d0c1601781f1002e07bc46589a322221ce47878cb5228905ae00c802f03e2005c00f81ef060a0b4c399816b0e6204cc4658f550c460f8c8e38ee10e7e1ce48a2845f0bfe3f5c21f8fad0c5a1be4297473183e207bc1aa894f04b244e439893508e670b4c0f881ef06b60f8c12c822791962db432c85eb0bc647bc32d4019844e0f8c651802f001e007c2d58ca7231200640974327868a230a113c2271f8644945b691ef1195089e0178017003e0634193822706aa0bd609988cb1f85089e00f8017005e0634193800f21360d942d882f51f862db446584f1003213dc097402f83e2005c00f81ef1f8600bc11389a311960b4c3998375055e05cc0b7892b1072063c39c8f0e907307c40f782590e620bfc5a38f09127e3ac2399c2d3002e007c41c926102e5089e0178017003e04cc113836106aa05a400c8bda844f04cc0178fc303e2005c00f81f503de096417c82ff12fa0dd41d58731065e25ec77e8b6d044e13c42d585a502e5089e007801d01722394560402f83de07c401782591f86089c39988bb195e268a45dc1f103de00bc12c8f0f001e005c45d4227805e07bc0f88f0f04b2003c00b8227117704cc1b0830d0101089e0f7802f1f8607cc4d188cb125e0b4c1138953224a24642b4870311a225044ab88bb124d23460ec890111fe22ec4ae422783e207bc12c81f505aa0c0446883ab129900be7e181f103de3acc7868f491dae089c1128e0d1f1e32c439f843f08ca117c7df8f9f1f4e00bc39c8fc0927f07bc17f893f03e23d441128f9691a323441b08952996317ac2f1865b0e7247bc657d111119532b60f88ead1d6e0c4474b4c8987864142466c8cd191132a627780ee994f269c4b84ca39196244c4d142d387a60b4a646c1f303de451c011491583e207bc93789151efe089c71a4915848208a46ff48cd991a24546448d8703aa233264fc3ab0f71269e099925512f50a6e127829a85a742f43918dc705a526764d3899c9347268c4ce4c99815e16542da8c9581a62612648c4e1015e36da646cd871bf932264858d8712d5250e5ee878a8d8f1b1c7b28f21044e3882480c90103b2250a472c92711ca025c4b24931923207644ce48ff926223fa43ecf7d1e6e089c71946998d3236b478382351e75137e43e84df0b2a15a24d1c9710eee268a45fc341069a22fa465c8cb1339269e4d387711345308e34d8d70977f0d7c09948cb919625c22f7c1f103de17bc5df8c22990b18bc02085268f2b162c8fb4329a3f2493c3b243258dea197c37b408586520c941c9404f809e02143ca4c83859e493207bc0350a56008407b854498fb0a74826861103de3cac31a845f0cb6459c47b45038a061b224c0c1c7038a157c4c04053801a00240b7402f80a644840174c79806e458263bc1a70fbe0e3263ac775142931ce3de84a497631a2c5d8463f8c7e394210bc355042d31c65f09152969b15ac5a64271800209c205ac59501690fbe1d183ee965f0cfc8ed49238b16248a3c6c7710f19)) (q (ReplayFast.packedGroup 6 0x10041fe854c8bd30bbc610898e8b0b13cc875454f8e9a167c2a744c78b0a124426385188b8f211c28c44f18b4a13c42c785c70abb1e1c177c2ef12e513c6177897309e226a43c091d289e343d42ae82ef0bd225cc27885f1927a246a278c74d0b4613c445087d5078a168c2d284eb0606172c2b0876f0eba41ac389868b0a8a496c82a45e9833e0684473893d11b1157647d85891311153e20083fd0be1078e3e084bb263506a623b81e30a0206a40d3854f02ae10e48f2454f805e007420e852285df0bbc87a898885df47bc17789a48a9b13c4739430f8aba1462177c2ef17ba153a17ad22d061e1f92177c62911f6246c177862d0a9a146c4bf84cd05ea47b449d42f5a10a251c33687a7073e26a2177c91b0c5223ec2c785ab106a20f482387ed05de24ec3368399192a24ec04a922d210a251a177c58f075a1dac052903f01660bd4177894707620f644d487730d1a370c3ad89950e2601242f481ca8c5b146c4bf84cd07f60ffc24784910cda02543b5893a8c53246c1cf89a9210a076c3ff8b290272251c469868d02a618a44ca45ff873e246a2a7c1d111f5146e2a7891b0bfe180428d8b290ffe04e44c9868b135218a620083fd12ea1c544b045ff932a13e406985fe8c4701fc0a991150e6e066a300c4f9230517fe21788648beb0b241a98c9c883710bc9af8cf71b66141c28486e10dfa04bc20d80d88be313c442785328bdf11f42348471007201222f5c40107fa1c5429d45e38b1e17122ecc7212235175e03f81948a9f169c2a7851a8bab1cac2a3457980fe039a2b4c77b0e42446c2b08b2c8a9f074447d858f09f21712297c1d50a3a0fec200898f12e614640e780ff234e23ea28dcbf112e5015602a8c6a89ef3fec71c82311f0513c61ff8401101113a636c888720d5137e031886689bb0aa4422809288c739a431f43eb821e0aa21f4c05d08be45120b0c5ab02c207221f2c49926090f8e1cc914087af38541188f548797010421640f7875a06e2007c00f01ed0c9e0078c768623003c3c4430d801e264203bc00f00ed0c16007891c8603003c4bc4277801e09da17ac00f16450bbe00789c685a7003c54a42a9801e1efa143c00f0f8d001e007800684e3003c47b4217801e23520fac00f05dd07ce00788ce82c3003c0b041f1801e22c20f7c00f050d07a6007889e8397003c44441c3801e085a0b5c00f10f504ce0078878825f003c34940d9801e0362091c00f0f55045e00787ac8097003c4214049801e20aa017c00f0245009600786708047003c08b4021801e1f7a00fc00f009100760078020803309c4104401787ae0f4c10d400f802e003c01183550265005e012800f00460b4c3ff88cc801f009401182d3003200743c1800f128a238c466400f804600643a081f103de3c3c00e802510ee005c007808100460b4c00c87830e6e007c46680d31652265c448401d804600941698365003a0ea42eb401d803a006401180250e8200bc0b58017001e07bc0f8804b1e1e020448f8935124a0bd41088f4f0d72139c7a3401d8032008c017873704ba00746648017004a003c0f7801900461d040f8804b1e1e020416985f10bc61a043c581c30b5613e42e2858d07d5007600c8023004a0b4c097801d0e8200bc0b583db0ef623320e1c1f103de317478882291e99007600c8023004a0b4c3a0880f06ca003c0f98017003a236c456801900460b4c3a0802f101e1cdc0d28cc920ca072c3c5412f804a003c00b801900460b4c3a0880f06ca07cc00e812f11b62f6c49c412f8032008c01282d30e8207bc0f8800f00963c3c070802f0e6e1cf41b2801f03ea0dd418081e91992070c3c5868922fe04ba0f4c02305a600944568bdd119905ae0f882ab02d64a62025c0190ede012c2bc416b87aa0dd401182d3004a233445685f10bc607cc0f787030f7219fc1f5905b01ba2452017c01900460b4c3b781e90af20aa4471802f02d507a600c802305a607a4154802f805e250c47c402f804600941698365005e22e2154c017004a003c00c802305a61d0440783650be217ac0f9801d0d5a1dec3b188db127107a602585f10bd605ac471839f0d5905ae012802305a6230c4ab80190e8207c400b801f03de05a4485813d1d8e3b441148ed88097008c16980190ede012a011c02500321dbc0f881ef04b205ac370802303d20c9c7c785790097012c15f896e83d300640f881ef04b205ac37081e90be217ac0fa832f079e0f4c3564023803207c40f7825902d61b842f885eb00461df44c386ac82d707a4012801903e207cc0fa830505520cbc0b58f8f064e008c3c28c62860b07c40f7825900321cec012935102660c140b58f8f061a0c9c1e888cc861b00641ba80230f0a175a182c1f103de096400c873b26a204cc01283c907aa23320f4c1f103de096439a801882d700643b78579128a09740114025803207c40fa81ef02d609640f4837518b20c144af8024860b00643b78025009605ac7c741e9803207c40f7816b04b207d426e81ef03e607c40b5825900320c14373827f0dc21bac357876f004a012c2f885eb0bc607a42fa8735134e1cec32c8953068e31547c68f971e123e547a18f990c0207e4314865d0df222ac49489330bb2132c43a913a860b00643b78025009607c40f7816b04b207d45c189a70e760d1c1a082fb12a2252448b81d91205) (ReplayFast.packedGroup 6 0x3ee41198f488c533d547e582291e2d04a6392812889ef13dc3148e21046a3d920a2c5db0289210e8818bb4907b3ed441c90250d7640a241cc6b50d8a409a41ad137050120ce2c08a228def1ce437b482ba4024322414d2870d5910ee21d80590a8d203e1158e04848f091c6fd47ed8ac21e044e685408fbf0a0c30b827c8f131f14356867d0f11029600e80a501251f5684087350c6e2c1c2a347c78f8e1ddc72c47c7983e1dc460d47bf97a22f3c2068bcc8f671c34329874a81af13948b880d68f5b3acc28a8f9e8f571de4301441b8886401206bc4e5085e16b420d804901ae4d4a3cdc1a725151e56238846b0c1e109a3c4c25505050bbe21790df10b60bbc238405f80be422a0b3c16702be00723bfc77f18ad1e062b088288eff47ec69b467d8cfa19d400f44a9a3d612a2314c62909ed1cbe397873705f91dae0ff890c8ed30ee41e1914c8ec7058c02485f7012512de25b935e8403080414046518ca2195c00f475b886e1c942a347018ac6024a283c507223502ce0ab8700814b0294059473f8afe160457d473d8fe6134485f4733867a0b1c398c21106251c6e280859112411c4626590be8e03053400e46f9962a1bae3b88b128dcf10d423546dd946e1a5e3b88a328d27166c3c684d1216e42fa20dc4e508350a6615c868d05321e32338d0b70f1902ce059801c8cbb42145bb463f875a4bf2316c36322f912a63de84a88c53092494e45ff94da084454245f1823602cc215406d81fa0072027c06d009d17ae383870d025d17a6810930520091726517856b83ba2aca2aec78525b509c63bc82708a9f0f343be8c2c8a9b1dc462441618b1e416c81f803b07a2058404591848a930e9c57545378efa4732298c787100914be32c886684e3444434d8719111a012c13886530dd9146e1e4878520fd143e1028ec5190910061af934687ff0aa497d420384063512177c60f04ed01b603682ef03ba077c20083ff0a1e146c29788c512ee166c941884f1652034c93f8a6f027225a42f589588a5f24f428dc06d05de074c48d450f80da0bbc0e985fe89e31c9438d801e89bb16d406984e12279131e1ac889a835316440d44491885e11dc26d90cc816b165427781a308ee16b434180b50af6032406785090039104e280868308ee104c18690c088ab13ec238430f98ca06da0e5c11d059648e4154815700e60652047c5b10a02164c0d181c7209626140248385011d06b61d691d6828f16c406c81c708aa2612036c14700da0bbc46981d70be1051e03682ef12e60784469406d85de01b40a38771092225cc8ea89a4828f124403682ef11f606b44ca81470236043c187891b02a6072a187c147023e03fc2cd874d03420c3c4c741478b361d3420083ff12e631fc0a3891b0ac615f42ca81a1078a262440488a110c21d7c2e0868b0992132c86f897e89230bbc47d81ad03b2265448d822782a649ec93e837f06ea1244113903f014e158407e80d88923046c08780d888ab027c02443fd879a1dfc83f406d835a26a4036899511be25ca036c06d133e07642ff43ef8a12057408a91a286231a5c32641ad91f606b41888c8b036e49941bb8375014e027c1f7806d133e115448d43fb8296055415443ef9a7a03640f781c4862306b418883ef00da0fec5b5899e87f701b41fd840107fa124407f811b021e246c4cf898f01b20dbc28c87c112c2211c4d4884d0e2a2bfa24bc0d91301124648d8497014e027c248449798ca06ca248c1ef16510fbe0d6831107f610041fe83ff03421684177849707de263c4c484c70856025426e85330a9e213c4d488370922133c31f44dd8286192c4b044c781fe0c3c3a6861b1351125e2bf858113050fbe22a82ee862306b4036859516e241cc05781b90a3e4b941bb8375133e1154188436fa4fe0da4062801c8623166407f83fb08020ff448d898f12e60c442bf851913520fbc423874d06de213438987150a66258409c835b066111560ec8972861f0fec20083ff0afe0c3a1fcc1ef224906b60d688d280470da41e88593038a412c0ad856b05521374011436981960da21b7c59908020ff457f854d0f3a0dbc92943ef8eea26a2011c02322610bbe036899e835b01b40d6899e83c701749ab8548835b06b40f081e285a71e141f741e3923624f44b941ad80da075c4cf406d835a01b42ae867105de17a40f188fd0b1e41c40a3809501fe18a41fd840107fe131a0f1c1ad0aba268447d41ad89e2265403681ad135216842f4858705de143c1fd840107fa1da43898531109e147429788d30a3226dc0848954835b246c03689a905de323c2f483fd0f3604e42d585870a360fec20084970ed2078c3898537109e147428c84b30aba19c42f4850f0a360fec1fe85c9200216340d682a31cbd01b617785e907f610043a686930b3e0b4c0cf85870c5a211c036854f0a9a146428b81390e2a03fc08487010f3624241fc890480db146c0dd87f305a61a4c2cf874d0bd2161c0cf81cf0c5a211c41981ab0ce20bbc1fd840107fa11542a7854d0a3201b409c81430e2603fc32e836303250b4e2ae88050dba1a4c33882ef07f60ffc4c488fb20e20b4c04a891b0922068431688348dbb15742be91c08d2713c44ca467185de1e1c26485ca8cbb0bbc2f488af118204241a888bc8c7f47c44d2462d88020ffc3a6859f10a918a6402898a8a9b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0409c89bf0e2a2cbc45188a714ee1e7441d8539194217042148a91099612fc38785010cb211c43c8935490bb075c024885d074e1e1428d921b246a41fc96d838111aa342c4868b1515ce2cbc56d490d959a2b144758ad490bb075c0ee80490f0a486c1fa835910b9242e068929090bb217449e8a51147a2cbc51f485d927a2922011c3690046056c154885d01ca00d40da49098ffe2f6223dc0cf08f5241e3ff8a80920b13445fb404980de288c0eb804900de0c8c58049038ee230ea301c76f0c0604da343c68716c123ee3368c1a80df0124842806f11f62752146cd0b120101be0ec88fb142a01241e4806f11f60a3431083a706be23e43428d0b13ca28cc4ff884312030afc0fc8f1088f701d4076406f83b223ec50a806f00921e1423d406f809201bc086927119251a1e3ba8b4288f716b434f84ed244a1bd4379847b0ca61a1a47fc3ad015a418c33f83ad04a202b43ef470384a21c0a408c69f01aa204247dc1e103ae23ea47ecaf50eea2c5247dcaf500920f2447383a720fe18843c2835f0e8223e4685868503ae2c4c41c8f31205a08ec7dd48f984a22352174c0ad05d123360eb86f8916f2afc3b88aba902313b484347e381d603b401980b880df0f2412892628093012446f806e8dd7133c2a887eb24590a5e1dd829680df012449e806e852f084414b406f8dd601bc51146eb80de075c580406f809224f403789f300de1a5e0eb8ad080df1bac51b86eb00de1a5c3758811099e1e3434688a50f3e22dc4f28811099e1bac3f1806f150e2332408c06f14661bae024893d0dd623da2a8c581107620442a848f783ae2c52476c2b921691bae0eb806f0dd6166c2c088ed099e100a476c1d700de2c4a3f1c049064b0a5449e8314852b24f4473406f80de012414a83a70aba1f8c3c2921b07e627a41c088d513ae0c9468581f913da132c2768f2c8fc7075c0378ad0852b0a544d781d3127a272214ac1dd03ae24f451d406f809224f4024878507ea0d6419c921b00de1f8c83f838111aa275451b874d13ca282c4ff824f05620844163839d05291f8e037831593aa0a360e989c280df01243c283f506b20ce490d81d711ce41fc1c083b111aa0c943f984cb051a01bc58a824b95ce2b6c5648211058e093c15881f9062a1f8c125428d962a16042cd85c110be411c146875e91cf075c472c1dd149d1d662cd82f10eb1238e5cf8771173923763368aba91b741fc1c0921b11a9236649e89d4864b13ec19248d5874e02b438193110855234e1e1874d260122ae1d291de864b10bc32c8391064a4a9243cc8791ee1221631e8d2080d701ac010487984563fa2421c66d13c920e63368ac88a8319b459b428d8d1613b437a91e31f6e428c146414790f21502024c049028e078451147258eee30ea2f7c6e1108510ee392843a814b17dc05245b1834e4b7a1ffc00d07fd006630b8018809311fc02443018f8a0c022a7c6cb10710a6e15a829a8a071d4428140d7877e035a09bc7c7026d078e22d81e286231de418844e58746153a174d17d04a20f241c683a505d1105e0c5888481af050452c40298b4e00a2024c1470092132c0f08a1d00921324265814703be078426781d9082e035c4ea44179436270409789d2828f3014024814709962fea0a3c8c10092132406b841703ba1394267814689cb04bc54b4147951e04be2d880d3165221dc4c2815d014e051a06bc42f0cb2480c09784e501ae11a445586152591140650681dd151913962d8842f0cb212fc2f79240882f283c2678a12825f14042d6842f09ca196488d92e308d2105c278812f207923462c1858114d1233e2738d68918b05740b182a8917b093c3e848b78cda22da1c8c4fb0721012645e81e103b2275445e81e113e6231445e81e1073e034c4b38b29011e0dd41c0815d02c60aa491d81b3009200d407384ed0dba28dc466c59b145228cc465c671217d231645e81e103be270a461c399164122f645e88c1942a22fe0eb8af4917b28541cf81650b72034c4b38b2906ea0e041d8815d02c622f445f82a9246e48140dc81b3009200d402080e709da1e2c60f859b0b82217c823875f0d16441c840887c917f22ec50a48bd9652058c0ae896707020dd406988bb05521f1c90281b309da012401a80e69177077454c40c381861c944cb408f8b2616c404780a713090fbe2d883ef1176029c04f80d90092071a45dc5b107de049c24b804901b21c023e8c3a1033e0b1c3e848b989ce437a093c3ab024e06ca45bc2b50dad22c60eb8aec8e03412c1c08701130920a68b3870d003d0c06881830081af196406b9202901f4204414935e851b0a347ba43d787ae3e6c7b2822d1c410f5e1eb8243101d22be4cc8dae915b16bc85e83288fbb1f7479648ab8072109a414d0812645030e21780c310511916392864484ff425c637827e905310bc2d68d6910ee4634414489f8ea2012c1b8489b8166297a32fc65f0c621b6c35647dda1321f72448c18f031a011c05942e985d209f22eacac31b5e05642ea43378e9e0cda444c60b2561221e1c380fd0bed08ce1198f4690ff16bc6d0487b9f1a3fa41178f5a835316b40d445078b5a3684395850704ed21e687b854290ef10bc8b748758d6a408a0afc15f190508a64fe81d715b1015602a8f0d1e9208a47dc4867a56e0a0a424ce0d1f1e08c47a448459f1e) (ReplayFast.packedGroup 6 0x107620e84a2816b16b405781a308ee138405a84a68ec71334525471f87321c7a3abc7a500f21d8a1b9c2c70e9a466c1b987570ffa2fb23dbc25118e1171e12885c6892f02b406c8497029e02923d3d04300211216067801c83cb139c0f24483890612143d347a592ce2ca41c08149029e07bc01092048f470ee43d1479d86b60fec0cd47639652034c0a4814f0deb00840724007800e066a36cd265023e0fec0cb45c78f4a0f54485458980e600722bcc1d11571124e0e88b1086530ca4515447b89ce11ea1b6c3d3213a2204442876c84db0b043e787cb0fd22054136836d07c511d6266849282230444090801c87bf139c2bc425384a648121b3c52f0de905760ae904914610bd659480d310e245dc8c9916e82bb28c48f7815c837306f4741415d9446057450a41638c921b620aeca3105ea1edc8f68163138216248f689c1033e16ac1cf8b2901a613ac3ff815d146a04e43448a090b8e28b43a68a270b3e1c544df84ff1142228c404879d08ea209c29d416385ea28c43db839f02c628c48c889f282c71edc3ff8a0b02ba171c3ff8b29146e06e4517415d92ce0e041ba84eb01a62ca48c8911702c605742b1917700421d8c0168c5f01cd06e609c8dc311521e3c0dc836707be4afa0dcc2bb0372434a3dbca1523da27540e889c285eb28c43db8a33144628548c889e513e6210c1cc82c1049e0e7c51b868d0ffe259c505837510ba171c17a485d812a025c82d89c28e3f1c7c916482d86f22c923dbca31142a27540e88bdd13850b5e33682d68e3f205c461469d8d3a1edc38f8cf48fdf1de450147dd82da3b823b4ca0b0e2a28ba398c58b0a4906e61a08a0a822b0eac65c8115055206e207bc3ef01ed1c9619d89b285db0bb441645f988e618d423545c7946e28cc3b98a148abb1c9460245358a6a0e7c169455983c222c22a6c54d14f2041c550454d820604145db42d3802630f42cd82d30026012448181e103ba075c2a68c0115da2a3c3ff8bcf137e2cbc0a0871511462e943ce812b20ba2ffa2a6c93d0a6b075c0098b008a0326fc0a0850085a70b4c0098c3c85a70b4c26980130eea075c3b78c0525b62c02169c1e100260b4c61e440391461e7482e42d389a6100c00981d705a62c02201c0130092075c29a854d080615745d24403965e100c2ae8bce8a9b012400981d70a6a2bb456983a7165e477c57145359802157457e440388063012269c01303ba2a92169c2d31809004e0f0801284971ddc624401b8076006a114d085173d004e269824b002608a42dc839f026d134e49e824b91ce092c45f822907231dbc1e6907e868b49dc573424b8026092a18dc84f0a69092e466822880cf1534625401384521dbc009891300cd049e163834480cf004c09383fd0452012442e87ef02da019c2df84ed1dd904fe88884ed0d3616cc81e81170ca61bd2093c01323e20432033c141027e2b7a009c0490636092c1c8812709a6307c609812b181a2f640a0871519421e7445187610d16034c2768b2922ee13040098cb900ce07ca202c1410e2a4172093c4d3024e0c6c125839104520124940868718262ebc60f839d0e9a2f640a0833f01ae0b1c1df87150ff620043fe92cf10a21a2c29a855911a60dcc5be824d0809134e3ff824a872308a43b792da852b41d482e424b824e0c6c125875f0451092e114876f00920e9c14a91b502da486c1d3876f236a02f483f83f50762342c19c81d715a2092c56e8acb15d207e415881411d8d092e0eb874d04962b9c56d8ac902fa035c16382b119c24c0a18dc8e7127a22ea093c2290ede1cc418d85bf03ba012454c8c13075a02b454380f7036630345d780ff024e307c27f858117f61da420685c6824f02b43b784fb0cb20e4432785f901de134c95d87dc81ef0eb405680f7024e06cc64981150abe036448747698ff2035c48447318452239c398875f83ae23f2398c76f11b508a60f0822884e313b4138429583ae2c2a114c29503ae08a438ec39f15e90a56114854905290d161dd83448cbb0e948dd4549879a15222fbc3a50efa46d2114c1e1045103de05683ad226603dc0d983690aca04542fb871c868b0d1439845018e2a4862201c3a724690a3603290a2845308a460f893d11ed08a63af85010b0201242cd822911f20a3448384cf0806170442f90470f1a26fc3b4440388061972483cbf3182226fc38a8b2f0282228c5d6879d02564174605428d8b36160414684cf10ba075c2e08adf225e217a47cc2290ffe22fa135c2bf04d521760eb8aee851b075c57942298ebe14040eb885d127a166c2c080490452133c14685c110be411c47c428d809208a41d38403159a4394174835f158a20e4342828d15a9100e267859b0b02100a114cbf3161226fc38a8b2f0282228c114879d02563284581485d90ba1d7a47cc9bf15cd0ba617488f890bb0e9c8ef475f91ce1d7c49e8c1e8ebf1d7c2cc88e70a02160449e81dd152e133c2e0885f208e26fc4834769a10a2d923afc049052a0774549450190ba140460f45398d1645da280c90d009221742808c132502034c27687ff210a259c594876906ea04e429c903f0f2203b229cd17722de1a2c214875f11461e745ec87150a71243e0e3879101c9008e1e8904b038a157c011490d90ba22fa280c04910ba4a040ee8a9b03ba2a4c08685810b6a034c27687ff1652)) (q (ReplayFast.packedGroup 6 0xa6c2e8871b03a616741848a6114ca296c91e88a71076001c39e43098ba2074c00384e10fe626644578abf09222fcc158830889230ad434684d109d2191c55d8a8909a219241088f70875f240c61e429b89c2189a0f6d20501650736165811d2472027c05382a9016601cc0c94163811206c434b80d902c6486c0eb88df0db9058e90d81d7009241cc0e988df138a0734346923d114a1e7c0f689bb075e1fcc268816283db075c024907303a6237c4e281cd247a229c41d87d9114a1fd42ce83a30e7a012427085ad20e607340eb81d3138a1a0c248842f0176032414d81c103da04e4058878901de18e48fe8760811306c434b80d910622c041ae82cb0746022446f871b000e1a4c3f9436987860da447946938df22c4c58a86931609232e2688a51148e166c4654627816203bc129858980f21622044c62707da0e04044807900e600741439204924f115c277807f0dd603b4472c30d033520c60d880d9009241cc38cc8e513a914be0ec88fc897b076458040258ef213d423b8c230d3616cc888888d019e12f438c852f004a1bb2415c595192202bc41547b389ea02c437589248d23459c3bc8721062219343488829003e194c3a144db8ef21eca1b6c64d06da20c20d8c1b101b22c2c0ec8c12850b01e400e41b181b206c414281d909b6247e0ef8a4e89b7072c024428583b2077c64f8a4e8363036457a84db0092074c0e58a98818716b41b082cb22ce10bc27380c300fe247c23880cf10b606c432880211ce24594142491f885e139c061807f08d6033c0648e7102220bfa26dc0d915ea074c26d42ef8bb2139c2b882ee923b02c41404905899e2412471c0b103911a5e5b185518d2e03642a846eb80fe32a22a8c6eb09ca0d845cf8ad103a629cc2e8811d0856486c5f081cb11022e2c04a8b9d11c62c7c5ca8b6f0cda133c4df8551114d220616483ab023a48e41fd888085df01fc17747b386c20c44418864d0ee31a444144745a0ce0dfc1ae83a3253d001e03f835d08ae1a0c09080c9000d1bae56881d916f91a5e4f980d90d2d16d664f889683e316643b881f105e226fa0f8c4cf122e2dca06cc1f101b224f45be441393fa004c5dc40d9927a03640f88bae881309643158df481b30e7c06c436d8e1a09da0b1c2b902c5054e1aa872306d903660f88153127a03f41b0849701b22a6c60e891d122e104c60383a1012e19b43e386ea81b3125c2dc878b092e03649408361123e03f40d285b90e8a034c2da89671652247448b837f06ea0e140a489270f66132445892a7017211f426187c508123472493c4970f8d1ece99e87b305e21e344df8bd68f670f0c6088c0109ba2cf23acc3c3152e295c54785eb8ee2137615a892a892f0d8407e80d30b6a259c2768b29123a245c1bf837511624a9c05c8ec908fa062c26180890f6617ac681415383e2125c49e84dd142e31d426e8153142d1c0638a875889bb0b4c26dcc9f1531125e0f881dd127a2852209c93d16890ebe26d841316d107f634584dc81230ebc04841f1924e07f40ef8a7f029f034c2da896716520dd40a4814f05520ffc38081f0835b06b4649863f021e158c24b48b192ce0e04594896d240a22c2493c39f03fa24a4493492b8b361a3433691c49253077c0fe8c9914fd249e16989fe924b02c433d933318cd248603f8d7e8e8b22541d48744923f0f4416483531e6507f61cf81fc92371ddc519420382460d84101426787320acc13347698f1a2fcc4df8ab083fb246c0fe877501ee077c55f41fd923607f43b4491d8752259c3d2837f269107f61d489670f4a0dfc09081fd06c20be248dc1e103be246c3ba8abf01fa28da48dc1df0ed203f455f81df12361da248bca6f122d246e07e80d9112a2acc556886b1652246c544491781a616d45948149029e24723b4c1e1146e077c0f0815393860fbc0958a29145e1ffc5948a0b0ed204e448b40fda0b248e4053809f01f9036606c812101b2054c03c8194923b13848868287227a0f7c8c9491b8272246638a8917937e45646504915856e0d043d1474b8eea2f2a3a2c3610e1e30cc8db874b0e8a0b34956488b89ea02c433d8c7318cd00ee445803b006a03921ecd073121a1a147884091834a1d3c1ec90c312561f0404891248633168c0a18715063112ae16383bb25ba12aa487c4fb08e524361d38d0a921713d4925406d80f2064403646ef9432424437744a7894e3c24323862b20fa37d2483cf2d143224da281c8530a0619f244ec4770b22428444e90c891f3052c96148f789c2481424280e68af315e458840b58b2a02d207cc00d001205ca048c09101f11c5e3bc8717022e4442473ce7d1c51233656381f915ad1d8603d80750039101620291590ec11e463c88b28917f22fc16182b7172d22fe5bc82b9182d22ee004812c8dcf01cc27d86e682ab05540a580208a9716b4059854a842f01940cd41c980fe2c5a0e3d05f07cd036693e82cb01b103f60f785610abe07240e3837f0196036410b80fc916301e40f744058b3e1012442c4fb01d9220695081928cdf1a7c3374369a09e0a5a14ac2cf022647ca0e2cf55249e3f5a06bc59f01ae1c540a0829482b713d41e88369038a056c0754871a21e18ac072485d98da413c91e4827878a050c38a90ef0ec120261ad91348fd30e8492247cf856a2eca0adc15b050d129e7c890911e11) (ReplayFast.packedGroup 6 0x424187908502a22a22114c1f104520a240a88bf483e307c41b783d103be04241878a6f14b90dbe48b81f10776166c23a83bf021212040cf81df210a125446988a10eba1c4c957836e892b29bc5ca448183e204241878a6f15650eee0f883bb14de2d5a1ddc10903e20eec2408229092a475460f4481821207c40ef83bb861e29bc55a41f182120c3c0f88a6303be24f45a141f1890226fc450874d02120c3c0f8828901b20b1c1dd839d25ba0ec40cf84c923aa2a62264c109061e07c41dd828901b20b1c24089bf11421d3496e819f073a0ec448b893d0eb112065b08109061e07c4240849523aa077c60f4495851203641ce82c70776245c0ef893d0b06067c6038c1d012e19b426787e90f9e1fac2ad849489030c3c55f41f1a10a245c4688a7303be07c48ea8b7c83e3077c842893d03e105461ad815087a32d5463f8b4284cf0e5c13341f196fe07c45bd4109829e04221b7cc1306de30da0a8c3d102a104261cf81090902077c264893d14de3022264c48103be0424264893d033e072c5d390850ffe2dd45e884e920d9132649e8c0e890304245578a6f1552120449e8a908903072c53d8a5b073a42143ff8a6b15060ec6159826786761e8a084c9172656099c0ef893d02110dbe5ca8b550786475426e8c488213072c084836f0e9a1204842896714de1ffc1d88c01167a2ddc45e8bd2890303646b08ba886df04245378c148213067c2cc84ff183e1d3423a81090ffe2ca409c8919179e2cc48cc87c90f9a1f2c42a884b10c212042e04267927a1ffc842891708ea4cac133896714de2ca41d88a9314ba2a14536813906760b1c46188130ff217fc189426788ea1664069896716520ec409c836f0b6a1f9442f85c1099222c404a891914aa299c54081f904cd16d62969047109a26fc479892d14ce1a2c21486fb0ed10dbe2cc8aa714ca2a2c54d8a750676230c4098819109a20ec49685c10e2210a426484cf153e248455e415182a2066c7998079059e0dba274cb3b11a62f421aec2b7057a294a0e5c1cb0b0615fc2c0835d0d4e327c1ae85b50b72225c16a84e88d4f14d44dc812b144116d616a85b506bb22543d881cb8d4e0d7429a81cb13aa1a9c16a85b5a10a10921aec2d50d4e10941ae85b9210a16d2055c0ab09de01ec07346a785aa11d438d9239014e027c353483196262bd433682c11fa11a9e08e83ab06c21a9c99b47459626133c580471b83960d74351c91f15e91a4e06a80e48a671c6c2e0435d85aa0d74274c40108490e8629a89d486bb1d1416a847509ca0d740e582d51d9e475444a855101862b245898a4f162a1a4c2cc824f056a0e841e184dd194a1a343f98c891602228422b807f09de02ec3e580ff24b911d684280d88397075c0ec88810396285218ec3610639072e44e9239012a41642af811d0256220464f83ab106207646068b43180a0d4c053809f17b20d840e58c130f5e11d460d87790d464a5c97c88f100e613a223ac4ff0b3a06ec267866d0b82217c43087d3109a20dc4f8853308ea02ec21487f309ce45ba44ecc5b11031394418c1d903ae20c450a8881025620c40ec8c0d110220c444e81cb06a607645ec8829182522760ec8c1e9103316c418c2d507460d7c440874507460b541af883111034394212483183a6225455682d51d9e030c67f81d31512074c4148abe875f069c28283ae9053050c48c47b19aa64c523d7cc1302862f6238dc85f208e1b1e5738b15137e2c2a353c07311e24a82351c77924ad0d4e1a988808c833644912416b86c2459c3908cfd0d4e1a8c0b588290c534a6c3a344558cb201fc217845488f3452c314912684af107421340c78e363032049c257018e11e405180928c5319042a3461f8c521b1c30f478997f61dd4618473d957e1dd454c471b8eea310a37bcc75146d1b1e46b86288d8b1cdc37b468388924062313c47108e6452c31788e887ab0f5494844f78c1a340a274c4f70f621b1a248cdcd09221ad435d902c892340cc362902e880f03441ea81a504a20ea420380b119ba1eba212c0c30d2e0364274921b0922074c21289c309d2109427286dd0c4e1a0c8398599106617042678a328d07139436e885f208e1a0c6e18a328d07139451b4627a0e6288a0f9c1f3036513a621284910987076450a449193aa10960eb8719084a139483982d2884b07840eb85b90b6a004c576441d8bbe176c39643f18b2211dc06780c9050e107400e4187830e378a1d7c74f0b661092184c0d913a906c648d8a1482c72c4c3bb8af48187001c0d880d91616075c0e980c3145e2f8455940c39616075c0e98a2f0e8a2aca037c89d0985001e0d8869701b2001c061847f23aa01ba061c47f00de0d741d1816303a6073446f83af069e0fb41bf838103fe30cc45791a506122fcc55580c3042242ec3f9430988fe01bc0e681d30b3a2afc3c688a7107622dc23f806f155a1c4418443af88fe01bc1ae81cd02c6074c55d847f00de0d740e6816303a6237c531847f00de07340e988b70782137455f4163874611fc037835d02c60fb41bf83cd18661a4c184c0c30fe5058e23f806f11be2b240b183bb0786266457441638df22c4c26e8b1481131d6c32d400783621a5c06c808902c647540034285819e0324142400783a6001c3b783f1079a0ebc2e888b6800f074c46f8007154a0d740e640078596))) (q (q (ReplayFast.packedGroup 6 0xd8c079907306d2072c4868999115e115434281f91e623c6c19e8bf30a822f8a22ac68507163fcc79882251ef103ce0da807101e60b861b1880902b21ca43048d15078e181403f807911f2364485240f385c203cc0da836303a62aec15f8f8f067a2a22170c0f300e206d4084845513322c541708b1315ce067c9768ad085c3293451d82e1147d11561b183c921ca0ddc4648b13057e2b9c19e8f8e81e7072c07983ba838b0ac40e243d981aa46a2055c59b08ba1fca038c1b523aa06d4038861b01550a860fc82bf07b102ae05581b500e211546298c49188220a43258bf2815702ac33681b500e20a8423f8685039624340fc8f3088ab01c405581b50212186c586836909910a8603881b50c36072c08480ab15b601c40da836905421a5a1b4c3a705df0d8c87242a183960f045e484dd179501c60e581b5015611fc3428109097a01c417782a108a90bbe0e988dd15760da41b181d30b02133c55f82ef091d01c60388599161501c6527858108fe1d140388b04899311fc58a8745162618cc56844bd81e62b6a038c071233102ae0da80ab20e612f461b81b520e630d40da861b036a192c0da907317c620a461e44bd836a02ac83984c8815706d48ea81b50156115429b81d306c64c545528abf1576123c03f819b060a1baa247c3c5078e167454e84d108ba1704539885f21ca1f4c823837706f2432c47980bb0d1646a222ac1b50a6e0da60e9817395662a2455f8829155903ce0e98a7e815706d429b80f3036a0d8c08481cb02e62be422b807f0336052c09a836308ae0104021807f160213bc055846b0b7623a20b9c10907762c34527931503962c045828b1309a2170443087cb232a025431384e1120d03ce0da8109039603cc57c8537262a2c4c58684d10a6503ce1b1845700fe27e40cd80f302e50b863468368841b0fac0c941b5836a08345a142a980fe08a632c890e841b08a42f082e1068a06d460682e1041a115408481b5045217841708345041a0aa40e587f3099610342478baf03f212f479182a31e1a098c72444bd990243f4762910f1cba403c13187ac891f13b42f442e1841a08a40da810903962bd45d78c13073a0b84606811f0db206dc8988bd906ea0de488782c7067a4bc40fc8c1f0ef213a46868b7d062f093c158859285c304240da8af5041a0aa417087f305cf01fc27d852285c313fc2ce81cb175e160426590bf081a218428e85190a2e0b8c2768f2d19024012106c1b5183604240da8af50b3a08a42f082e7068a303415484cf11f61a142c081cb2072170417088610aae20dc24785110a2640d4760820d062d0b9e2f0868504520aa40da81cb05ce047c898910f11f6306c4808bae862f3cc40fc8bae85cf06d460981b5181a16640da82a911f613fc1738c1b05c304240da82a911f6178434285810396133c2e088610a3a0b843f982ef89ce4082170cbaf081a146428b82e305c20bbc3a0864920590bbe78f8c811fc10b9e2f0868520710aa60da85e1180909ae1ce81f905cd06d60ec8109036a2b220e3c5af085e4b8c17741b583b204240e58adb097a01fc0da8195033603fc19c835b07322b9c31383b3058e0af40e382e4836b072c084822904d62b6c09c815902ae053415484bd15ce0cec16383b30732189c15e83e7102620543fc87f7062e0b9438980ff25ea06d225ec1cb021208a42f0826b097a2b6c3f9855300121dfc2108205160a10343138f228aa712f4265826b045204240e58553014e027c1f580b3032a038c31586271e59154e114810924ca2c14114926504d612f42f08109039610342a985550e22166c58a872124c21e043428b13036a19b485c900c8aab21a43c7834711862b4492f86a68aa712f4135810902b2156c38885530aaa166c2eb8ae7162a0ecc163926124be2c4c568883f07c5175e19d8ae68ab70e6408488690f1e1b5c57344bd8bc2042425e4345823e315c898803f013e1dfc05985d684d707641148345036e0dd42ff8dab02122c4c11483450db2047c8988095039604243638adb07320b043368ae704d6205c37d44e98ef21a721a2c1d902122c2c2ff86c70bc2042439f84e90212072c1a284cb0fe601fc32c890f1902189c2ad43458ef216642e08adb10d21e3c1a283990daf0af437d44e98bfe1784363859902121cfc0e587450732170456d8b1310c621a4160866d0f3e1e3c36b868b0df613a457346fb87663e82363c5e1099117fe1148109039607642ff86d90d8e1bec45446d986b61b622ffc5ff03b217840848b0d039613b4385810916022c1438887f300fe148a385c8690df71e3c353c399162a2b6c1dc82bd2055189e0fc8ada8bff076408485e10b721e2c342883116010b9e19e82e68bc308a403bc7b906f2147c08792e5015e2dc4270920511ee01dc41545b589c20fc2246d025200e12347334593858e0cf44ef455b8ef23cda291c659265e0d6c313429582960a52012d261004913a61e98723112513260848b00892b0424564448195864baa23ad1991a4a1fa21e8c3470bc10b6e336851d106e1d8c20685570ab60b6c28b43bf80fe22121ddc10903962b6a1b7c1d9149d08a6114810914821a8a114c10903b2247a0f8c2c706764afa0a8c11f0b26444c291870b1f5104261cf886b03e22cdc48b81f10452042443581df210a2f8c5b783c309ba2fcc8ea8bd88213) (ReplayFast.packedGroup 6 0x47c9328151013e029c282850f003a01cc0ca8a1f11d106e60f791d5037a30143c480c7081a13fc5d7814f11fa132c17885990d0e307c5be84ed04520d6c13882a307f63b940dc80cf01ba0832138c1f91e5a320483e862b143242442468f67046a388a114c1a10a5a2f643d7871511a60c6a0dec02507fa06f41cf836713aa07640de839f07fa0d9c50a41bd85e21dbc0de807f063a13ec32c822908e2105484087bd25d506f61cf81bd0a5a1dbc34d84ed1a7609c409f888d06ea10f4067917720b2342c2df81d91e5a189c56441bd873e0ff457a83fd0ede352434d8d3b027e0dd40db83c50ede223488885bf03790f160db84ed00fe10cc32c822907fe181c37641bd89da14b43f9853f066a10f400480cf08421c5c32981bd1bc23bbc2288ee4837b06f40a187bf1d050bc63b7908305e10e8647d8b4086cf004c2ac415182a24992178c76f017a14b417886f70f8e0c26276866f01aa1a7c26083bf11050bc63b780bd0a5a0b4c3e384e10cde035434f8811042a0d9c26041f1800607c406c89ff0543013420381ca83e30e7c0268c99127a10c400183dd03be1ffc594813903e10a6e0eb871883e326d44e281f11365071650a81d913a901361d08003053601342a481d306110136001804908ba28bc1d0845d000607141ec83a705e202f424a91df0e6e0d7c1748685054228044fb838b00990a8619c829b08ba000c1508a2511662812150c3a1121a0ce414d845d00060f1451a89e710860a821e2c68508ba104c45988431202276a178c00308ba288c0e2845d00060bc451b829b08ba000c1e289f313ca17ac51942f187b207141d0829b08ba000c4558a87095228dc22e847f0b3a130c6e184cf05e10f6614d81d307b1071614d81d307421174001878507ea486c19c835909a612f4486851b090a280434b89f713b2084438a81c4890b0ce424244d3938a26c445989b28827117420988b31411130e5048829144d12a64fa89eb105227ba242c485116627ac47589da890b27d447589e68863000c50a43d980060c221d0c00308ba130c14d430988ba270a14dc00308ba275449e83a1210a0e7c001845d061211740248b290ffe04e414d43a180060e821d7c9dd03be26b214dca0b146e28540f88a2e840316441d2836307da0dfc14a8381016209f414d8477001a12a2001c20105de000a1c4c197033601cc01742ef86c602ae0f283d90391000e00181d3040201c41d2853723d22c5410091d500e20e948f482ef0006160c0558b1286df241460184cb17f1080600181d30401045e2d980b109c2164442983af17d619d42da8117227a1a9413b850307124ad2100c0710eae080457a4295875230ca100c1df0005001e3d280a91161000e0388007000607be3ed8b5882f319ec42984d2829319ec42987b2824b0e5c15b921e800701c400382710005048e09187c1224a032c0628679029207bc01082008007001c8ea80710eae13b4092800300fe08a41df81c90a221964238843109761bc413d8273093e012c7de829507b5000e00391d51532001c8ea80710eae049400184ed02f22a7453984cb056e3eba092c4ed04a21a7c06a9263079e421a001c67b18ce13443d980b109ea200c8508003024a4d52003c07106de0e942428abb06de01c41d28007090b1f6c05681b30be20a660728173821e04261298484800f01c41b7848f1512001c038836f074a47a429b8109149e2afc3c688a30ffa0a62084c51714e5001e53f807106de123c544807106de0d8c1d283ed06fe30cc28b8007018614dc28e84cf0b021a5c084848f02e6294434687008a3b01c41b7848f15120dbc28b86970a3a0dbc03883a506c614dc1f6837f0a462a9c53c80c3186620a4550452380e20dbc1d2836307da0e041bf8537091e02c4270828304fa03bc95d8007186605ca28ec07102120e9451e8a4520ce1394058837f0dd630cc4658a428a2f01c4316836e85330b1c1e0833d04224c3414c45138a12226a1b7c36f00e21f6c31f80ad075a06cc087807104a6007406780e48a23072423d802086df2a641b7875700e1080e15d82668243048410142ed870e0bb209fc779027d14062cf850089d306c451844dd872e1bea1a2cb710689134e27a892489a3222c48544c989d622d225ec78511b504be273812e875f16441d7435397c20d4a24ac3a721c9001e2968006891f0e941a7447f90660572212c2d50849030e16a80c288df0b542a842d382ea0b4a22ec1750a69004e23f801284a7028412943bb82ea134a0dac55f0fd904262e380d880e304241dd807103a62b22038c3bb036a01c46458a62877706d48ea83ba87e319245c243bb87e2074c1dd43f180e2072c28781b500e2322c0e58a7f08ae2aea1ddc45d077501be2d984770b2213841d783f100dd0a36146819a8777042458981b50776072c1b1843508af07e415f8f0c815702ac568407180e22d4422b845da3aa06d222bc07116ba01c422b859d08ba06d41b183a721ca41cc2378b4f099e15fc2e08671163d11be038845d036a186c5b0445d80e24c6422b40f381e6439222bc0710929115622a8cd304c6309222acf3108de3eea21ad0fd0c5606721f5c8e503390f6603f88e508ad03ce1bc83d880e306d403888df036a4754079436980fe13ec1df80ef0116029c059819507d61b9c21a84270caa11c2079c071036a)) (q (ReplayFast.packedGroup 6 0x41540f280ed00e6464a0dec01123de06f40e5800716bd072e909839b000e464443591ef163a245459a41bd802247bc97f4011802206f40038a5c837b21ac0de8052838b16342c241bda32206e40038a64837329fc3b98a89040629ca029d1ef157500465598a4f23de29fc02983b715762afc3b980111026411c27580d520d61a2c82a4053a3de29fc55d8abf14e61dcc0298dc283631a2c275920c835711343f9417381aa14e20b2c02101dd058e58181d11555001e275800682a3000c58841258006314208fc00316b5046e473811b203e113c805411b88a6442a08bc003167e07e45d540c780062332061c003185502d600192c0814b046c08780a480e3306c5a1866d180901be0018bc480cf19b438f404d80060132029c8a90f1e0492026c1f91665004e0018c18801709a4001c0130006077c0ec81e100a6013400583b900de26ac0338813208e07f447940678006077c03781e100a607644d58067137a0c8c4d780b51362059403889b3002601341ee88c309ba0ebc15d888b138101be009804d1932004c02687b906fa147c0338053000607840ec806e8017014c00181e10015019e009800303c20f740f880668007000c02980c3127a000c0ee80531429030e0d581d680930cf445940038026012454c80030649012602480130006013464c88c0816b004c00182a1084901c61a4872480a7004c001400b946e0e7c02981e10016019a037c0b5139d019e00980030389014e1cf801300062304005d233127a01240eb91d1127a1df4005404980260122005c01300e2072c1e6874f0b66454493b88590d42014c0d183a700160e4c5a485bd0099014e009807103ad002e1d38e4104b64b3400581b2809341cc026402581f20812009c05300260094033804920e622dc0dc81dd18fe1b72024c02500a61dbc8e6804880cf014c01291d5009213d483985bf2436222c03784d103ba3cb44ff81f913c90096009802500ce0094009805323aa28bc16990730ad5004e0618053002641cc46f80250b91004e02988df004a030c61b8013145d030e0de805380a600943b785b9026e031c934811701862f243bb8bae822f014c2dc8025018e180c0b181d9022e014c3b785b9026e009406382af06ea180c0b187b903a6047a08bc0530b720094063860305aa058c62d8053004a031c0b985b9026e1dbc157837524d2045c15783810e42324c056863f03da1e0208bc55d0d0a342c0a840c78496304a029c0c700a600940d88117004a014c0d880c70ede20443a4860902b23454394865904de190208bc04901aa2bda086cf0d19023e7a063c0c7021a014c37b81dd0e79043602980c70dee1d7c0f780c719320122063c053018e07bc08681df0e790436113852e818f07bc4cc80250186014c5be8bd9022e222c602810d004a030c44581ef1332014c1a28c930c7e0da406385610abe10843c4840d101e08447b4411780a607bc08b810d8e7a29bc086411780a61a1c5be80250186045c0f78999044e23f427685bf1b462f64106c39d062d07be01280530363304c3ba8c4a80a732f4029802503b249845854053804a498460940258362009402981d785360c52012c025037b1dbc8e641b9916e074c37c41b1927a00960128053023e16e409b81d3073e058a08fca990eee2aea012c02523aa047c1498424823f00948ea805300de074c0ee88d881b30ac41088ef880df16fc8ea89c3077613d42688f2d11160362012c02500a61cf403781dd0ded045e3a58bae80df0094029873d03be0094029873d00de04360e988fc80df245c24b8c05175e01bc3ab8025021a132c1738788821b00945d7868709da143c66b406f804a3014029873d0a5a031c3ab86870612307c5be874d0786093c3e8886b17b1009603780250376014c0864025804a014c037876f0776244c4ea40d994c607e453f406f80de07640298a4100df1dbc841806e814f018c072406f8ede014c03780530d4501be06c812305aa0242029c5b9014e06e40579073026e014c08b806e80a7047c05381b920e606c42dc813705e21094296876f00a6075c0b14053a24a371c28f805321fd06e608f80a703720b4c36e41b9814e047c1c881738aba004c0d8411f814e1dbc08f91cd0f8d047e03b861b014e0bc408f9239025603f41a98be1023a0c7423783610c32058c0ec86850aba1dbc6068b4306de2fec47d840d2012037c071888d1d0e3e8c0c9828b160e3daa08fc0a70aba0bc408f9089061e1a140b1850f03b205465d78b4311f607e44808f1105622dea08fc0a7023e053c0ec8162823f029c0a884e702e602b41d6863f023e0f7a0b9c55d0d0a2d0c47d85bf20410546053839f02c60764053839f02c615742c082f10a5a2ebc60684ff1a9216cc5fd840d02a22d0c05683ad036603fc28c88470ff22df43d78bd907821cca0a8c55d181a06842c0852d0ede2df460d87af17b2093c1e082b505b61fc44278ca10e261d943458296823f05cc0d940a7837a029c08f90730dee32643af411f837a0b4c053876f0dee4b6c4ea83a7236a282c0a1852d02da12f41788425121a3b5c766822304723b4c6668de2814f06f405391d503b2053c47e40a780ee0bc405384fb0cb201fc2398471023e4224173411f9ce21202053d1d5037a30143c484cb014e04ac1b08619018e10342769004814f0bc40dc90890db2) (ReplayFast.packedGroup 6 0x1bc204cc2530b12142403c80b326be12b43cd837d071e072c1b8403d81c6142403c8073249a221c1bb81cb05050006129807901661624284935f0a8a1a54015825300f202cc1c485890a124d7c0cb87db0b2e052c039832704b20004105857b0202177425a82ab06ce094c2c4814b013200f412c414b8252326a01ec2530b12142403c80b300e60c9c3ed87570056000401e92bb0f7a09d40a5924d0226165c9af857b02f312d424881d282970dfc16783ed0636000c7c48f9103563e3204cc2530b12142403c80b300e60c9c3ed802b01d602640a5800125760404926888725a1040628481008297094c2c4850900f202cc03983270fb600ac14081490c2a493440f81018226003c2cb853d26bd026610587988057094c05888e3037201cc03c85890056177c2f682d102020264059924d09e2003a04cc47704a606e42c4802b0a161d44058838d11c605e404c81010af601cc168806d0bda179c03b84e1087a173409183a5170e0fb2080c5890a16177c03c855f24da44fc08987050a4900ae47180b109c200ac33e8d57020100ae0dc807911c6026405880770bb600ac9368821227e06a4100812282930ddc856406d831e01b2015c25308ee13840dc80790ac2052405880990bb6082c03b8123074a09f41b1802a829310dc2a5863921990406058838d09c2140c33e80b106d2129204cc0b109c203bc05884e1122e01fc03c836f0292052c90084d91222040406181e30132400a0f1c4470835040680f90190202402a0a5c253016248c4067807911e20a520a4c2530b1201fc0589231071a12e40a485910a0a49b441086c88293094c058923100fe16241658f2b01aa1384561814908ee078c25185612556052c0e982f11eee0e4e32480c28723004c0a881d105350e2e09b878b0d310dbe27080b1094a214c0e4836989362472154c40b055217ec061840d04dd0d9e03990ae8007000c45f415d80060572192c00317850c8e00189d08637000c954431780064b6218ac0031b4d0c3e0018cec85e3000c6b642e780062f9a16dc00313c50b5e0018b1a85a7000c56742a1800630e214dc00315710a5e0018ba28527000c5ea427180062fba137c003187d09b60018b5284d3000c62242678006311a12ec00315c9096e0018ad68497000c578423180062842114c0031655087600189fa8407000c5de41fd80062eaa0f8c003178d07be0018a0683db000c51841e180062cca0e0c003158d06c60018b3e835f000c53e417380062e4a0aac00316f104ee0018ab68273000c62740ff80062e6a073c0031851025e54b81d51499025600381d503b6293a038c25125ae418a003c003183213ac0018c190b4e171400381ed1835001e001800717f630642c6858b180a3034266840d012e4012003c0031832001c27c8139222d001e609800702aa1c72003c0030276306c60c84f9183e001c57a80e7114e172c3b78dc320d606c45be40078006001c50a813b1836306427c85ab23221a245be8c0d0d1a10144844007800604ec60d8c1909f203fc2e585610b1a163c3b78a9902aa2bd48c88b7d0c46304c4588007073e02545a1821d00e2307c2cf87e682ab03fc0aa8139182505560018c1909f2172c0aa877b183d05560018c1909f2172c3b7813b183603fc07388a7247a41ac0b98b7c8273000c2b08c1909f221dc2b48a5f223602ec0698c1f0b9604e43898af50ede201a09dc003103a306207fc0032396306204bc003183216342c58e710816163c54c8c05087e108415190b3260a00e41408b4301fe025c27e8e6b1ba2114c0f040ff800630642c78a990b1a30145a18071012e39b2073c003183213e40738a15039e43c454c40e7800604ec60684ff183213e442887a10fb2167c03f81ef038202ec07380ff17b21c5429d842910c903fe04a879d06b62a640cd819d0b0e055407f821d035d07be29681390f5e0d6c0cd413b8006306427c813a83db000c8f78c1883c340141518e6483bf1d443a9801e83bb3d3470882311f2507661ba868e83af000c5cc41d3800631320dec58f197106e605885d28247004c029c003002215e41cf80528123000c008805315723134249877902460242033c2bd0f45014e0018053033e0044033886b178a311c62880b517de1d3438a8b290eae421409c8b5b09562e62033c0030925014e0018ab90023481c008805300ce06e40de8bcb162a21ac8c881c517ea2e7c61e833b08ea025c3368c430e3e1dbc63d41bd8022074402941b9a3de314a033c01100a606e43b981bd03a22f04585886b232207145f48b95186e0cec04b8066837b1dcc1cc91ef0b3e07442d384eb21ea0c0c344857d037a074c8c88b01160a025c3369199068e09b20e9c2c10ee6099c0e9886b17c62f9423a8b6e837b097456d81bd0716464404b87e716c506f687a8bba837347bc624839923de07448e9876f16262f24435919117e60ec45ce4053957e2acc0de80530372293a0ded1d30ede13ac1dc91ef14fe2aec0de80d520aa1a2c3d3906a837b43d453982d7154906e643591910371004600881bd03a22d540038b0a8397038c95e41bd837a2d8400881bd000e074458a41bd837a00440e580d309d60c0c0f282f4839743d40e581d115b64724181857d03a72c043b9859f0e9a067c5688b051b8613fc45088a710161f2c2419194839713ac18180d522de)))) (q (q (q (ReplayFast.packedGroup 6 0x21c40f88093047e0a1c01d8005210a21040f680c703f20d2c98f8ea3057e040c09d40c784b6073c0d7400590e21b940ad80ed01d600cc0b38005018e21040fc81af039e0872143c30511f21624072423f89e603ac14380fb0b1a11dc17941f18f0e43941d288990f0a0c5c82283cf06ee0cbc1528871066207c4114c2eb04523c441228f38845308fc11b8fc483e31df4374876f0d16188439d81f11f263c7c7fe8325127a0afc420822903160b8c5d041f18c8e3cc41928237127a3f3c06382df0daa07c2175cf931fee08ec78f40cd879e033214fc29f22f50b760e982bb05a3008c0a842bb83aa004a0c1c1d502a105f60c1817d1d3905de6ee81771bcd041e5e48103020d0aae1a18349052d0a661dc8124852b29bc011893d03a613b40b980d316522314075412f927a0fbc537817281cf1d34092408f868e0872011d08504fe034c49e81a903ae004c35787550ee61a343c58fd30f8a008c14a8a6f127a004c35781a90ee61d543c581d70d1a3f4c88187c501a6008c14a817301a6023c64c812f04de107c15085f301cd0a56138875504ce360c38a8fd6804724f493f802302e509fe1cf812484fb111c715427588a61a0a0a9c78b0b66054a073c15701cd08061008a4503b62bb2134c5610f85092e3f984cd012f025c0ed81cf15e5082e7f08feb0912396a100c1d5039e2a3a0fac15d21ea07b20f4c16d242e14242ec4061958601842384155861e05541e0824a83cb1e0486341e3810a287a083cbc9020e2aaa0e5c1d30f0e306a0dcc2c3057e06c20d5c021111105960b281b105760b5a0d4c0130576075a0c3c3a305b905ce009829b03b607b20b2c2b5058205520afc73b26a1055e1cf80c302ae057c0e2815c82bf05940af8c310ee6030c09c87ff076a0aec830817307ce204c5ef88ef169505ce0af87ff06862f7a0b2c0c323da2a740ed815f927a2fea0abca6f018613ac0ab4139927a04e48c8815f02ca0e7c0c38b9113de2dd45c681730ffe2d9a0b9c77307720d0c4df88a90f1e076c1f1817314d5061e2d5817989d61a220b9d1ed163105960af919109d644645c7415f8272057c0b28173170205720b9c00723222f740ed8a7282cb46445ca415f873e001c09c919113e613fc8c88b9f0ee614048c887ff16dd04e62758a6f0272055e17a83028273034c0f241358b3e100c910411381ba0faa087ce7b042e449a085c61305f504061af800a81ff176c2f240df830e3b8a052c8391601027653088dd154502663be800a80d700d4019842a8097014c1b2403d862e1a147d9400180021d5c01e8390805701f41384001805616b41d2804107da0e0412982ef0096065c0cd875b00e607d4000404b816601e405492e7033900ae49e8151091e09c401583a500820fb41c082ef04fe47541e6837f07ea4394247893d04a601ac025809901fe1c540b9409984a600ac020893d091e0e9487283f507da0dfc1e691d505de0e0413f806b00961dbc0528ac3199a086c31b80c30422027426282b9060e0262052c02b074a01041f682ef23aa0f341fa90e5014a37d42f78c87033a066c369830d1c2d029617791d5074a01041f6838106fe0fd401582530b12029439d8c872526219a052c2530056010449e848f074a43941fa83ed06fe0f348ea82ef070209fc035804b04221dbc7ae8211060e026415c8844813309a418c81388097012c0eb406ba49e107439a8df504b201cc03c820b02221cba025c7f300962b0c666821b0c6e131404e8243048a38da025c2111ec63d4c19e8243048a0ae47018f81179201cc0fa873b05f9011e1b081228083003c1b08363024600f631f87db015a0eb414c81b2805f153c41e86bf0da240ea007ca6f0b5a00ac129800f02ae063c0a680210a2203bc07284ed021e0354259802f212e042c3a083630c9a000c025402f831e05340ab8021031a05644488281008e051430a9179211a20d444783a50e420e2a007c00f005e03b4067803d02ca142419380ef015a00ac0ca935f013210dc44f402f801e16b4015825309da139c0ca8041087212b4258810f064e00bc08880a50a12165c19b879b07061dbc00581368083003c0ca804109ce13b453785ad0056150c8f2850921720404089828101be01aa089c1450cee042e9ad87f2820316b42a185090a8e0c8408080210d2643e2080c547064216b42a18561192615d42b9857123ca065406789f924d60ea4175810b23f1011e010801d05020f94023404189da003c2d68041002a040413c879301c9010600785ad021e065497b935f23ca010409a85611925043e21c84b10de90406007825302020074020819482030c9c1b8803d0b5a00ac28481010226043c2cb935f095a15ea080c00f032900f6007802b04a603bc07680a9015a033c00e8327007a0dc40ca80998a12044c2cb84b6807b003c07680ef0152094c067801d0a262094537814b02361fca007c5ad04a601fc0398589228a0b2c284924d02be4d7c2a282d108f210dc01e800f0296026495d854506c61c8441181370c3d026603f82530b120b2c039914500f2142444385ad0a8a49341bb82d126be10dc01e800f029600ac13f87db05da149c2cb81790b61012e09b8fc2801f012c362400184a601e4059819704a6162403c80b300561f6c1c48597013200042848073064e003c9af81e906e215ec25a86f30e6a) (ReplayFast.packedGroup 6 0x1a142d4877903a6237c0b28fba829f459c1b6414386221dc20a0c77b0bdd04fe00781d2827718444cd40a58a620572049c0a5162500be017883d012620f435c86c31f9904de1868c2682030674613815c81bf1eec08080de801b003400a8080826b3fe47f486bf1f21048670681811dad046e08d84730185041626680c2808304140208f8c820b1b4435d8fec820305ec0c08dda81f3122c6ad40c78d9617f205ec7ff0f221322020c6b91f290096357878b00061aac0dc400f8202001c16886af0ede040409b800f214e09c43268267028600940908023023e0b041c881d509d20d840638041031e02f407c82051e1d0096357876f020204dc007864d0242009427483610246324c638855f070219a2012c6af0ede040409b800f214e1934011817502da0c8c012804180821b3c09d40419dba1adc76c40258d5e1dbc0808137001e048439c8cce801f04843578101004a0104007810480831dbc3578101026e009485e827124d2000c456868b0242008c003815105ba0bc40eb811f034213a4688824f07320d848cd806e804b1abc3b78101026e49dc09a802502021abc090802304e20d940a0804b04ce0b0c0a881430082031e0379091023e031c0fc851f031a3b1a09ac1010d5e04d40904025824200943578101026b0d840824025804a04d4090810106ca1abc3b7813f026e099c9348721115e0bc43a18f4b0c921b3436080c31e8e3d34277915e804b04d4090810106ca1abc138813f004614b40a0804b02a2050c01286c11db200040c6851f062d009609a82710d5e008c09f814102a2050c037812102020d94296804b0002047c0fc80250a3e063487e8ec6804b01bc34280c7004a3b6a0a0c101000d04fe357876f020204dc8418101035104ae0b683231de9048609080010d5e1dbc0808137000e047c160812b026a16cc13881d70652001a09ac6af0ede040493b813682571abc3b78101210604da090c6af0202041616e84e882031abc3b781010ede0fd2081c103020a2c9a022c0450242391c1308e628243097c1318f2881a30d540e182fe811f03440478230823b07bc19d821c821b107469640fd88e2056c06140fb841639542438e5681ef11b474880c281cf103406140db8b460684346923d0ce60ad445287f506d5030e3f980c302ae30ba061d1ef0185035e2d285c281a30d341a581fc819716bc03285b7101e03ec0b440c58046225a05ec0650cce423c7ce8a1e81233504029406788720202026c04d052d014e0e980530ef2039c092876f0196004c05e81ed018a019c0488a6f0721019e037839704e20d040688151035a089c08f806704cd0346138806f058e0e5c1a088b304ce0d1413780d10f6e047c15e81f909ba20543fb826b05ca145408640d184e20d04459826703ae0bc445782b71e86003c106811e818b004c1388341024a0d8440880d101fa03140a840d181a20e42062cbe1039a4a8c13382c525e1014e06580bd03da074c0298811002603142e882a104e20bc41a085d1023a0d8418e82a925f231a47ab40c5872203443e080c502420fe2068c0d100022252068c125034a09c4009896714de245c59484ed06fe0dd41c0838504ce0a8445881e30e2a0bc41a0836105523d5c7b192a704ad014e06580bd03a6014c0f682671022034414d819f002601bc1cb80b504e20ecc0eb8001023e093c15982f1115e3d541b983910a520492068c01300de09c4113815124c2039c40881d700020e5c08f824f0566164a029c27100de0b1c0658013016a0ecc05e81ed03a614b4029814f02a2050c06880d7035e14b44f880bb077e13b409f9111066a03b206bc52d061103460a185a103420b1c1cb83b3024a039c38a882710ae1a2c3fd88010f2e1f64428824d13e2417405d829104de075c0db83750559032e05e81ed23aa074a05ec193017a05440ba81d3026a05040b9827104ce004c065812b193e03dc137811f057a0344327868b080a244c09240d1854204ac13780c318d24a32065c26704e2004c1a1817500de0d9416380d101961f0409280d7259e09bc3458a870dde0f4408f40d184e2072c0eb831f01b603441ea855f105a05ba0e5c289056e08645154141817a0a540a84135832602f40a8827f0ede09c40098175052a099c0a08b2f0e2a04d4037826f025605ca0c9c0bd127a054205ec1d3032602f415d41af8fae1ff41788312817b068413883bd027a46f403782c7067e073c14d80bd20fe0ff40eb8381024a0bc418987fb11a6235408f41938326066e0ea800683271e140e941678756068c16483d310e61cac43f917b066218f414f8d20819b03340ae40f38f0e03ca036c07300d9056e4e5827504fa389a09dc6bd1ded03ce1e483f306f200141e480d509d63a94896403b81aa00ea066c131184d001606680048137077c04d40cd8f0e4c22002c0f3208a01bc8ef83a5023e033414d800507ba04ec195832101b60fd40a881cf03da1cd43c2819b039601fc1f880c28277477c1bc83c9243903ce8ef83a5019a0a6c822806f000a424487e862b10e203440a880f31bea0d5c0e781ec81e70cac190819303da0d2c3dd40cda08a01bc00283c920e60e9c31082e91a160c8433780c7823e074c34283171201024e7e286b31f8d00ee27580ea800b0d6407983f5053e03341e78621208a43941bb837b06fa0e941978331054a)) (q (ReplayFast.packedGroup 6 0x54e3058053027e0244463865b01de18d424c80bf035238cc809822d03c502fe3a080bf033e091c121822d02a63d62086c053027e05bc048810d1fa21d040ee410d82de014c09f810d07ee3e12086c61100a6196c31a81d30e8204343178083036105be029813f0dbd024627780ef016233a2029c091001e1abc263805280d710e425d80ed00d6020205ac06f031e047a051c36111e24a8a044c17b06461f72007c17b000e054409282990342168c0b7806f041a02240298271016a1abc00782c71166075413381ed0002047c1f186731026075c82380d5035e2ec4835408982de01bc003821109da085c10e800100ee0a84051830901120d6c36c826f043e039c0db83471f11087e03f879d039108760f68007030705ec0c1421782f60e42108c17b0722001c0bd815103aa07b40008077035d05be0bd800702de05ec1c880530d5e05ec0a8800703aa327c0f68be1035d071e94a8f72807f08947a44039807200fa0e0ce71050218548ae41bd88aa18745a741598146056427581c7218d05867f881651fb9028e4048161014626641e788c88147000401585ad070e0b3c2c4847d0192481407180a3097e06bc9128ac30c1106be09f878b037206ba0b0c3c7101203641f68377119100fe01f80ee81ef03a407b849f038102463578090828f2b0c0a340bd82f605840de83ef017908361cb801284173824705814f1c1d056e7c58e0702b63e42102cf8f031238320fed17f02f505860bd858f18ca058482d903f0376038c06e8417233906ee264817b83761ffc0bd416b9e1a05ac08f41f383e607e402e84bb18fa03ac0198f311f7608dc04080d91fe507e6810900d026a406a0fbc22b046e3c0a0f9c4eb03e61b8c0e980e308ce18c48588281023e0afc7dd41f389ce12bc0f941c18de200bc0e941b98372074a0d8c6d30049038679c8fc50382038407181b11d2639bc140908504be0b5c145828f1efe436481d41c19f8a3ce411c8e3483633ce47e280e101c639bc140825f05b6070442081d5247e06c4295842a83e74034816814f203507c680a901d02a638f20f7c8751f5d07a61ba91ae83c73db40a98dfa83a340147148153202d067e0cf8fa6822b163c08a41cd9dd23bac0a98de483971d0408d410d9c5a40340a9901a81f718ac826810d1e69027604981d1013903e610580f901f5027604e8a630cda2a92081c10314c5071e2af856122e5070e58281cf03aa2a420dbc2a30ada03ba09bc0dd026d06d63ff8390804735040e98023072106be34283171fa104f60a8813d04e106b60f6829b039e05ea07ac5ed01ea353a0d4cfa51f5a054c70a40a5814a07b20c7c2b1031d067e70681531f3d064e7dc8f9f029e3e9a0c8c375105d063e0fc8f0c80cf019c149833f03f90636166870709ed06066668217043105f6271842f08d105be0a883dd02de0e420bdc2d100a505de138885d024905c60e7815082df0d4c0ea81ec81b30d8c008406d87024af40ec401181b201b41b0816f0022001a0b7c0d9031e05bc2e5873703c905be27580d8822f0ea4141406d81b206442c7903f06ee4604071809f04d201b206cc35b06c6000406c83610c5605bc0d881171e1a0afc40881d282df0d8403783610c56047c0fc82bd1e1903661b08ccd0c5609c408f80d902d707e403740d981b2075a061c6490185059e22780c282cb1134061415b8896030a0abc4490185055622380c282a71114061414f8886030a09ac441018501060208134828705f40bb4099a3e2026209cc3ab03e504ce0ef8576825f474c14a40878db6021a08ec1390045032e15e82b713ad005600a88ba805716a4015406785560472015d25f0b5e237c01580670002050a033c6af0fde014a015c1d70056498409f402b8056019c0b880890196047c037824f11be04bc4cc815500560c6c1f388130baa05441788271034234448cf40cb91be032c6ca8142825f008c3d581d2819700ac46f8365063649840e98003094e07dc026811703ae28ac10891f9043633346b98f9501fe1ac4374402ba4c200aa044c2bd056e0b5a015c02b06c216a446f814280cf237c009402b8b5204cc46f925f00061c840a78a390b5e1db41ba802b06fe0bf439d870f25120be41c0887f24be16a409981d3004604bc8b388df0112030c24d81530b9e0574065801f0a1a1a14793821f00ce2c3a065c87f086e1d6c065864482a703140e9414f8056459c39082770e1a18a20a1c2dd03d904ce01587790c9a0abc0a18d4a825f237c2d480130b52136c0e988df005605ac2fa800102ca36bc0eb8a2b04e100ae01581c70b5200ac34881d300461c8469891670a0e09dc044c721119e07a4655402ba4be00ac2d488df025e225c0a780890b5200ac09784e10e42059c0da8c930ef216a40ab4089811204cc8b38277029e00ac2d4877911be056c0a991f904b1056e0e9861702a6000c18a8f8d1f261b0c7c84133811200ac2d4814f0ef2074c46f887f00060c5492c40898b5204bc015814f0ef2459c2d7872102b61db443f837f06ea1834099805f0111056e39d85a9025e1de48b388df0e422d3413b860f0c1618440a9800311ea06d418a84a1062e3e4a015c5a9029e1de40e988df0e4217d4000816502b605bc3ea88490a5600aa0b7c2cb22ce1c843a3870d103609dc09982850235056e2d48001029e1de42708157862e) (ReplayFast.packedGroup 6 0x1cdc43880ed01d63a9473d808d0fc600f4023812b0b5a265c5a6806b097d00f60298685038e00f2023c05303a61b447dd4037802a43940114027802a00140c88e7b01d9009601284e7002a014c34280d5000205d400881d310e20e4c07040258046100400a400b80a6084c00540238012001a00ac009000e00040bd8015002f05c414d401583ae00540299073062e04fc34281d3023e0ad47e8877d074e477c0bb400f89ca0262004c183000307b400480770002003c004801100a6074c18b868503723f14061807f063a38441248241046a3e4c7868f4d06b6081a007c00920e605741b183a721ca014c8398001062e0d3c00b4009801207b40da82e10a6e04941a7839519fe000400283c706b60044029813f03a605ec0a8811f0106075c06d82ef065a064c64080b48013003c0f68053027e05ec0048023042e14dc0008ecf004a009c0a88125009201ba013c01100a6074c0f082970812081c22b402580220134103840880470d8c10b400980120d8c0234009800200440298017062e008c0018123112a0bc4012914b04363334923821923f2176c07b800909de082489f820b2672056a012c01100a6074c6fa8f4b00fe030a011c0110a6e060412c80fb1be9005e0088053002e086c10c85db01fe00241048228802f0044029802503a5003e008805303a600ac00781ed06c6000400b80231b5e009612c8df500fe1f840618f7f1f8a08ac7fb4023802e014c015800f00020d8c0088ecf086a102411480ff021d005e029802b001e0d8c0008317124e014c0078001023e09c40bd8151002204fc0e98177057e030c0eb8f911d9e0cf4037401582f60542008c025002218dc0298017004e0f1c0028359215e34843108037002a002c31b8d212452008c052403785b21cd41a84027802e00448b683c90c4a061c0088637224e0194437802500a604fc00a81ed0286008e3a080de802f009c0128023011e00dc008863700a604fc11e80511f3606e40b983ad015a003c05b8071002e1d9a028c053027e0094011808f047a009c8ad878a804f0094011808f006e014c0018f8e8047004431b8053004645b491490af1586348426a878b08f6009a011c0250022014c01f81b900a21cec3c5802b03da008c4378090804700dc1648023075613da028c053007e06e401b8025002218dc09f81d3018a357c7cd83ab062a063416483cf0c1a026a01fc6ab001d00de01280110c6e014c09f8741215600dc01f83550e72452c00785470d5606e4044403f806e21b400840378e82014c09f803f006e000c7e1403f8e82014c09f81b91f8500de01b80250022014c0e990410e06031201bc02506ca004410a832704a218dc02981d30cae077c0df83ad0189009e008863700a604fc001865b0c1e06a2012c02506b6004431b802706ce0a32013c025000a1c9c0074025802218dc0128363021d0096000801110de18dc0298ce72296449c0dc8065042e05d4029813f01da03940578461062e1a147d18fab1c223b6c7e880270e6a40da008c011004a01b414e805100a6061c1e481d30572075a008c02500da0a74028835f030e0dfc00883a907ea1cec17e8735208a000463e817b006e01d48458547007d00de028802500da0a741af83f50e6a014c8228011000231f401b80812162447c21d803e80db014c028809f00da1d04005406d813e01f40088051074a0094029917d20d201b40f480e301ba02c432f8c8708be130204fc051030e0d7c0af83f480fb004432e80518022000410e404d80a6074c1368457040500fe03e805105cd008e02980230f150046026809f02a6027c029813f009a00fc0088f9b239a0d640d6409f80a6074c15f811e809b00fc0268237004a4134029809f00fe028c2b781f681470094826805303a60c5c3659306813f014c0e9817b057e2102026c025209a3c3419c801100a604fc1128f550e763d4416f806f07464d441f6403f80220094826805320e60e9c18b868523be00fc19c83f50c421cec39a9351206e07dc7868f4d0616013201fc053002241cc3428317004a413409f803f013e1d047c282231e7d027e78f82231ec100fe029813f1fa21d047c94011804a014c09f817b037202fc007802b007e027c0088089064605b43a08ed48023014c09f8025017e00fc04f81b9209a00447cd873b24e6043204fc315063601e40399239013e028a01fc025209a014c0dc8f0d007e014c01281b90242054e3a08f8e8243014c09f81d30242031205fc025209a014c0dc8f0d027e074c05f80230f163d540628225024300447cd40bf804a02fc0908c90821b014c0dc810c8243165405780530c1603fc340865b0cc2119c23284a2821b0094826816a817f0094826805303723c3409f83170d0a3f447a68741044a3e4a048c17b02da0c8c029813f01121d040908ed48107014c0e9811f056a075a012c053027e074c0bd816f0c22020c04883d70202266c1e580bf021a0ae4012840100021b4c169815d015a073c14d410d840a00040ae40bf82de020c0298c87118e2c5a048c053027e1d040488e33045a3df2048c053027e3f0a041c16f0c22014c09f81d30122054c32d810d0c6218d40418741017e06a435a81f0817f0664317408382de184402980910cb618d40a9813f03a60f5c05f862f0106126c3de80b70da6414c062416f80a604fc43e87412689))) (q (q (ReplayFast.packedGroup 6 0x3cbc018805718f23cbc0f5864300ba030483c8ebf010248a47788033051203c40278e6a802f004405d80450122008c0fa805d001618d463e8f2b0056011c056809507d21ce43a0808d0cb600347578029011204bc06b85dd220605a40688016812b011405d80910c6a31f404a8f491dfe08dc7ae40958022008c00591610cb619dc0198889094a06f2048c00b01d9016e02280bb00163da402d80ec811b44a439c874101ad016e0348f9f0046016c8058c79081d016e0119161214600cc01d40458022002c072806f01e6008c0228f69208218dc02d90a322c2196c33b80bf00662224252861d08aa0232022c091001601bc01180f301ca004409a8f6d208218dc02d90a322c2196c33b80bf00662224252861d008a0232048c00b00de008c07980e5002240147b790410c6e016c851916101c6196c33b80bf0066118c44484a50c3a02363da8b3880db3a1474481351d1501667328e5d026a3982026cfb902ca3e7a023c06d01210006011817f030a3b5c7598059006a43fc00090c4804b01dc03e8094802f041c082854c801f0134005868500fa00fc0598053001e005c59480530186011c0128023011a07d2023c0af0e6a15140454017807e011c0a280b300a6003c061868500fa4cc400b815d01ce023610081c301b20232073d0850602026206cc24b040102ce06180b301c9030e01c918e8167021c06f4093a03e3ebc1178f6e811b039c802406f83a201bc71281351c4d022e79584df01d901de0cd809280df07440ab8167200501b639d808c80871b44365902c802f01b403780770086017c0458017023502761198fb0811700f439a80b700ee062c026806d004e01bc021885b190d01de03b805f002d01de036802700de01dc98292cb033a01fe3a0803c80ef06740e5803c8087010c24e40738392022c0764025836e046a011c053002f002c01180a300fe019c0db802501d612ec03b8011002e01cc01780798c3a30ea039c07f00f201cc0a28685087a326c0844017802201fc01180af004a027403b80eb0976028c03381b701060364039853f066a005c0ac80c90222015495d802f18762f2407c8347067a2f5a050c3e1000d0276441803b028d01de01280eb004601fc79580c90b1200440a54025815e00f4011807f00f201cc03b9193013a02cc2a280250dc204a2012c0110106001c03f80d90146019c0db802300e601dc8c9815922962114089927d016a0b0c1f08c3b02c605840738024813b00440518077007a028444c802300fe01cc8c9815922960364089927d00ce06dc05a8083018601540f9809d000d030e04180d90226008c03f807300ee464c0ac914b014602d493e803d113241340618c3b01ee02741d040f79f7640b4122822f1ec1030e0618fb90586001a03bc0d9022601da011c00b014601fc03381b70046039207acfe31fce04d47ee40f39f4e3ebc09a8f9e81cb0394802900302aa402a072c0e5202e053c80f40e5826a059480c40e39e5a04d47924001822a0002070c731000100ee01d800081bf43cc00040dba1b6000206bc0d7000103168c18000817f03cc00040b783ca000205ac5e3000102c684a8000815f09a400040ad97ba0002053c601000102964c6800081474854000409f838a000204dd117000102664c980008123248c000408f97e20002014c029000102369138000811320140004083a39e000203ed1ed000101de82a800080eb2194000407186060002037d119000101b6863800080d743ac00040678d120002032c81d0001017e2d2800080a7169c00040518b160002026c783000101262d58000808f1dec000403f8f0e000201ec5cb000100de2c78000804f163400040258002036403f8689036e3f6a011c0010b96219487980d50281005e0cb80d90329005631d8132802743d40004011a3de0002007c1790001002e2758000801305f40004005965a0002001d1cb0003014c004800b00460e9400183c9000a00040d180ad20e6003c2154001800205ec00b400383ae008c001800b00120004029813f03a605ec0a8806f024a48f445187fd115609c409e8126801f03d447f40038012000c2fb80228007002432e80090d5600ac00081750016019c0bd816d0646014c00183651da9002e011835f001e014c0c3837f208a00f400a8013001600241d48001002207fc01b802503b2051433f821b0bda009c0e7829b027206cc64982f70ac2157c01f85430e5a1d1a01fc05d014d00de00480ad0536061c1bf81ff208a002c0008037001200f482280a900a6061c00a800b000205d400881d302f6333410c932d1b5e11ec19184230186073201ec35f0012014c0c3803d03b200541c083a90fbe19fc330915d208a00040ba817b007e039402f8100807f00040ba817b223a05b445c911e807b0024056829b208a002c0008a1f06be00de0e780278002014c0e9817b05a623b412e4025802a00241d48053050205240858834802b014c00a82dd000100561af84e120e60a6c00480b1001603ac82280bb002a073c00040158002014c0e9817b05a6097415c8d288027094c004400b880200fc004c00100a605ec004866b062e324400b40098016138400a80d501d6002c0578015001200040ba8013000a06b2005c01500460f240c380150022014c0e98685004a00bc35480230792002c00280d5000205d40bd8027006e) (ReplayFast.packedGroup 5 0x76005806a8037002c43d800b013a091443c400f890e1b0c61d40078106002c011800d0392003c076803d00e6007c07e81e700c60074056836106b61cdc003804b029a02da003c083000d003e055800c800b007c0ae8005229e003c0478659001600f43a0801b006e07f404d80771fe605fc0c480211de6325c716401b801600f43a0801f001e023c32c801b02ba3e3c7f98025000e4214013401b803e0574007808f02fe008409d801b00a2000a00dc00f001604c400d82d501de119403d90c5005100860c280a11d65007e007800b00fe02aa002c00f0cb2002c002801f2256010a00fc087001e1964053800b08be01ec00f80dd00e9007e3188281007e0a7401986ac800b003c0058051008e001423285210e7600f2002c00f001618c40438047000a11ac20c8657006a1cd439d874101c202ac02687090232007c3328255008a008400580cf01b50136070805100fa04b40d386ff003e014c943400580a2003c22c85210e760012023c00b015d011600580e90502045c25d87bd08d5010e005846b0f2a02a40e040298c3a3bcc7668ee71c860994014403f85022034216403384aa045a018c02f012d00ae55d81cf162500a6208906f03f5009e06581db06b90036029800c802f002c7dd804320410036006800b00ce028c0db400f801e003400984d6801f003400580ef00e2014401382a2801b002c00b803d015e003403780ed01de022c038805f004e1cd43a08545061a0402006c00b007a005c008800d01ba02c4007861d187600a4079805903f21b2c13181ef0c6242c401f8741050203d41f08b388053003406e80b1001600f4007861d002e31f422a8281169d0036011800b007a005c006806d01d631f40198e7522c21d0473c82251d01005e00580e50236003400880171f5e3a2c80f80dd097600f40589023001e1aec03c40178016046c0068011009a005c06e803d016200a200bce8d02ca3a12006c017001900a6007804300f1005e014800b002e039402e802322c50036006820f00aa005e0068011005642c401a8741002e3c341128f8e802f00440148017017600c40528013010e031c0f94035801600f2018c00b002200ac858800d1e4600f43a082251fb900ae05d800b0c6a465a00bc00b017601d40188029001600ac00b8ebc80630034005820f012500ae005802303ea00f43a081851fcd00a605d8090802f00d40118220801b02ec0058045002e3dbc07680ad0c8601a444180110016008c63c81f50052458404680470cb619dc0068033006a06ac94d845502063af2014c02318f2002c7968faf0476407a00bc0450176016c0b280910046005c7bb804d18f2)) (q (ReplayFast.packedGroup 4 0x3ac2dd801525760152004c01300a6002c00a868504a60034002811b0ec201ec00481450006159c2b280b5015e0314033847b001e001c06e827b04e6029488480170262007415391e1010a1ea200ec37f079e43a200bc013002a00140a2868504f2003400185670aca11ec74a8054800b004c029800b002a1a141299105001a000c2b38565016a00f4033847b000e1cec3a080050ca21734331845f01de033413c827b01524d444704015801a000c2b385650016014c05a80af007a0314047800700260574033847b001e007400a80ed01de17e44f080c901aa018439a873b0e82007c066928f066623c468380b907b61daa00ac0170016014c05a800d0006023c003801302ba173422f8014802f002c0068053016a023c009800f000a001c0ae8097004a005a00ec00b018a004c006805300ce00e4213801d08b601d406f80d5220500760058039002600340298067084e183c0768795097600bc003801302ba002c02980b5001e00aa00ac00f001600c2007c09f0132002c00680c5011e019400e8563000e057405e908500920694002802d220606ec06984bf21b20054007811d14e2076c60d400f801a019401080231f763e7c0078fb88047002c7d74021801600841458e851d1e031c74540219ef23dbc0638f68803f002c076813701dd) (q (ReplayFast.packedGroup 2 0x2c029806700060054000803909390006002801300a6002c00a868504a600340018567016a0314047800702ba019c23d800f08d2046c03d800901d600ec37e85bb002e23c400e801907b60d5404b80410036000411586bf1ef50076005800d000a11a400480eb0b76015200bc00d000a002c234811b0012) (ReplayFast.packedGroup 0 0x11001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28730 : (runProg 6 (evenMask 217) (s28730,get4 s28730 0) p28730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h88 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7733,(R u1 Z3 1)⟩,⟨Z928,Z4990,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6815,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3821,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1144 u88 88),Z5127,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1925,Z6022,Z1925,Z1925⟩,⟨(R Z2782 u126 126),(R (R Z7121 u44 44) u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z462,Z4198,Z462,Z462⟩,⟨Z1358,(R (R Z5283 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨Z573,(R (R Z4584 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1490 93),Z5546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,Z7621,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7798 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z988,Z5022,Z988,Z988⟩,⟨Z1760,(R (R Z5759 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u49 Z2576 49),Z6838,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3882,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1190,Z5158,Z1190,Z1190⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨(R u103 Z2827 103),(R Z7203 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z499,Z4316,Z499,Z499⟩,⟨Z1395,Z5431,Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6418,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z7521,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4704 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5587,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R Z6602 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,(R Z7646 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1005 20),Z5062,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,(R (R Z5848 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6918,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4075,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1216,Z5208,Z1216,Z1216⟩,⟨(R u103 Z2026 103),Z6164,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2851,(R (R Z7273 u44 44) u108 108),Z2851,Z2851⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨(R u20 Z1418 20),Z5460,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2236 u108 108),(R Z6454 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3096 124),Z7565,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z750,Z4917,Z750,Z750⟩,⟨(R u29 Z1567 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u44 44),(R (R Z6652 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3417,(R (R (R Z7671 u44 44) u88 88) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z5098,Z1108,Z1108⟩,⟨Z1856,Z5980,Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4136,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1323,Z5248,Z1323,Z1323⟩,⟨(R u103 (R u72 Z2060 72) 103),(R Z6245 u88 88),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2871,(R Z7342 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z555,(R (R Z4507 u62 62) u126 126),Z555,Z555⟩,⟨(R u124 Z1455 124),(R (R Z5508 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z7583,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z796 16),Z4957,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),Z5671,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2509 113),Z6771,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,Z7692,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7743,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z4998,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6819 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,(R (R Z5136 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨(R Z2786 u126 126),(R (R Z7138 u44 44) u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z478,Z4207,Z478,Z478⟩,⟨Z1368,Z5299,Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6384,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R Z7501 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4615 u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1494 93),Z5555,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6556,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3310,(R Z7633 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7808,(R u1 Z40 1)⟩,⟨(R u20 Z993 20),(R (R Z5040 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3886,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1196 u88 88),Z5172,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z6086,Z1975,Z1975⟩,⟨(R u103 Z2832 103),Z7209,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z503,Z4330,Z503,Z503⟩,⟨Z1403,Z5437,Z1403,Z1403⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z7534,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4731 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5602,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6608,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,(R Z7654 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1009 20),Z5067,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1825,(R (R Z5858 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u20 Z2647 20),(R (R Z6952 u44 44) u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4088,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1281 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨Z2855,Z7310,Z2855,Z2855⟩⟩,⟨⟨Z539,Z4422,Z539,Z539⟩,⟨Z1425,Z5468,Z1425,Z1425⟩,⟨(R Z2240 u108 108),(R Z6462 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7571 u44 44) u88 88) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4923,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z6660,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3451,(R Z7675 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,Z5106,Z1117,Z1117⟩,⟨(R Z1865 u108 108),Z5988,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,Z7011,Z2731,Z2731⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4148,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1335,Z5257,Z1335,Z1335⟩,⟨(R u103 Z2064 103),Z6270,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2878,Z7356,Z2878,Z2878⟩⟩,⟨⟨Z559,Z4531,Z559,Z559⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6502,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,(R (R Z7590 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z830,Z4966,Z830,Z830⟩,⟨Z1639,(R (R Z5696 u62 62) u126 126),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R Z6794 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7706,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7752 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u20 Z941 20),Z5007,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1736,Z5739,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z6824 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,Z5141,Z1164,Z1164⟩,⟨Z1946,(R Z6056 u88 88),Z1946,Z1946⟩,⟨Z2815,(R (R Z7154 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z488,Z4215,Z488,Z488⟩,⟨Z1380,(R (R Z5305 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2144,(R Z6403 u88 88),Z2144,Z2144⟩,⟨(R Z2997 u126 126),(R Z7507 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z605,(R (R Z4668 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1498 93),Z5571,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6578,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R Z7637 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R Z7820 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u20 Z997 20),(R (R Z5049 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1797 103),(R (R Z5788 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4052,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u20 Z1202 20),Z5179,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2010 103),(R Z6124 u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2841,(R Z7227 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z508,Z4350,Z508,Z508⟩,⟨Z1409,Z5443,Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z6434,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3080 124),(R (R Z7547 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z714,Z4908,Z714,Z714⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6620,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3376,(R Z7661 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5072,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5868 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u124 Z2662 124),(R Z6974 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4114 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1299 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2047,(R (R Z6208 u44 44) u108 108),Z2047,Z2047⟩,⟨Z2859,(R Z7320 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z544,Z4450,Z544,Z544⟩,⟨Z1440,(R (R Z5492 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z6472 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7575 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),Z4932,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1591 93),Z5656,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R Z7681 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3795,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1128,Z5111,Z1128,Z1128⟩,⟨(R Z1869 u108 108),Z5996,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2763,Z7082,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨Z2070,(R Z6356 u88 88),Z2070,Z2070⟩,⟨(R Z2889 u88 88),(R (R Z7377 u44 44) u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z563,(R (R Z4546 u62 62) u126 126),Z563,Z563⟩,⟨(R u29 Z1477 29),Z5532,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3272,Z7606,Z3272,Z3272⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z5701,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3538,(R (R Z7712 u44 44) u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z7776 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z983 u84 84),Z5016,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1753,(R (R Z5745 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z6830,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3868,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1171,(R (R Z5146 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1962,Z6068,Z1962,Z1962⟩,⟨(R u103 Z2819 103),Z7177,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z495,(R (R Z4246 u62 62) u126 126),Z495,Z495⟩,⟨Z1386,Z5424,Z1386,Z1386⟩,⟨(R Z2158 u44 44),Z6410,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3026 124),Z7513,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4694,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,(R Z7641 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R (R Z7826 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u20 Z1001 20),Z5058,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1809 103),(R (R Z5809 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z6873,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z4066,Z298,Z298⟩,⟨(R u20 Z1208 20),(R (R Z5185 u62 62) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2021 103),Z6146,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,(R (R Z7241 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z512,(R (R Z4362 u62 62) u126 126),Z512,Z512⟩,⟨Z1413,Z5455,Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z6444,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3087 124),Z7552,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4912,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1557 29),Z5621,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R Z6636 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3385,(R (R (R Z7667 u44 44) u88 88) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5966,Z1847,Z1847⟩,⟨(R u124 Z2671 124),(R (R Z6985 u44 44) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4123,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1310,Z5243,Z1310,Z1310⟩,⟨(R (R Z2055 u8 8) u39 39),Z6218,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2865,(R Z7337 u88 88),Z2865,Z2865⟩⟩,⟨⟨Z548,Z4471,Z548,Z548⟩,⟨(R u124 Z1446 124),Z5499,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2308 45),(R Z6480 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3232,Z7579,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z787 16),Z4953,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1595 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z6753,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3813,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6008,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,(R (R Z7100 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4182 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R (R Z5275 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u72 Z2074 72),Z6368,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),(R Z7489 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,Z4556,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6538,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3295 124),(R (R Z7613 u44 44) u108 108),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4981,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨Z2522,Z6808,Z2522,Z2522⟩,⟨Z3572,Z7719,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R (R Z7734 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z929,Z4992,Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5721,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6816,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z1145 u88 88),Z5131,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1928,Z6024,Z1928,Z1928⟩,⟨Z2783,Z7129,Z2783,Z2783⟩⟩,⟨⟨Z471,Z4202,Z471,Z471⟩,⟨Z1359,Z5294,Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z6378,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),Z7496,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4595,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1491 93),Z5547,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3307 124),Z7622,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z7799 u44 44) u108 108),Z35⟩,⟨(R u20 Z990 20),(R (R Z5027 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1761,Z5760,Z1761,Z1761⟩,⟨(R u49 Z2577 49),Z6840,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3883,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1192,Z5161,Z1192,Z1192⟩,⟨Z1972,Z6080,Z1972,Z1972⟩,⟨Z2828,Z7204,Z2828,Z2828⟩⟩,⟨⟨Z500,Z4318,Z500,Z500⟩,⟨Z1396,Z5433,Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z6420,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),(R (R Z7524 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4714 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5593,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R (R Z6603 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R Z7647 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1006 20),Z5063,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1821,(R (R Z5852 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4078,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u20 Z1219 20),Z5211,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2027 103),Z6178,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2852,Z7284,Z2852,Z2852⟩⟩,⟨⟨Z531,Z4402,Z531,Z531⟩,⟨Z1419,(R (R Z5462 u62 62) u126 126),Z1419,Z1419⟩,⟨(R Z2237 u108 108),(R Z6456 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7567 u88 88),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z770,(R (R Z4919 u62 62) u126 126),Z770,Z770⟩,⟨(R u29 Z1568 29),Z5643,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u108 108),Z6654,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3422,(R (R (R Z7672 u44 44) u88 88) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z5100 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1857,(R Z5982 u88 88),Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z7004,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4138,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1327,Z5249,Z1327,Z1327⟩,⟨(R u103 Z2061 103),(R Z6246 u88 88),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2872,(R (R Z7346 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z556,Z4514,Z556,Z556⟩,⟨(R u124 Z1458 124),(R (R Z5519 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,Z7586,Z3246,Z3246⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4961,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1625 16),(R (R Z5678 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2510 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3508,(R (R Z7698 u44 44) u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R (R Z7748 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z933 u84 84),(R (R Z5000 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z6820 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z5137,Z1154,Z1154⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨Z2787,(R (R Z7145 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z481,Z4210,Z481,Z481⟩,⟨Z1369,(R (R Z5301 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6386,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2986 124),(R Z7503 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,Z4619,Z593,Z593⟩,⟨(R u93 Z1495 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u126 126),(R Z7634 u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7816,(R u1 Z41 1)⟩,⟨(R u20 Z994 20),Z5042,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1788 u39 39),(R (R Z5781 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3915,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1197 u88 88),Z5174,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨(R u103 Z2833 103),Z7210,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z504,Z4334,Z504,Z504⟩,⟨Z1406,Z5438,Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6428,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,Z7537,Z3044,Z3044⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u93 Z1532 93),Z5603,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6610,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3372,(R Z7655 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1010 20),Z5068,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1828,(R (R Z5862 u62 62) u126 126),Z1828,Z1828⟩,⟨(R Z2649 u60 60),(R Z6959 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z331 72),Z4094,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),Z5221,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6200,Z2041,Z2041⟩,⟨Z2856,Z7311,Z2856,Z2856⟩⟩,⟨⟨Z541,Z4426,Z541,Z541⟩,⟨(R u20 Z1427 20),(R (R Z5471 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2241,(R (R (R Z6466 u44 44) u88 88) u108 108),Z2241,Z2241⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7572 u88 88),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4926,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6664,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3452,(R Z7677 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1118,Z5108,Z1118,Z1118⟩,⟨(R Z1866 u108 108),Z5990,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,(R (R Z7016 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4150,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1336,Z5258,Z1336,Z1336⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6272,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2883,Z7364,Z2883,Z2883⟩⟩,⟨⟨Z560,Z4534,Z560,Z560⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,Z7592,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4967,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,Z5697,Z1645,Z1645⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,Z7707,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R Z7753 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z962,Z5008,Z962,Z962⟩,⟨Z1749,(R (R Z5741 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6826 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3856,Z244,Z244⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨Z1947,Z6062,Z1947,Z1947⟩,⟨(R u103 Z2816 103),Z7158,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z489,Z4220,Z489,Z489⟩,⟨Z1381,(R (R Z5308 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2145,(R Z6404 u88 88),Z2145,Z2145⟩,⟨Z2999,(R Z7509 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4686 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5572,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6580,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,(R Z7638 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R (R Z7823 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z998 20),(R (R Z5052 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1798 103),Z5798,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R (R Z6868 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4054,Z290,Z290⟩,⟨Z1203,(R (R Z5181 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z6136,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2843,(R (R (R Z7231 u44 44) u88 88) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z509,Z4352,Z509,Z509⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z6436,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3082 124),(R (R Z7548 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4909,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z5612,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6630 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3378,(R Z7662 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z5088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z5871 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u124 Z2665 124),(R (R (R Z6975 u44 44) u88 88) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4115 u62 62) u126 126),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1304,Z5238,Z1304,Z1304⟩,⟨(R (R Z2052 u8 8) u39 39),Z6210,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2860,(R (R Z7325 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z545,(R (R Z4462 u62 62) u126 126),Z545,Z545⟩,⟨Z1442,Z5494,Z1442,Z1442⟩,⟨(R u45 Z2304 45),(R Z6474 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7576 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),Z4933,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1592 93),Z5657,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),Z6750,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R Z7684 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3800,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1131,(R (R Z5113 u62 62) u126 126),Z1131,Z1131⟩,⟨(R Z1870 u108 108),(R (R Z6002 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2764,(R Z7083 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5264,Z1348,Z1348⟩,⟨(R u72 Z2071 72),Z6360,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2890 u88 88),(R (R Z7378 u44 44) u108 108),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z564,(R (R Z4547 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1483 29),Z5533,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6526,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3273,Z7607,Z3273,Z3273⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4977 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5703 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6805,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3539,(R (R Z7713 u44 44) u108 108),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7777 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z984 u84 84),Z5017,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1754,(R (R Z5748 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3875,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1172,Z5147,Z1172,Z1172⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R u103 Z2821 103),(R (R Z7181 u44 44) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z496,(R (R Z4247 u62 62) u126 126),Z496,Z496⟩,⟨Z1388,Z5426,Z1388,Z1388⟩,⟨Z2171,Z6412,Z2171,Z2171⟩,⟨(R u124 Z3028 124),(R (R Z7515 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4696,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5580,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6592,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R Z7642 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7833,(R u65 Z66 65)⟩,⟨(R u20 Z1002 20),Z5059,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1811,(R (R Z5812 u62 62) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2613 113),Z6877,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4070,Z300,Z300⟩,⟨Z1210,(R (R Z5188 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u103 Z2022 103),Z6148,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,Z7243,Z2847,Z2847⟩⟩,⟨⟨Z516,(R (R Z4363 u62 62) u126 126),Z516,Z516⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨Z2215,Z6446,Z2215,Z2215⟩,⟨(R u124 Z3089 124),Z7556,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z724,Z4914,Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2444 16),(R (R Z6640 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3386,(R (R (R Z7668 u44 44) u88 88) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z5095,Z1091,Z1091⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R Z2677 u84 84),Z6987,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z346 103),Z4124,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,(R (R Z5245 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u103 Z2057 103),Z6238,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2867,(R Z7338 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z550,Z4486,Z550,Z550⟩,⟨(R u124 Z1449 124),(R (R Z5501 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2309 45),(R Z6486 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3233,Z7580,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z789 16),Z4954,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1604,Z5666,Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3472,Z7689,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3814,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1141,Z5120,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6010,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R Z7107 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4183 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5278,Z1355,Z1355⟩,⟨(R u72 Z2075 72),(R (R Z6373 u44 44) u108 108),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u113 Z2933 113),Z7490,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4570,Z568,Z568⟩,⟨(R u93 Z1487 93),Z5538,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),(R (R Z7614 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z908,Z4986,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5715 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3574,Z7722,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R Z7741 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z4993,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6817,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z5132,Z1146,Z1146⟩,⟨Z1934,Z6032,Z1934,Z1934⟩,⟨(R Z2784 u126 126),(R (R Z7130 u44 44) u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z472,Z4203,Z472,Z472⟩,⟨Z1360,(R (R Z5296 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6380,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),Z7498,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4608,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1492 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3308 124),Z7626,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7803,(R u1 Z36 1)⟩,⟨(R u20 Z991 20),Z5028,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1762,(R (R Z5772 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3884,Z281,Z281⟩,⟨Z1193,(R (R Z5163 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1973,Z6082,Z1973,Z1973⟩,⟨(R u103 Z2830 103),Z7206,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z501,Z4322,Z501,Z501⟩,⟨Z1400,Z5434,Z1400,Z1400⟩,⟨(R Z2185 u108 108),(R (R Z6422 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z7532 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4715 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5599,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,(R Z7651 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1007 20),Z5064,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1822,Z5853,Z1822,Z1822⟩,⟨Z2626,(R Z6947 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z328 72),Z4079,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨(R u103 Z2028 103),Z6182,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2853,Z7307,Z2853,Z2853⟩⟩,⟨⟨Z533,(R (R Z4414 u62 62) u126 126),Z533,Z533⟩,⟨(R u20 Z1421 20),Z5463,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2238 u108 108),(R Z6458 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7568 u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4920,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6656,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3427,(R Z7673 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z5101,Z1114,Z1114⟩,⟨Z1860,(R Z5984 u88 88),Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4146,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨(R u103 Z2062 103),Z6260,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2874,Z7354,Z2874,Z2874⟩⟩,⟨⟨Z557,Z4518,Z557,Z557⟩,⟨(R Z1460 u84 84),Z5521,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z6498,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z7587,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4964 u62 62) u126 126),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1626 16),(R (R Z5691 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2511 113),Z6773,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z7699,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7749 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z934,Z5002,Z934,Z934⟩,⟨Z1723,(R (R Z5736 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R (R Z6822 u44 44) u88 88) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z5138,Z1155,Z1155⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨Z2796,(R (R Z7152 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z483,Z4212,Z483,Z483⟩,⟨Z1370,Z5302,Z1370,Z1370⟩,⟨Z2133,Z6399,Z2133,Z2133⟩,⟨(R u124 Z2987 124),(R (R (R Z7505 u44 44) u88 88) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z594,(R (R Z4666 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1496 93),Z5566,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7635 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R (R Z7818 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z995 20),Z5043,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4050,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1198 u88 88),(R (R Z5176 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2004 103),Z6120,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2835,(R Z7215 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z506,Z4336,Z506,Z506⟩,⟨Z1407,(R (R Z5441 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨Z3051,(R (R Z7539 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z682 16),Z4906,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1534 93),Z5604,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6614,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3373,(R Z7659 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z5069,Z1042,Z1042⟩,⟨Z1830,(R (R Z5864 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u124 Z2659 124),(R Z6971 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4102,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,Z6202,Z2042,Z2042⟩,⟨Z2857,(R (R Z7313 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z542,Z4430,Z542,Z542⟩,⟨(R u20 Z1430 20),Z5477,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2297 45),(R (R (R Z6468 u44 44) u88 88) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7573 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4927,Z776,Z776⟩,⟨(R u93 Z1583 93),Z5653,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6674,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3454,(R Z7678 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1119,Z5109,Z1119,Z1119⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨Z2750,(R (R Z7017 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4156,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1342,Z5259,Z1342,Z1342⟩,⟨(R u103 (R u72 Z2066 72) 103),Z6350,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2887,(R (R Z7370 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z561,Z4536,Z561,Z561⟩,⟨(R u29 Z1474 29),Z5528,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6510,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R (R Z7598 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4969,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5698,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3534,Z7708,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7765,(R u65 Z25 65)⟩,⟨Z979,(R (R Z5010 u62 62) u126 126),Z979,Z979⟩,⟨Z1751,Z5742,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z6828 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1169,Z5143,Z1169,Z1169⟩,⟨Z1948,Z6064,Z1948,Z1948⟩,⟨Z2817,Z7174,Z2817,Z2817⟩⟩,⟨⟨Z491,Z4234,Z491,Z491⟩,⟨Z1382,(R (R Z5312 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2156,Z6406,Z2156,Z2156⟩,⟨Z3018,(R Z7510 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4687 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,(R (R Z5575 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6582,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3321,(R Z7639 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R Z7824 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z999 20),Z5053,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,(R (R Z5800 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z4056,Z291,Z291⟩,⟨Z1205,Z5182,Z1205,Z1205⟩,⟨(R u103 Z2015 103),(R (R Z6142 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2844,(R Z7232 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z510,Z4354,Z510,Z510⟩,⟨Z1411,Z5450,Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6440,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3083 124),(R (R Z7550 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4910,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6632 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3382,(R Z7663 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z5090,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1840 u44 44),Z5954,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2666,Z6982,Z2666,Z2666⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4116 u62 62) u126 126),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨(R (R Z2053 u8 8) u39 39),Z6212,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2862,(R Z7332 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z546,(R (R Z4463 u62 62) u126 126),Z546,Z546⟩,⟨(R u124 Z1443 124),(R (R Z5497 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2305 45),(R Z6476 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3211,(R Z7577 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4935 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1593 93),Z5658,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z6751,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,(R Z7686 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3810,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1138,Z5114,Z1138,Z1138⟩,⟨Z1871,(R (R Z6004 u44 44) u108 108),Z1871,Z1871⟩,⟨Z2770,(R (R Z7088 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5266 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u72 Z2072 72),Z6362,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2891 u88 88),Z7383,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z565,(R (R Z4548 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1484 93),Z5535,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6534,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3274,Z7611,Z3274,Z3274⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4978,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5707 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6806 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,(R (R Z7717 u44 44) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z7793,(R u65 Z29 65)⟩,⟨(R Z985 u84 84),(R (R Z5019 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,Z5749,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3880,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1173,(R (R Z5155 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1967,(R (R Z6074 u44 44) u108 108),Z1967,Z1967⟩,⟨Z2822,Z7187,Z2822,Z2822⟩⟩,⟨⟨Z497,(R (R Z4248 u62 62) u126 126),Z497,Z497⟩,⟨Z1391,Z5427,Z1391,Z1391⟩,⟨Z2180,Z6414,Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z7516,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4702 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6596,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,(R Z7643 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1003 20),Z5060,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1815,(R (R Z5816 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6880,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4071,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u20 Z1212 20),Z5189,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2024 103),Z6150,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2849,(R (R Z7265 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z518,(R (R Z4364 u62 62) u126 126),Z518,Z518⟩,⟨(R u20 Z1415 20),Z5458,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2229,(R Z6450 u88 88),Z2229,Z2229⟩,⟨(R u124 Z3091 124),Z7558,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4915,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1565 29),Z5638,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2450 16),(R (R Z6644 u44 44) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3390,(R (R (R Z7669 u44 44) u88 88) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5096,Z1095,Z1095⟩,⟨Z1851,Z5976,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4130,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1321,Z5246,Z1321,Z1321⟩,⟨(R u103 Z2058 103),Z6242,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2868,(R Z7339 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z551,Z4494,Z551,Z551⟩,⟨Z1451,(R (R Z5504 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R Z6488 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,(R (R Z7581 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z790 16),Z4955,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,Z5667,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6763,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R (R Z7690 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z182,Z3816,Z182,Z182⟩,⟨(R Z1142 u88 88),Z5122,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6012,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,(R (R (R Z7111 u44 44) u88 88) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z455,Z4187,Z455,Z455⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨(R u72 Z2076 72),(R (R Z6374 u44 44) u108 108),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2934 113),Z7492,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4582 u62 62) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R (R Z6544 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R (R Z7617 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z926,Z4987,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5716,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7724,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7742,(R u1 Z18 1)⟩,⟨(R Z931 u84 84),Z4997,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5724,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6818 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z5133,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z6046,Z1936,Z1936⟩,⟨(R Z2785 u126 126),Z7132,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z475,Z4206,Z475,Z475⟩,⟨Z1364,Z5298,Z1364,Z1364⟩,⟨(R u109 Z2121 109),Z6382,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),Z7500,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z579,(R (R Z4614 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1493 93),Z5550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6554,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3309 124),Z7631,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7804,(R u1 Z39 1)⟩,⟨(R u20 Z992 20),Z5038,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1763,(R (R Z5777 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3885,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1195 u88 88),Z5164,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,⟨Z2831,(R (R Z7208 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z502,Z4326,Z502,Z502⟩,⟨Z1402,Z5436,Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R (R Z6424 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z7533,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4730 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6606,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3353,(R (R (R Z7653 u44 44) u88 88) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨(R u20 Z1008 20),Z5066,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1824,(R (R Z5855 u62 62) u126 126),Z1824,Z1824⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z329 72),Z4080,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),(R Z6186 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2854,(R Z7308 u88 88),Z2854,Z2854⟩⟩,⟨⟨Z536,(R (R Z4415 u62 62) u126 126),Z536,Z536⟩,⟨(R u20 Z1424 20),Z5464,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2239 u108 108),(R Z6460 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7570 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4922,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5646,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6658,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3430,(R Z7674 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1116,Z5103,Z1116,Z1116⟩,⟨Z1863,Z5986,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7010,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4147,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1329,(R (R Z5256 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z6266 u44 44) u108 108),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2877,(R (R Z7355 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z558,Z4520,Z558,Z558⟩,⟨(R u29 Z1469 29),Z5525,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,Z7589,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4965,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1628,Z5693,Z1628,Z1628⟩,⟨(R u113 Z2512 113),Z6778,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R (R Z7705 u44 44) u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R (R Z7751 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z936,Z5003,Z936,Z936⟩,⟨Z1735,Z5737,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R Z6823 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,Z5139,Z1158,Z1158⟩,⟨Z1945,(R Z6054 u88 88),Z1945,Z1945⟩,⟨(R Z2810 u39 39),(R (R Z7153 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z486,Z4213,Z486,Z486⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨Z2136,(R Z6402 u88 88),Z2136,Z2136⟩,⟨(R u124 Z2988 124),(R Z7506 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z599,(R (R Z4667 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1497 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R (R (R Z7636 u44 44) u88 88) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z7819 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u20 Z996 20),(R (R Z5045 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u103 Z1796 103),(R (R Z5784 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4051,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1199 u88 88),Z5177,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2009 103),(R Z6122 u88 88),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2840,(R (R Z7220 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z507,Z4346,Z507,Z507⟩,⟨Z1408,Z5442,Z1408,Z1408⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨(R u124 Z3079 124),(R (R Z7546 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z696,Z4907,Z696,Z696⟩,⟨(R Z1552 u126 126),(R (R Z5606 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),Z6618,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R (R (R Z7660 u44 44) u88 88) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z5071 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5865,Z1831,Z1831⟩,⟨Z2660,(R Z6973 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4104,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R (R Z6206 u44 44) u108 108),Z2044,Z2044⟩,⟨Z2858,Z7314,Z2858,Z2858⟩⟩,⟨⟨Z543,Z4442,Z543,Z543⟩,⟨(R Z1436 u60 60),(R (R Z5479 u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2299 45),(R Z6470 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7574 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z778 16),Z4931,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),Z5654,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6680,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R Z7679 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3794,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1121,Z5110,Z1121,Z1121⟩,⟨(R Z1868 u108 108),Z5994,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2757,Z7022,Z2757,Z2757⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4162,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨(R u72 Z2069 72),(R Z6354 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2888 u88 88),Z7371,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z562,Z4538,Z562,Z562⟩,⟨(R u29 Z1475 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6512,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3264,(R (R Z7605 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4972,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5700 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,Z7711,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R (R Z7769 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z980,Z5011,Z980,Z980⟩,⟨Z1752,Z5743,Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z6829,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1170,Z5144,Z1170,Z1170⟩,⟨Z1950,Z6066,Z1950,Z1950⟩,⟨Z2818,(R Z7176 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z492,Z4236,Z492,Z492⟩,⟨Z1383,Z5422,Z1383,Z1383⟩,⟨(R Z2157 u44 44),Z6408,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3023 u60 60),(R Z7511 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4688 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5577,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u126 126),Z6584,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3323,(R Z7640 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R (R Z7825 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u20 Z1000 20),(R (R Z5056 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1808 103),(R (R Z5805 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z4062,Z293,Z293⟩,⟨(R u20 Z1206 20),Z5183,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2016 103),(R (R Z6144 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2845,(R Z7236 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z511,Z4356,Z511,Z511⟩,⟨Z1412,(R (R Z5452 u62 62) u126 126),Z1412,Z1412⟩,⟨(R Z2213 u44 44),Z6442,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z3085 124),(R (R Z7551 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4911,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z5618,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R (R Z6634 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3384,(R Z7666 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z5091,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z5958,Z1845,Z1845⟩,⟨(R u124 Z2668 124),Z6984,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4122,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1309,Z5242,Z1309,Z1309⟩,⟨(R (R Z2054 u8 8) u39 39),Z6214,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2864,(R (R (R Z7336 u44 44) u88 88) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z547,Z4470,Z547,Z547⟩,⟨Z1445,Z5498,Z1445,Z1445⟩,⟨(R u45 Z2306 45),(R Z6478 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3216,Z7578,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z784 16),Z4952,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1594 93),Z5659,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),(R Z6752 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3463,(R Z7687 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3811,Z176,Z176⟩,⟨Z1139,Z5116,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6006,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z7089,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨Z2073,Z6366,Z2073,Z2073⟩,⟨(R Z2892 u88 88),Z7384,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z566 16),Z4551,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1485 93),Z5536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6536,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,(R (R Z7612 u44 44) u108 108),Z3284,Z3284⟩⟩,⟨⟨Z883,Z4979,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),Z5708,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6807,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,Z7718,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z7797 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),Z5020,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,(R (R Z5752 u62 62) u126 126),Z1759,Z1759⟩,⟨Z2575,Z6834,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z275 72),Z3881,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1187,Z5156,Z1187,Z1187⟩,⟨Z1969,(R (R Z6076 u44 44) u108 108),Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z7202,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z498,Z4314,Z498,Z498⟩,⟨Z1394,(R (R Z5429 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2182,Z6416,Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z7517,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4703 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6600,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,(R (R (R Z7645 u44 44) u88 88) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1004 20),Z5061,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,(R (R Z5845 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6903,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4074,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u20 Z1214 20),(R (R Z5192 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2025 103),Z6156,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2850,(R (R Z7272 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z519,Z4366,Z519,Z519⟩,⟨Z1416,Z5459,Z1416,Z1416⟩,⟨Z2235,(R Z6452 u88 88),Z2235,Z2235⟩,⟨(R u124 Z3093 124),Z7560,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4916,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1566 29),Z5639,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2455 16),(R (R Z6648 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3413,(R (R (R Z7670 u44 44) u88 88) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z5097,Z1107,Z1107⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z7001,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4134,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1322,Z5247,Z1322,Z1322⟩,⟨(R u103 Z2059 103),Z6243,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2869,(R Z7341 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z554,(R (R Z4506 u62 62) u126 126),Z554,Z554⟩,⟨(R u124 Z1452 124),Z5505,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),(R Z6490 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3235,Z7582,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z793 16),Z4956,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1618 16),(R (R Z5670 u62 62) u126 126),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2508 113),Z6768,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3817,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1143 u88 88),(R (R Z5125 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R Z2781 u126 126),(R Z7117 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1357,Z5280,Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R (R Z6375 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R (R Z7494 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4583 u62 62) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1489 93),Z5541,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6546,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,Z7618,Z3299,Z3299⟩⟩,⟨⟨Z927,(R (R Z4989 u62 62) u126 126),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3577,Z7728,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28730 ok28730)
