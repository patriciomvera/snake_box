import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s31855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 6420241635954756255760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 9298059827641410191404) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 140747017928712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 131952938975276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 9371954894725486215220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306159669) (lf 13959102484) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 47830836371475) (lf 963877532305375248) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309039) (lf 138552693194836) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9372063017957162926262) (lf 936857585284857894) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005338443943) (lf 774711497837576227) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 8264916056523206393896) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1130511269750145062) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304224686305) (lf 1153056760375722092) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 11745468585) (lf 9150404794865009737744) (lf 11745468585) (lf 11745468585)) (node (lf 65427317907479) (lf 9371765740242601426990) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192090799) (lf 107756703383560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046280383705464964) (lf 3178861) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 66524816023605) (lf 100067638165556) (lf 66524816023605) (lf 66524816023605)) (node (lf 8523620447) (lf 9298122883533751631926) (lf 8523620447) (lf 8523620447)) (node (lf 139104933028069) (lf 1071947978161569814) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399822) (lf 12215148598) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 139654889193596) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 16846028808) (lf 15906676933) (lf 15906676933)) (node (lf 17249018103) (lf 129756331606072) (lf 17249018103) (lf 17249018103))) (node (node (lf 31338833174537) (lf 878300895061114926) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124496039062568972) (lf 9150404808059149271080) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 138005219033144) (lf 7449976939) (lf 7449976939)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 109961766567966) (lf 3691421747) (lf 3691421747)) (node (lf 2040023) (lf 9371900848231422787630) (lf 2040023) (lf 2040023)) (node (lf 202317723697256) (lf 1062977062656868360) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 96217938911367) (lf 3309943) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558540946620442) (lf 123157516910646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818524) (lf 1117010363385823296) (lf 193520556818524) (lf 193520556818524)) (node (lf 69827109511283) (lf 134154378182678) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 7895990176750040891422) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 140747891392526) (lf 6912794663) (lf 6912794663)) (node (lf 14020088513050675347516) (lf 1062963874422947908) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3154485291) (lf 1116992774085738550) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 9150485872852442087464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 140750776918086) (lf 62129722662989) (lf 62129722662989)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 116559507521576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007711) (lf 900818886352961588) (lf 1007711) (lf 1007711)) (node (lf 16175177937) (lf 114358738927630) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187983) (lf 3359103) (lf 1187983) (lf 1187983)) (node (lf 1548349) (lf 123158724870216) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 9298167929425630068808) (lf 843843) (lf 843843)) (node (lf 140204444672231) (lf 936857585150640164) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6641602578041397330052) (lf 17046683715) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 8265042151815214858270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 137999849668630) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358953199) (lf 1108013065641574504) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11068532857727317475340) (lf 95667175669776) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556881) (lf 9298167911833444024360) (lf 123709085556881) (lf 123709085556881)) (node (lf 130307900154029) (lf 1130537662727225452) (lf 130307900154029) (lf 130307900154029)) (lf 3490079)))) (node (node (node (node (lf 548871) (lf 3359023) (lf 548871) (lf 548871)) (node (lf 11142328850567594819598) (lf 6641611572038928285712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 8855446056262632734764) (lf 1744981) (lf 1744981)) (node (lf 62129856929839) (lf 13958823944) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 24740152582149) (lf 3539297) (lf 24740152582149) (lf 24740152582149)) (node (lf 1107989974220161190) (lf 98967723868206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 900819985864589366) (lf 8389402717) (lf 8389402717)) (node (lf 68727597867093) (lf 134154378182676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256632915856606773254) (lf 11275624488) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341871) (lf 136353804124246) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 16844546070) (lf 7047258181) (lf 7047258181)) (node (lf 66528440393785) (lf 1098992669428711462) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100617059360903) (lf 900812289282998307) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 6715425583125804515368) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 1130533259983028262) (lf 132506789388457) (lf 132506789388457)) (lf 1157564759124345056))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 16174669993) (lf 1080943082922835984) (lf 16174669993) (lf 16174669993)) (node (lf 12618104422856248672278) (lf 963865983540789294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773485231) (lf 129749620293640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750364200) (lf 116560312827956) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054815) (lf 918844280247222336) (lf 6376054815) (lf 6376054815)) (node (lf 136905641074869) (lf 13959102486) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 999903581552459918) (lf 1335360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 8264898036627138740254) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 138005084798984) (lf 15369543845) (lf 15369543845)) (node (lf 16712114409) (lf 17181573176) (lf 16712114409) (lf 16712114409))) (node (node (lf 57728185999397) (lf 1008901980485435427) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 918826688061112360) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 123155906297886) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 8855446057362144362542) (lf 1745097) (lf 1745097)) (node (lf 16175194349) (lf 936826797213990924) (lf 16175194349) (lf 16175194349))) (node (node (lf 783713206245908614) (lf 3449251) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548443) (lf 139650191573046) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1135030259721961536) (lf 1843423) (lf 1843423)) (node (lf 69827109511223) (lf 1108015258624950294) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88253503491431971867082756) (lf 15033172035) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 8264952079822667284510) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 137999849668628) (lf 15638257831) (lf 15638257831)) (node (lf 141304224719037) (lf 1153049061109858372) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745468587) (lf 131954482479168) (lf 11745468587) (lf 11745468587)) (node (lf 7449698319) (lf 8265060171711282511912) (lf 7449698319) (lf 7449698319)) (node (lf 62129722466349) (lf 138004548681836) (lf 62129722466349) (lf 62129722466349)) (lf 3195157))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675319574692) (lf 136350717116456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 1080962874132135988) (lf 1827037) (lf 1827037)) (node (lf 17248952529) (lf 114358739206158) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 4094074925) (lf 139651399532616) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 8265105227498765598796) (lf 1925349) (lf 1925349)) (node (lf 136905775440055) (lf 1071971071530221604) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113556504708) (lf 783715955963707422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 9150539910550412492830) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 16846028822) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099734106334) (lf 140753327751276) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684992677) (lf 109960827043856) (lf 12684992677) (lf 12684992677)) (node (lf 132506252353681) (lf 6715398563727063498796) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104396091597) (lf 1130538762238869612) (lf 139104396091597) (lf 139104396091597)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 9371729694952907980816) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 810743594733699118) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826572574767) (lf 1044925280483049480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974220161190) (lf 112161863598126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 1144014369366474806) (lf 15101305037) (lf 15101305037)) (node (lf 68727329300533) (lf 891802890870751254) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777044239291965446) (lf 11543273516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 136354475212896) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 137998238859272) (lf 7852564549) (lf 7852564549)) (node (lf 13872496543863466164280) (lf 9076861025044543668262) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8486322024707362447522) (lf 1008898686447255592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 876619) (lf 8264952085320225423400) (lf 876619) (lf 876619)) (node (lf 136905372803241) (lf 140754334040102) (lf 136905372803241) (lf 136905372803241)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 16174653585) (lf 9298059812248247402512) (lf 16174653585) (lf 16174653585)) (node (lf 14967038151) (lf 1144009971319963694) (lf 14967038151) (lf 14967038151)) (node (lf 1080995317913796782) (lf 114362497417224) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080514063) (lf 3457393) (lf 2080514063) (lf 2080514063)) (node (lf 499755) (lf 136351522422836) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 1135017065582231616) (lf 17114603743) (lf 17114603743)) (node (lf 134705544077493) (lf 114362363183126) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1843345) (lf 13691543628) (lf 1843345) (lf 1843345)) (node (lf 1663171) (lf 7822194193255813709854) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 137998104985612) (lf 7986815079) (lf 7986815079)) (node (lf 1024123) (lf 140753326932024) (lf 1024123) (lf 1024123))) (node (node (lf 10920940896786378440740) (lf 1116999921649516590) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 121510062301381) (lf 1116985074618204200) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 1130538759554515012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260681))) (node (node (node (lf 1543626759) (lf 3424585) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 139648580960286) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040009) (lf 9372062977818008420398) (lf 2040009) (lf 2040009)) (node (lf 141303419363537) (lf 1062926485121597452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564827) (lf 14362001472) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 1135043453861691456) (lf 17248821457) (lf 17248821457)) (node (lf 69826975260759) (lf 8560036937906308562980) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517413531813) (lf 16107724912) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 16846028820) (lf 16577781959) (lf 16577781959)) (node (lf 9445872513899808129212) (lf 1071971073811923014) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15772016811) (lf 1144026468625399884) (lf 15772016811) (lf 15772016811)) (node (lf 1504253957554880526) (lf 8265096200508301541416) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 110016824881924623630434348) (lf 17181573275) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3162391))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134153036538020) (lf 98967589650476) (lf 134153036538020) (lf 134153036538020)) (node (lf 1810587) (lf 8265042163909842763828) (lf 1810587) (lf 1810587)) (node (lf 16577896691) (lf 936857583674245134) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 13087408144) (lf 5570224147) (lf 5570224147)) (node (lf 16980091061) (lf 131955086458956) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 9298167931624653324364) (lf 1925351) (lf 1925351)) (node (lf 140204310323415) (lf 8707908128071660404772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 878301993499017246) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477220814650114056) (lf 8855446048566051340318) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 108807456308923179341512744) (lf 138005084798998) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9408965512754617893054) (lf 140753998839926) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15906349229) (lf 123154966773776) (lf 15906349229) (lf 15906349229)) (node (lf 1080987069898621072) (lf 8264952087519248678956) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104127590573) (lf 140754334629998) (lf 139104127590573) (lf 139104127590573)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 9150395787665754980368) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 7379517380278345973806) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523735143) (lf 891803990382395400) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 3260777) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737953558569) (lf 131953073193006) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353229) (lf 9150485880549023481910) (lf 16980353229) (lf 16980353229)) (node (lf 139104933028083) (lf 891803990382395414) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 138554572243056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 137999849668616) (lf 16443580645) (lf 16443580645)) (node (lf 141303956300021) (lf 114362497417272) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1384489) (lf 107213926957100) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 7822239234749645635624) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 138004279394360) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 131953073684624) (lf 95668115193886) (lf 131953073684624) (lf 131953073684624)) (node (lf 14430150857) (lf 7822338317239982850094) (lf 14430150857) (lf 14430150857)) (node (lf 1974385) (lf 130855843250184) (lf 1974385) (lf 1974385))) (node (node (lf 2080497671) (lf 3342709) (lf 2080497671) (lf 2080497671)) (node (lf 516139) (lf 109963377180726) (lf 516139) (lf 516139)) (node (lf 17114587295) (lf 1117009263874179136) (lf 17114587295) (lf 17114587295)) (node (lf 9150688575524852891828) (lf 1071965570347876374) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 352291) (lf 14227767363) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 9297933719155262193694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751)) (node (lf 2089211) (lf 140753998102584) (lf 2089211) (lf 2089211))) (node (node (lf 15637749927) (lf 1116991674574110772) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 7822320299542938452008) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712109) (lf 1130533262130511942) (lf 62129722712109) (lf 62129722712109)) (lf 3195149))) (node (node (node (lf 4764917767) (lf 3490125) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 100066832859176) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 7896026217641687826484) (lf 761931) (lf 761931)) (node (lf 132507057856721) (lf 9076861010750892507148) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 149534722326536) (lf 3441021) (lf 149534722326536) (lf 149534722326536)) (node (lf 2056371) (lf 16912449600) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 9150503904843137646664) (lf 843877) (lf 843877)) (node (lf 113038991888536552793096246) (lf 1062939679261130788) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125905424130181) (lf 16912769148) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 1008893184392560670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 138005084798996) (lf 1908841) (lf 1908841)) (node (lf 14093884496544902529086) (lf 1153049061244076102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 59926403964941) (lf 1135039060579942512) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556937) (lf 8265105207707556298792) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873101) (lf 1130537662458789992) (lf 132507057873101) (lf 132507057873101)) (lf 3326231))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508503) (lf 112161729380396) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 8265060178308352278580) (lf 1826971) (lf 1826971)) (node (lf 16577880243) (lf 140751448162318) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243022085866012676) (lf 878297594512916496) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4362592311) (lf 117661971955796) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9150593983432754987092) (lf 1990891) (lf 1990891)) (node (lf 9372063017957968363734) (lf 114360349818918) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811120682653817520134) (lf 963877533244899358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 6641602578033813061672) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 137999715598372) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304358969585) (lf 1153056760107286632) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1433647) (lf 139647641436176) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 900814488306450476) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368016167084) (lf 738668406630367240) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424553))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 6641602564839673528336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 8265060173910305767468) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 13958807560) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9298239976024551850036) (lf 1810525) (lf 1810525)) (node (lf 68727329415253) (lf 114362363183124) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832446984211) (lf 10940039198) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309023) (lf 139652204838996) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 9298276029010826690656) (lf 1876069) (lf 1876069)) (node (lf 9372058511608756486326) (lf 1044949473900167206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100616656707719) (lf 774711505823563816) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638012101) (lf 783718698434543656) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 1130512369261789222) (lf 128108608430249) (lf 128108608430249)) (node (lf 9482770506747171700960) (lf 1153056760912593012) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1335435) (lf 3309881) (lf 1335435) (lf 1335435)) (node (lf 11745468561) (lf 9371765723749927010320) (lf 11745468561) (lf 11745468561)) (node (lf 65426780905495) (lf 900815587818078254) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735783) (lf 108856349229064) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401546) (lf 3195245) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 66524279119913) (lf 12080119860) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338079) (lf 9150593966940080570422) (lf 6510338079) (lf 6510338079)) (node (lf 139104933028053) (lf 1098969576328445974) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572064459407374) (lf 12214362166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223011896) (lf 6715371534432717832222) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676901) (lf 138004279394312) (lf 15906676901) (lf 15906676901)) (node (lf 16712130793) (lf 130855843250232) (lf 16712130793) (lf 16712130793))) (node (node (lf 57728185999399) (lf 819750800632234030) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601153036) (lf 9297978760649094119464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 109412288176133265261412394) (lf 17181925432) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 112160789856286) (lf 12282405043) (lf 12282405043)) (node (lf 15101239497) (lf 8265105211006091182126) (lf 15101239497) (lf 15101239497)) (node (lf 132507192107241) (lf 140753058463752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 711647915559436422) (lf 3342711) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564861) (lf 131953610063926) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 1135024762163740736) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440377431) (lf 135253889826838) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 8264925058224903012382) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 140754333843470) (lf 16040927463) (lf 16040927463)) (node (lf 14020088513050675216444) (lf 1098992671441977412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3020251147) (lf 109964249595968) (lf 3020251147) (lf 3020251147)) (node (lf 8707854107422429315212) (lf 9298059825442386935848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662957) (lf 140754334302278) (lf 62129722662957) (lf 62129722662957)) (lf 3490065))) (node (node (node (lf 22541129293831) (lf 3539279) (lf 22541129293831) (lf 22541129293831)) (node (lf 134702322573477) (lf 117659019165736) (lf 134702322573477) (lf 134702322573477)) (node (lf 778267) (lf 918833285130879028) (lf 778267) (lf 778267)) (node (lf 141303419314385) (lf 738668407972724750) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 4362575925) (lf 131954818023496) (lf 4362575925) (lf 4362575925)) (node (lf 942147) (lf 9371954905720602493000) (lf 942147) (lf 942147)) (node (lf 140204444672215) (lf 8560181053094384680996) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526040113757855906) (lf 17047249022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 7822338308443889827870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139051561) (lf 16844783638) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304358953183) (lf 140753059315816) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11068532865973856059404) (lf 98965710602256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 132505178579089) (lf 9371954888128416448552) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104396091621) (lf 1108015258624950299) (lf 139104396091621) (lf 139104396091621)) (lf 3522847)))) (node (node (node (node (lf 548883) (lf 3408175) (lf 548883) (lf 548883)) (node (lf 91277957943849737030778894) (lf 6715398548333900709904) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 9150593961442522431532) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211047) (lf 747687700647411720) (lf 7584211047) (lf 7584211047))) (node (node (lf 42332338626565) (lf 3162467) (lf 42332338626565) (lf 42332338626565)) (node (lf 135252682399922) (lf 100067235512366) (lf 135252682399922) (lf 135252682399922)) (node (lf 6241820749) (lf 963870381587300406) (lf 6241820749) (lf 6241820749)) (node (lf 68727597867061) (lf 17181573140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777031044682629126) (lf 11274838056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341855) (lf 138552827412566) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 138005084799003) (lf 7047258149) (lf 7047258149)) (node (lf 66528440295481) (lf 1107999868683468838) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875364007) (lf 918826688060915747) (lf 127005875364007) (lf 127005875364007)) (node (lf 630859) (lf 7379508369780556333096) (lf 630859) (lf 630859)) (node (lf 136904835899561) (lf 1130534359494672422) (lf 136904835899561) (lf 136904835899561)) (lf 1157564758855909600))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 16174669969) (lf 1143993478645547024) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248573974) (lf 1008901980485582894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140203773452463) (lf 17180327944) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17043571204107) (lf 3285391) (lf 17043571204107) (lf 17043571204107)) (node (lf 11511308769138242404392) (lf 117659824472116) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1040479) (lf 954873077803057216) (lf 1040479) (lf 1040479)) (node (lf 139104664461525) (lf 135247849521174) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302673) (lf 548928) (lf 1302673) (lf 1302673)) (node (lf 680003) (lf 8855193846986918133790) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 138005219033096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249018089) (lf 1062977062656868408) (lf 17249018089) (lf 17249018089))) (node (node (lf 57727112224777) (lf 1008901984982138926) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 954855485616947240) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 131951999451166) (lf 16308953267) (lf 16308953267)) (node (lf 2040021) (lf 9150593962542034059310) (lf 2040021) (lf 2040021)) (node (lf 141303419363561) (lf 882782497342128140) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206178758790) (lf 3506553) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 13422362688) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 1144037459110920256) (lf 17248821469) (lf 17248821469)) (node (lf 66528440279127) (lf 140753863868438) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 9150395795362336374814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 16844783636) (lf 16577847527) (lf 16577847527)) (node (lf 9445872513900345131228) (lf 9076861041537218084932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 7449862215) (lf 9150503887250951602216) (lf 7449862215) (lf 7449862215)) (node (lf 68726792233005) (lf 138004682899566) (lf 68726792233005) (lf 68726792233005)) (lf 3277077))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134153036538034) (lf 138549740404776) (lf 134153036538034) (lf 134153036538034)) (node (lf 1810643) (lf 1116991671687970868) (lf 1810643) (lf 1810643)) (node (lf 9445818464107210014928) (lf 1044913185855307790) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (node (lf 8389107765) (lf 116561923440716) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 9371909871923351961676) (lf 1990885) (lf 1990885)) (node (lf 136905775308983) (lf 1098992669294493732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368103) (lf 878297595452440606) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9298113863140357341214) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 138004279394326) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099734106302) (lf 1108016364176457838) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11611185293) (lf 112159850332176) (lf 11611185293) (lf 11611185293)) (node (lf 1008921229187940496) (lf 7895990184446622285868) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104396091565) (lf 140754334613612) (lf 139104396091565) (lf 139104396091565)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 6715425569931664982032) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 8264952088618760306734) (lf 14295916741) (lf 14295916741)) (node (lf 7584210991) (lf 1062939679260966920) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737953558581) (lf 116559910174766) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 7896107283534492270646) (lf 16980386013) (lf 16980386013)) (node (lf 68727329169461) (lf 114360215437334) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 13087637548) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 138553498501216) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 16844488712) (lf 7852564517) (lf 7852564517)) (node (lf 1693419988264583224) (lf 891820483057057848) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8486285992611741450374) (lf 1008913530189774888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 9297969753449839362088) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 138001863180344) (lf 132506789159081) (lf 132506789159081)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 16174620817) (lf 9372062961325334003728) (lf 16174620817) (lf 16174620817)) (node (lf 16577650887) (lf 8265042160611307880494) (lf 16577650887) (lf 16577650887)) (node (lf 1144046262788374702) (lf 140750776483848) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3154255887) (lf 3482023) (lf 3154255887) (lf 3154255887)) (node (lf 499739) (lf 138550545711156) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 1144024264971190336) (lf 15101321375) (lf 15101321375)) (node (lf 9298276040563618513108) (lf 114362497417238) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15033680016) (lf 13690830915) (lf 15033680016) (lf 15033680016)) (node (lf 1728707) (lf 7895981169550786134046) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1130512367516958732) (lf 7047274567) (lf 7047274567)) (node (lf 1040507) (lf 140753461166136) (lf 1040507) (lf 1040507))) (node (node (lf 10920940896786378424328) (lf 819754099167117364) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130306155323589) (lf 1134999473396121640) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 140754334285892) (lf 1941613) (lf 1941613)) (lf 3293449))) (node (node (node (lf 2617368583) (lf 3457353) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 94569274638376) (lf 64324987412517) (lf 64324987412517)) (node (lf 1117015867253227720) (lf 9372080992216517935150) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17248952559) (lf 140746884055052) (lf 17248952559) (lf 17248952559))) (node (node (lf 1224988445433233416) (lf 3375485) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056383) (lf 15033172032) (lf 2056383) (lf 2056383)) (node (lf 1843409) (lf 1144050653250650176) (lf 1843409) (lf 1843409)) (node (lf 69826975260727) (lf 1153012775078117412) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692598437) (lf 16644333688) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 9150404802561591132190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 138004279394324) (lf 16577781927) (lf 16577781927)) (node (lf 9335178535360133824700) (lf 1098992671576195142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8633859947400709554314) (lf 963886881576763476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262753647902734) (lf 8855392010868080934952) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 110016824868412175078228012) (lf 17181925584) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211543))) (node (node (node (lf 9740205152083120300038) (lf 3391835) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 9150485879449511854132) (lf 1827027) (lf 1827027)) (node (lf 16443662547) (lf 1062963870799069198) (lf 16443662547) (lf 16443662547))) (node (node (lf 115460667555987) (lf 878288798419763216) (lf 115460667555987) (lf 115460667555987)) (node (lf 16980091053) (lf 136353133035596) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 9371954907919625748556) (lf 1990887) (lf 1990887)) (node (lf 140204310323383) (lf 1153049058962374692) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 107212987432990) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 9150593953745941037086) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 138005219033110) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002361) (lf 9076861061328427384936) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15906218125) (lf 131951059927056) (lf 15906218125) (lf 15906218125)) (node (lf 8855446076609772716176) (lf 9297969755648862617644) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845)) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 9297969740255699828752) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 7896026214343152943150) (lf 1761367) (lf 1761367)) (node (lf 8523735087) (lf 114360349671432) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835717) (lf 3309929) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524816023607) (lf 136351119769646) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232471756) (lf 9298059833138968330294) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905641320629) (lf 114360349671446) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302559) (lf 12080930868) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 139654083887216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 16844783624) (lf 15638241477) (lf 15638241477)) (node (lf 136905775554793) (lf 1044943972181000248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 918841537910636588) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 7896026211044618059816) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 138004547862584) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 131953073651856) (lf 98966650126366) (lf 131953073651856) (lf 131953073651856)) (node (lf 1761493) (lf 8265060175009817395246) (lf 1761493) (lf 1761493)) (node (lf 62129856946281) (lf 134154378182664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154370575) (lf 3162487) (lf 3154370575) (lf 3154370575)) (node (lf 516123) (lf 112162400469046) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 1135023662652096576) (lf 1843297) (lf 1843297)) (node (lf 9298262528114529304756) (lf 1098987168514752534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9371720695450234617886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 140754333827084) (lf 7449927719) (lf 7449927719)) (node (lf 2056435) (lf 936857587298123844) (lf 2056435) (lf 2056435))) (node (node (lf 15637749925) (lf 1116999922052169780) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 7896107275837910876200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 1130534361642156102) (lf 68726792478797) (lf 68726792478797)) (lf 3326221))) (node (node (node (lf 4765048839) (lf 3539277) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 11274813480) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 8264961099116549947444) (lf 1007709) (lf 1007709)) (node (lf 16175177961) (lf 747675606019391502) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (node (lf 2056363) (lf 17046683712) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 8265105225299742343240) (lf 876645) (lf 876645)) (node (lf 113039213249465437307715638) (lf 1071946878650089508) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 99517413499013) (lf 16912449603) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 1080950779504230430) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642343) (lf 138005219033108) (lf 66528037642343) (lf 66528037642343)) (node (lf 14093884496544902398014) (lf 9076861042636729712710) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 59926403915789) (lf 86871082516496) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579145) (lf 9150548923247225389096) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057873069) (lf 1130538761970434152) (lf 132507057873069) (lf 132507057873069)) (lf 3359007))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 8265096207105371308084) (lf 1728715) (lf 1728715)) (node (lf 16309182643) (lf 1153049057485979662) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243039678052057092) (lf 878300893047848976) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592303) (lf 123159530176596) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 9298167936022699835476) (lf 1925315) (lf 1925315)) (node (lf 9372063017957968363702) (lf 1044926379994841126) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120685952352403462) (lf 1080971123556745246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 774711499179786280) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 1130537657895387172) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358904033) (lf 9076870070726705397868) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 61026049810471) (lf 6641539514444890226704) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 1008900880973955116) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 78069083783176) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3506477) (lf 155655) (lf 155655)) (node (lf 11142328842320922066958) (lf 6715389541134645952528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309182611) (lf 8265096202707324796972) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574827) (lf 91262015422472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 24740152582155) (lf 3490145) (lf 24740152582155) (lf 24740152582155)) (node (lf 135802505322663) (lf 138550008840236) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 9298276004821570879540) (lf 6510321749) (lf 6510321749)) (node (lf 68727329415221) (lf 114362497417236) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832447049751) (lf 10603749406) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 123159664394326) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 9372063005305799114848) (lf 7315726437) (lf 7315726437)) (node (lf 2039929) (lf 1062963872409681958) (lf 2039929) (lf 2039929))) (node (node (lf 127005875314855) (lf 783718705078321192) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 7379481348182792060968) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 138002669289510) (lf 136905372803301) (lf 136905372803301)) (lf 1157564759124410608))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 16174669997) (lf 900799095143661584) (lf 16174669997) (lf 16174669997)) (node (lf 12618104422856248672326) (lf 918829986595995694) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192058031) (lf 13959102472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524816023593) (lf 109963242962996) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 9371954895824997842998) (lf 778327) (lf 778327)) (node (lf 139104933028021) (lf 1107976775717404694) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12819095695) (lf 13087719478) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 756691603112132638) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 138004547862536) (lf 16443547845) (lf 16443547845)) (node (lf 141303956283625) (lf 134154378182712) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727112241161) (lf 819750794189783086) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601103884) (lf 9371765736944066543656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 107763146522757) (lf 3342661) (lf 107763146522757) (lf 107763146522757)) (node (lf 12148170899) (lf 116558836432926) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 9150548926545760272430) (lf 1843413) (lf 1843413)) (node (lf 141303419363565) (lf 1108015258624950280) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783705509597364358) (lf 3375481) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548467) (lf 136351656640566) (lf 1548467) (lf 1548467)) (node (lf 23623114846) (lf 1144031961552699456) (lf 23623114846) (lf 23623114846)) (node (lf 66528440377399) (lf 17181573142) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1351717) (lf 15033172003) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 9371729702649489375262) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 16844505108) (lf 16577798375) (lf 16577798375)) (node (lf 14020088513050138345532) (lf 1107999870696734788) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7181017131) (lf 112163272884288) (lf 7181017131) (lf 7181017131)) (node (lf 8707854109071898083468) (lf 9371846801737359360040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 138004280246376) (lf 68727060930637) (lf 68727060930637)) (lf 3522833))) (node (node (node (lf 40133315338247) (lf 3391829) (lf 40133315338247) (lf 40133315338247)) (node (lf 134702859460773) (lf 123156577386536) (lf 134702859460773) (lf 134702859460773)) (node (lf 680011) (lf 954862082686713908) (lf 680011) (lf 680011)) (node (lf 17248952553) (lf 936838891976294414) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187981) (lf 3441023) (lf 1187981) (lf 1187981)) (node (lf 4362575917) (lf 136352864600136) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 9372026963314640552008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204444672183) (lf 1044949473765949476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412490009117514285188) (lf 756694358199435294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8265060166213724373022) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 138001863180310) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358887647) (lf 1099008065410072684) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11068532865973856010252) (lf 100065222246416) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 132506252353737) (lf 9150666016837537234984) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823949) (lf 1108015261108060268) (lf 132507057823949) (lf 132507057823949)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 783705504295010320) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879364) (lf 9298167914032467279916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856897071) (lf 90163711868936) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217707533) (lf 3195235) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252212596902) (lf 11677466670) (lf 135252212596902) (lf 135252212596902)) (node (lf 8389369941) (lf 1008906378532094006) (lf 8389369941) (lf 8389369941)) (node (lf 66528306044981) (lf 1108015258624950292) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10256777044239291965458) (lf 13087604776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819292335) (lf 139652339056726) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 138005219033115) (lf 7315693637) (lf 7315693637)) (node (lf 66528306077753) (lf 140751448358950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 918841537642201128) (lf 127005875298439) (lf 127005875298439)) (node (lf 7181279307) (lf 7527082322370501181480) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 1130537658029604902) (lf 128108474212521) (lf 128108474212521)) (lf 1157563659344281824))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 11611218065) (lf 7822320286348798918672) (lf 11611218065) (lf 11611218065)) (node (lf 14430134471) (lf 1080959575597252654) (lf 14430134471) (lf 14430134471)) (node (lf 1144046262788374758) (lf 114362363183112) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1140973575) (lf 3375473) (lf 1140973575) (lf 1140973575)) (node (lf 516157) (lf 123157382692916) (lf 516157) (lf 516157)) (node (lf 778271) (lf 1008916274136809536) (lf 778271) (lf 778271)) (node (lf 139104664461493) (lf 17180327958) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843359) (lf 1597504) (lf 1843359) (lf 1843359)) (node (lf 1614019) (lf 9150341752166807830558) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 17181925384) (lf 1892455) (lf 1892455)) (node (lf 1153058410315284712) (lf 140753058463800) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57728185999369) (lf 1008913530592428078) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 1008898681950699560) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 1130534361507938372) (lf 16040943787) (lf 16040943787)) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 136350046027806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843401) (lf 9298167915131978907694) (lf 1843401) (lf 1843401)) (node (lf 132507192074449) (lf 936838891842076684) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 1564851) (lf 13690830912) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1135039055815114816) (lf 1843421) (lf 1843421)) (node (lf 66528440279095) (lf 747687701855387684) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 88255274414891845003001860) (lf 16107462768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 9297969747952281223198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 138001863180308) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513900345131196) (lf 1044949476047650886) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15772000427) (lf 1080976073842098252) (lf 15772000427) (lf 15772000427)) (node (lf 7449665551) (lf 9298077839840896450600) (lf 7449665551) (lf 7449665551)) (node (lf 110016824881924623630630988) (lf 138005085552756) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293461))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134152566751396) (lf 139649252048936) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810635) (lf 1135006070465888308) (lf 1810635) (lf 1810635)) (node (lf 1990771) (lf 140747018272782) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 10939924496) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 117661435084876) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 8855446073854818779212) (lf 1876163) (lf 1876163)) (node (lf 140204310421719) (lf 1107999868549251108) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 878300893987373086) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 9298122870339612098590) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 138004547862550) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099733975230) (lf 140753461969006) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15906218149) (lf 116557896908816) (lf 15906218149) (lf 15906218149)) (node (lf 1080978823225868432) (lf 8264925065921484406828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 12819226767) (lf 810727102059282448) (lf 12819226767) (lf 12819226767)) (node (lf 14832804037) (lf 9150395804158429397038) (lf 14832804037) (lf 14832804037)) (node (lf 8523735147) (lf 140748494503944) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772813353) (lf 117659421818926) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 8265042165009354391606) (lf 14832804045) (lf 14832804045)) (node (lf 64328208916533) (lf 91263223513110) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 16844505096) (lf 6778560549) (lf 6778560549)) (node (lf 1693419988264484920) (lf 114362363183160) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8486322021408760414342) (lf 1144006672785104936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 819747495453573160) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 138001997414456) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 95669055717520) (lf 92369580261406) (lf 95669055717520) (lf 95669055717520)) (node (lf 1108007568553951430) (lf 8855337970971087274030) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144046262788341934) (lf 127557308317704) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 25840603750411) (lf 3506545) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007677) (lf 139650057355316) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 1008918473160097856) (lf 17114587351) (lf 17114587351)) (node (lf 9298276040563618513076) (lf 1044943972181000214) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 13691805772) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8264916051025648255006) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 138002669076492) (lf 7047274535) (lf 7047274535)) (node (lf 1007723) (lf 1108019656671526968) (lf 1007723) (lf 1007723))) (node (node (lf 11342766245) (lf 954870335466537012) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1144006672785080360) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 138002669551686) (lf 68727060930667) (lf 68727060930667)) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3391821) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 95668786282536) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 7379517383576880857140) (lf 778333) (lf 778333)) (node (lf 16175194321) (lf 1107999866938638348) (lf 16175194321) (lf 16175194321))) (node (node (lf 149534722342924) (lf 3391869) (lf 149534722342924) (lf 149534722342924)) (node (lf 1466539) (lf 16107044928) (lf 1466539) (lf 1466539)) (node (lf 2105569) (lf 1144052852273938496) (lf 2105569) (lf 2105569)) (node (lf 69826975031351) (lf 114360215601188) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517145063557) (lf 16643981379) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 954849988058808350) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 138004547862548) (lf 15503777959) (lf 15503777959)) (node (lf 2089087) (lf 1107999870830952518) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 1117009268907638868) (lf 1417261) (lf 1417261)) (node (lf 1504262754990112782) (lf 9298113868637915480104) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 110016824881924623227781164) (lf 1130533264412213352) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3277079))) (node (node (node (lf 9740205152083120300036) (lf 3440987) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772698647) (lf 11543248940) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 9298059832039456702516) (lf 1827019) (lf 1827019)) (node (lf 16443662515) (lf 1071971070053826574) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801122323) (lf 878294295977984016) (lf 46732801122323) (lf 46732801122323)) (node (lf 138551150149804) (lf 138552156323916) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892547) (lf 9372062994310682837068) (lf 1892547) (lf 1892547)) (node (lf 140204310192311) (lf 9076861023945032040484) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952419553314) (lf 900827138461597726) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512069) (lf 9371954882630858309662) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 17181925398) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304359002353) (lf 1153052362060709992) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 130303739076749) (lf 136349106503696) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 9150404810258172526636) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 140754334679156) (lf 139104127393965) (lf 139104127393965)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 7379517363785671557136) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 8264961095818015064110) (lf 65426781003847) (lf 65426781003847)) (node (lf 110621361578709332567834670) (lf 1044926379994693640) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 774698310208405636) (lf 3342697) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279136297) (lf 138550143057966) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510338135) (lf 9371846809433940754486) (lf 6510338135) (lf 6510338135)) (node (lf 139104664576213) (lf 1044926379994693654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551816850382935736334) (lf 12080144436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 138555109113976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 138001863180296) (lf 15638241445) (lf 15638241445)) (node (lf 16712130805) (lf 140750776483896) (lf 16712130805) (lf 16712130805))) (node (node (lf 22542605918217) (lf 1080971124496269356) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153092) (lf 8264961092519480180776) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9150666052579047833768) (lf 138004682096696) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 131952939434128) (lf 100066161770526) (lf 131952939434128) (lf 131952939434128)) (node (lf 1843415) (lf 9150503890549486485550) (lf 1843415) (lf 1843415)) (node (lf 202317723713644) (lf 135253889826824) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 1007679) (lf 116560447045686) (lf 1007679) (lf 1007679)) (node (lf 193520556818524) (lf 1144030862041055296) (lf 193520556818524) (lf 193520556818524)) (node (lf 9298276040562678857908) (lf 1107994367903711254) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351843) (lf 14362001443) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 6715398556030482104350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 137998238924814) (lf 7986798663) (lf 7986798663)) (node (lf 2056427) (lf 1153030369411907652) (lf 2056427) (lf 2056427))) (node (node (lf 127554691580068) (lf 1008906383028650038) (lf 127554691580068) (lf 127554691580068)) (node (lf 8117504253868195217548) (lf 8265042157312772997160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 1130537660177088582) (lf 68726792478765) (lf 68726792478765)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 109962437656616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761883) (lf 9150404814656219037748) (lf 761883) (lf 761883)) (node (lf 141303419347153) (lf 882783596853772302) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 2056347) (lf 116561655005256) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 8855446071655795523656) (lf 942181) (lf 942181)) (node (lf 140204444672243) (lf 140748494667812) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229502117) (lf 16913031292) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 1116979577060065310) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642341) (lf 17181925396) (lf 66528037642341) (lf 66528037642341)) (node (lf 14093884496544365527102) (lf 1071984268622545000) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11068316684945203691532) (lf 92368640737296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724066449) (lf 8855446054063609479208) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127639757) (lf 140754334580840) (lf 139104127639757) (lf 139104127639757)) (lf 3440927))) (node (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 117659287601196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 9150593965840568942644) (lf 2056403) (lf 2056403)) (node (lf 9224480056519836713138) (lf 9076861011850404134926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 107212047908880) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592287) (lf 131955623329876) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 9371954912317672259668) (lf 1925283) (lf 1925283)) (node (lf 9372063017957968232630) (lf 140748628885542) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100617059377319) (lf 1116999920575774750) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012103) (lf 7379472340983537303592) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 140754334023716) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304224751857) (lf 9076897092324469669996) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 61027123585063) (lf 756683906530738192) (lf 61027123585063) (lf 61027123585063)) (node (lf 16309199059) (lf 8265042159511796252716) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 114358738862088) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375405))))) (node (node (node (node (node (lf 286727) (lf 3522861) (lf 286727) (lf 286727)) (node (lf 11142328850567594852366) (lf 9150359758868735950864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 9371909854331165917228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211051) (lf 108856348950536) (lf 7584211051) (lf 7584211051))) (node (node (lf 42332338626571) (lf 3514795) (lf 42332338626571) (lf 42332338626571)) (node (lf 104465887019174) (lf 139649520484396) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321741) (lf 9372080995515052818484) (lf 6510321741) (lf 6510321741)) (node (lf 64329148440629) (lf 1044943972181000212) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47832446984199) (lf 13087522846) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228243487) (lf 131955757547606) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 9372081019704308629600) (lf 7852597349) (lf 7852597349)) (node (lf 66528440393833) (lf 1071971071664439334) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127004935774343) (lf 92369916002344) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249747652) (lf 8264925063722461151272) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388489) (lf 1130531060959739942) (lf 132506789388489) (lf 132506789388489)) (lf 1157564759124410592))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745435793) (lf 954842291477413904) (lf 11745435793) (lf 11745435793)) (node (lf 12617996332616565440534) (lf 954858784151830574) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140203907735727) (lf 127550328602632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828891648401540) (lf 3342701) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11511056563710617616424) (lf 112162266251316) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8523604055) (lf 9150666024534118629430) (lf 8523604055) (lf 8523604055)) (node (lf 136905641205941) (lf 108856349229078) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14966579343) (lf 524323) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 7379454321087469649950) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 138004682096648) (lf 16443547813) (lf 16443547813)) (node (lf 17249018101) (lf 135253889826872) (lf 17249018101) (lf 17249018101))) (node (node (lf 31338833158153) (lf 95668450885678) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 900812289283194920) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 138002669535300) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 117658348077086) (lf 16308936883) (lf 16308936883)) (node (lf 16711852233) (lf 9371909855430677545006) (lf 16711852233) (lf 16711852233)) (node (lf 132507192107217) (lf 140753863868424) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 783713206245908618) (lf 3424633) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1548459) (lf 138550679928886) (lf 1548459) (lf 1548459)) (node (lf 23623114844) (lf 1117015860944044096) (lf 23623114844) (lf 23623114844)) (node (lf 69827109511255) (lf 140753058463766) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 15033720928) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 810734798640676894) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 137999715434516) (lf 15638257863) (lf 15638257863)) (node (lf 141304224719085) (lf 140751448604740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7181033515) (lf 123156241842240) (lf 7181033515) (lf 7181033515)) (node (lf 7449698375) (lf 7822338313941447966760) (lf 7449698375) (lf 7449698375)) (node (lf 68727060930605) (lf 129756331991148) (lf 68727060930605) (lf 68727060930605)) (lf 3178773))) (node (node (node (lf 40134925950983) (lf 3359063) (lf 40134925950983) (lf 40134925950983)) (node (lf 103366241173668) (lf 131952670539816) (lf 103366241173668) (lf 103366241173668)) (node (lf 104576584825608356753915930) (lf 1008905279020466228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16175145169) (lf 8560027918612425900046) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 8389140541) (lf 138551887888456) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 8265096220299510841420) (lf 1892581) (lf 1892581)) (node (lf 136905775440087) (lf 1062963872275464228) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526037914533249156) (lf 878296495940796446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 9298077834343338311710) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 138001997414422) (lf 66528037642281) (lf 66528037642281)) (node (lf 140204310388927) (lf 1108015264664830060) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11611234469) (lf 9664200720) (lf 11611234469) (lf 11611234469)) (node (lf 132505178546321) (lf 9372080988917983051816) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057823917) (lf 1108015258960576620) (lf 132507057823917) (lf 132507057823917)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 8855220860888101011472) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 9371954890327439704108) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523751535) (lf 114360215437320) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135252682399910) (lf 109962840309806) (lf 135252682399910) (lf 135252682399910)) (node (lf 8389369933) (lf 1116992771199598646) (lf 8389369933) (lf 8389369933)) (node (lf 66528305913909) (lf 140753863868436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292319) (lf 131956428636256) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 137998104625160) (lf 7315693605) (lf 7315693605)) (node (lf 1693419988264583272) (lf 1153049059096592422) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715398561535624495238) (lf 954870334661230632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5167996939) (lf 7822230227550390878248) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 1130538757541249062) (lf 136905372803273) (lf 136905372803273)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 16174653609) (lf 9150485859658302554128) (lf 16174653609) (lf 16174653609)) (node (lf 16577650899) (lf 1116988373153087534) (lf 16577650899) (lf 16577650899)) (node (lf 9372026984762366017710) (lf 140750642249736) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603766799) (lf 3408241) (lf 25840603766799) (lf 25840603766799)) (node (lf 499763) (lf 131953475846196) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 1117002666804314176) (lf 8523603999) (lf 8523603999)) (node (lf 139104664330421) (lf 891820483057057814) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15100797073) (lf 13423370312) (lf 15100797073) (lf 15100797073)) (node (lf 1630403) (lf 6715389548831227346974) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 137998104707084) (lf 7449944167) (lf 7449944167)) (node (lf 2056315) (lf 1108015258624950328) (lf 2056315) (lf 2056315))) (node (node (lf 10920724715757726105608) (lf 1116988376039227438) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130305886871693) (lf 1080956277062369320) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1130537660042870852) (lf 15772246187) (lf 15772246187)) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 138549069316126) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 9371954891426951331886) (lf 2040033) (lf 2040033)) (node (lf 16175194345) (lf 114358604988428) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 14227767360) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 1144046255204073536) (lf 15101305041) (lf 15101305041)) (node (lf 66528440148023) (lf 936839992964333604) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414894044026257412) (lf 16107044931) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 819741997895434270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 138001997414420) (lf 16040911015) (lf 16040911015)) (node (lf 9445872513900345000124) (lf 1062963874557165638) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745452171) (lf 1135019269370642508) (lf 11745452171) (lf 11745452171)) (node (lf 1504262754990112838) (lf 9371864816135868874792) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 110016382146554406048989228) (lf 138005219770486) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3326229))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1098981675319574692) (lf 95669054717996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 7896107282434980642868) (lf 2056413) (lf 2056413)) (node (lf 7986913395) (lf 936856484162600974) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 9664225296) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 123158993305676) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9150593979034708475980) (lf 1876131) (lf 1876131)) (node (lf 140204310421687) (lf 140751448342564) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724199943) (lf 819744752982736926) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477237857281687620) (lf 9371909846634584522782) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 108807751488355205487820840) (lf 138004682096662) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9445881521099197104318) (lf 140753864622196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684992653) (lf 117657408552976) (lf 12684992653) (lf 12684992653)) (node (lf 1080987069898653840) (lf 810742495222071340) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 139104127590605) (lf 1130538762373087342) (lf 139104127590605) (lf 139104127590605)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 16040452239) (lf 7379508356586416799760) (lf 16040452239) (lf 16040452239)) (node (lf 16443416773) (lf 819750793988456494) (lf 16443416773) (lf 16443416773)) (node (lf 7449960495) (lf 91263223513096) (lf 7449960495) (lf 7449960495))) (node (node (lf 112709673787525) (lf 3228009) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524279136309) (lf 123156980039726) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 8855337975369133785142) (lf 16980353237) (lf 16980353237)) (node (lf 112434528969722038816768052) (lf 882796790993436694) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 136355548954736) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 137999715434504) (lf 15906709733) (lf 15906709733)) (node (lf 1693419988130267192) (lf 1044942872669356088) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8486322024707295297670) (lf 878300894926897196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 7379517376979811090472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579048063144) (lf 16846028856) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 131953073684648) (lf 94568603549726) (lf 131953073684648) (lf 131953073684648)) (node (lf 15101255893) (lf 9371846805035894243374) (lf 15101255893) (lf 15101255893)) (node (lf 1144045712696983726) (lf 129756331606024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080497675) (lf 3178869) (lf 2080497675) (lf 2080497675)) (node (lf 516147) (lf 12214337590) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1135019264605519936) (lf 14967038111) (lf 14967038111)) (node (lf 9298276040563618382004) (lf 1062958370958917654) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 319523) (lf 14228414548) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9150359766565317345310) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1130531059214909452) (lf 7986864231) (lf 7986864231)) (node (lf 2072827) (lf 140753863868472) (lf 2072827) (lf 2072827))) (node (node (lf 128104447402149) (lf 1008905283517022260) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629957) (lf 7527172394363048755240) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 1130531063107223622) (lf 62129722712141) (lf 62129722712141)) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3457357) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 98967321215016) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 7822239241346715402292) (lf 761939) (lf 761939)) (node (lf 141303419347177) (lf 140751448145932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 149534722342920) (lf 3416479) (lf 149534722342920) (lf 149534722342920)) (node (lf 1466523) (lf 16643981376) (lf 1466523) (lf 1466523)) (node (lf 17248821457) (lf 8265060189303468556360) (lf 17248821457) (lf 17248821457)) (node (lf 113039213253971786519593014) (lf 1044925280483213348) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125906229469349) (lf 16644595832) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839069255) (lf 963857187447767070) (lf 5839069255) (lf 5839069255)) (node (lf 9076870068535266164902) (lf 138004682096660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14093884496544902529118) (lf 140751448621126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 59926403964965) (lf 1144037461594194016) (lf 59926403964965) (lf 59926403964965)) (node (lf 1504262754990080014) (lf 9371900844932887904296) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 139104396091627) (lf 1130534363923857512) (lf 139104396091627) (lf 139104396091627)) (lf 3293463))) (node (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 109962706092076) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 9371846808334429126708) (lf 2056415) (lf 2056415)) (node (lf 16577880275) (lf 1107999867072856078) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 878296495001272336) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8855446078252865290324) (lf 1892515) (lf 1892515)) (node (lf 135805189939383) (lf 1153051257985663012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811084653856798556166) (lf 954870333990141982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 9298275992726942973982) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 1130494776941264932) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304359002337) (lf 1153055660595642472) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8707709974640019669132) (lf 138548129792016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 9371765739143089799212) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368016167116) (lf 140754334695542) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 8264961079325340647440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 9150404811357684154414) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203907735787) (lf 140748628738056) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918813498284261508) (lf 3359083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953542185) (lf 139649654702126) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 8265060179407863906358) (lf 794719) (lf 794719)) (node (lf 139104664576181) (lf 1062940778772611094) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 13087703092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 139654620758136) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 138001997414408) (lf 16443613413) (lf 16443613413)) (node (lf 141303956300009) (lf 127557308317752) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727112241189) (lf 1135014320024813612) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052438445024641036) (lf 8855256902879259574312) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9150666052578913616040) (lf 138005084799032) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 10603724830) (lf 1466419) (lf 1466419)) (node (lf 1761481) (lf 9150539919346505515054) (lf 1761481) (lf 1761481)) (node (lf 202317723713640) (lf 17181573128) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 417835) (lf 117659958689846) (lf 417835) (lf 417835)) (node (lf 193520556818524) (lf 1080981565829988416) (lf 193520556818524) (lf 193520556818524)) (node (lf 2023543) (lf 140750776483862) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 7527055295275178770462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 1130531059349127182) (lf 7986798631) (lf 7986798631)) (node (lf 2072701) (lf 1044949475913433156) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 8855337967672552390696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 1130538759688732742) (lf 59930564993069) (lf 59930564993069)) (lf 3408145))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 112161460944936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 9371765743541136310324) (lf 778315) (lf 778315)) (node (lf 17248952557) (lf 891790796242731022) (lf 17248952557) (lf 17248952557))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150015983770) (lf 117661166649416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 9150593976835685220424) (lf 827427) (lf 827427)) (node (lf 136905775538359) (lf 936856485638996004) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229436549) (lf 17046986878) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035937878814244998) (lf 1144001175226941470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 91269867290646) (lf 62129454227529) (lf 62129454227529)) (node (lf 115457101795695841518534718) (lf 1099005866386817128) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11068532865973856059428) (lf 94567664025616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 132506252353741) (lf 9150593959243499175976) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 1130534364192292972) (lf 139104127639725) (lf 139104127639725)) (lf 3473695))) (node (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 123156845821996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 9298167918430513791028) (lf 2056395) (lf 2056395)) (node (lf 2007157) (lf 114360215437332) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 900827137522073616) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 136353669906516) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 9150666047623862812768) (lf 1990819) (lf 1990819)) (node (lf 9150697582724241866934) (lf 936856485773213734) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96218610196615) (lf 1144021518340046878) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399365) (lf 7527046293573482151976) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 137999849816102) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304224751841) (lf 1153055660864077932) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 61026049777679) (lf 7379454313390888255504) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 8855337969871575646252) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 1044913185854963720) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p31855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3afc26990308f371c14025804f008e013474c80491cbe08447508eb50e1a3aec75f84d306fe19a43c68eaf0e7e1d1c75b839b0b4218ec45e4063809603240278047009a3a640248e5f04223a8475a852f1d66033400380631d7d0856188876a80c719a411d4007809603240278047009a3a640248e5f04223a8475a8eb300c601940668007000206d4748850b0ae622543ca87e7029607540ed82390cc23ada064c04b009a011c19780c91d3615541b18197887e4082092c79b0f99032602690290096011c0248e5b019a065c10a80c9024a3a5210ac197009a40a402580491cb6085474ac705009a012c0238bb71d3a3a54816870d0e163a8c75284330aa23efa0cbc04d2052012c02380491cb6033481780c9024a065a818c66907e140be02690290096012472d8215032f065c816c047065e0a3c2a8843306c5065e023819700ca0cbc1bc835d08823262815c6550c6540a602390278aaa0de481050238cce0dec2ce501f88660d82800c4bb02653a8609f85490372064a74fc1b503d208d226ec6d909ba15ca74bc413082a120272ec4950781357e121828890870b9c18f481f9ffa207a410c2591dd51dc60ea82388da70b947c443ed8e721dc21ecc8ab1041065e139806300ca012c026804f0092011c003800107b20fb47598e5f1d5e3a64108813f032e063c27384f10a5a154c2a481b51d7a3ad47488ea70a161c2c2b988950f2a1f9c0a581d503b6407c75b43ed84e6012c0268049008e0fb474d902320010fb61978273019a012c0268049008e210c74b8d5f1cb635841b9835d099e4084273854d0aa23a8475283ed1d3e1b4c06480c5024e004403f90268da701340258047176e3a74031806503f21b4c3858e949087012c02480470aaa40044218e5ca04f0d441fd8480a03f0ecc33085fa899f133c1d883ea9fc314841db834a87db0ecc33083ec915323443e4488b919e22a2421c37320411e462948043069d1b4e29b8009000e141431d85a10ae6224c3c8888b11521394369861c8f3f21ec42143d987b209cc025804d009e011c3cf8eb320023a6a3cfc3d904e6018c032804b009a013c0238fe11d3204fc0cb818f0aa6153c2a481b51d7a3ae475a8e910f3e3a9a7f0c27307b2018c03280cd009601340248047065e400472d8bb7018e3a7409683791d2a0d7481083eb086614b41cc8ea50e163f827fec8d10fcd1e7e385879e9f7f19c437f4bb786f61fb62a390208f3f14bc284800700023ff42b9808d113a052c3cf87ec8103046404043d987b2012c026804920450f661ec806300ca0334025804d009e0124023901f1f7e0fb481086610452155474f839b176d407e72f82111d310f66025804d00920f6480f9022a04b0cbc1ae50239cc2084474d501f825a018c03280cd1f7e0fc41148a5c9f7f012c026804f0092408c10883791cbd0f6619a8065019a020c0258049008e407c80e849107b20ef41ca80c31cc10f661ec8acb05ca3efa811c3791d314086197835ea03f018c032901d089a29741108a76a03b0334099500f865e403a80dc2630a4e19d435d501987a23fb63d287de8fb73fb43ed47ab8fb61eac7d1c87d0989217e7d1885ea02f116426150158b4a18b2809c211037939761088e5ca0231ce40cb854f0aa61dc2807c55506bd40361108a5aa01704fc0cb485d90ba238c43e500989721ce408a876f042e04a2803c32f06c540167f484c2a0070cbc2aa8362a00304fc2aa81969fff0fec20c4ffd8a5e3f823e5c7cb01f93f8e2848fe29ff7238c42e4ff990823fbe45587ca917b0024000850d06763fbc2e648a5917a22927fbc6710d653fd639b87509fe7234441e4ff18aaa06527f7c8a5117a20fa433c8e310cd1e963d2885e8fff235c3ff4fed8f563fae43e84c29fd33e6443f486d910e21b27f3c7a310d51e5e42087970f9603ea7f2c49907853f8e28686408ed71ce43b54fe180120004284833b0ae63f7e41e88d111293f7634582eb0e8522b6456863c9fb715142ca459f89ce1bea2cec59d09ce167a7ecc4f309f218b27ebc4e709d218b2470c54b0df522b647088e3115922c63d288b09fab1ccc255860f0ead3f4e16a821e9fa305040a182de9f131ccc3078f889f9f1cdc17985f50ea53f362b3863e9f6f0be47db4fcb81521e943e080d49f9322bc18d47c3906a03543d3c7a70f853f1e417881391ae204a7e2c331066612027e1c3f508213f0604d815b03ed3efe4f48fbb14813ef61218f8a9f7702c42568f969f17072417782de91ab1cc4150868b06361d04457cf99105d1e8639882ed0b8e18f445688af0f561e8442e88d50e8a11547c54fb985f60be460c4fb784820a027dac52506a13ece3f28fb1919e1fba7d7c08301a918d619182ac8c6718cc27886349f5b02c47c840c7818e00640644fab905a0c6a41bc8eb06361ea63d4883690231ea44084fa98e6612ac3ae4fa78f22222c2724fa59f3e1d727d1c8b311cd3e861038f9f91ce2036459880c9013238c4044f9d82aa06f27cdc63d0e8a22bc7ccc8d711a93e463998f909f2f044c17e831f02423e564168f9391c61f6a7c8c4ad0226183c185875d02423e3e47487e1910e1f827c6c8e311c13e2e22c83d49f130bfc255875d1f0f0c7c191c8e111c620b2190c49f09850ab619182ad06413e1608984a305fa047a263c6130c7d131626384550989) (ReplayFast.packedGroup 6 0x2132446c04f064e42fc7764643809e01c230bd01f0a8a190c28b90dd1d9e013430b90af009a01c230bc7af0f6a1ecc468882b10f6223442787f50c2d433641e88d10f5e01c21dcc3b9069d190e321901ea193146c86950b980624332321d0af21923b3c0268ee700e21ecc85c887b04e6190a864d0c9203f3b84197854506fa407a864c13f0a8a06e486450e1a15e01c286fc6dd0a0143760dc865b0b2d0a16141828505bd42fe3da882b109e42fa86dc82b11854366468888d09c9110e3a384430d65065609f81949177233c45d50d78a8e0ddc28d859aa1ab3b3c0d08ed4a09b41342ce40dd80f60374062504d8cca3bba03ac137009a01ce29f904c800301cc0008074a1a70ddc2ca50bd864a00c419e466d8b4a18c2321c7f52185185e2a0813702ee07e41938545217a13e433684e50c2e3ba43218630a16b14fc85a8eeca1a304dc0bc81730a7607e4774864b0ec218ca867c1d105bd433676f837706bd432e2a3832f06fa0d7a864c193218f42dc10890c59dd20f3473250c3826e15040bc50c18e563bba85fd08f1d2542ee09b827502f242ec3f750b98a8a150409b83270f5e1ed43d990b911a220ac43d864f111a213c3fa8ee9217a168433684e4a17b0c9c09b854102f20d64139841b0dfd42e62a08137064e1ebc3da87b311a220ac43d888d109e1fd41ac8177083607e485c86fea177233c3d68072a17313e4336863109ca168477450b784263a8285ac71f1ddd42ce12782a88677383c19d90ad835a3b5219dd0ad06760d941b58ee100c23b3c74990551dd639fc8588ed4a127424c3fb50b184ea1c3412c881d20fd4156007801f0a4a105c1a8433b9dce011c82a80611d9e3a4c29a8e7f005a01c43da87b3105621ec44e87f50ae615c438286390c763ba419d8eeea0ab42b48578ee11dce011c76a853300e242343da87050e161c344158eef1dda3bac44e8525082e19c42b886b30d7218ec3a48ee904ce090c82a50af805a39fa856cee71daa3b7c707836d0062011c85687050e161c347778eed1dd6135433890af00c2017c21985511d9e399437c85350ec2420c0ff8ee8a15f383c0d68edf06da00c42ac8ee1070e14cc03883250f5e1ed4468882b107a213c19e83590812106c22950ad835a0db402390ad1dc201847678e93026e14d413a90a5208205e2856c1ad06da00c484650ab90f61fd2854c47507750cee09b8179212a05dc1398eed03f2152c3b0905509f218ba0f9c1f301420e641dc8edf00620cea853c00f00321414773850903e63b7c1dc80a0a14b14142b950a3a066224a850c25901f9427e37d86290a0142768278e64a13714c40d686d9055219b412786b8a01f018480750998ce21494280484ba11e212c0874fb5865a3ed284bc04b021e000c038509584f641fa849c82b113a15ba848c36506ea15cc2848ede9c9b00bc0158e4c909741e4425508f8a7a108c1ac508da0ce013c845c89b00e20a3e43d87b2851b0a34166828ea1131464394859aa05b04d481650878d66091c300507f826e41fa842c13704ee068c0bc90410ae918de31886370ef21db2841c137034205dc840d04300e141fe29a805702f141f6197835aa0f704dc077827502f2043c3f9907991561f5283bc05f06bd09c60aa826d84e20b141364ff180c23fc283ac43306b50e061c0851b0b292fbe5f98c6d05da2fba5f9c2e705c60b945f9507388de11a4188876ca0e31b9410a46bd827a00fc0b046b785fa128c75146018d7a13ac35b45fd8c0213a42fe506f85960b0c3bb876ea0db1cc4247808d1d5e172c0f1906b91b6200e4598802a0d31a2c3478cba900f20e440350678a6615ca832c1c1040d418e2948168a0c301ec04e505f8ce21ad282ec30d050d3e9610387331f49416e0468aeea0b320ac44e47018e721cdc3c346fd8dfa13cc3805057818a072c03d81f69033232440c50558a961d8437d505380f6027a828c3fd0cf9413e03d80c2a09b09dc0bc504b803a1402824c32700b60d62823c24305bd411609f854f0a01410e7d887aca0833ec4449503f9b3e09546ac4f9b8e623e6a81ec5010e7619dc240503b8a86165a81cc2c1105a238c412444388861e3281bc2fb0635236646c88c78e261e8e3d188c6a06b0b9c3a04e4b864a0cea01ac035007a392a819c8cf108d052e09a814a8e831cc43a050318e620bac3a0502f8a861652339c73b0ce61202816c2550a1600e40a6481d85521fbc467881ca0531abc3a74fbf8716121c1cf4ebf896e04a2053c4b9062e1dba051c0a30022029a75ec49506820ef275dc739096a1bd43b64eb982260c1c05d812090870bec4214eb78d561a742804eb58e661b1c3ab4eaf85da172c3a24ea785ce1224752c49d1d47130c74ec31f074b2214443883487430e8422c83a49d2b1cdc24b86a30ea53a4624785c51f35397e2148fe70fb91d4624c87509cb71cdc3a787510ce2147c28047958f5e1e4e00687950f2522f639c86dd0eda11cc33e47e789861d743e6cf8d10f91e6e18a83ec8193146c1a540658a3a06dc2cc40638a16052a003c04b009a013c024804701923acc72f8e9904223a8475a80631d7240ac75380070e160192003c04b0192013c023804d1d32012472f82111d423ad409f80631d72153c0c98eb32056001c29880659d7a1d8475f4063809603240278eb300ca03340318ea70f36)) (q (ReplayFast.packedGroup 6 0x5e629a813706b605e2435c63b0ad90d76197841b06b921962a69020877314841dc4847861a3ef23fbc82b0fed110e0d18442904b152c85047d980fa03123e8c1a321611f2e2338825085110860d1870b00e60d6e820857280070d6c70790ad1c1e42fc001441f8aa241d2087c0612041000e76a8e0f1cfe00b4001836506b60db476f836b1dc21f4474980ef083e106c2198eed0a6209e43e5810f0fb21f5c415887b1186208c36c866f1dd6149477787272135107e001836506b6383c1b58ee11daa39fc1b68edf1d2621ac196855906c214b42a885551dda0a3476781bd04f2208483d8875083e1084227844b173a2e6424284bf107b103443f87d591ae21923e8c32d06b61c343858eeb1dda4154219855106c1137601880708677046c09940039c1e0d6c001833b083610cc7768e931daa1c2c13c90030a6213723d9c13703fe05da19ec32506790cee19d90bf1c1d0cee76a833b21c2383a19dce0f217e0cea1b1c13702f10cee3d9887b0fea1ed4415889d00060cbc1ad8e930676110c76780610aaa0d8c1b08eed0a624242221c1370a6a432a1b1c36300050cee3d9887b0fea1ed4415889d065e0d6c382870d0e163bac7768eef0aa219c482c90a704e63ba483f852f1d9e01841b083751dbe14242b886390c763b9c28f844280073b8476a833b1d9e000c74941f38a9619b2001ce0f009e0d6c2998327209a42ec13a90d50052000c72680cd0fe21fcc46888ab107a1f540f98109023602c484e433b9c1e013c1ad8533064e211c74987d11daa0d6c19d8eed0e16108c5ed845117750cee3e88ed51c1e013c19d882b0f6a438219dc553027e0d6c299889d0676064c02e8e65079a3ba485390a50aea3b9c31c866ca14f0d6c382870d1dd63bbc33890a18ec21be23e8ce0f009e0d6c29983270fa2211e20d884706b14206067806e8fa3383c02787d121c10cee1088213218907ce0668e0f06b6006485381f3067541661ad87050e1a1bfc3388eea8fa3383c76a8e9306b615640de804f064e1ed43d9882b10f6213c44e8823211e3bb42a987d120ce140c28385091dd63b7c38e8671082e1bfc35c827321651f461ad8559037a383c02783271d261ed4415884f211e3bb42a98ed50e0a1c347758eef0ce21be437f876104e605f47748e0f009e0f3473287ad119e1f447498e7f01de042408d80e1018d137644e88c309b9400e41587b50fb2425a772c02d00e10d8e2a8832f06c521d676a832f06b63a4c43583610aa21554776828d0e1609e45d0486b86b6018482a8ecf21623baa1b1c06106c5209643588c910e91fbe03090028fdb41643da437da08601aa1afc32f06bd0dde02b907a86b73b94860835a86bf0d941af435b904a3b3c76a8e0f009a3b941ad85191dd60ddc77688211cfd0dde1bb8ee506fa151c197836520e90d6e76a8e0f06fa1fb474988251d9e09d402f8e650342013409b8ee50a8e0cbc1bb83650b2a193c774853b02f21fbc3f988cf11561eb43ea835b0836044408780b1000601aa451c1a1009a14fc38490c68fdb0df41bb83650fda3b92412cee506fa151c197837706ca01841af47e789421f9a410c2590e121f2240ec8d111450df61be90c11dc91f260d08277103a01ca1bece0f1dc220947678e931dca0ddc1b48edf1daa0684857854100b643543f888d10f920df473f907b01de106c2118eed0a8a435c41080f891731fdc34b882b11712096772854906ee0d940dc859b0a363b7c1b48e0e8f9f238c41282c08f9709e420b837d1dd61f3c33787091056230c36c437d8812105c73f8eeb01de42821bbcee506fa1f2c0308ecf1c1e3a4c023801f1daa420485a8275034204dc2a381790fde1fcc46788ab0f5a1f5403890970062106c76f837706b542067678ed503423a4c13a90810a7e14ec7768ee90c9e432476f803100e21ecc43d87f521a23bba864c547219142060d08275026e42040bc47cb86fa1f2c7724c6f8ce21be2425c82b0fb1210612c840b01f91f2e7078ee11d2631bc76a8047215e0e0c228843f08923b7c86d90af1daa0c9c02385491cfe03bc3e58eed084609e442547cb9cfe3b5486e90d710823bac455825908161f2a86ece7f21ae3bac288840b0679435e28c86710d721acc37f824305e2099a637ce931c1e3b8486b8ed5008e42bc63790db9d9e41360d0807120864352637ced50a9242247758e7f04da0964826872308823bb42118c6ea1af06647498e0f1daa011c85780710f6621ec3fa90d503723b3a86ac27521850df61be8e0e9fe304fc7f850c780e619bc36c90db0fed42e6375828c86a30cb41a84ea189d218c226fc8cf0fa10df67728ed521823a841be84df0342431a26fce9306fa3a8485c804b00e21ecc43d87f509be431e76785470a0606e486e90d7218d137e26f84d9219709d40bc43b9865a01041dc50c7a1963b9a750cea1218e4352865c50d1dbd431e8658ea19dc23b54857837d09be13648718ecf218e3a82871c04f00e21ecc43d87f521c605e21bed0c106f901ce09b8072908f211c46787ad009e4382871c2751d2542068579080a1a716842e7461791a21f2407c437d8c2e435430b819921960df482650cb8a9204fc0cc8193218e3b8285fc04b1d2542e62a3832f2171185e30b90cb1dc122361088ea08c2f42bc30b804f111a01c2855c32704f6423c861901fa156) (ReplayFast.packedGroup 6 0xfc09e887501be3d6c19780651ee62edc722807b00be009c07680db209e046c86380710f5a3ec426f90b50836042c76450c79c8a012c76450b580be3914062900703f2155485a50b39c8a012401f80651ee63dec3d6828f1f62226c8598f11217707fc1e243cb86e615da06fcf7b07960f3473e80df1ecd42d61e28f10a1673dec0328f730a5e2edc0f581b502ca140c2938f2f0ae61c347be487588ce39121e5ce450796119e0168e8c87970f2c7a58f6706fe134c1da83ea879739140278bb7219a01947b985091c8a013c0418f7b0a5e2edc6f18de700e21eb48198359078e0f2c23347e99c8a3964015806a8aef010443a4467867a392c24583f50746215c233451384ae144a1bec5190e4a1652032cbb71ef639143f480651cb200ac2bb81b91e2214ec85990b51cfa033c0ff837d02ed42d61b28f670cce038c86150b39ef642ec2bb50ad8a7600ac06790ac8a27144c0a650a78cce03ac86145779ece0e142bb5023870a3d9a446c3930b610dee121828a80cb39148598065005200bc8538ef480cb3d9c859866701d21fa45db8f7b1c8a0194788853b06f61eb4038836520f63d6c2a38e930b3239f428e81ff1dea431c0bb437b9ef614ec7978bb7216901967978f672166199c3f48bb71ef639142a4888d1cfa432403887b107b20f347ad837b20463fc403285990e0a09cc77a85190552095c7be50c98a920d9483d859d00ca16647ad87051dea140c28c8ff11efa09cc12b814d103f207c15447e99c8a01340248f11111a39f207ec7e901f942ce7bd81b91e2214ec722804d03763bd47978f670cce03a45db90b3218f391401787f5051e43160388365218541ee722907b06d201047a550c389a60fc285dc1b91e2214ec722804d03763bd40178f2f176e42ea860c771029142fe0fc88d0a17701c43d690b59f6242ce84c8ec8a15b07fc037904302ed15de2bb8f80976f3dec72290ad1eb642bc72290b31dea06747888061176e3d9a859c547033214747b3837b0cce1662858c555032542b672283cd1cfa42b4857cf73035a3cba856ce45111a3c44855c1a11e5d41ee722836506d241ea853c1eb2105428626f87e4a13f392c7ef8570a13b19441f8509b807609540a6509980ae09d41b150918a4e059a847c72b1f014236121830d051542162739020a10714740b2507f8a123d2a83dcf671e96146c43a50778a52059a83ac52902c941be0f581649fdf194c7c047e99fde1fa2836c3b507e5418e10b80dc878b14d40d28176877f0efc23683c4904b1d84412500b843a153c8054eb5843a3ad282cc30f05151016202867901e5414607781088f2f1a6428043398f2e0ce2826c4c1104e21fa820c24304cd40be2a98192a05b1b6443b88989ccb092c732502983a2140280fc31105bd4046249874aa00715348034fe180ae110a7eec49107753f66283870d0ae53f3e288833c8aef1cac7e745758aee13642ba48d78e16235a7e7c6650b393ef637f86f9061e3ede25c81289ddf0e540404eed8f321fd2775c72908313ba67708509007622547f9833c9dcf3e4c08f4ee18a1215c276fc54d06c13b5680f8eb89d9f162c39187290cfa140275fcfd7205d20967ec88249d6b153c0c94eaf8aaa0d82748c54706c102d605a879291c7152c84f48d78a6a4212468c04d2105233e1b5908c91931cc474844218a6a10823e4c04d0f9122fe176906c916704fc8084875865a21d2451c27711452086026882091570cb484c489f80b642aa448c327211d223e02d90d480c704d403148878e623aba442c737205121ee2538eb4823b044c08e4121822604820a7c135029d052609a8148829b04d40a64339864a0ce219fc325067d21e61498fb68247044c091411f8226047a0bdc13702f505ce09b817286b30c9c1ac4177826e05da0bac13702e91d6639987588ebf1ccc3af475b8e661d6a3abc7330ead20e63988fdc8e871cc43a147458e621d123aec7330eb91f8e41c87e28f8b20e43e24829910e20a2430c8871109216644388609057221c42c479d90561e723ddc82b0f751ed641587b48f3321ec3cc484d90f621323ebc87b0fad215e459885690a722cc42947fb91661fea3e0c8b30f8121464648850902b232440a47f991921fe2413c8d7104d1e3e46b878e90ab235c42a45a391c6168a438c8e310e1205e471881690ef22ac45f47b991a21ee2006c8cf0019168e44f85a289cb22442724873911e1392233c87708cd21c64388466905321e4233482790e6119a160c82905811e3e41382c0801b1e3c00647998f3200323cec79d00193aee2a6907c9d73016c8614e93865e41da73fc13d20c5399639d9050807312c48374035807200d2726c1151d7d1d4639b87509c1f12b475c4bdb835240b25ddc32d1fc1032619680c880cb152403240f3822e03ca33ec73b0cf9074e0a081d28ed31ce43b4476d8e721db23b7c7390edd064e09f8192832304fc0c8439786620e5a0b4c13d02d1059e09e816682c704f40b14165827a05920c7c13f031d0d36196834c86a70cb41a945b18e7a16c23a7c7370e9d1d3639b874c8e971cdc3a54361865e0d82126c1430499101e199840682c304f40b04129822a04a23a9c7370ea50d3e196834e86970cb41a5488d80ba2232461c3111d75029e39c80a68f230cb43c8489d89323f3a43ac3b5069d0d6e3c586a30f11))) (q (q (ReplayFast.packedGroup 6 0x150c722806f06d23d2c7b3864d211e0e02037c06300de3bd4797806500920d7c2bb8f5b036e3c4443a90c701b603b43d68fb100ed0d7e8118062841715040bb4077911e3b22031c06f1c8a018c77a8077009a082a03bc0631dea01dc7ad8f7300ca1534024805f06be3914746802d01da1eb47d8806f036a3cbc78884431d9101de72284671c8a3dcc1b580631dea01bc07687ad1f6201dc1e2820b836a3c4203bce451ee60dac07687ad1d923ec406d804900ca01dc13980cb1e22223c79740cb80ba402a03bce451ee60dac07687ad206614cc7648fb106b2137c3d7832701b6012403286031d723c4402e807720a23a3203bc1f90152046c7078101060e032c3ef8077101a1e4c09c820a81db036c0388e4480c73dcc06d8049015201943018e451bc6379c017842d1eb6013c1b580ed00ba3c44038850b005e1ebc3d68ffd1f62018c0a683c505d2070440540ed9ee610b47ad8bb71cb2391406d836b005e3cbc00087af1ffa03b25dbc04920c60192216c04900ca017c6f280650a9a012402f835f1c8a00bc06d842d0fd60a3c000442d885a3dca000c00100e1202e29a804d078a0d8c1208301101501be0328049042e01247b38bb700dd37968318e5890171e3c40582068f7312c43b6457780be219226cc40b1f9d133e294837f0aed036e024806503320a9c06d8f10854f017475a40dba156391205ac275054d01e606690c28093036c7888e451cfa0124746802d1e5e068403c80cd00d602d47644431807e059205ac7ad09be3ec43d78137213209d407784e102e602d4828407980f23d9a1e5cfef00c901e621884d91d1a391479780db1e2206840168e7d00922edc1e5807111a21ebc0fc87b91ffa08e40ea84cf00f23bd2434c82d063d133e12a814887973a345db84310a06391479780db1e2206840168e7d00ca0d941e58f730a8637942cc87af0f5a06ec7fe8fb11dea21a412a81f921810f2e1b285030a12142c2838f4b1dea0f2c7be44319d1a391479780db1e2206840168e7d00923d9c5db84cf1ee637a40358071019e0db472c8f4b09a610c26f4c0db1e22133c7b98f671d1a2edc7228f2f005a39f402487af0f5a1ee47fe8fb117b60f1477a81f90472075403cc1eb1cb201e4067808e899f3d9c7468bb71c8a3cbc06d8f11034200b473e8de50f5e1eb47fe8fb1099e07e44344de59c8a0124862486981b63c4472281a11cfa01244344bb78caa0192434c17304ea3b22267c23b047206ec0ea814b1de910c61bf906c81fb14a407e43538cea093211bc37d1f01065e0cb900683cf21a421240e98a52010c1a940db80ca391406d80e90c9e42ba087c5ad03a503a603282130a9e3a8403282130a9e06640c9800f0322066472280651bd2379479781a71dea05940b381e903ce090c16f83110c65036e03282130a9e036c7b990b70372193c0078191021e18c431985ad06220a2c162824302ce08dc11d81f701d23d9a087c0650c9e3a8206dc0650a9e39f4722843101b60d941b5810f1eb5036e722804901b639642678ef5005e01c2267ce45036a07ac01f81650a5213747a5443180ca084c2a78de91bca10c477a81b5032606440078f670caa40ac318831109d216b40b2816703d2411a218c7af1ffa10b679780ed97b63a3206fc4f909d21ae2032c0651d91036e0158049210101be070823a8003001c000406581da391406d8e5900562edc02580711ece0a3c44d806f1dea019431c80de80cb03b47bd80651ee614bc5db85711dc2140c2838f4b1efa0dfc1e5c41701fb010c1a840df8f5a3ec4722804b01da036c72c8bb71ef6037c73e83cd215a3d6c78880fd204d037e3d78ff301c6134c0328f7307e2037c1bf907e81bf03b472280db1cb200ac216406f9c8a03b406d8e5900563dec0328f730a5e2edc2858f6700de3d6c06f85710c723e041e587af1fe60f3473e80e309a210b61f783f107320dfc7258f4a87972edc0768e4501b63964025802b00e1037e025802b211501be0328f730a1603b472280db1cb200ac7bd852f176e0de403780cd01be3d2c26983f107d618e41cc909e80df0de40328f730a16391402580ed01b639640158f7b0a5e2edc03787ad051e3ec444d80fd0ae218e47c084d101da036c72c8bb71ef6391481083f10aaa038c78890ad1cf903b60328f731d9203b477a850b079503b67228ec90096036c72c836500ca3dcc7b3836b1eb60db47a580df00562edc6f48de50f220e9c1d880ed00d640943d68fb101f90f2e06d8e5906ca01947b98e451ece0dac7ad836d1e96037c0158bb7009601ac72280651ee60db47a5836b1eb63d9c1b280db1cb200ac5db8de91bca1ebc3d68ffd1f62053407e83cb085a03b41d3902109ce13c41a78011072d10b61d8841506961494746825b1ef903f60328f731ef63914030805f01f90f2e72280651ee60dac7ad8365204903f678890bb1cf903b6218842d0901037e7228de91bca03340678e7d00be134c81284cf07d610c421683a70901036e0328f73176e391406d836506d60db47b38f5b1e9601041da83cb0f220d3428185251dea10247be802f1d1a3b2412d80ef01fa053206dce4501b6012473e804d1e22011c06ec21101b9036e0328f7301b63bd42858875176e391403887af1ffa053479782551d19036e43a8bb71c8a036c73e804900e2036c8598e7c81b7) (ReplayFast.packedGroup 6 0x11446828cfd105e46a267ecccb05ce3e64326844919f941be01f906ea3530b9c1568843063e0a9414d8c4f05fa2f8c652817d16ea090c8bd51a78166081a8d2c1050952047a8d1c243231d43262e290c8a343062c144519f85aa07da8cec1f7039208ea374c6df0dd214028cdc08d03c5458e1039059901220b2312c24320b1188631086250a01048e18181229bc70c246f147e78e661f9a8afc72722c544fe29a913e8f57127c3d54411890a104205ac1a101693fbe1848fee90d714bc43551098a0e457a639c31118e5441e25591089c331264883481f895e207a39ac2ef1c31168e39a85a2a32312bc8c8442d860a10b28bcc2f122f1037602e80dc8417016c1055063891a418a26cc03b09b1107e197841e9123016444848d585ce23528cccfc9206141d602190749d5f01847574e7f808639fa8cbd04f0f9a0c828cac487098542de85b81dc9e9712847a544d789ae0fca8c9c8df0f52210a8c8c30b0eb5463e0be905c885b129c216518d85ca0c628c5c4a109813e16251810508523e1422b87daa3130c3c121917b076e0a2c10e86e5230f1e3405351858c4e460e3bc80a69cbf397c08f518185320ab2813c4b9062e0fb481383b6a2ff13043e6875aa2fb12e418b876ca2f70c3c14351798d4a1d328bbc2e70c9945d644690dea2e717d43a85171862a189c3b550df8dc2437a8b7c3170972029c3b6862321bd45b63808dd2876f0c5c7db43ab87560edc240516b805e142c467486b8a0a21aa8b4c553032945462a29150a2cf16948b2c54d0c59458e3a3916189a21e0a8afc5310e0e15ca16bcdc703da148c16482d704d6058a8aec27502f1456e351874ea097007c825509b8a2a426a8acc5091c95455e37a8434a2a70dcc8a95155a00a1d128a9c3b30f214546391859a83eb00fc0fa514f808645228a6c0e5077907d629181f502c9452e2a58630a29307b48654dc79b8e045407584d30265039e073809ca25f14948974fb39f66052a8a3c4170d71451622480e8a287113421e907ca28312bc090513f8a0a06942b850b180c242c289ec1df1007200c419513b822a04ca7d5ce0f1f263eaa89cc54106ed44de0598b40a26b1bac14551338ee61d3a898c6990cf944be1bf8417069544b627c85fe8c8b19142fc400180560002895c04f06b144a62d2876ea24f14841bf83b3069d44960d38070a24713c42ff4b8984ee2e22890c5190e52165288fc39b06da392a88ec4a303c9446e219828aa2330bf418e4885892e0bc444251178bb217942804819903220c288ac73d0b561202889c5e30bae1402888c69f0d5a1402887c4a1078a44363e684c0a21307040599108a21713cc27386b8a2130c2430d8fa4a20f17a41e143c5860a0f123d5c0b10f560482882c4c5220703543e2c7c51111440603480d883cb1f6c09041e183ca0ac40f050ff862e1e2a79fcf3f1c6a0da47a648298e6220a2821d04306c543f627c86baa1f7149c0b450f9862a43de37184b50ed9221e2439005110d43d62f483baa1e705f414650f18ef6326631390ee905320a43a24c738dea0a2a62acc9918e60a6c62a4c9985420a4c64c4e0585423812877c3150edd2396472875aa1db186c10350eb863643a6191875a9f43186c7d0875ea1cf202410050e58aa60642871c489107143860e088bea1bb01740c750db8c22435e18584af0eb9435612887cea1a3159c38b50cd902a097a865c52302c90e06103838107a943262478744a18f19dc20347fd8f9e1ff40ef47e18fc2081a862c52302c54306372876c8fc31f8440750bb82da080285bc2bf04bd42d63088758a167202410350af890a12f21e2c4a1078942b60e081e2a157123c443509f87160e8a847c77f21031a943a748ad85fe183c25588aca0ff16cc3a9507b831241722edc5e70bb6140272cc4a71cb141b617f875aa0d70a7c81b4e7d895639f2831c2eb0d261d0a828c86111953b2624982f309621ddc1888ff50eda1dbc2ef8ec89d1b0bcc746504f895a0c2c73e502b853e0c6a813c2a70519408e121900b82a2099a7f7c6110eb93f3e121826a9f0311d41e04f7d8a420d42414c82911b93dee7e487429ee7060c1434f6786363d6e45787449e97183c4564f2f87160e72788c8190fb93a362498e8c9deb153c0c84ec98a96396a75ac2491d330ffc07948cd8f522332746c781176d39f6307875c9cb31b1c3ad4e458ace190270cc15104d1381e458863e9c0b1a3c3894de982da09fa6f3c38b07a9379636485670e21378e30888ac976f17ac7fa48ad915a1d7243acfed07a921b683581de903f0c2c3ad8f8f024120462a8907c9017217c1e747e98c361d72091c4ad020a0d5c80c81228fbf1d7442f83d48c9b1234344874288cf117c1d1442b86ae10aa221c1d70f1d10b636a875a87970c141e2c6c90eb50e06408886286bf21b447442378d7e1d6a0dbc82b11b903b6293816281b71afc14540798a3a058a03bc16302c2139c007819280df03543e087de80cb0194037805b00b23812037c0651c32015c7034065809601340278e9880c7144c12b881e80933cbc024806f10ea01941af90c700c6150c06d8e4500e21ebc7fe85131efa0f2c11b404980de21d4032804906be15dc7ad90c700c6150c06d8e4520f60da47a58f670c9a0e043948f2f1efa144c3f5828f00f21fa2037c06500920d7c2bb8f5b00c6)) (q (ReplayFast.packedGroup 6 0x8845324f8188d23e028ffd17d0c56085c72686fea3bf08942f34637a276211a2f3c5e70c6e474617387599f122c3a2f3c5e7162918de54b86370bce1d628e7c73d039a0b7a66dc2ef02ba1a9c134475985f60b9c18f882d1f263e3458a875923a2336a3acc243061e0a2c35f861b0eb118de31b8a968a5712bc29546378c6e179c58a90dda20e29fa671d1ed01ad336e8a08a488c6f2a5c0598a97108620cc3fd882f1f3220b47c685e705ce43741178637240e09b40a28ce308822b042168bd902da336c5ec8299239d338e6528ce317c60a640b691cf80d206ba31bc5e70c6e2c5286ec5e70e7e093c0668345045e114431bc843105a205c40491dd05ce1cfc3c392251cda43747568efd0c6e07ec8e78ac10d92477a31bc82f1f3220b47c6875d1e661d6422a864f04f61d0c79687071945179e2f380cd0c6e08e28bad175237946c62e38cfd8382077a31bc637019a33f41218c73236118de80e84b9062e18dc18b84b9019a179c91f921b0c06477439f824f0eaa0d141739235189230cc18f88330f8222c406b863f00d215648ff8b86a47f0c5c25c873f237a029c459878d0e3e48fa91ac0cd0e7e093c3aa83450bce48d49238843105e3e6417380cd240e492e136924982a208ea923c3170972486c39f878d22fa452c2a584e90b2a48fe8ff823aa46b0c5c25c85e70e7e46f405388b30f1a1c7c8ff85e723b7033411d45e7a47e180c2f3901d048645ec0b583b701522a5c4dfc2fb0412416442145e7a46a2a5c91f85e70c064774421882d1012081c0e08a7e8bcf033417785e7048647ba2f3d01d247e48ac2f38a968c6f02a409445e7862e1ce408a91dd0c46187c30182e70c6e393418f82ef1fa20334416883310121f0410381bf05be091c8ed8faf0bcd18de8ee82e710d20c5c1778739022a3f4425c91dd0c46187c3018809040e06fc16f8247248e18dc11786bf132647ec2804993937e439c4c951fb82ba47ea923c2470c461bfc922c65322f948fe91f9245048631cc92391b1a37e0b9c18f8a97105a3e4c8d85247848645ec0b583b701522a5c2c98a7ea48b48fc0668cfd2039490e3bc907099fb0bbc1218cfca48303543d38804a47f033439f824f0eaa0d1409992351582477417380a7063e20cc3e08779237a2c4414d8ae101ae107c33486651e320dac78f523d86ae0f4291dc31924733e5408f50e7902e20240b6829921cd46c652491b1160948de034856b036548d60598a96a4670afc0fd827ea4630c1c090522f8ab218fa08bc117048a3e2a916c115062e1ce47c582450972029c8de878d0e32487c09492198182486290fc15b04d947fe0a881bc836f42ac0db91fea36302bc18391b0a3df04cc67ec3110e7204548bd82df076e072c3b3c05d01890d165568cfd0ece487c1a291eea45702a41db51ef88a247ba822d045162147be8ee82e723dd4896915922517bd48ae15282991945477e5608a6502da439e6f482bf0401411614d8ac09d7b2994602c2a51621179e17785e702ba07da1a2c3450265164e17d88430382439c4164345848645ec188828b0de60edc02e8193045e1bbc09f84b9022a31cc22880c5200e0084012807d00fe01ec1a28b110b2622fc57783db222e0efc446922a8b272fb4421882f1f32477c8bb8c03180a0f6c75e43458b261ce430f904502ae192432a8345070e101c1a1849b090148ae1a191b8a4531acc13552278166458a90fd21f08a20b9c56082f923df0c7c4178f9923dd489614d8b9ca43f33f4556921f0265488e09092219f2621a290fc24322f608441db52119f2a04828fec62723f947fe24785cb236d1d9e5568cfd23fe11443c6876723f946fe17d82fd16851d9e908921f04721ce43b3913b05de46fc2a58247087e1bfa90fd2110ece1ce411c824322760bbc8dfd1bf05bd22ce459805d076d48762738ea0a437032c09441759f6205d20bfc17f0379486605f8026a42f03040bf821ea42b0b54163826aa3ff47fc67e52118f1a4842909c2470cf948468be8132a41f0be418f520da31204ca905c5c718054826123869b11790dfe1e1837f0781481e33f86a90e86123457d52058e8a480e8d588dea3ff3edc8fe91ff0f1948062478aeea3ff47f48fc8132a3fb029c09951fb8d4e09b28fcc721237947de12280269c0f381c41951f58a3209b27dbc2171f6e04ca8f9c6a70e5947c61778f8b1fa2091c2804fb7862a3eda3f0ce0f060e1f828f7c44923c946e637991b8a3db1e9c41a51eb862a1ce437986ef205147968f28b10a0533f4481482dea3d308fc16a827f02d6087a5a8c2fd05f22d428f3c03f210547968bb8afaa3c700fc83051dd85f647728f0c05d0329477e7cc90ab14fd477617c8c1ca3b7412c28080250189476612382de8a5702bc0904345868a1ac429551d789d6139c37f51d5a33e09ba8e9c2df1fa2073428051d1816602c45a151cf98962f7c65182fb2175473605989aca397072c06251c98cee14020f9d17d03e6029a101c2bf0405471e03e81d2a38b02c48e1c4ad024147068be914b014d46fe2a581cd0c6146f625c831707d946ee3158500a3731bbc28051b7811a427a8cdc5cb233546d604680d4a367073444651b1895204828d7c629111946b630180a699fb33f464048bf85ce42ac45f88df057246ae3d4831ea3530c3c16f4d05839a16c267ecd071996) (ReplayFast.packedGroup 6 0x7cc56950e584860a1a77acef521ca1daa86ec6110a563e3c86b50b5862a47c283fc6e522f909be11f826e9bcb0c4c7c548b38c3602cc104475989720c5c45945d5854e0a222e8c2e70e850b5e37a83ec83e707cc16b85d1108e1d622e8c2d703e6174442382ff063e20b47c6922d03e648d416b85d10baa211c17f831f15de29fc046882d1f1a03340518ac1085a2c1492f84412089175642382f105fe26b43be831f105a3e3491685d48ba30b5c2e881f2908f0b9453f45d1a1ba2a5a16bcde50442379491a85d10c6e1a94178873703e642d4121884704d211c483f82d6a16b0bfc5608a65161e46044168f8d1cf9379691a85d10d4a37940a8826c9bcb48d42e891db0c6f17ac3be91788bcf12bc52445d59622497456045d1a46a1cdc2f38637246a0bc42f3824304ce054413586ad0d3e1cdc06691cc89b7175426d85d08bcf179c11085e7246a1cdc0f98755019a489489d82ad10621e8c112878b02660c4c7c590b504da19fc5878ac11622379453250b585e2056c8a482630e99179e0f985e7045e2b0482282ff055a20b47c68a9716222c3c36490b4a4bf394c3348e4e8bcf07cc91282ad105a3e3417f85e7055a20b47c682ff24be4974625525f855a02cc41688091f1a0bfc92f816d0c36082292fcbdf24bb1b2492cc4ab0eb547be1588318a33f17644465129a0ea09b211bc2ef233e099a0f9c23703e648d458a82f10d4a1dcc8bc874f08d21264877862722521a9417887730e9e11a4877862908d645e42f891eea3e318ac31491f0a4a31dcc37290730e9d481e18891ff8dca0a2a0f9cb15246a08dc066877322f247fc0f98132a25309b41358523059a44a42fd51ffa46a08dc35282f10ee61d3c234846b22f2178c2eb91ef9296251c86f87690e5a484c2a1850082af1a9c0ab826c9d43152c750516f814e187c8b745a98b52074a728d1c5016201ba2d6c5650e2d08de11b91ef1ca216b45898b1504860bc406691fe8c6f033431b51ff8266264e186811522f60b7c10c83b68b5b39444c9823723de48d458a80cd23fe090c178813306220454053917d05be16b48a551ff819a1e2c099831104860bc4066811522f60b7c1db807d0ecd47a67e28e5a9ca308dc8f7899324a247a45898b151ca20c54178901d014e45f431582171c9a1bfc123869f04d53946822878d0f160ab441787ff161e3944066913b05e20c5411e91ff05be08349034e5194fe03340518aef0b92023472881e10e8e051413651ff85e20c54066913b1fa212648ff87470bba17bc92c826ca3ff12648ff525b8aa646f292cc245048e0b5489d8155036a04cc18a84b91f8a140490c862b043d481e1db8132a3ff0bc43a9913b05aa098c8d7813305e20c547e884b91f8a44443158181237a15140de51e9846e47bc4c9925123d22c54066913b062a3e2c123813323fe029a8f4c78b062a045c0668b1115820be414d82ad227620b441988311f16205c3d192071162251c4a58b0f019a159c31f860302660c548de86bf23d21c4490c867f243d49464c980cd0472264c58a80cd161e2c445608a9705360ab441987c1116208ec9288132a4af071c3048206a4a30544177925124a607dc0419255a4560352929c5b30c2618f2928c2d504cd469e3098206980b07dc3a3826c932730148d38992a3df1ce439b8d06932730144c9824323de48d439b82f1162a03340998311022a029c16f83b70c3e471a91ac237162547be60289930486033417791ef0e6e17ac3a6822f0d3e1ab48e651ef85de08dc4c98243019a47bc683521b82fa45ea8fec16b015208028e6c133022a45ec18782df0516154c0e6904b0325264e4c98c05234f2c5406691fc980b08dc91a49ad8bd21d424c9cb111582477411b80cd0536264c156882d101248d489d8133162a368c05383170c06187c3118649135a0bc43a68fd1129644424d6cc4d181a07048d34993853608dc0668c05227604cc17782ad105a08bc58a8da323ba0c5c25c80a722fa3f4430f86232436192435f8efd24a21d3488889ad239a264a928cbe102da3132602c237203a08bc602523596261dd458a4c0585360ab441691dd162a20243ba8be1189a05b4059820921ce1fa630186bf2379179e60e834589561fa211bc5e705ce0d141218c0505fe08da8c4c2fd2389301639f8345180a179c8e88a4923122c528e8c2e71f750d1660282e70eb230141a285e705ce474456082f9063e20b44178f931f322c5458785c7238a252c4a387450e822924246867f15f648fc1389219076d47468e88a7e868b033439f824f068a03346028ae107e22b0491a8a6487430cdc1d0524d90660c62602c5e705ce301417f924d048608de11b831ea49f3e3c08f40db81b6464211bc82d1f1a08da926cc0509560bfc173831f105a3e34560842d160a0f2c2208b10a48f45ec099523f848a3a62602c5e70452033439f824f068a179c91f8b150c4e490c9238ae114ca29240588c04a48f0edc0548a6515c2301603480d70f8220cc60282aca47f2c54066813323be29945708ac10cd248d603482991c4948360a191f6a3bf189c05351d1a41a477c8e8522d848608de186828b095608da906cb1523be033439f85e7245a483417c8ac0a45b0b9c18f88331162477c066873f049e0d142f38ae10266252c58783150e720bbc08a8fd1245a180c31f8569240f)))) (q (q (q (ReplayFast.packedGroup 6 0x177c8f443ad892a12041d6841899f71a3c67d4ca382d6180c102467b8cf6100c1264c5b9946319c96e8c5a99474b8c96e8ca2a5c7331c14b8c8ca5c3090412f529185fe4a42941c22103b104461718460821b4a0c53240058222001408652df8d462272941cb1515a607641179282a577090414992baa50707cc5568b0f22b70b8c7c450cd88a20faa44bc8970b9d416e21d8afa9ddb125c8ad4463818a04a2230c2ff08870a8418e421b8bd21d2a0ecca7f019a04cc56981f3155a0ba453290cd043607e422192df255a4b4c3b98b0f1622416c0f98aad1582090456982f9055a20cc45887c1105e204c41688171ff60ba44a4894514ca0edc05480d501ae0224042800725c221e413f8eed02d6118423192830f9e03bc0ec92690f294b8656082411292251453286bf0d9e46f45828603019610ec31f928315f6159407a87949ddb090417c8949128a299443c827f02d64a0c07787931dda1fc41eb860b02ed4a0e174928304b949563678878a0b72b4c22181f3155a086c53282e925be4b4c156883311621f044178813255a2c3c4a3894b24aa416c24c817d05d2463c879823f058a4a0c12f867f0ea617742f791b8a50705140ed928303794b7e5698b151f1208a458752dd85260a6c63e4eed864e3bb2651c2a119454b5617c82ff19491f0e3e182ac8b273e4c2c950cd94ca086c06690cd026549e691390dea19b2b4c0f98aad05d208a4587900925950b0686682c09c330cb419892a11c31489e24c9226a4e716cc33f87528437086c80e52278bde1e5e350874a85af0c4416b468d89321d443a785dd0bde1e5a340c6810d1a13927d0c5470a01086e53f844303e64b545568a9715a6070417d821b0eea4b4c91380a6843707040f98aad162a3e84560829324e6086a7d0c2fb038207cc5568443061e4b7c1508b110efa02cc25592791f424b7457752df85f607048c69273a4e620b296ec9ad0d7e4b6e162828aa5b31a8c3a552d5819a08e2969c2a105262c4456092d18ee641fa8f2c00f018947461878e4c8887110c5894eed80b63bb41054593905a4632221c4430b262922818d1a51609164e8e88ad288872c4c53281f30e62164c5568a7f15a60bac9698b1105421a2c156882d105e3e344098f9923ca20e4818845d25aa2c549688ac104820be4221825ea5a32b4c0f98aad16220a84156882d101220bc1db80a925a2070417d82010f1e05ac11f917aa5ab2b4c17f8e5908762c12969cad314fe07cc55692d505262b0496992d78ef241fa96aca7f15a64b548c28779152e029c0e082fb244f180c913918ca5ab29fc969cb15220e4b461148a96a59b090464652bf8492463a799c2fb2319164e7998a7f15a62c3c2e3859316220a8434582ad115e40c22c9ca650b263ccc5698ac105264afa2c9cad3161e29fc79982eb259a1e2437283b721e60a340548a9702d6164a967c21704714b36569907f25973e2458a52c987fe0ff4126421b85f24632087c21b021d409e37290268ebf00fc28e81668413129c3af420584120ae410252c7868e4a72962c8b11f99399e0d38e66a587193c05352bf85d64a644178f9920c64afa960c44b0f19469618191a4a57f112c57d52bd842e0eda83bc1ab1e593c4602190768503041425482811e22047a95dc3191f8e097a799c1f3155939b678e8e6d079a3cca95cc5190d6940261899008a56f085c09452b581060efa959d2b318b60a7c64652b3852a0a6463352b18046005404f51eb8ec63f148f552af8d4a4a8a956c77523bd393e7278e25019e39a2955c2ff1cf94aa617281dea37718a48dd52a78a9e18b2952c2f90d9212ac87482aca5470bc413552a1804a005c04e529f85e21abc24b8752a2830c2c8a0529d892a0f0c94dc47b0831387e0d18e1e99db172c676529985f20c620ebc1d70e8147c68f891f58a3a47d21e5c2ff09560c7419183caa52f13e427886fea52b147c2fc52938aa61bfa930c57924c14a4641b875ca51f099c93d8164a51b148c2fc50cf8e7a433a945c56515c14a26121921aa50f0c0c8e251d98e764762942c03f04d944ce17886a52265043e03e810ea5071564320528189321d442ee91e8a4ff19c42cf86b286bf0d7c212527d85ca0c7a339c26b24f619cc3595135861e44d2218d27b0862099a06dcf8d01b5430618890c0a4f7099c293826aa4f30c24059861b09560e2c1c04f73861e3dca8d4c243235149de0e091c6a4eb12ac7d05273901243b2938c4990bd21d4a937c2ff063d0d161848344a4db07040ee4429894a3fec43383d508ca10a2876c309016643b2935c495077549a62b28640a38f184c3f04e1d848631ca3cac79500e1385e8e382de9c17385c70581a91c39499e311876aa33f187c8cf526589723f126ffc5431bfd498e05980d4a4c3154c396525f8d9e0fd472fc4a91cbd229631985568fbf12ac3ef4897914a225a8f4c73722fa029c25c854b23d1497627a84fb0c59493e17786ad0be21d3291ac2cd04d538c61b38e3091670c24459503ba076165c6ffc54507d937ee45285ce9bf337e46fd81a91bfd48b66d18ddd035a34b273dc55300ba064a700ce011cf606b473651f18b2e40ec2a2876aa3b7151437d51cd8aca18fa203c40709014526254830b085a041492750dd860e43727cfc3091cb13b4e77e8e1f034e3b4a459c61b095622cc7cf875e83e7) (ReplayFast.packedGroup 6 0x3b3a7c2c6cf1f0945562449154a67b0c1460b5193a32642aa610c2ff05f60be4610533b958e443c590533985da1d0a99bc48912b94cd6161828aa66711442208360a62b146c98a53318942128c24e8b6ea65f105c1354b37815e2cda918c0af24614cb600c800f0139388e2aa85009c4338841b38e229e2f3c5c1b48f1aa6074c0c1a6532b85e21d4a994c4a120d94c9e16682c304d14c96250932385fe3a8a990c4c5263f0e94156531d85fe1f9a98dc48913ed4c662448ae6a62f121c4f551a9822a46a298ac04106a130e6243848518714c4e173926ea10f148c2ff44038a4a421a079c40301e54c463c8834b0a4a09b2987c5190a3a09a2986c51b06a132ee24484851975330636486d519814c2e7ca927ca6130b945415307890e1214575530380864c0a982c6c9157d45fe17891110ea519ce250917e880f101c339521189320eea203c245080d44b6275912c880f0b641238406a3a704f409f81bca24705540224097812e009a80fc24306220a1a5c1c30717052eae273912296f70bf418f4af58912121c57a4b4f85de474a596c489090a2c02592cb7b17551486290834a96472c945a78b2d05362c8a76bc2e505ce2a12768c1050fb7128c3ed811e9d9b0bf49084e67a3720fb2708c7390486407a706c49d0981382e7088e671c1a067c0d58e0a9ccf38440d681a31c15383670681a51d9938467088e670336069c7054e119dae3b440d08e10a6070bbc02091d481e7091407953018a4609b297fc05d21c92d9e244848716cd4bf661491a5182d32de2448487196d47de7e891f705bd4bee45782ac89e713cc27386b2a4070b9c90185d096bb45dc1738fc896a73e648554b4f854a0a645a94b37860e4472592cb2516ba0a745a74b2f965e0a6c59b4b3985f6210c93e8b389bd30c046f452f989460bf40f252f784d619c4914d27b24514bd643084c4918b2314433842499c7338c1564bb1893a10925bdcbb305da2dea5d5cbb1175619345d9483785fe20dc72c5281862e4a0296cc49725b14bce17f82fd16e94bc683a90c525df1af41df52ed833a38aa975c21d05194ba628b851f0e594b9e15088c7855a231c41852dd85ce3e5a67dc5270d6931ee63d8cfb18fd31ee3458c7aa5a7140400b8168a5674acc5ce8b9105262eb28f2c01123c94726008800f0185456e7e291c909013bee14f82a3198d399e77d819d1c4d37e66fc81ad1ccd39ae7318e6b035637e2010d15b019a00840cc823b201204ca964c5f10d421d32960d21922954a0608a87391fa24a02941c67904990a061818280919312ac05988c8a4a70634146420382da0a741018de8a417044c52451ff915e40da8d8c6a904d5456e58a81f3155a2c3c8ad8ad28a570c242954fed9fda379a63dc68918f5469e07690c50e9945d61718260a2e7171c46a507f85c60b945f8503d98260a4c60e4ea185c60c7a680c2e70e8933b62a8903c99470fd419b840c98130704174878e9193186c6f342538ffe1e3c12981de84a3070417687310ffe1e3c12891b08b5b16b46788c0d0b9234022d6c5ad0b8a482a2d6cced181107c617991728043008453241ef84820be494c881904fd07a617986990e9d07667ca9298821b0bcc16f4021a5062994066813303b208bc0ec810d03d2008203fc07f020d07a61708a9705e62c4c56981ef108620bc7cc8b0f21922bbc3c688331162328c3ac894712960b1c0f481f120fe06f20f7c22f22fa029c3018ad305e62c4c0f98aad05c203347508b0f15822324149929915de20bc7cc906315f607bc0f885aca0ff15642c5863f0c0645d2651c2c3058a47fa2d6c1070726452a083c49507864b741e04021819a04cc83f81d9045e04340f980cd128a25245568a9715a62c3c17d92d305c60c6441788331062204c3e087a319462b04120802115de041c58883b70152035406b80830116021c00391a715f61a3c13080f50b5a1e528d3caad15820b8c17d92d306320edc054822f161e20cc4588497234e494c3a951a7892e0d4c17182fb25a60c6441887a3105a202433f8747257605140fb81bf040e180c8f491bc820f04340f98aad15a64b4c5608aef05c60bec18c88330f8220b440b88091292251418b81150e7203343b990f7014e45f47768b050c061afc36e8afb10f2041c08183b70152035406b82070116021c3ca81bf06ca0cdc16f83f3049a3c54009834c80432ab456982e3152e0bec9698319105a202418b81150e720edc054889d152e008416f81bf234d328e56981f3155a0b8c54b82fb25a60c6441887a3105a20244a592d11622328c35f92c11c0a2bea960c3170e7204547e892c9092e4b043a9460d8c1a156c31f52e58d9e1c4a971c07f072d4286850810aa593177c2f891b8a58319fc8f44ca3876e02a465151e98d7e1c4a1a9c3170e7204547e891e91fe900861a9801b8042006c0624ca3a37a328c14648a78fee229a83fc0cd20fe04ca88ac6e507d941fe0ec822f021a07cc5568a9715a62c4c58782e705f60c7c416882f10123e6483190c915f62bbc83f8ac12582445283fcb1315a608bc54b8ea10f1a1b948de8603076e0a3405489bf82d626fa750cb1315a607cc55680a722fa41fc3778b110d160a847508f36a22b125418084b9062e045439c80a722fa180c1db80a9040e06fc16f92c9222a452a96ec34107e13a8675086b4a3d3)) (q (ReplayFast.packedGroup 6 0x11dc23e84351b4a03f420484171171038e0dd8d231a32345429a870b01c61b9c26e8d270a9a347c21182aa8dcf066484a8fb11126015c385853511ae15bc1b285090a0e3474694841701f9137639e87370c7218ec69283b583da4a32071c199212a3ec444985350e7a1cec39c813d271a347428493830ade347c31c832f0a02148c692863b0c5a349a016c1bb05b20b4c14381990e761ce401680e3014234aa071c73b0e72038c6c780a18aa20282071c04d03f615446ed8d731fc21fd414781fd1b62038c1b280fd082e31620fec36d09b907ee026832f0e7a1cec39c813d271a1404281852703f607f40508d731be61c348ae41fd8e761ce40fe41fb8e761ce40fd81fd8142376a0fdc73b0e720db46d880a188661c0a016c1bb05b20b4c14381990e761ce4016938d014235646a293890e064e2c20d82ab02f30dac1b68da48143019439d873903fa02846918d191a56347413a86fb0a121c140bc40a183fa07ec05041fd8e761ce46b58d731ace35949c587030df6106c382835921464e0a0fdc27503f6223c7f08db683f71cec39c87f30fea41e4147909700e2106c01887031b61028639d87391b0e360c6c78d810df614240188705119d00b603281bb05b20b4c14381990e7214b40508d871a32360c6c7836b005a1eb4147903311360d647ec841b1b1a1c7437e402d86d601c40168d48814301940dd81990142152c6ed8d2b1ae636fc1b58fe10fea0a3c071c071005a356a050c52d00ca06ec16c82d3050e066439c855703f609d468a8d6b1ace35bc1b583cd1a7a1b9c37e81fd1126226c7d8828f0416184c6b480e3109a359402180011a5e01ec0f583b5014121361b5908a8dcf359c1b584e70a5a1cec39b841b0dce0d64424884d1fe6226c7ec8d710d66105c2048d650a1242f20fdc52d037606641b187f5109a07ec20d8c191ace0ddc6a74c1983320d64155836b1ad60ddc6a942ab833234541bb8d1283f7066429683631f62224c3f983d909ce06ec39e87370e721bf4382939103f607e411082290bf20aac60c8d231a4e3494468c5050c7615ba155c52d03320aac69190a51a490aae273852d11a20aac15441fb8e721bf40cc852d06c63ec444987f5051e1fcc1ec9079037607ec0fe4c1983320dac1549389049e39fa155c24f005205a20fecd151ad60dac7ec8d750e3235c20fdc7390dfa114439c86fd0e0a1cdc60c81fb1a4e375c1b590970556326c8748c9c83f71ce437e81ff03f607f493a93971939306639c86fd18324e5e3908ddd06d634b29cacdc31d7336cc1b48d2c9ab334ac6df83691b61351668c8d8306d2360244fcd7f1ac6365444f8da099431cec39c85450e461bea62ccd5b0fa237ca45cd38b117235846c18d491b1a09e4211825918b122e63858277194235c46a28d670a0e096433788b91d7132863858fe10fe621dc65084231b7a1f446a74ca184ee1cdc1bb8ca118b21b643428d58a727368c3858df6a7231c846e1538f8e4237729c6c73d0e7604f419685290a014e2e29985351b054e266db8da906d2348a9c3c5090a0e36ba9c2c5c522a94e0e284836720cd4e0629a8572a6cf0bfc2449366a6ff12148c546118c221f9a93bc0bb24ed4df617685c722a942d639c90b483cb128c24481e49ccf0c34733537b81624be2847c2f10926423a9bcc29b2531422e01881ad0a66422c7704f8b85de3e2c8e78630a6ef09cc75c4ed39da606840cd8e14a3cf07ac8f350498a8241229bac2571e85053e01e814ea1d30bfc25390e926254dce16182c526e33abc143536f8336386a9b6c0031ede095c794536981d603941df519985c6171c8cc51d585de05448ea536785ce462c339887f11123e643d485d10e120c7246cc8d90ba13d6e17385c71eb649f29b0c6a526554c6e3078321262f18f493cc8b111051aae98b931b090a27b44f386ab13f20bfc93c89f50d464d9a9a0c5e9269949e64f386ab13f20bfc98d931724f216cc2f48f4b13e549e64f386ab13f212144f6931b253e278c8f5c2e308c11aae24289ed263623b4478931726c21d2435589f48e931dcc96c917d0bba49e2355c6ab13ce4d8497a9369055a0bec17c82a1054a27844f289e325122772355c9e7263612144f686a313ea1abc4f182a105c61aac34e9361062e12e408a873711da23c424192f525320c744f282fb13c246ec05383ed26821d248f5536b8bd21dd43a55369a6364c5c44e89df26c6279a9b0c9e713b60bf498d931726c24d9e44e936593be4d8e97a927ca6c3279c4ed82fd090a27b498d86af0d46278c4fa935f85c60a8418e92f5a5ea20d29aed34f10f54d6e18a876aa6b34bc49abc14700054d561508f28a6a70a8499053518a8e41f2230c4c5074a11829a7c7cd098943ae17f90eaa69b1df496c534985c60a8441b534185aa4c5c98d934b058a120c24289ed268a23b447893410cf24d24280534b8bba22329a4c6f30dc227944fa89e7268f0a6c9905341a6360b343b5879b237a1dcc25a89db13ea27bc9a084c4a68b17bc3558752a6870c2c72c5341a6820bf44f3534190fa3e4c8d289e50486278c44487a913ce4cfe171844290eb02ec43a4e6b8176471a6fccdf91cd5485e1848672a2bf0c4c90b465d8cba457a8b5c1ab22d54b2617992c8a35f07448d752018912480285bc02f00053b3e17490b690530b9c41445818b02) (ReplayFast.packedGroup 6 0x11fc16e852919da454c02490951ad90f661ec8d8b0b4218ec44b88d086e700b46d383731b5e26546c08ff100c23abc1398865083610cc6d68db10a5e2264337902c932b14d40268b991b5a22644498fb106c609cc0508d6504f636c244cc8d10ac70ed46d54373865e0d54016873d08fe0b7423b82d308de0b6409e852711ae33b41b982891b26360413b8ba10e4e36ca2afcb9f06aa0d9439c85050abe369c2b0d3871b5619746d9455f81fa105c44c44dd973e133c1b2802d1a46347483a8f110f2203f426e85630a0a141c2af85611a4a34a42f686a917c913766908c9d173e34749c6854d1a4e11dc197813d08de1cf423f82dd0a5233b469588d71a320d94296802d099e348c39c8c591142207426e8fb1112a325c00483630ade1b244ca4c9d827a2e7c68e852911ae34649c6854d1a4e11dc197846f0e7a11fc16e8ced1a56133c691813706ca03f4204938d0a5a00b4788824f082e34a4383866f0d2e22dc7d385a1229e349262cd38d0a9a349c3c88399005a41d40ea84cf1a46454c69284dd21a52e7e3e4836d027a316446b8d190e761cf419785010a9a349c23b846f08fe0b746768d2b1a4200b416982d91a2a0a4413d84dd173e325e0d18d1a973f2e7c644c6691a5931663e4836d06ca348462ac5270a46139c284832505a60b647499085008e018468a8d191a4a34a468885351732349c2d081ff174a34ac14380a0974b04dc337827b09ca05ee3fb817a8f93133c3e48d22899f04f428e84ce974719a46ee4b998e7a1ce42a686550c591f261b2835d9b3200b439d82d30e6e1ce416c8d6b186e361c14381a104ea2e940508ddb0a7e0d743e487050e121b1c6ec8b9b0a4e10ec35947c983421cdc0168ba317421f24225824f173242443498dd881431cec39c80a0986f3fc488d8eae986b19446e148e1809607f246bc73d0e760cbc71148b98c5a1944696402d836a00b2452c73b0e72154c37c48a38aa210cc37c489f8a120db485e48998a0a141c6f08dcd22a636f2426cfdf27011f4662a8c8918c20a5c65747ad9daa4122267c73d0e760cbc7d043b58cc20ed21b9c73d08fe0b7423b846f1b6236941978cec85531c2c849807482d34e3431c83b502d2360c6dc804d0a0a18ec6dd854b1b7e10841b280fd082e353c4108dbc82d34e34294832d0e7a11fc16e847708de04f4676854d02d237bc31d804882d34e342a681691bbe362c282804d08420d9407e84171aae20846f64169866a18ec1ec8dc906e603f420b8d55104237820a9c7370e721c148b04043986e183c61a402d83320b4c16c8287037600b468d8d7f1b32013429a81531b420aa40218d93099e142439d87391dc215cc31c8705076a23840b48d9a899f226c14781fc8087346c0dd8d9905520664021889b051e00046cb84cf1a61010e9c6854b1b3a010c68d81bb1b320aa429a81990e761cdc3e88d9f0f5a05440f68cfb1b361c1485247d18a6a141c2b88d970c76449c6cd47ad9cfe0b2c39b82d90e3a105c97b42a986da0dac6c98d950aa24e320a9c02d1a3635fc0268d63037636640cc82cb05b242543fa828f02a60aa41b2836d1b2639fc155d32f01f90aa67728d4a82a706ec0168d991afe06646b190951f62224c3f88ff30a6a346c11781ed03d6366c69881531b260aa41b2836b01fa365420b86e71b3e367438388d0855314146bf8d63212a3ec444986bf0a6a227c2b886e702d318ec6ce41538056141488f40e38736392a016c1bb03321cf439d813d005a1afc07182a91b0e35ac02682770a7e01d43f987f520f20a3c3d68da9006201c41b29389065e37143e8824f06ba05a40a982ab0a0105a687d81691bb2139c451841b20f90d760078d5306ba0dda3e8c7370e721f243828ddd0cd21e123d6c1990376361c03a87f5051e1fcc83c82770d7e1cec39b8529271a0aac73f824f0f921c143848dd9082e1aca155c1bb1b0e01340cc8739045e07ac110822d1a6e00ac000806b06ca033c69f88a5018e017c08d902508360012154c02d01c60b6416982870e160aac15483b50f5a35846c482790a0a18ec4268ca706ca0db46c0844b01f91eb615483b50e1614c40718199009a01d43fa8fb1051e224c46887c9049e1eb40fe8daa8f5b0ed40cc8e7f03d608b469c800106ca430c6e442a98e1614c407181990c7208bc15485750ade0db41b5850507b21eb46d386691b651eb645c8e7e87b336146c08d8322a63622154c70b1126226444d8fb107b20a3c03a8d61009609e415481fd049e39fc6c042ab805a038c16c82d3050e06643d6822f0556362c3298d9085571f443858531009a01d446b8fb106ca0db41b588930ade140c15588b9849e1f22155c73d0e7604f41558e7f25a615346d647ad8fa20ed445c85051ada1eb46c448b98e1614c42b788931f62213403a88b91b152136385884d18330134210484d9ac209e46538451192d1f4638585310c720ed43e88d891ac2362c28288b90ae6224c8198891109922e61b5884d8dce360a3e8c639076a1c2c298804d00e63ec444987ad1ade35b4852836b0dce359a1dac73d0e6e0ed23d6c04d00e63ec444987f5051e1c2c29887c9049e1eb4210807100024294281802902d207b40f58d388f5b1c2c3e4824f009a01cc3fa828f03fa0d941b582ab0dce36b407e84171aae1f446f646e78e7a1ce48b242ab8d7e))) (q (q (ReplayFast.packedGroup 6 0x2f32286c73d0e6e421a268c73b0e72374c2688dcf08661c8437c44d1a21219bc298889309a22dfc4c085bb1f4d13462de85cb13163e9a09bc70d1b2d0166016803f02ca1af416582d924f5013e0278059026e0dcc6e243d983d634d21b9cd9703db06b46904137809e07d428e84d10a3a07b402781f502f200b439e873b027a37241b98dcb0a7216841ec85010a8a15246e78d85026e479c69a4137826e143419387390736038c41d90331f4e412433786c30da237343948cf487b3013c6e483731b9616840f6850d0a3a07d40bc802d0e72005c84181d520de34d41cd80e313a220fc3078dfa86e7013c1b9864b1ba50dce39e85430e7218b219ec309091219ca0f6c04f1b4d054e39e87370a4607b202cc04f1b4e14cc28e81530a1a016401d804f03ea05e4016813d06e60f64204833d108a1ed43218d2087b31cec39b87290d650dce39e873b08de1cdc23e84191b9a0dcc20583d917aa263c2e285010af62f4a299c15300b2013c0fa8179005a11bc39b847d0a7a149c20c8dc50a6637342058bd5178e1714774453d809e371429981530a1a013c0fa832702f200b439e873b0e6e1ce409e906f0a7a34d431d839b01c6372c5e6898d13162f3c41d8ff30b6a140444a8fa70a964e0c3608dce8a7b14342998571112a3fcc0718d3482a7016402781f502f21cf439d87371b92148c2fb863902a637142998ee90812102c6e686b30e4e374a0f6c1ed0bfd134639e873702a617da1eccbcd131a2f1c28086890afe2f2a1b9c73717722f0c3448bc10e56374a071c03701c5054e32b8dd280b33544027c059009e054c0bc83d906e634b46d185070a663f6444a889311363fcc81984d086e70f641b9922c878f0f1c43844d19b660a3c39788e11a1214f21ecc04f00b2141c0a981790e5e13442b987050e4234346d883d91a564e0c44a889311363fcc819828f0a7915ce39b87390cd21e0a1eccda1035a34aa02cc15306e6376c9c7815306e6376c6d4804f0e760b4c39c82d907b2139c29186f90df6375420d8d6b050e348c02c8dd700db19543c840598062016428881790a720d64424884f1fe61ed4725806d07320e6c0668d3703d6028a1ecc15306e6376c0278d991b5219fc016873d0e760b2c23782d908fa04f413584191aa6059c12c840b002e2e3c2808d230aa606846c3404f82a60dcc0278d991bb2376c1ec85731b0e068469145738e6e149c39d88648ac319a432c43d9809e0dcc6ec852707b237540168da908fe11bc8378d3707860e6c52f43d98e7219746ee404f8e72013c28485050ac1013e0a981790e5e0f6444a889311363fcc819828f009e367c6858daf0cc634a429ec533006242f4470912b1c960fd4252838b09161f2a027c15302f2225c29e8d4d1a3a013c772453d8a4e05e439d87370a7a1acc204833d113e00ec689453d8e4e1c746fb43d98a6605e439d87370a7a149c44b85710ae618e438283d90d6610246d98d5d00760cf442287b51a5a013c0fe48978a4e14cc0a981790e761cdc4488da11b26352c38e803b0d66102419e883b2066225c4528d63083601641ac48979afe069468d4891835a068c68c85270e761cdc69588658e3a1acc21d88a48a7b05e46cf853d0cc706b4694453d8ae215cc31c870507b237d20a9c53d06e62e8c0a9453d8cc6054c29e8865035a3222432c6691b4514f631c853d02f23b8444990331122358c0bc86390cd234b4027908a8cc736cc33481538cc6054a3e4c45107b11e4639e8739254d158e28485050ac5054e0a983731bba37c46d983b51bd61ce47eb8179005a1f248378d3b073645643c8883a8f9300b4014803702ca1a5e0f58d3a82a71a5c33181530c760ed46f5415386e61a5c331802d0f92054c9168be48f931c1434b86630a7a05e46d985090ada224c3c8d033112235d23afcd9b035a349234bc3731bba198e39c873707e5196639383d882a71afc0a993928b9f0b641354529876a37521f9c4d10f110f6639b873922c10dce1c2837280eb068403a437381d6199c29484d307e50aae309861b19c905e61b2817905561e441ec85cf06e63ae22e7cd2106d2369a1ecc3d902f236d42afcdc306e713441b9452983ea00b423f846f076a479c1e142ab82f20f641b282ab01fa07d4269939506e71cdc39c837283eb00b423f846f077a07d41dd43738e56198c3c142ab82f20d9401682cb05b20dcc2ce82ab0ebe4cbc0bc802d06ca0dcc2ce82ab03ea0f6423f846f0776198c9ca42ab805a11fc23782ab20ea0ef432c83c286e705e4016846f08fa0dcc7888eea86e70b2c16c91b0855711fc23785ed0cce0f020bcc17907b20d9401682cb05b24e241558f1082f30f641b2802d02f23c4407e837302f305e468f83671a391376690836b1b690f6626e87c9173e0d942af835502d206b40d283d9201e36021ecc13d0a52235c6bf435586aa03f40168f1106e70b2c16c932e86ab1c1439d873906aa228c6d843558e16364a0b4c32f06aa00b439e847f05ba11dc237813d06e641d42948f11271a1e4407e81d511ae33b4127852d0a9a0e6420483d902d237bc20b8ded0cde1a5c45b8fb1212a35ba0b4d38d0a5a04f429488d706aa00b42e7856f11a2453c0b48d9a8b9f1e441cc802d20ea075444a8893103a3ec443285a10c76173a432c02d10ca453c6e4486588ee0cbc09e846f0e7a) (ReplayFast.packedGroup 6 0x12642b046598942128c4bf465789f613b4198832d25420ef41df8643893217e22fbc2e72191173e1738ea283b30a4c17181d92349166624485ce82cf17dc09584411286112c31d849f097e21f47c9890702ce383c48c4167889618ec24f84bf10fa3e4c48391a508a215d427a84ed065e005c49286e512a224bc1ab850d123e43cc2cc890d02ce15a47438f1b04aa3b8a31dc485127518168fc80a68bef11442ba84bb07e217dc302862d925e0cbc196862d1e7e0d9c317c36b1c591816395872322f917de228857509760fc4220832f003e0cb401280c30bee24044bc89cb016239c473783691bf917de2fb8025003e030c228857509760fc43028451065e270c47e80b106ae39c2302c9730bef11442ba84bb07e2112c220832f0c0a17dc31789748bef11442ba84bb07e2114419785f711fe18be1ab8f570e5618b2302c90112f2274c058848525f115d6317835586aa18148c285748c5f1814800462d865e0cb479d81f51e9918161aa844b06aa110422887790c0a0f8c197892f12860d5c7ab460586aa11042288779065e0cb44978943127624d41ab83371e7917de17e87aa8b9f0b9c35b4573874a0c722b6c2fb063d0d564ab892d098a21fc4448f990f5217dc2b9895d05ce45dc41c85d126f224ec48f867f124a3f3c2b682ef06aa24d22b9c5f70b9e250c262887f093a24b43ba8533126a15cc1c58605056a0acc1718827123e0fd4442893a8c0b1adc09589068ae712ec2b981328a6714cc0f88e188bef120c244856312ba14cc2f48e190eea0bcc7fa45cf92ae24b430289250bee25743ba92f50b9d17de1739379105e3e642fb4605896a0cbc19991568bef45dc21d893a8b9f230c49285bd85360ab22b9c12b0ae5158608a85608b770c5c87b45b59f2646922bfc487011a440c25f4575803e009406283b68ae7007c01284b9062e4ab423145718166379a2b6c32d0666125420c4563890e24d22b0c73924c9157e33383f08aab1a3c7e1453d85e617ac3a6453985e62eda299c3e306bb12641ae44d989b23c5c7134531878619841de452f838202ec3f04529915e4462291c49922651436121920689b338841b5836d1e25134619683330d5e125c20c44cf8d121242264c78b004112ce12082970d9e0a0204cc331065a17d404c8fe489230b9c7bd447f85d63f24831446f86121f9a218c2ff0ce5108632a80a6880f24944b1842d12850f664798e0f11f10ed643f8f9920c50e6e14f82ac86e70a6494c435d86620cb487a4355a156244a19fc4930e6e0cc41998115067d0d061a089cd0b9626721a0c5c50b8e266a19fc4b309010c9629d909885bb01b448941fb8922027a0fac36d1c6104ee12182ef201504e609c813b0f1d07b626984d5099213346e88dd31f8907ae058914082f31ce42588fc482d3102c19f415389ce13c42fd4137809600bc89240e38d5e3f3a036c2ed0b8e12243a2405980b22f7c67f856919bd016602c8bdd0aca2ef202cc5670ad63372027c29d254900b60368451009e01b402c802d1e2211fc16e82cb08ee11bc39b80e30682101a071c04f228a01b6165804f01fa105c01685cf1e210166027843f087603f2027c04f00da016469184cf1a3d01660368059009e038c6db804f0abd038e0368059099e0de41ae406d80b2013c071806d1b4a36b437386511b6501b6071805900da013c68f873d0e72349c2a688b880db038c02c804f02a636ec036804f1b2a06b46dd8c351b8605e401687c9177d01b601881370a0a013c0bc873d0e7218e40368d83271601346ca84211b7e152c85f862e82a7038c02c81370a0a2e641bc855902f200b416982d91b3a06b40a98c37050e35bc6c58b9704f207ea0a9c5550aa2362c60c8dee81c701640f6852f026e18ec2828179005a1cdc0a981f51fe60de40f581ad17862efc33481690062038c8ac85cb0d2e2df20b4c35502d107ae09b850502f200b416582d91b26038c0f58d3083eb14bc31d850502f222542b8913f035a35fc1bc900e82a704dc28281791a36054c44a85710ada1c3438588911a51054e68e81370a0a05e40168ff301c6343c0a9906e83db04dc0278da51a3e14bc31d850502f200b416582d91b2a06b477088951fe6038c69981eb83d610c435e415386f2315209bc04f026e0ed46dc4137899e14a4197873d0e761ce409e81370a9a140431685230ca237aa09bc179005a0b4c16c83b50ac636ac6ef8325026e0de40a98de103da01242199371014107b639c8bc5131214bc884866f11263e9c6f586050cd22efa0a9c3b50ac237aa09bc3b50ebd01660fa805902a6372202cc0591b4e013c6da84cf1b8a14240bc83731b9a04dc0f68dcb073621aa0f6cd97009e36d42678dc506e6373409b80591b4e14240bc873d0e7215340f683d90c7218bc0f582131a6a361442680e287b3013c6da84cf1b8a365c0f683731b9a04dc6d381790aea22547f984d91aa10e6e44a8ff301c60f621b9c04f1b6a133c6e2832f1b4e1cf423f873b05ba11dc237813d0a4e235c67685010a5a15346e5863b1b9e36142848d9703460aa469040599b4e013c6da84cf1b8a14240fa8179005a1cdc09e80591a6a14346e4839b01c63fcc44a84d11b9a149c1b988d7179a2dfc6c285c7227e3482268cda70a12038c7f9889507360c9409b8d9710d6372c2a6853103da1342298c73703da)) (q (ReplayFast.packedGroup 6 0xbc1b5850b1aea04dc3d78ffd07760532030c2d305b201cc14380731b4600b46be8d2d034e1cf439d847705a61ce402e818300c206340c481291b86412c0558ddd06d62f145c284f5164d02ae6d1802d1afa34b40d382cb05b2146428d930f1bea3ae412b8b8a80e7368c0168d7d1a5a069c39e873b08ee11f403980611b8635d40558df7086a09e42118b9b1926061c75c836b2096146c6ee40ab80c2370c696802d1afa1cec39c85530df61c8c382916b1bb901ce0398df7015602860508dc2815736446d1802d1afa34b40d3854101561fd408040ab9b2215040398df71b4600b46be8d2d034e00bc3cf80ab1bea144c3f28fb1020342646ba40ab8e6e1ce438e927f20aa0f842048db3113e3772039cda3005a35f469681a7005e364402380730fe23ff42898df50fea0a3c3f9907904ee35d409b806b0202370c02f8d430156106c05880048203415475c40ab9aea3644023802d1afa00bc09a82db08ee0b4c02f8d430252374c5cc8df1043e07fc4d28b3d18360404055879889af0b4c16c8286880f00b439d82cb0e6e0b6420344d1805a35f439d8737049e095c6fa87292571101e13392b887c31cec39c91da87b3099c82f43bb805a35f412a8d5c86ab210c7ca852a86670b54163826683db1cdc39c872b0f09025e0a381e08127005c049809682cf0a343b087210f15026653f85c9161d007e44487a9146a0e6c51f4017802e241c00f81ed1296005c49682fd09460264262887d11123e4c3d4812102ce0eec19983d904420f2447a4333925a0bf40f687ab1295059e0f6894b098a22243d4833f125902660b381ed129624b419f891306664be42b18099266d0cce00b822307c224620b3c1ed25ea252a00fc1ed1296007c0b3895686630bf43ed401f803e255c1aa86bf12c60ccc3648331211a2492198c1ed1296101c31d80170cb2130443e8f8d0661101e21d840686ab101c496896305fe07b44a5867308760d52199c333080e258c21d84d709a213d61a28f8f1c1d134627a84d1134113d600f892d12c60bfc0f6894b13aa26c424285f889af101c21d8333003e24b40f6894b09ae27544dd848509db0b8c35b44d7880e10ec199892d12c60bfc0f6894b09a226d43d5937f11f6222411187a924fa265a268c1ed129624b48f589628667101c00f892d12c60bfc0f6894b002e25f421d8977090a4dfc339887d0d7e0ccc7c6834512d642348f5896c880f24b44b181ed1296005c32c8407269e41b2203c943003e258c363895687930a941564333803e258c00b897d0d9225c2073c3c92099007e00f80e7066621f47c6822b06610d560f6863b12950cce0f684c51295039e2208951125a258c17f801703da252c262887d1f1a183c073432f85c640aa196c2ff24f900960f887271139007e00b81ed0265005e00b801f088a252a00fc0170976184408a892d12c6007c4ab936712ba1cdc24b8fc5096e250c9a484d1123d007e2258017925a04b400b801f12c60bfc4a5863b231619cc43e88890d7e3e343d48407061e0dec750891e803f005c096894b0c7624b41978333096e10d435f832110fa3e349948962802f04b44a5812b002e13d42768355014e15840b3878d0932007c21f859509ae18b200fc12d1296059c00b83b701520d5409580a70f1a158424c84f509da007c012865d018a0cb42cb82211226127c49a857f11e10cb6197832d070e114a397c6c720d90f1e253873307ea121425e887d1f1a219c3ad8757084a0aec1e3470b905a4462360c77d13591af617f84a10caf12242e746438f1607c2308c94b002e0d54053856102ce125c3c645f98c361f9a2bac6eb21e514ce258876889f70c443b744cd89423fba265c3090c210f8605d8906877702c447b4367835a06a470a435d8f9a42ba1a0d00510710cc64b1834512310b261b48f5683f73d5c7b683cd1cf105e671f819d1e1904be184861b01661f7a073d0d70eba129c4bc40178d7a180c09780170ac6039a00bc0170aea258a097c017025e0d743288532825f005c2ba89630c06257424480e78fce0bfc49640a59c5e0d9c7194017868213ec360925d002e0cc4196802501ce04bc266809d014a0f847ee412f892605e41648ff481cf04bc27d86c10c06252c48984c511121ea443f8f9903f6132c00b8331065a00941dd849901cd132e4968907133e0cfe17e927c85bb0b7419f8f790e123cb219fc7070e1a3ce216ecf371f061c2c7bb412f8d824974301812f1296131443f8f990ac217e424c895d03f70b744a8412fa4ba15843608017004a04bc19f81fb09990d0627d86c124ba180c3b283410996252c0b3878d0932252c2fcc913077725442fc869686831ce42b08fc51b8e0eec1a087771296131444487a90c8627244cc85c91389190e49a864312f617244b3464385fa49f448943bb802e0cc4196802501cf0f0c07383ba89f71b0432184fb09da17ec198832d0e5e252c269914d0cad1cbe92e86c10c86158427d84ed0bf612ec397813286cf0d9c721472f86620cb4075914c8c8713ec27686430bf517e64a885c91269133639c84b1099a13ec27685f906620cb47e283c31b8e0d061a089d9133e17244e746e783420dda361c40b1d151b0636084fb09ea088c31846c1a4ba13ec27a863103da3eda0bcc49302f11af60f6894a8d2f4c5c262466385e2420232ec13307de) (q (ReplayFast.packedGroup 6 0x26dc4e382e305260c644168f8d0e491f3605792f88f970b8c751464581860bcc32282868e4b0d144d544ff8ea21d4c392878a886f4b3c1db40c392520334143801d22761cdc06184371fa20b8427f8791a5ea0c7a27fc13f02860be48bd8920886f0a1c189831712be243c8838914850f007480e40c3928e007649480cd10ea005400e8e8d0186394c3ef89ad05e2113c24984ef09fe17a41ef83bf228e1d2a061c44f050e1e44061428790ea04fc0a1843705860a1a21bc791089e124c27784ff0e9e1ae421b87ca8f230bc442640c38f9a270414989b8804712c43b7401d825a1fb406688750f22007401180c30e6e05040a18903016247146a08f93105a0c7c15882e105be253418a91c7122921d63c08777025a1e42427c56510c91e46481894d12be1e447c8483f815e1e3a348c4890d751a162d98929129a22b44af44e58d221a14272483b85320c723f6c13f02860bdc14388748f9b0a8414d89b28d6b4af48de44fd8e3a09b21aac4b121e109a613484fd0e461f32134c4fd08962564134895f09fa113c35e894684d3256449b848d09fa0d5449082f9028604f435a867f0d26246c134932705de243c3f687791eb625323f6d17d21ee240c227893f1da2251a35ac959126e12341aa892112b20b9c3a188df0f52483a27ec3551242254c14d895905f213f45ae893689fb10ec1aa892112a60a6c27b84ff127e1bfc36784fd109e240a27ec3551242254c14d84f709fe1bfc49f86cf1e721ad409e814304ce0bbc27e811b237a1fb43c344fd89fa012441d865312991ad627784ff0d6a246c41f8f3486ab256444f89531172240c451893f11a2246c45d8947027e050c639905d12be24541aa889291a304fc0a1813d21ca0b0c13348bb891214a617382a10a5220e245cc13f028645ea45bcfe91c19228e20d87cb113f256409f90b9127e04fc0a18287051a0c4435f90e912bd226e24485d08c8b04543224899820a497a44bc49926d5224e09888ec91233e64871487585fa0be44b7486b89121302322c739062e3f4227ec4fd09de1912432c31d119a1c52427c1051d5521360a1813d04cd20fe4ac868b12a520ee4ac85c7121d1fd614982ac8fdb04b448147e19c063a141b48e828fbf243c0468930802b0054011809d03e24ac23e6c13f027a382c0de89088f9713dc09f84ff02860a1c14683110df11f2641684551dcd1e7e3c58ff48f2302c4481478f9d9a0ab23c2c6e10dba0b4c9a642cf8bae0b3c3b7846908ea3fd416385b0859f0b0c1678ff508da16c210ac3f30429196637886588f07189c1f6476581ae1f14261409f8032003c04f475f85fa4884918475d894a0d5c1eb475b83a24d2a3abcf951c1d1d2628c8ff68e7b1f1406b46fb893a42ba374c6f10dda061a36cc4a324611aee17392048d1b128432ec485200a418a1cec3370739196625a87688c773e4c707462d8962124c3b685810edd188643a8e0e809b1a2c15088d8805f00bc0ce804d1f660d8a308c5450cf2061a284c5130cde1f9445d86d888e31d3c23484710eda3f441f041fd8a1201340d281fd0fda4e022edc2f303d24b247fa85df030d16062a58ff50b4a06222bfc3bf1cfe000a2b7ceed269a0b1416188bd0ed6188c16942d987ea1274213402d85b21cdc165802d04ce1aea2b1c6710e321bfa2b0c6ff1c221be200bc0170e91156600b8e668a6b005c5a7452b802e45fa285c0172419141e00b92c08a03005c8fb44dd802e1a3226bc0172375134600b921888fb005c85a4477802e40a2203c01722dd0fce00b91b887c3005c86f43d9802e176a1ddc0170c410b6e00b86e885a7005c88942ab802e445a154c017222107b600b8ec88347005c471418d802e3ada0c4c0171cb5061e00b8500804f005c0134137896a1b8c3b4407385f62034926406180c201cc39081ec80e7061c09b80610e6e1ce40808d8503da1c9c0398705031a1cdc39c8535034618e42b788931f6206246d08fe11ae506260c690951ac61ce439b81a30c7214d4039802d05b20b2c134818d0ab20aa40de81891a52095c68b428fa20a27fa0c3c02d05b20b2c133828f00c21cdc39c82ab030e31d463b84d518e21af463042ab8e4e07b2147c061026e403c39b8739020213720f6c4d50e01068e26a8788833f08a43c4418fa05e0a2c0c7418d805a067c0c68d78833f00b40d481a31aed066e1499298831b06a40cf8d7e831334ac0168d171a360b4c16c8d190512066c5c44137826e018433281ec830f00b40c38d791af609646a34187a07e095c12d8d4a826f01846e287370e72040633483f2815740e418d40a1981220ba039c02d0a16141c6bd40438556010a030cd2d00e602ac0308ddd02020284016916b1af904060168d7d00c2377403980ab1a5a0404807916b1b8504060308df71bba368c0168d7d1a5a364403a87f11ffa2f6c6ae406180e601846508df680c3005c03980611b4600b46be8d2d034e00bc39e82d908fa04043948df50a261f947d880751b2204fc2a48581032904066d184d100e602ac01682cb05b2101c1348c5d04f235d2055cda30e0a02ac1f08df70e12101c6fa40ab8e0a368c016873b05961cdc39c82d91bba1c349c98df50df6139c1ec407389ae01cc6e18eaf05a60b6488d4073802e135c09f873d0e7601cc6ee85490a0206e405540739b4600b46be8d2d034e) (ReplayFast.packedGroup 6 0x23bc4a984c5122e22243d4833f04462442004c009128221bc4a484c510fa3fec00581e7862e3932005c0a9064e0ca424f83d0801324ac4378949093a002c3f189230012079c4b0831112d6256c195832711ca130415a887d10ce2ec435f837b051a2474150829f12aa242c3b98183030a4ccc6e041e78e662392005c00910de252448281e712c2002c41a88612315079e004886f1292259c4ad8317093a0cac19382b5098221f44338bb1084e1afc13c917d12461dcc1bd895505422472005c905001221bc4a489610e660bfc0f3835f0d7e248c187837b1d422472004c92b10de2524193832b0d46219c5d8849d084e131444487a90886121449c8487126612244ad887109c6002c00484e1264209e449180e3063e247408482ff05421f5c46086d68d4721bc7d18948888721bc4a484851272121c499848912b621c424e87e305fa248c071891d08862554351889d1295259e24e873106560ca44b3435f894e0cac19386d506be10b24b5c73111c9259e173904d05763a8a472c32b0652044c82641e7893a0cac1938bb103ce3f9c15d88e490e30b8c172891d12be244215ac32b065213044b3887d056a0acc43848b7891222dc41c49698cfe22724b3c32b065215cc15d82bd209925963c4802083cf0cac19381e692a70c1c4a9486f90de24aa4b1c393030d247e6ff859490df04b4482891f10dd257e357889c92bb1a641dd404180823ed2405c4ab064e0ca440547078e0e10924acc00f069d255e3bd907d1022255a48fc2fd123d25361a6834b001e421248fc0b11299079e48f81e692af188c2994953817625324a8c31509fd25361938329095a4064090494ba4fa2442437c13111dd202e955860f10151f8e1958327020a109c43787e32349251e3678303020a397a4a1c31109fd24fe17886a524a124ee18a82c5058e0a443b0821e8c8b02cc17d849f0c8a3a8c19082b1216621f249bd01707a924d68e88fbc9263135c2ac492f89a204a2055c2ff0e66070417280aa925b3cb472181a11e1d24a64948f4906d23d62494c36d06d63cf2492c243254504be2fc8459025d248618090ba923f0ca41958826923731ec63e8cf90d26340a3b3c21d00f61d9a2fcc3090bf1246617d8ea2922b121c8c548a3811a070492088a2921b0b949924907859a3f4a38fc5c5120d15be2a2871f0b29005600a856e909b00544264863802a218a10ac01504291ba600a86e88b0300542c045db802a176a27fc01509fd024e00a8092802f005400b4559802a1562295c0150a55141e00a8506921300548ad44dd802a137226bc01509ad134600a84d0880f005420343f3802a0fca1f0c01507c10f6600a83d8877700541dd42db802a0b6a169c01505a50aae00a82aa8553005415441ed802a07b20d1c015034522ae00a88aa831b00540c64189802a06220c3c015030d009e00a80268a131c242844903862a0c440c84685871622e2277c61b0a5d086e24c821a827b0b8c99240e586123e9200ac015123204ac00a80e5046604f44c8849f130e08ac4c282fb0462260c17289650176488a09fc665258504f609e801501d613ba09ec0e5027e04f427bc6651c1513be09f813d02f305e400140e581ca2532143c757108505062e3814081cb039449442698c2602ec32292f881cb09a4072813f027a0a1c48484ef0ee6243a277c4f709de04fc09e89090b2e382a143c015025608b41138287122a243418f882d1f26383c481414189123e6a072c92912be00540728f89028204f417082870d0a07da434ce0f1cd63e4c1588868923304c400a42d185a211e43b749139e8e3d8c1b68e3e921f3b4c77e92ed1db9243617d82fd12d1241e24786ba90db0bb485585cb10d924061d2832091ff0b9c18f88fd906a2184476426984d224a200ac929002a09a247dc4a30ebd23e617d88f78d16480a476c4890641008e18a8022821b0c4c0864015802a23b247ac4990ea51dfe3bf90108a17056c285466d8cb60efa028c0ef00a200322a7c54f043a19b21d8c6df04960a2a1d3c34f06a20ec41d38413090123ce17692fb0e891f2617e927d0f923d6a3c2c4b50dc61dcc18a876c8adf1dcc3c286a30add07be17181ee91c70b8c471473b8602439a016c73b0059226618188988e5f128439748e1822a37920b4c03b02d118460d688e0859f1dd41674143828618423c1c3150f05038e17880e28a2b12649a2414f8a2a053a478c5e12365094e174825284070c0410141ef852607ba471c2f92575236639c899291af148498148d185364a9245cc4a52479228e176919a913f02348804893860248ca43ac30924e90d4e1798352880f1de42034863896a1e6c3ad86e8909b12d4374876c8fdb0a843c747df8eea26b2392c48914d5191617d845508b20f541c08863056246aa2b9c573098118d617e8b828c5b18ec43e44ff8eee18b2086c73702190bde18a82de850f0b9448740c38c6a436a027c293048245d200ec49f1d45005600e80cd0e6e030c179801522763f4200ac2f70c8a030c1798141027a0a1c189830f0e4a005402781f70b6625344af89150942378a027c28706261914187801501860bcc00e80cd256212642fa84ff23a608ea00ac64501860bcc0668141027a17ac0fb822f002a1df4041895f0fbe269c4d18985009e26ba3efc34511ce1f049314725803a26f432289d703e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292258ce3f1cf2033c72b44679c7e3d1c7ab83690fa10d76152931e86a712142438b6283db10fc1f541eb8d261a245a5411d86ba0d12045c49f13162174857406f852e47a201cc6e111fa022c01c8933089e3a343c089ad05e227bc568811d129601ba08ec2f11d1a0d543df806f94fa25fc2c9894e807324cc01c89ef11fa1b840458e8d12b607ac4a5811d1d1a256c0378a4683d72d5c0378cc4807327bc47e86e101163a344ad80a306aa24cc4b380c71c921e0424986550cc200e47fa411d99d62dbc603808d1ca1022e0458b0681ff177416d408b95a227bc499808b1296254c3078b0c811724cc56889ef01161b8447e877703e229f42ed8a4681172c1c37089ef01162bb40968b0d03d6291a045caed11fa1b843bb84b10eaa2b4407f808b12a243bc17882f30c06260441988b1130a29f207fc44f0dc1022e07f8b0d15a21efc4f788fd0dc2124c584823905e607b449e8a95148e3fd455f80af0b660a6c04540ff91fa1b84249823906a62c32045c78f055a1154416883308ce3e4c3e088b1010e022c08e80ff12f507ae05884ad03d6183c7f64933825a1b863708b048f9b4b241f046e1826624cc56886e105fe4d8c53e46e192661f3456886e111fa27bc58687750fbe4ab405382e10c060edc054898312de0c7c416880920ca2a524c1c64517d524ce37088fd0f9a27bc112893305e61f7c5864933825e2a523e6cad112661f344c7890d14f91f3656889330dc223f44f78225131e1f344c193250c6e26524c1c4a10eaa130c992887d132a3e3499486bf0c4a25b2499cad10dc223f44998983161a4ab4099498393de256c05188fd0f9a2c343ba80a70caa395a4b9c3e126b524ce11289ef11fa260c4f788fd0f9a2c244c78973132a24cc3ba917d0a7a1afc33f897f118d25ce26288890f520ab4586829b062e25cc55f4983931e1df431b92c9132a08943e6840712651b865828b070dc223f4568898314fa0b947c48b0c93070bcc4c1849903e217d43c58e9526c22c344ca9325090a2be24cac2e31555260e4c7879716191b8658386e111fa27bc568899914fa26541728983148e128c4cdc0b11f2d260e17283a325ea2c24156937912fe0a944c18abe87471dcc053917d244e0e8a4ccc9ef15a21b8447e8999090612144c781e915f217d494f897f264126660e482f30e6e4dec1908a4711121ea41568999161225fc14d91a9157d26663b992c9014e0e8c8be49978a4e07da370c6e1160d265653e81e315d91f364c78a950f9a291a4c9c0070f29216e2b38e4524e61c42370cad113de248c54a45db85ca3eea0f4c7732592176c0f484d70dc24d6a403c08322090e8e36e84d683c70b94243808d0b92264c8ca845f0746216c3d4880703c5264e172887f11121ffc3d481e383c60ae493e41e3811a17240f149918c2641924c7c48715d926362f885df030d17062ae85c10c81262e24f80b31313184c6f34987998a33046454679850a19e494948fd91fa2c2a4c2c5c90c7925ee06b86411c8a001c47fc5650f2923f647f88fc92eb18fc3f4871091ff27bc0968ad105ce3eec52348fd960a04cc56888fd05ce12249928b0c91fb2b444ba897b11fe0be48c288fd157e2c24156897f054a260e9448a6293030ab44bfcaab05422c224bdc97515a223fc17c897b12fb1e34804497b92ee2afa4bcc217014d25de81386e521e525d65828ad112de23fa4b9c3b70e720bbc8d48971a5fe472a4b7c2fb152921ce86384808f331e64439496d96124c14586496b8ace0a8c38b4967816244da4b0c1ad1c3d256e576808d14f901be058806e92ab12346804953929e3e3c7d48b0c929f4714523494b85fe0bf45b74051a3aa08ea004c00900a1139600484e4929300245d2479580121e52340c0090d011e76004879c801b00240064873801221ca4a0c00921b1247e0048fa68f3300243cc479380121e4a3dfc2fd05f62d02037c06f22811ef628b891e88cf02bc06a87bd0f7e3e4c42a84672461094e7cc87311a02094c81a493985ce0bec18c882f0e623d6c2e381c12332094e22e825292674c94623892b893e2462491c6130c89247617d887d111220243d491ef040d245e17d81c122c64632488c4871219242e1f991bc920b218419048fb848237a242fc8c910be0d120a0c2ed028115868ec8560849b473c094801b049923ce175938491df0b9c47d48e5895a184c05d8fed1c1d230617f8f871fdd21c60f8835b113921be17f82e51f0e0d12405c64d1fd242ba3f1c61b26391e5e307931c83cb0c1c05d81e48f07122435b46d790fa21aa351c2fd2616383a33ec7750a7113862a884e08a430bcc0f8834b0a4214943a646598d4a24922c0c57905a5138e24b818d0e951386803846180be0eda221c6e5218211cc21c907320e2188c30f82d30f2e061a21cc24b22610b3639b913322f20bc4352846b08d2178c2eb847107c20b3433e87690c460b4a1fdc40124250b3e30f82ce87a31e34010404f9f8e013a1afc7610b010cae2e388f28653188c32c4327896a0fec18b91bd025210d421c8576856b0c5c37a837a85671e0c3c6400ba3fe42aa004c92b10de2524005848912b6121449c848712660024438880b129e17a49a0929f12aa118448e400b925621bc4a4800909421ccc195832905fe41341598ea2801324ac4b08009120a0bf443789490f56) (ReplayFast.packedGroup 6 0x1f7c596832110fe22247cc87a9024a2a7432282ad0c060b5c07c44cd844a24a401a8b2d09b5052600280130976052422082f70f1607c4596832110fe3e64266850b16421e5c58c450ba6ce45dc58144cd962e1e5c58f42f78626072408a82ef0e72079c17b8117018202fc268850b013607dc10b85f5230d0526002849f002611040a485d1215e21f44448f8d0f520ab429584cc8ba32bf44918a928a570a6c15a8a8b0a43248c5614149962e248c54d4005897604cc220930706424dec0028225260e0c849bd8441000a22243d4887f1f3221f47c68013024a05242dd873709bf0ab4177852b0cea04bc9948a9b0d922a2a0a4c67b045e2c741e48a6a824b210c2e88a9b0d122a4a07ccb1d05362b1a002c4b711121ea4009824f03aa106c25d83ef22da148418981170caa1e2c2c98ec50052056c0018e8b01de03e43e3812509be1fac00291810291195600988890f52148425d81e707de03048b688e1017e142c05481c912f21e3444187c105de03540418c048a4312ec1f7916d00260bbc15685210a5746a4187897123a1148629089230ca9148658b829b1585136e19088890f52136c0978520899b12ec3c581f1099a14aa33dc4b7062e1dd43b680a7249e187c3744675963e0a6c5644655953618be14d8a8a8b77136c99486bf0b762a6c5499177153916ee4218b1d221e189456344cd89b61af4266452b9632210c54c452189b64c4c54e44db953e210c59044cd9642133454e4467893214aa210c68924050df6191884286ef23c4374433b8fc62782100c4d710c5004e21f801280cb1bd487940138026279c25d833b0026110435584bb13c6276c4fa82e3054212dc24f857323d60be417d89f913ca27840f382d71186189c03241b59f2a4cfa08ec48915b1032e2428ace802712ec099843b0882004c25d80cb044a08040da8adb09422b3c08e8a8c869b04bc31742018882032c00984bb036a089426288890f520ab41a6848504022bfc0888aa8869b131443e8809040210c409e898284032c7c1508ab4836b0bcc3ba894b0fbe230c29083eb08ce3ca2065c441002618e408d81d5083612ec5968601098a21fc7cc80cb12662b2c0da87871ede3b2c1f583990bda3a3c7238f7f01de012c08587d3103a136c3a182eb154506d620d81e7129606d410082110eb1080612a820080df01bc5ca42558cd21082100cec11c763a247a98f251e1201a489c40cb802608942208013165a131443f8f9911121ea4100897f23a202a41bb84c511121ea443f8f99165a08bc06587bf0caa01a44218be6840306d4112883912f62acc1718b1d26f22b1a0dac6f5129d059e3be81f0819704f435e8ab2806b1de42dd4013887612ec1f88441006a032c56580130f1614847a38e3f12260da47ab900f0866151c8908820802712ec1f88441006a032c0b381f11186004a0b3c4bb088200d41f8894b03ce2b2c06582f3096e080400982d702ce1d9c0da4201913a442c06f837d03ea22ac7da86b523c9004e25d8441006a0fc425b83171296079c56580cb05e604544b082010392004c17b420189760fc48f2893d069a07d43f08dff0b2a1474001825518d2318c0458c6481971e3430089331edd00d625d83f10882046c20d80cb006a1e2c2908ec51e8e3ca47458e3f01de00ec025810b0fa641e445487b1108218447b78f632216448201ac441019612ec1f8894b006a14844618f571c7e3d1c1b48200806b12ec1f884410196079c4a582f3096e045401a889d22160df433d82f700ca19d410089530d7119ee06f910b098a22243d484bb07e247943188fb505ae07d42a7403589760fc422080cb03ce252c17984b7022a00d40e482f700ca0804009c67b086a1bb43789283131a004c1a6905303ea07dc28e859492c33c64712836b06d23c7c0648f1484031f44990406585ae08740b3403589760fc422080cb03ce252c26288890f5221f440480a9062e0bcc25b81d523ca0d3482981b50eb2153c03281f50fc216746ff85950a2e14740cc8503000607dc01a81bf055a052c12a87e515622a247d8829b05f6081c100853b06c5252e219894a8a9f1f4415641b585ae31cc0b382d50a9e0a9c0da81f6819712ec1f8878d0c023dbc0658f291d1609644c24377965a2602065c3f10f1a3b1420d81e71186029c4b080cb1eae3c342a08f291d1638fc1bb87d0933b2ba40978c22821b072408649998ee616ea4cac89d1f6a48424c2cab515664d9c55849838d7e0bfc5448ab10d924c9455082b123a247f4146498195d204f4552497f984220e44bd8ab3267e2c721bbc06906ed25ee17388430c9a418c60a4839960217444218839187d25be2f5934c92cf05b40f74961814e15dc0f3495b93c61a3c4fa49538a4a07d2410cf6f1e523c347b88e8b104238fa1ecc3d9030e057411b42f78e72072417b495185fa4cfa4a7d2452379033e72a8e3d019e39da4a5d1bd0aee0eda2d5c5ab25c507ae0f58b68927b30bc60b829718211b6636c9287182d20e641c82e70d124de462b4933926631ac6688693197124ce8348c6d0d1231922f0c5f30bc2061a497c961125924a6352889c8def48a497b8401086914d612186f70a6921760598c308f7f1cf4262478f8e4e09aa317cc2f078a305a0facf3f03ea18bc79d46e185fe0c2499e465598a231048bb8c528b270c4c49740a59252)) (q (ReplayFast.packedGroup 6 0x1bcc0c28d5e806f073c01b47d79676167c5a2441d84860c3c08a82ef239e10723e6c77d11091f16171814725520afc12e441d99b60b6c1bd43cf8e660e2c3078fd51cfa0f3c20e82bb104d1ef666086c7191d1ec67cf8a8c878b0f149bc476785ca29e23a4c89110fd023e2e491b6806f0c34823400d806e00340474701867e29c2266c77509991bde1728a368dcf22c472246df8b9239120a0c6130281169624f85a48db3127c176880a8d6b2de48558b928d23413c51c4633893e465201dc03b1081015e02b86328d131dcc3e6467b893e4df233ac00500710b363b982cc88731b7c21c44438eea110a288c71b0e9105a6288816888e31dcc238465585fa48ea319c53f129118b617d82fd167d0f1619183c48c231dd416782f10be60aa4235874d0bc60b4c37492128103020401345f385e20aa43a745e18b8a34022e8c487152116ee2e28690811f1edc04745a5897e1f14295459f85f649f229aca8b0fea2a22295c08d24c5141e17886ad0e99002e173800a89b7121c33940139dae004c5f741fd86da07f216bc4b505ae1bd497543278dea0c9a217c48709950ece1e68f5886ef0d9c721434d893e379a1a1c589030d0bde7fa874d092e442a164c469215107de25a82d6834b13ac2cf4179825e2ad20aec00302ba38940ce8ef882bb069c9b7414f925a24bc71581a51df9052613182de816b07d452e405186860e1a021c46908ea0f0a009c2eb15b1001621d800513ce12ec099814900a207c402185ed088200140098225016a053c5968adb094244341a6414f85de090c18791d121ca4bfc0c7815120ad02d60098051008608942f68149000a0bbc26f81e7062e21340ae905700be0c5c26f884d044a230c3ac843f02ba08bc136890f23ea2e9c29280a480a312ec0998043044a0014983844100260144262887d1f1a2a3456d9217069a1afc3124051896e04540218149002612ec39c80a722fa079c33d8050808712ec0998149016a07c459680050086110400984bb05ee2b6c18981c901e6142c726815b013611f411085b30422011498d83b302f22eba05ac0430292004c12781d5083612ec1f78133023603cc285815b1d8a000c74580ef087e0ddc71f8f47009642840a740518b56126c2178480808700144f380050882052402181f1098a21f47c684bb026612dc08d801305de093c20d843f07e23b1471f8f291d16012c077810b0fae208c05a8f0d201e1bdc121834d0eb22b6a021c4bb000a0524099844100260fbc6e9805109b618cc9278f6d087e010c1bb8125922638fc7a385950a8e0b22028c11505de029c8be81e7062e049437891e520a63e2c0e685a500a207da19dc0bb2239052600289e70292089419d85068a1712dc2c9450789761e2c00987890d4a1cdc0a49001096e0c4c08b83d9a43e164a19dc149044a11040a484bb0f1a004c39c8315022e0bbc25d81332276079c19d80a909a2056c11088072339052621d800507b205243558a0d0bf228aa0a4c43f097611041ec8787002614d444e86ad0d3e05243808133000a131443e8f8d00260454295822f0a0e0d342858cb28a57131443e8f8d0a5618941a68cb28a6b052422083d9087e001400984bb06ee0fac4ce8133000a004c295822f086607d48fa85450b3514ae262887d1f1a1894117834d0a172ed4034850a87b300144f3843f0a56004c70e814908820014262887d11063e4c3e086d9147e137c3ba84b505de079c054894b0dee091c4a786f11f5e0f62295c43f097604cc0a484bb002600141f58377129619940fa8aca8a1721743df44db95b62cb42fc8a8c846f18b41904149897604cc00984410f161e340f382370876227435691e5029210fc4a583f109b508de220843f0976004c3c581331c3a1d640f390ff096e4794829823b02a206f43de8236899b12d464c447d85de3f0219dc4b50bbe17c423e86e90f3501ae17c82fb1415001600982ef097604cc89d84b701e601ac21d800503920c4c2c991d902b6026c0fb85f50be61104266400586760014262887d1f1a27e41a289e08a0f0c3c29a433b8976004c0358133000a38743ac833b09be08bc4a786e902ba47d470589dc89bf07348cf433b897604cc0098e1d0eb2079c035843b083611048f2843f12960fc426d86ed0de2178419d8ec51e1a3a2c71f8f291eae150437344db896e45f421a878d08f617d44ca433b8f1a1d84478846680d710ec035822506751336359921e867712ec21f83eb000a1aac19d86bf086227e419d8433097610fc009931100d6110409980050d56079c33d8e1d0dda1bc48f29053045e0f64274915103ea3ee45168a2f084228c219dc06b000a13344fc86ab0675133625d894f02650dde1a5852511ad01ae25d8133002603cc25b800507de01ac2c9815b087e1314988887f008a215404189ed13d227ac19b8fbe80d7110425d813302360014009841b087e4c441bb8e3f1e523a2c7628f47009600c4077810b20f21ec4308806b1ec606642ce437782661e343c581e723ca414c1bb405184c601421bbc3770e8e492a1bbd249046d05263b08376824b079c8be80a70036479428340058876001207cc7e90409001625d8133000a004c17784b70292089426680f9024a1cdc26d8485064221f44448f8d0f52137a26dcb03025e2a4a092cb2d064221f443f88891f1a3e643d485ba81f3) (ReplayFast.packedGroup 6 0x196c00cc76b218a1ce47058ef5205e0a0c00c82f50b520b7a1e0cbe1175a2e445c38bdf05f6235205cd2b312363cda055c0ab046202ac05c8025001902e605c87550156190c00640b995a604ac05c42c183ee387421d910b01be18c205cc807015607c458a8a490eea088c17e8b0f10d22a5a055ca7f02562b4c16080ab0172151424c85e926c20f04344862a87830b0417f82e5017202ac2a284990bd24d845248b110e3e13d454b42c181560bc405c85450fbe2c52055ca7f01720f0405582c104560f846098c8109de1842160c5c518cd02ae09582e901720f043be879f0e66151424c85e90456482c3a5867f0baa1b8411992b3015632346158bad048207040a382c0815729240558a968bab0f042a280b90efa17a44d682c3058a08ac3cf823315a60f8c3c28a49152e18a453281c1053e02ec30d88751cc63b6c35f85d48f3f02e41e08545162a0f8624c877d0bd21d2c34c89ad0586489c16783e124ce061a2a2c5c515a50f061e08a7e89c717a43ba82cf0fbe138c16186230ed6151433547859cfe4bba3a3d357170d1a263448ac087832ab41e080b90c5708ac54b43c182560f0456945f39f020efc455876c8bdf1dd4167917d014e152c27145e78eea0b3c41c85e68b4713bc594409381762e1a013c093004d02e605c8ad28a0f39fc862936881732c3c05c8a7e87f7051c59443c18a0e29221bfc2f126c21e7a1afc31b206e0bfc627429184864a8c17885a285031afc84641bf897217742f788570ab245f426b87471cc902e605c85f2804f0efc1e08349072a009a05cc0b9108e4b2a05cc1bf001a22f405c8201850217742f782010dd21a7c1fd428189324cac8d784670d5a18ac43140b9908e0a043c28c5b16222ab482d82fd063220c43d180b885030bf493e88310f461e145888e1d08762ab457d82a101731a3c05c41bf8236003424c8847037e0a0400688e5115a137462d41bf801a211c14889250d5e0bc48208145048649ec49f831105fa12641bd835f10ae0fcc1c9934b037e49f441787ff08a60774041837e8b47423435688d68523003445e84dd0522089c0ea429185fa22f44238319105a3e4c8e188310f4620cc3fd8891155a003447880a9058a003418884990b46159c0a38717036219fc0b5893b0522215c3a5489185fa211c18c88310f4620cc458800d117a2244478c4dd1621235e24c835f0eb60fca448c499044e224453248bda4ee2a5a26ec3150ee6489c46b84dd058a22f426b875b030d22f63b986991179239617e8319105a3e4c8188ac091af13c43158972850344cc14048ada4ee40f2448c5671c8a49cc38b41d583aa235c63e48578bba17bc1f947b78f6e0242414c5ef08cd200e0e0859f10064aa2411c23100191d5e3ab892c900f003411885c483130b3c8b88c9908d206222e2c00d0456171238fc243211a463c35f8a650e3e46422e2c5c5152d1c7e19188a88d132c4482286c91e6620b47c691910be518a60a3823314c902ae08980ab158118460958b488b8b17142f9c12b1491171600685c514fe13bc58a45c5952e29fc2e28775025617cc55682cd110a030c5248ac116222bec44c8b048be704ac5248ac105260ca22e2ca7f152e0264221812b0b89179e167877509c606342f188f105a517165248aad0a0f2c4415083299046383a061c7750652184204cc2cf0eea17cc83986f30a0d00365778ad3001a026458782ff0e3e2c4a04ccad3001a179c04c812b0b8a2c3c179812b149218a42578a65152e230406182e305322ab44038ac08c533af40618a968bcf00342f3809984462c3c04c88ac8bcf04ac006822d0b89178617990228b8b2a5c58788470bce23020f4c77303d116de3b9892e871b0c4488a41d59df60a845ef40f18382224205cc43f25161c5a05bc31106f5003656985b7025603349058a49161e2c4c4a2838d05fa48042e285e103aa0e2c256882911a6236c7c98857023e048484f8f2f01e202dc05c800c8b6f16dc569460985e611c4352923483d30c540f4846921de1db431486888c0f182c30386808b6f04ac5248b0f162a239454b82230c1204ac5248b0f11ca2a5c2db8b11127a43e4582493d925e2b0453f82e50256292417e91a51f2620b418c82990b4524be86086e520e211cc234862b0c5210e40c386a125d21d2a304c12b14922c3c4728a970ee62c4411185b78256292458788e5152e0bf404c8a7f24fa20cc4588e450b47089c532438d94922c3c5898a7f05fa48047ad41c7871a18242db81c70b450a065248b0516222b04254829b020a1b3c14082af0ca924b688c831d05f62d0a478c3f31cc9235e1528b9082b7056c0134837854a20da454c2a50635039625780e4912321b486a88d281cb186c05d80e490bb200c79944ff85e213fa39dc73b105a20ee17d883a909b0a945ae40a185f60a4c12080a11e6502ae1498241015521064198fcb076d17c617985f10a321d4a2adc0031c7206ac7ae43598ab615941ac45f38eea0b3c2f9883989ce20e2283c6ef07e60b4c28348398c4608522efc2cf0a7214f4964868908d2177a411cf951e65201e3528fce8fd7051c67e47e985ca1ada3b4c49f074a465239ac2f30486473c39a45df8d321da4311818688e30bbc39c87730d4a45e496485df08e11f8e07083b68fc31dd429e82cf22fa029c2a582a88e6b090c18887350552))) (q (q (ReplayFast.packedGroup 6 0x1bec2258aa882c726640bc412185f60484166899922662a0401c848305ca3a92090c4410072058c24186630efa04820b1c49d05f619642618ea310fa0b947c68123950e10b45394121825e2c6a049c0930242048c33a8a8905f63a9c5594123812604840918a031436282403688af0b3d048e049812112462a22090c0f1083a0484091416189122462090c2e7091219d424e8ea312320482091c9f712462a72078c6390471024e0498a89024603c409b8a9882472a64078803508964b5c47e849d01f6048617c8a8a81e32a7435e8a9e812703c433a81230126286c33a82fb1d4d024e24e82fb0126195c64140938242127417d86570125048e09180f113ee1aac17d82e71d4a19d209cc0b3064221f448e8809085209d4102412381e219d424e82fb024604dc32b8b18826f47ec2034123893a0bec32b812f164104868c1811f8c06191207dced7165a3a8a078ced70ada20d4430844b165a0c82076c31708e1028617288c0812f127401c4093825e321a048c77d00f3126433140778de61bbc155801880670904174882f0066204c97040338e6220b441787cf1f32075a006c3e325e1002e00190c50afd00265698aad001202ac589400982560034004822d044e0b8c8df831f105e482c0058a7f152e0944587400b80ee29fc49c8a968013002411191bf0012088c171831f105a3e4c54b8e0f14910026005800d0732033403c803303aa2c3c0048b3522e62dca004c2e3063e20c43d1882d1f2620bc3988113095a470c09c811f00122e04605868b21a1002640987ff0b8e45cc1298bdf0386002203cc2e305720bf459a8b2916e202841cd85c7227900ce00682e3063e20bc7cc906300f200cc14f8a648067002c04880a10a0e03ac00140098f8a025c01980090f6d024653f82e30e620c7c417811302723e6483188130ffe20b47c9832b0f92171c22a8a6504a61f1404b8121038600cc00480ef0f8e03ea03cc44b19ed01de1718282801b003403b811b0c2101de03b800d825601e45ac800d199608c45fd822b09de30aa03cc00d045608cc118807917022e1c2d18be280f302ac1188bf3001a08ac14f835f105a3e3403c8d07068a313203cc00d053e08ac055823117e60d7c4168f8d02460a7c006822b015608c45f9835f105a3e3403c8287068a2dd203cc29f001a4bcc11580ab04622fcc1af882f105a3e3400583e304660e6406689a9189e2d0c8c890d70a6e01e42d987850456002c1f182330e8d01e67cc88130ffe0a7c12987c501da1d040e281c3006613943dd8090801b1f8c0068077845602ac168400d84662994115800b07c608cc11880ab0fc600345fd8c2b19922d640a381c10e62044c18380770f0a000a03bc2e90b66192432f85e50bb21ff410a92cc801b08c40068a7f00160f8c11982310f0a4d5a00cc3bf1cba0d1c4b1400d853e02ac1188bf30456002c2d986490cbe17942ec821523ba0c6c41787ff001a30343f58c4c801b0a7c118822b0016179432f86490bb208548ee85b311aa003400c8a7e801b197c1158c4b001a2d0a00cc2eb028e070442e81de801b08ac3249243183a08ac324813703b2310a005c00d025608ac119823101560064332865b00f201dc5f08b8117222f245948b870c6a002c39882eb2156172c08981c111a6435477b4077846200643328667045602ac7948077034e38fa00cc22b046608c4055801901262f845c08b9117922ca45c386350e620bac855811301e1024e03b81a9034e390c33481a7035238d203bc191053e31fc5f88c790b8a304a00cc22b046608c400c80ab0b52002c0cb92f317e60c6c4168f8d0782024c334814f00ee3b72049c019046208cc11580ab0b52002c0cb92f317e60c6c4168f8d0782000c73f816302c201dc273814f0f0e02ac007844108a20d8426c80928783051c091419797f6051c0c8cbfb0baa32d2091cbed068a303a076d0ad012e304a005cbe117022eb45e4800b170d00663f1801881c3192432f80a6817302e407081a703523902070ce2903563caa05cced91de206b4709401980320032050c3fb1669024e6708bfd1866335c8c98cac803302ac118823304560064333866501260f0405c8efb1e51024e00c864f046208cc03c86650cce08ac055858f0af2490c09b80a1032205745e48b29173a2f64049838b02450066075822b046608c405580191cfe058c076816109ce003c07083c1017202ac77d8197070e13646708b6119be335c656848f0a5103863bc872d0dc61b9480392b3070e136405040b998ce07542d44019803208cc11580ab04620f040708df901724d5c1684019845608cc11880190ef219ac30180e10a8a14bc6fc9357017117566158cc90b8b070443643c197020f045e445a998fe2fc463c8c130016319a297cbf1182614bc5a443c197c2172c1e0454597022ca42978b8681432d8408980a085a331fc6098c67050e2d22141cc490eae2dc2050cce117fa31c464a8c33195a1cc405040199046006205ccb3501762fb200cc0b9089602ac2fe8233218a197c32d822b0c922eac2d983c10032240c705401985a2006205cc0ab0bfa08ac3248233175602e492192b303220a0c28f90fd0bfd0a0e05585fd0466431432d86611c162f845c88bd10d263c9205cc0ab0bfa08cc32f860105060c4405c4283815616cc2fe823304560f0432f864905a2) (ReplayFast.packedGroup 6 0x174426088890f520f24545813b14a90ac60e68a95153608b44af8a9314aa0d7437d41cd952a0ac454a80e3032307340c88a92856307344168f93234a2a2a129c0152001054654988991515025e00a8a39153a2a640a88097087630e400a84a3098221f47c68691153d025e25d81510876070c54c82531536128c04b828391121ea40e64253819609368cb8c3082a3054454d84c511121ea454683c9039a08b452a41519c3a0014262887d11123e4c3d48151250e283419f8a0082a3054460b420385ca121435b41cd867e29ba0a8c33f17d100d617889ac802b00d400a8a8c8283414438a41378d8e1b5462e4035806a0054551411f822a09348e04035825600d2045c26d008a105c201407d89c2400c8de4035823e0054129813713ce01f401a8039093a12ec045870502824a7c2d98ad50166184c14188b50c790506177878d0399022e03e844b15ad01f601a803902821c1424e82ef00fa07343ac808b1452289c30990af110622c47e689fd02a248bc0de408b8e0a12ec3c6849d15aa2b3c55b80b30116184c85786cf05062b3443e836f101e232c44e82050cfe09d4972414195ae00d401c850d13ce03b465d849d15aa249c5678ab715b202cc3098301097a0a0c43e88dd101e22d47fd820524ae081c31e863f07ae1d740b68171056214148338743112a1a0c4a04137802a094c01a8039023e0bbc09b807d045e1f8456b849d13ce2adc56c8a5b01661b3c24482031fd5047e1298015023e0504178807d13ce02cc1fd407d822a090c3128e1122f60edc03e8e7b0307060c062411f802a047c12941798eea221208fc035056a0e4401c849d13ce29d456b811f01662b64262842909120bb4882887d10fe220c0418ffb10ce3e6442993390e8a19fc2d98449253a2b2c19a81788723047c1e042b5880e055c11a4035800a00d415a847103cd0d66309849f215e21f444188091ff622c44c483d70d2e08147e6863f07aa016c2ae856506b20e443d68849060220744c885d288e302a41fd4035806a0014061843b078110a64f38ad914ea228c5664035800a00d44cc814087f72b5453a8ab70c26127c18089910506203a1e0c3c115b1072e0e58ad48283050456c43c194ea2b5c36c8ace82832b540a08a7486df02cc21441cd862e0454053917d2296152c0e6856086bf070424f80b320ca0e0440784591209094e0958252867b1ef44c3432b9bc632fa168c6cf1445080e40b8809053a080c449892084a70054129428390c2216449b425393ce2b6c129885f1599094e1298adb09422b5c25d8283000a2b447cf88e910c20b440b190af159d0b4656b8adb15a21b1c19e8ad885072b6c10a89e684a72b6c4f38215000a2b4420e8ab7085a239c3d286d50c3602cc1e3875d159e09462248aca842b441c53a41df8d8e2b120ebc0b30e7a0c820eac6c70daa28820e5c6130d2d00560958014812f1c1425d8097215e2a4c0b1c2f102c507164378a84838712642fa837e8323064441a419785f63d2c4378a808127072c777401581260054544417986ae22e41b784650e0d058e357888524e21e2a00ac093002a04540b181790cea2a6c0cb8317098a22243d483c914aa4c8439a862e832f131443e8f8d0e5e2a7a0bcca9b02f20bc439b9321054a0a6c52a8a8b048646a47b987d9076d047e3ba811e82f329bc54f88d1121a2a2c24280e31525058e04980151536058c33a849d05de2a74173886b10fe22247cc87a911364de433f8fcf1515058e76b8a9d0912127c4768ea310fe0be47cc8a8b1136090c8bd867f04d63a7c1364097953a4d9c54f4093812e278c04980970c8a248c0978603155e2ad43ba80a6812f025c049801502c60bec9b24163800a00e424e86ab098222243d489f50792001401c849d0d56130443e8f8d0e5e22243d48115055a27e44ee829b062e1cd44f241218d8e19ca04bc0970cea024c00a812102c64c84152829b02f204ec29041799246299a0b1c923162d048617d87e102424c8426282a510fa3e3472c822f14d904860978b1e823f029c17882cf0c460aa4070874c812f024c00a8163012e04840bc81970eea047c053412181c64c84262829b11062aec53987c10a55025e17d930903520484751843b012d06a62438af282c7024c178816302f21f7c0cbc1a9090a065a0d4c1a912462a020d4c2fb05ca00720cbc92315f905e60cb848502f1065e17d849f1d460b940978a8682f304bc581416385e21abc938823882434c2449580f1890a2bfa049c015012627dc17386ab05f60c7c41a886113ea10847068039087627b2049c2fb002a024c33a849d0cae2c74491932116320a941178a6a81270bec76b879080d710ec01c4015812603c433a80150242282420e80ed0d5601ac50581391421048600a80f10126278c31b80ed0d5627cc26589f8802b03c433a8093002a2a24494841d01da17446108a8b02722a7a00ac9230cea0484557877d025e0052090c2fb0cea18dc494841d01da2c6c5788ac3090e04e2078c0f1012604840b18a0f1412196416684410d5601ac5058a11027200e20b1c1210d56277c22082e500720bec75241398daa19ca090c09302422a2454c8a6f059a024454f85d112190486049812102c5005655a92d1002a460c8be83e11542180c35f93070271058e0b181790071064643086fa82f329c42cf883510c2)) (q (ReplayFast.packedGroup 6 0x1c1425d823d0f9a1df43319179255e11442eb8bbb0bc6091c1f581871e8e15e49308f631e1a07f471f403580521a941789271047900a60148229006a052401c8029098a0de40a888850cbe4a7a0a8c8890f5221f47c6930702a210b455b83c9121a2fd20a8cb1f07922b6a05cc4850df60fd441e4035805217a417892710d3e0ebc1dd875b08ce14b425d81630732052437e80390c721cfc18981f908a615fc1ed857b006a04a47c082c920de0dd4001855b017237e409a850f0b421734450888b123e0f3430e86d11ea905260a4843f0afe03cc28580a308764c44022815f005207b498383131c9a131444487a909ee098c2c781a1093e279c156815105320bfc56441a1898a22243d481a10b05163e8a8859b0a92199441045839e2a3a0471282ad1e4a102c0348caa834302a410887bf034206b478144f785e21cdc1898115041a0b7a0f6c4bb03d9052601483131c9a00d61789271006a1cdc1898115098a0de4108820d029213da2bfc4c506f322243d4804b94b2296c5298a6d060a49f2014c4bb0f1600a401c823d00960aa637e84bb07de3dc410787ef0995012e17884990e9e1a7c1d787510bba061c0c086fd0976012c107c6fd1ee23c3479482770afd012e34f83af0bba061c0c082f10e6e0c4c08a83f1055206f413182df06f2083c2ab402989761e2c08d824f083612dc0798593005210fc1f88e8b1d8a38fc077804b0216185c3e9457f83be2b22155c627092a12d43cd86ed0de20aac8d786e90d620d1c7ff4561a346294a2aed14915b515165819149157914be3738882875f139c274882887530ea41d7866a87ff12541ff912908310ff624a83490a5210641fe82aa8a530d24942929c88531a9c21445238ee645e2214c42909ae029a23bc69b04ca11da290cf791eb2108c76344298d4e1a6c38c842888ef406c23b446f88de21fa283cba717862f048bb8bb889df053c841890e89b33dc4265cec508463d5a154c5830b1a061a135c313022a433c154826a88e329ac533867b14a511be7cc846f267229cc541910f150d11be99d8b1c8853135c8de421d843a496c8f043fb83023e721ead27924d10d4e27584e70e050cd6539910f1505093627a8b1a81f719ec52540c38186048400a80fb032e291a07dc0c301f62bb20cbc487046d064627a8af68187030c09080fb08764c1c11b40c3802a04840c880fb049a065c0618b6707f5065e52780c3818610ec0cb8353093e130443e88891f1a1ea4118846e832f0d4c1ea40fb8322065c07d842915a2024419a442981f6065c0c8812108e20cd425d803907c610a417887df09b111c656880fb8882132c0cb8191024213bc238843b060e128c07d44ef8976030c0b184d989b2139624284f51605136605d92f88997065c0c8812109b2139421d84ca89cb0c1c25d816309ca121419d44e589ea32f226cc1910876030c265c4710781065e0c88015032e0482238c2310ce911be1a287d6832f065c523442989c6058a0cbc43b032d101e2448a4e832f065c51f840704620bec24f80fa880f001497a8b38832f065c2f4929f056a030c1ea849f0462100e17d832a87ab0bec0028a5109420cae37b8ea2856b121452241978bd24a7c0618b5516be121423780c30c362d7a0c8c2b5160e0ad40cb8121002a0644523830706562b4458585bb15d90cae4c78ad1065618242658b0c8657263c3f48a7c83230ad40cb8121002a0f54134819109460bc4352852311ea33142d9832a87ab0f545b6848916ae0fee480884287ab2d5c494852316664cc40508b6e872328dc0368a4e86ff12242428b6a86df13d456d42b58882065e15a8197160d0cd62cc8b0a832f04840cb82b504d22b4215ac121032e0ad419a826909462c6431d86d6866b04840f28ad8856b065c09082b506620cd21aec48515f90cd619a80bb15e2121c97c43359c1e02ec7c992f9105a12142cf8afd12be2a02198c26902410ad60cb81210876032c11b4197802a291c00a8121032e28fc527849f09120b9c48c4197802a0484129824d149610ec0cb83530996293415a82c1a68e28f20cbc197087612ec44e81c3045a0b045228b23090a0a0e48082ac832f292c21d819706a6132c14182b59c3a29420cbc499032e3874141419789760dfc2d9819714a10a0e97a859f165e0ab2126c015147d06460f28cc282a3130c751888905ca1ea450385bd1409048654480e781ce04842cc8a8c8243005451c40e7812e00540738121153904ee17e8e9c824324a42e88a390276182449485d10c6e048209dc4a30c6e24a46168c25232a21f47c9824d127e110497e40e7812e112c00a80971472039c546412195321e5c54f40e78882064454a4097802a28e45468599012e005409d8a39153a12ec1418121188a039c243848502a230f40b18c3e81cf0bf4251811325f21f6c0828c1f0132038c6288c3f0e661f9c1fa80e6824312ec09081510ba2058c0e6415185e205e43ef8c3882430a0c17e8151152a048454f4151813205e40a88a94850712ec6178c29050621f470686fb090e309c61282b182f2058a141cf931f1a46949a18c17013230c209dc097002a28e421d8a8d027608c417e843b039a128c26088890f5249f4537413b839a001409d41cd890a2a4a09dc4a30506130204bc015012e28e454e825309462a3415885d10662073454a81051536) (q (ReplayFast.packedGroup 6 0xec25c83130102475c030813f207501860408029076e030403e907523c612ec01680dd23be040422486690cbe0efc57a832111121ea40308ad71dae0c7c17c8ac480c3018405a410188a609541c340dd897600a401683b7043a1e340a78470810341d401484bb005a00ec21f80f308761bb4378843302be2cb426b859b014e1e34334804b064222243d4806115ae4604562406183ea22243d483c91595012e26281f510fe3e64283403b89720acc8be402d80521ce408a82f1255a00b4030803b04ce09b419982470d5a135c8de8679252e08f40a181bc807700a41db8739009600ea030c24311b1012e17880c1017e0c4c08a8155041a140201dc029255a08f201aca590536296a016d2ad0402028c01d823c805300a40168243243600d42258b2d20ba44d43f7862508a213f4391872120ea02945658ae9121a29da01ac02909761e1c016824320ba062c312921b022a00d47e7826d059641d402587ef0df213ac27c816500224a14030859722a211241c2865b077e126c1cb8909024e193c0fd4061805a00a425d8787006a090c90d826d20ba062c312907500961be42758165002219dc7e782cb0626037403083fd083211241f5912d08d24adc33540618fde12ec3c386f909f213ac24f86bf022a2cb422984c1070e21f443f83db1f1a3e6424d83971212049c0808e01042639b403080810e1a0ecc7ba4101965a2c942188a6c81bb00b4121809da43608f2040cb1f26522b5a030ce47035a3dda025c24320ba0c4c1088e4c806b090c82e818b0c4a19c41088934805b012c030803504e203cc01c802d0976114422583eb262202047b78f471d16102c0c04081805212ec0cf4061806a09c40798039005a00a425d878700c1012e01680290102127c354867f15ea12ec22887270e5213041f5931110fe244c0254081805212ec3c38035005a028c01d803900c308a4154403b887610fc0799311224500d601d802d006a110424f8039089600a457a84bb08a213041f59311242a21f444483791f1a1ea40a4808100c21cac7b786c31e8d020618990251fe241f42a680c1043d01860fa8060807700b401a849f089600a4353867f15ea12ec22887270e5213041f5834b122621fc44483791f321ea4565889b2302326a01ac035005212ec3c3802d04da08f404e83eb007602040af80f2813b2bd421f84490072127c2608151034100ee25d83eb0afe3ca471f858f035a3d8a01ac02909761e1c016831300760204726843b09e600d2040c0390dfa054a01dc4bb07d613142bf843f0892054401c402d805a02741388081073200a425d84510896055c1a8819f04520fc47b78f291d163b147a380ef02d23fe401d409d810200b422080dd04da05941a9908323e6432c83a80290626040404e82c923c604a206ec081089600b4014800f250a09b483a849f165a13041bc84bb08a2027406e823d0abe19b206ec72d22d2053a04ec4bb0f12040432f83be80c32ae421691811965012e7cc804b11362b2a025cb2118022434658402d810200b422080390052037422084bb08a21ca4030809d02fe012a04ec6a906260454132901b05be433c0e78229041a02741f892951f0204a206ec4410072003c025c4bb08a21c9c38e902504520fc426c402d805202043548b2d088200e424f802d0d4e059439387290e3a13041bc84ef1fe214841b38f391d5a108c78e402d81021a9c354802d001e110424f803900522cb4189811508a21c9c394871d0982409429080dd014a012c0228265203611dc16f8163021e08642ab41638626058c094404b91121ea401f804b15960d9c156416388ea11a4298823c81bb41d41bc83671c5606ac76e4081810200a425d878701ba09c407980390dfa127c13681bb05ba06540b184c281e703cc285419589122c720b1c87d1f1a078206ec0290102037401c867f098a11bc43e8f8d09120474590872f1639037618984b71c9a03cc21d850b24fe13cc0aa843f1d2610d4235847b08021acc28f852523ea0f0c06e81bc8103020401484bb0f0e065421d803908761bf424a923f2252058c0a9841908e6164c3308528832b020401484bb0f0e2cb40ca8039093e130c43e8f8d03c21bf425d845302a60e1416e41e1963e10b45624195805202041898e4d01e6142c06084bb0f0e10fc262826d20ea057c1bc8195029e157c2c7823c832b3fc40ca85490aa60b740528ae481030204014867f247e10ec0f080390dfa125425d87870892105c262815303da003c996859308ea14c20f6c4bb0f0e409433380a5263211ba0f0c03909761e1c0b141a18e4a0de426141638dfa12ec22483f102a5020601484bb0f0e49fc11e8081007212ec0a983db08a5054e1078f711fe2132a040c02909e612ec3c383131c9a00d68f0843f0afe42240a7402985e200a4121905d031609aa014c029006a058c05182290d4a09c495782450b2611a49b08153202a02020c0c49d260e130c43e8f8d157a10b458140818d4a09c4957815705aa09142fd915f09a2169c04041638052112c17880290d4a23d42ee83af093249c403c803504e212ec22883f11efa131443f87ff0b6609c4189872b0f1e09b416a8247048a05140c384d10b26060423a821f077a180c8b380830d2e07d40f08bfe8293127498384c310fa22247c687a9157a10b45eb918115b500d601a80290d4a) (ReplayFast.packedGroup 6 0x1ea41cd82ad14da0a842ba8b1e8203009c24280f302022adc56d83050ce61b242208ad682031214013810114e624043fa4101893e1214080883510c242ba07dc313090a04ac01384bb0df621f443f88891f1a3e643d480fb01e6418c0878adb14ea2b641e386bf0d8e2b5c879828b14b60b140a38123234e1df411e4123800611441f586c107e1043e013848501e60b8c24e9323004e121437d887d1f1a22243d480fb01e60e6c43383f514da43cc15686bf05422ec458f835708a22ba2079c0f3154503ee091810f01f6044a079c0f314e1044e56d842d156d043e55a842d1541040607980fb8fea0cb456440f3921a2ad2071c42d06461fd206dc29305422b12050c29725c9026617288a881031b540ef40298b9214bc25e4027849e009c00a80810052026424180a12266112c1bf40a18132121424180290102093c01380c3093a005407384070cc61df406d8a3f14a2028452540db88962cc204cc24f01b600a404c40db8052093c07d402981b60204014844b165901b60368ad881b7020412780270186127407380290906121433191330efa036c07980e301962c0c050835c81e7020412780270186112c2a240db94f62a1c071914914e50206080824f004e005404080f3080e030c07380911c190206087848701024a7c2d980f3049e009c00a84bb149a290c22482b11482036c525410f8202093c0798099804e030c24e80150131040612780f301f7009c00a8a3681e700a4079824f004e039c08e86a3021d03ce07d824f01024a7c2d980e30d5e0bc401380e7060e044c061841b08b6055407981c10b3e0b94401882d0f9e051413740f394e603cc54140fb849e0204071802701ce0c1c061849d09821f6c44481050f5203ec2cf8ab681f702040718a728103093c01380c3093a00540738081056a100c51f409981ce1304048c8890f52167c51f4081849e009c0738029090a032c3518a7a8053093c013823701cd009e048844b013202440148101010228dc52682e5024e101c527936714a203ec24f88871486125415583e3148e383443f88891f321ea43a1874526f219fc2d98a3d048641ec1138026824f2934071843b147a291c17c829b078a1b3c528886502f2089c52585671469040604c8029147d036e1ea84c481330244225808104560262013c3ff004d0266048814901320bf406d80e31dae423422486bf020212240ca872526322c64152884e8203024406d80990292049c07187e9021e2a0c53e8a5307920e9470640db81320bf40939363150629cc53e829b02010266093809102ae038c08e80991c1a2b4204cc091010205240ab824301c60c3453a84bb0f1a21f443f80db1f3202648f8815100db01b456a415189761e346688ccd1766159c0a84157824e055656b8ab701e62b420a4c2270101049e21d80908133333c0368cd4812300a404c8a3709460264093814902aa110432c8091059a058c98386bf098221f47c98f8d2322301c8d28bf6829302640938a7b150212140aa8149232e2a1a0aac4a3013229ec85788890f522a0c0aa8a8714ea0f24529815714fa03cc8d18a7282af38742de8a7282ab026453d8485061619cc140833482a7054c52840998052026415a8127147e00a40a98a51029229340aa8a471c1a1274444832b0f520be41e48a3d234628d20aace1d05810266093815502be0264220865901220b340b193070d7e128c260843110fa2c342da8ac8813305540af82fd05ca049c0b48aff01322c0c1e28abd04860c348d180db14c220b44544099899a02640ab416982aa080c0afc12702be110432c82cd15a2157455b415f959e032c0af8ad7099a02645688899156d058e178877d0d4a1d3c235874d0e5a484c2c0415582aa058c1018afd0da62c0a0b1cacf02aa2b54242919715b5057e56d8ad7061619cc88786bf211a2ada0aac4a3024e05240aa82fd04062bfc93e883510c2465457582010522055e57c80f3157905565678127090a052425184c1110622c456a8ad702aa2b4444c8ab70522468c56686df14b505562518485098221fc42a8201159a055421f8aca82ab17241c5839c82930c543b986a52266148c90484690ede4c0426b41278052049c51b8149024e166453a4149950a049e09380290292276c11580fb81f6293a0a9c4a105fe0caa0a4c14904562cb4093815305da1adc4f341538fd22b620a4cb2d0946130444487a902920cfc56c415181d63d8a0a4cb2d0946130443f8f9905da01b435b8ad4824f03340404119806a0a9414e8ab6821f12245424101893a469408287dd0caa3f9c7c2930881e70c0c082894708ae1f6a06ec0dd06ee38aa06ec0dd20ee3b7206ec1a706ce3bca01bc119006d02d620b9128810300a4800402d996e13040fa887f19622fe45a98ca8805304ac014802d076d018634d8428805b00a401682170c09012e2b5870e805b00a41db802d0486084482e402d897600a4016803b09720c4c1db804b00c2020413886710dfe37fc1fd40818076475c1db84d1080a135c05382290f19018621d80f302aa09c42889012809712ec014802d00760edc06080a909720c4c10e806104da19c4025807d23ae1bfc7fb84d71bfe48fc20b8449014e08f470584d1008a19a404181f5051d012e1db821d097600ec21f843b0de210cc8448ff71c161494025825507e1018625d8029005a))))) (q (q (q (ReplayFast.packedGroup 6 0x125c39c81150062104c20b8481072e4a5c2d38753058a0272018c00b0876112c02583b7018201f400b812b014612ec22483eb004e131444487a900623ad4268804500d6056411e406b804e023c56582ad154a0a845724031a3ae023c2a78aca80374ab496791bc802f002c21d8031004e005c17a812b0096002c11c894f04aa006a018c027002e0bd4095804b0016125425c8739022a12ec1db8449089600ec00e84c511121ea40188e7f06920d1c20983a720c2134424080771d320e4c16a8679028606f47058a5b14d2046415640318096002c09580170976112c1db806b098a220c3e0801d015200c407092b501a900c6025800b0256005c25d844b076e095400ec78d259e029a00bc00b009602e40958239009602b4270800b0172005c1cc84b90e7204ac2048115097611241f8801d006206fc37991af077e49ac0c6847b075900c601391d7011e1f447548e811c4a3c540778031067102b6005812b009646f405c843680370c5c39c8115076e112c00d91e501c6418403b406b80d604ac056803881c74a5c9418e16815b009c095800b08960522035c00b009602e40958039004e01ac0568238817317a42f740ad893a1aac26188890f524ab42708017092a12e439c84bb08920fc400e80ad037e1bcc8d79211031a4a6a056d1d7011e02b4512401d822a0d2420983ab082e164c00e88f4815b285c3fa8a1c811f04942b781f480d7012c095917d237a1dd421b404b801604ac035808f009629e45438487004e29c409e8a74811f02e4095804b021e002c013808f024e02b40718acd15ae121c48a86c71106485c3e08a8d04a208a444f8a5a81c74d240d4890c815b040456d408f954e2a8c4888ab48097012c0878a87004e29c40058a7526922a0c9a086bd1509012e05c800b021e0544013815501f6127408d80e304e603cc4938ad70d8e1314224887d11022b2c7c68ffb10ce1e8c43d808f06ae10ac30a8619084a11941fc88b9015a08a40848a5b10961a0402540e381c64d3c08940e3a692038c56240fb95b6040424e93411642122475384c301f6222411487a9073629b20aacab515460bfc93e8ea7105a2acc7c693410e5e2ac20a8c12b0016009c225812682931aac24e89e313ea0d044fb412793f2278c4f3934913e9043e01380b9021e049c5578b1726922b52093c027024e1b4c53893491505049e56b860f26b9043e56d8ab502034d4c58f40b98896002a047c7b115ad019657990ab150500761628e988017002c567801d00ca005409384c4803b0194005801d025629ec4f68a930b3e20d443088330f82248c295832115fa2bac1f08b2c80cb002c567801d0016019401381e708822aa4087932080cb002c0958027007212740328aa926a62bfa032c00b003a04ac4f6918514f62bf49be81e316020e8c575400b817204ac00e8101001611041e0873f004e2b5c4f38a8d14ea079c054841b090a0c5c8f285a506b241845668ad50bd21dd41678897221609542f9400b8172009c0808aa314ea0ba4493812b13ce00740f380a9090a127c190887f1102204c42a8f990f46418c56c92ad011e2b5456b91050f7e1a3c0448085011a001c566800b033205240328ab682931a3c120829704c21c5c07a88fe820302e42428101002a1104190812785c622243d482ad0ada0a8454d4101803a121405c81e702021104141810f85ae036a080c02714e20b9424f8ea305f20b5c55040b9821e29d405c8015021e0404242801d025600e4546849d0df621fc44187d51f321f048318ad9024e2b5c347855501ea03dc1db80a915ae249c25d852b24c6075c5668085000e002c0cc879506ca114a093d2d10ee62adc05383010c060d7a05cc10f020200740958a75004e2a8c242811b0072249c37d887d10fe220c440886710aa1f547cc87c111621e8c8318ad9255a2b540478ad70d1e155405c80f501ee3f8c05083b70152035c06a8007010a02343c9879d0fa621140848e4b06ae0b62050c68f0141023e9568ad50746023c566412385f23a8a087c12b00721bec44487a910fe3e6400e810f002a418c17187f5055a15b454582a1153a4b4454d410f825600e437d88890f5221fc7cc83f5090a007408790630fea048c539897726a62a0a091c7f5025600e424e801d073649f415682bb057a0a84413838909721ce408a8123158a2c74534838b257e2bcc879849910e5048e4bb8ac707160e8c55d410f825600e437d88890f5221fc1fa849d090a007425c8739022a009c53882e524fa0aec15e82f9104e2a841c4897715620e2c40583c9154e2acc52b8499257e21cc87941018256279c09589ef0df622243d48101025627bc37d88890f5221fc7cc801d004e278c1cd90630fea27744fb89e502fa16dc14689f512b61afc973401d803a2b3c00e8b0314f603ce17f9362803b0074079812b13ce2b6c10a8a8c8203277c2cf89e0803b03cc07d801505c6121400e40fb85f60bfc54f40f3890a04ac013831301f600e4726849f01e604040878adb13ce0c8443e88811f1a1e8c09186bf0dd63f5456b8ad50d1e1c4c151822914b5048e242832111061f0453a80a908822b5c34790f3001646d4566400b864222043d188830f8229d40138a5b028e0a8c3b280d50e2e01a404185671596002c1ed8ad4821f009c095848501f600e407982e30202127c99183211112) (ReplayFast.packedGroup 6 0x88c54c80e3032e2bc2071c2fd03e21dcc58b81b51c1d025e111824d1531024e047809309da122404b80e304d22a7204bc08f012613b4171800b01c6025c07982690ba103ce00581f10ee6038c17e826926be2a6a04bc485090e128c25d8097113a07c41ad84e51525039e54e88f31521025e54888c115ed024e04b80930256101a049c097090e024c073808f001607c4095877326a62932073c097090e024c00584bb113a07c4095835b0569025e04780e305c604ac4958a38812704ac521408f8126023c17e80971632002c11182870241025e557800b012e2bc407181970241025e494895f0446025c1ae833a8127023c0718330811f04ac5258a3b01c6024c047849d05f6039c20385cf149d039e071808f0126127400580e7148610bc8ca8a51111218243d48a4d07920ab451a829b0bc228f2073c92912be2934522822d215e28d444186132589038e111800a801b21fc4448f990f521fd400640e1893e1972061c755067902fe20d87bc817712b4310406b914a01aa056c7750311025e1278096813b045408640958efa177a049c24f0185024604a8092811f093c07340778056264a036c48d084101ae16a867880cf04844f18b371475013e34783f701ea1042022c68f1945004e25080128053013c0cd401f828e0a8c91b4017876a1bea009c2ff0ae5003656390631579002e00584bb026600a400f8013002e00340138aa3008a2b34243823700ed011625183e309c6047456c844b09861d2456b401f8016004c00f8a3f06de2a32014c00b147e004e0228029003e004c00b800d00ce121c2518237090e009c53784c3110e222454e87a90bce14d2033ca790d462a42022c01f0026002c51b8a43147202443194029803e002c009800d0896009c24f802900d601141718067090e023a033c1911521011627a8120805328ec5218a51149a1da40884013802e003401383e30052138c009801f008a0f8c27184a3004e112c036808f091206540338a9c811f0bf425184c10ae621f41508f931c1e2a6a036c12103ca2aca022c3e309c6002c013844b0089012e1ab8f18808b28ec5278a4d116e0112014c029003e005c025800c805b00b4090404b8946009c025806b00da009c25184f500d501b609091eb153501ae54f8ab5163e019e05d87ec80974d040258027002601943c181c480cb1af454e404b953e07945904029803e002c51b8a3910de294200fc22b002f00a456a802914ea005c00f802924ee2a3200bc02914ea007c0068017159a128c8ca88831162112456a8acd0b922b2c225926915ad005e0148ad5124e29d40138aa303f2007c00684c5110622043fd88b10f46112c21d8ad715a212cc1138a5b002e051c2b382a307ba18fc0d9871703622b2c305806702f6181a00fc029003d011621d8a468063121c578402d952a4d2454d4029805200b426282e3027500b601392f50e0100a60058027098a22243d48a3b146e292c032832d14a1007e0058a3e802f29d40478aa2801b005c0069307001628fc25184c110fa3e4c036822b001a002c00b8a3f159a29d456a85c9003e072c546401f802e003498384a3159a29d400f822714b5007e2e484c1110622c40148ad70c8211442b48aca802f0034983801709da4c1c25184c111121ea417e802724fa29c200bc0170016012c2628233003d005e00b800d260e13b40184017801a4c1c005804500d6005a006c00b005a032c006849f098221f47c98a3f1c1e01de1158a8c801b00b4065800b147e128c260887d1f260034036ce0f1519003601680cb004e002c0068a3f0946130443f8f9914ea01b456a8aa309ba01dc1ee8227011f4d6452d407795462b3c56b868f11021e8c56585650e2e1c3c15182970d7e296c8798ab6805b00c401682fd09da12149b18a7a805b0034018800b00d60ad424f84c111121ea4119802c80d7002c52584c500cb002c51b887f11123e643d483910fea167c1568a3d14720a842db8a4c8097009c51d40458016054a018c00b002f009c5548a71040628ea006c01700620114013823314ea0f8c006935714b5011626288890f520b8c5bd84c511121ea4005802d146e167c1138a38802f002c02284c510fa3e3400b40458062131444487a900160b8c5bd82b502a500c60138aa3098a22243d4800b004e1c0451d402d873628d200ecaaf1cfa2ad200dc4990e421c7491380ff0e95005e56d8ad5209e28fa005c1150016012c39c84b9002e0edc224812b0062479400d841508260d3c24084e925c5006e095801700161124225804b003600c400a843b007212741db801d008a1384016404595ea127425e887d1ff612ec1f580a909721ce408a917d237a180c32585770b56011474b81f4808b2bd424e8ae706820d3466c4031802e006c57a802705ea012c1db80bf001604ac224844b0972007425d803b087600e424e83eb0e72045425e887f1f3200c473f8415082612041cb92970b5e08a4142815d14d629a445b86b5171900c600b801b0256012c005843b007212741db84bb089600ec2708449003a00b657a84bd11121ea443f8f9909760fac013813f03ea00b45528ae7055a0a84032401d8976007200dc04b076e005c25c87390016045424b801b059e1dd42f780a722fa178c2a585ab1211006e00d812b0471006e005812b0096005c1db844b097210ec00d92ad017e)) (q (ReplayFast.packedGroup 6 0xc401b802c802b04fc006805d00d600c400a800b009e019c030406b801a00c40e68a8d05fe04fc00a82e31d490036018800c80cf2a74244813c80c300c4546405d806217442508031027e005454682ff0f9500c602e812f00610176018808f0d5617e2027c001097621c2018c08f001619d409f8015006204ec01a4031809e04fc00a80010016023c01a8031164204fc00a800125be0402018c2e305f619d424e80311d45013e09f8015011e002c33a803505c60bec24e8ea3008b00042438af6806f25bc005403580022b6a018c001090a2c0a006ca9f000300340008031004e04fc1128014806300340008031002a08940054031811e00340058225001600c433a8001024200d4022800105f600da022c001024200c450d828713f500de01b8ea7169900de17d88ef00b900d60008a15023a2cdc5a34031801a000404a867d015a120c033400d8e7212ec0068315008a009c08b82ef0392023c0028037009e00d439c800d008a009c18a8117006e023c33a806100d600c411088890f522b0c56a918114cd01860228027006a1ce40068315022e00dc047867504422b0c03084c4806300c4706406191121ea443e8f93234a2d6c8c08b2a806b1ce40068045004e0c5408b8037011e00140e482ef097600d4027c13f022a12e48ec8060806b013c39c800d008a009c18a8117006e18241108035098901ae0e4831509721ce408b85f508fa164a01ac8890f520ab401a9181053629a201acac511121ea41e48034809f1ce40068045004e0c5408b8037011e00140e482ef097604fc08a84b923b2013c030c06b00c20f62035c78d0076029c8eb81a2809f0114006802703920bbc18a813f022a476439c88e1022e00dc04780050c12088402785f5075e11f426b84d100d646f2027c027011e19d45668ad7156e296c2b3829d012d00de17780370486410483d815a808b023c005806f008a00040278675001a400475382f900ee25dc5504077897625f2037c001009e2aca02ec7ab1435013e022800d0002002c0f48ab10002002c99082a50442295a022c001154500360478253000304fc000800b011e00343bc918325ae46148be8603045e0114027800b0cea005c35f805d08961914549405d93c227944b389dc809f1afc0058001012a2b1c535896715390116000800b230a4b5c117877922fa1afc8c18603011e279c5468ab701f6296a006c13f009e00040228977011e002c33a806f0912093c025849d0986112c0064045811e002c33a806f09120b8c24e804512322a62022c08f001619d403780170912093c000804b05c6127425d805d1d46455448c82f90b66039c5458045204e1b941db8183051901be12780010016023c0258b1913ee248c54e8977158e0a4c990405d92322a4a027c13f011e002c33a804f002e024c000404f849e0004005808f15b2012e18b877325a20bcc0f4917d0dba0442022c09100f601fa000c08f00164004027811f009602e40008b170002047c800804f009612e402285f505e6145444e869d00ba19fc4918a9b235e135c8de8559076e088435f80db158a02a453481ef11c60674671405d800227d2025c00b00022b5c1718127007206a470688890f5215b4025404f80022b5c005812700721274171800101e2383448c88890f52012e156829f15360884534404595ae00060479353008a04fc08f804b13ce002c05c8ad5098a22043d1889d0d3a19fc17985150bea12e44b58001235e135c8de8559044201ba000c675113a19fc0008297156e131444187c1000a0bcc28a85f5017212ec1db80a901aa020c0838393072a013c1f992530189000626288810f4625ac44187c110fa202438987170d7e1b3c3658565237a180c546922b0f7e0354102800720860002025c11f008a125c025867d0015012e022813f13ce2b540938039098a21f47fd800b00960a8c1db80a900ba2a34128868504422ea2025c4bb00ee2a341f7812700720edc060807d0096094203bc4c510fa3fec02ec98b159901160479353022604fc08f849d098a21f47fd89e700160bcc02287750fbe4ab40538603159a15c45464045823e093c262800b11021e8c20d813f008a227433f80df2216013c56a896b2019013e44e85f509320bcc9408631237a158c1f983b70be2149c82b805d037a08ea022c4c510fe279c44087a311061f043ea80cb159e2b544938acd0d1e0114027896b076e02a406a87bf010e01da09fc08f2001049e002800a823f04fc08f808f0016001401c88b7093a122409384c311121ea4110839b14d104fe093811f011e002c0028039116e2a6c09dc49d05d60582093c11f011e002c0028039024b22dc56b411f963a4d4c56c41198492164a089c6750015044625c811e80d701ac483410f8a920a32086c2db0519042616d91a0810302044b640ff85a228ca028c58707b6014207dc0fb02da206c40680b3040903ee14a88fa81e70b1499a40e9890a0cdc25f887f0faa103c206825b04b2000c0748f14817f02fc66986cf192102060408b1f0d9e2b22016c02d1519038e25c80a7071a1e32056c2f30bd61dd417b80ac81770b8c835408f811e08c400540978d9e0504319409388962b3a047c08f025628fc0058223151a2b5411b861308b202ea047c08f012604ac5258097163222ec58b80e108962bf204bc0930256292c047800b012e) (ReplayFast.packedGroup 6 0x4e0668013018a234407340f781b603dc117819c81ef019c42087f481eb054405580c0817b06740d18110813b063c80f403b81d225dc01d809d02a2005402786bf017a065c062868b118d027605e80c08137072404e82f30bea22740f4824b023246bc0ac809b132e1ae2049c1070126441c0434091868a050c468809081a7159c1518710811b0474855811680ab3e4c385401f809e06d40d881a901d201940a382e9100220143ff801f0ff22054428882b0f4e20bc06580550366097202ac6870d2a122c032814701c2023407b80f5081606ac030806907420dc40d7839f01a616fc2a08055071e1e620dac1a901d201940a382e9036220043ff8815105e097c0d9c2b72319007e40087f9003e112c062401f80ca007c2248060836306a40748065028e0ba404681dd05720cbc417883310261f04767889f00c206ac0d6c449019506ae3478451018906a607481a7053e01920d3c015009d068e060808d01b5068629d87b2833f15f41a1407780ee024c184808680ef0bfc17d8076833b023401a415d85c620ec40c88fa82b3145434e893081e3473431f85670f29030e2fb80da817f04c40958223012e04bc07480ab050e0542058c41f1d7614ca057c15d01260c1c0924073857e0abc039820680f7030c05f8cc4806b00d451b812d01e100d60788a75006a2a0c256819f13be02c496e8f97150a0b8c03d4035806a2a1c0578a81033e067201ac035033e277c2568158833f04c4078415994ea03c40ac8a6f062a13fc05892dd1509056653a815901e102be057803594e229d4078813112a200d44ef40af81e210f40788a7d015e04c44ef40af895229d417e819f150e1b1c72c9149103e23ac53980af0f5229bc1e48560833f29d4078835514de05663af883f05c23b5c14d8158833b3eb44ef4159928629ca03dd08f14e101c603f8071036e01ea009c01302b1066e1ca8462832f03a40ca804f054203120cac015018104fe09f829d023d0646000818985ce3d9a0c1c0ff054a04020c0cf8901cd05fe707809282fb04ac0974001800246fa055c001015505ee000896482f3000448d41698002132202cc00100b10086000802082c700049594161800216b20afc00125a905760008b5082b7000491241598002287a0abc00117d905560008c4c82a70004678415180022c4a0a4c00119dd050e0008c1c8283000464f413f8002323209ec00119cd04ee0008b0482730004674412f80022922093c00116c904960008b58824700045b94121800232d208fc001198d04760008bf0822f000463c411580023032089c001166904460008c02820f00045fd41018002302a07fc001170103ee0008bac81e3000453f40e980022b4a073c00116290386000894481b7000457740cb80022bea062c0011621030600089f0815b00045e440a1800230ea04bc001152d024e0008c2a81230004625408f80022c3a043c001199501fe0008cf280f7000468340778002313a038c001181d01be18a87b880d7000403386d51629019e0008ac0802700040098c1c80cb0004532406180022b8202ec13100130004004405ba40223da027c001155901160008131015500de17e9172806b20b47c99188806739f447587a9231900c60008bfb199232d48708c2a805b000483f402983d62dda013c2e30051009600083d0802f0be400b401d814223343fa401785d60c6c248845d0065005600081f280270004652885f193d00361b280708017075407f4005894a184c0598991131218f41028fcd0c7e495c1eb860d0a0a174c02d88a706c50006005800d004e089400b801d0d7a005c00a8001269e10b2000c017003a002c013800d0392023c002813f0626004c00084bb15862b1c0e180311575007600e8489002e002c013800d0392023c002813f0626004c00a8025156d007600b800b004e00340e4808f000a04fc1898013002a000425d8ad9156e070c18286d509b62b3200bc017006a0b9c244800b004e00340e4808f000a04fc1898013002a127400081231591005e0058027001a07240478005027e0c4c0098015093a000425d8b2115b62b240e18045098622243d49181002d004e177841d2352189445290e480170184016800b00261af4551400b80262acc0098aa3155e000455a801d0016013c5538031890e1e5a00ec02d0942004c5548485098621f47c6800115460bfc00e402d8026000455a4025860a04e2009c08f004a00b4009844b002a00c49a486bd163900c60928ad8805b002c009800d005a0894027402d802a0094009802d2692112c0d4813c805b002c00a84a1159a121c48a887d10fe3e347fd805d079e2b52012c013098a00d4005800111121ea4012844b163d0096018800c802f08845364013804a005c596800d001600540098acf0d1a2b62012c01700022c0c0708b20802f0034016800b044a002c0f88001097600943c5401385c6004c14f822114c2005c535402da60e00b425084c111121ea401b82e324dd00de00a803700c3002c02ec225001900de01693070942130443f887d1ff63e3456a83cf159900b6006800b044a00b2018c3c9044200c2016c4bb07de00b42288037002a12740008b0315ee0fd4074403780022ba2018c00114d900b625d83ef000200d43c59355163d003600680158016023c33a400d801a0054035841b00c200b40188064805b))) (q (q (ReplayFast.packedGroup 6 0x4ac05f818f00b2002405580b500ca08ac008807f00ee026408381570306044c76b8faa80ef01dc70e80ae80ff052409087670142049c31682a51f55004605f818f00b202d4032822b0c7202740088077006a02640a4812100fe04e43b38836813302ac0a890ab11be1ea407480990189027600980fb008648040a080350b9606440744011801202fc02c806500223f3c1369075089202748fa80eb26e6036204ec0bf001208ac0b2800f0622090c04e40118012016411580bf08921ac4188824301ba066c9478011001e053c05b83f30de6187c2cd8361033a13ea0a7c73908f20b7c81281d309e2166c0c9814f033b19a406c40dd8d620c44132819d06f61d8c379859b01b9067605b937307e61bcc30f859b09f6382c334902f12b2036205ac18f033a016432f8009017e02d49b4419d831e01641f18f2901f6002405f8449087602d41f1822b26d2196c06c90b102b720441464059889202ac032878d0b3a016479680e9027f0a9406240fb82b604fc07d419ba0ea41020c7c44b0195050605780ad024205040508127027212a40829239107504fe0ad813e8317462409740b98ad202e20c3c36d017101a603480b8830b0dac05c417f86d202e2019c2ff006505661c1815880970114025405380a60682086c10d0231030e061815082f30f5c22f83d282db006c3b9802082d71234065416782fe049209ec08f0bee05844aa813c82c7025c143812e82bf381c421415d804203020acc4450191050e3ae80b882530a8450941198156065208bc3570171002e00589ee821b0bc4084c781135903de074929101cd03661c38118814b0bec2cf90591321018617d806c803718e439f801b089e004a00dc44f015604cc00d85eb0156175c2f1830f021a0ec41698185031608d200dc01b0efa042406c92c901ee14e42368d05030e15e43358e8d0a7a07c4897844108a2043475780a500c1042600d877d01560fa43bf87290cd503663be80f70036036491389ad058a0b0c163888d030e0b6c0848289030a08d206cc01b0efa036433590cd00361df406c84d30cd503663be80f7003616142bc859101b2061a07bc699087211ac3a540d9846a0c340e885b108da1d2c7fa871b25b5006e327873f0c72113c009877d01b226b400d80f281b31df406c864901ee08bc114844f0e7e18e4009844108a24b642218603022e1a841a58ebb023307d405c411780ee02ac22080390e961d343968469058a0b0c35f813322f604a40b580a9022e046410281568233419404b4117901a239c10480e681ef1cfc31c844f002619243be80ab022e08d407b82130e9a0b1492341178e7e18e422780130efa02ac29e85390e3a11a4099830f051a0a9c09440d98e7e18e406c84d30025036606c86470efa045c24981191fe9045e06c877d022e26b408cc2c505861c7414541178156433206cc64708a2036207bc6a112b903663be821b0efe02ac1f540b980c202e42278ae48173018405c8ae7025a290406c82f101ee2ba43bb8943110a2ae456e8899087a2b7a07bc061026227a456580f715c603640968a4121ba2a3c08b88eb0f520ab41e4829b14ba468c55c411781ee2b8c030812d148204c44f490dd151e12bc56580d920da1afc364908d157103de030812d14822b2c09889e901722b9c74685db006903660308acb154a04b4520813101b2254205cc0b9159503d607e8266817302e421e806081db0df41a240b995be018407a80b901d903d6098806081db04b452040d9905a3e4c8c489e8817312a4173899b13d1025642d8093892e032a025c0ed0095024630189be80bf017c801402980522bfc3498b1c805305e4048812d00510246642893305ce05e40988fbb143101e6033816d012d010e17382ed020d004e07a8015002600fe02782e301d1004e02180db01ea0054027808f01ea054401f804300f200540328163044a025c074806706e6057441686bf1f263fec074822523120254097894f002501e600a8035003e036a035c117003e0472021c08f01ea054401f901d0bd2033400a816301d2010c3be81670d82489c1f0821b05860b1c0af869901ce08d41dd875b030e15e433583db00ca0334048831910661fec3e0882d102e019c030806901ae03640548e4d043e00e40b585530daa06bc024827f03b6090408e40438932010c956867d00d5010e00a80e902c601e4112804280f3057c0b18091063220b47c6806701ce496436480c4807f054407a808f01ee050c00a803f00f24ab40498067018a1b240734093807e01e49568225012203340cb80e902be0c6c4168f8d24b2039a048c02d01d101e601f849900d619f4074801500f20b8c0274079819a065c0338119018901ae0668197002a01ac3ba80b9014e45f444b80e92216180c33886ff03ce02a404b8917006901ae06681970126010e07382ad105a3e34048403f819a16443be822907c2059c36082c300f217a40ac91e51c9a00e401f81bd02d601aa01fc00f1cfe00fc0214159819a16443be822904360f840b3807921f606f40b58441007201ae03580e71166025a021cfe50086066a0a1d01d01e903de07a80f7203902f606680bc81ef03d4047815101d2036c07b81a700ce1fd441688331ff61f0404a80350a5608a404b4095844a025404b88c901cd03de0d380e9019a065c07b8067018a0b8c08cc3cb01cd) (ReplayFast.packedGroup 6 0x2401a9027018a1e344b4802c802f03a40608015009e00340338009006a00dc96b8097018a0bec00b877502a2016c26f80190ca6242a00cc00d00ce030400a804f01d200dc04b82fb00ca0a7c00b877502a211fc065832702764b5c06288d50b66016c15688330f820edc05484eb09ce015400f8019010603440288068802f003403392d7018a03a40608015009e019414f82ad10621e8c4168ffb076e02a425c8311118613ec3b6813b0c061afc0a18e05035900360608015009e03a414982f9001200d40068097002e04ec0ec812f044a40241108065004e023c07480c1002a013c3fa88310f4620cc4588293001200d4062878d0d9e00741798094804f012c0a8847f031d005e0068097001200d41108017001a025c07480c1002a013c3fa88310f4620cc4588293001200d40328225088203140608015009e023c036802c802f03a40608015009e1fd44168f930315003607480c1002a013c3fa882d10123e4c059818b002e0034032401781d203040fc8273002a00fc39d807901f1003606080e9002a013c004803501c20664006822f011d004e004822f0069003605987f5106622c43e0882d1ff6202417c92570c26081426380d701aa18f40bc816f02e214140158185001a233c3d787b51ffa1a040a588e2801300240278001032900260048017011e004c03380e90066025c01b812f004e176c0604037876e4ab401d403381d2009c06080330bb604ba019c01300ce002407482fb004e005c04782e525ae0edc25c80c5032e02a418e89171062180c3d184fb237a1dd435f81510d161c4a004c24f00ba00240738017011e006c0a880e9262620bc7cc9063031d002607480c101ce0bfc00b808f0026019c17280c5032e4d2418d813b105e204c099830f001212ac04b90eb04521afc032843b028e032c347825f047e0a2a00bc639002e00dc060803302d100de00b80c501d202ac0958151006e04ba019c0e902660edc0548033014a025a019c01300ce04cc1db82d7018203a400b80c50542004c0338133076e02a415688330f8246d406d80c101d2031415083b7015212e43e18083055a20c43d18833116218e4012802100661e6c87986031f9a0192019c0c501d21afc379882510ae38143ad80cb121606349634017804e005c0604027849e017200bc0e905ca40740c086390026019c96880e3076e054430180a90f41004e0748273002e004c0a881190156013c0608293004e03140b6803301cd009e0748273002e004c0a88119009e1fd441988b1105a205c7fd8f930526090405580c10c720be4070870502d201ac0fc8315004e495443c827d02761afc36686c5096a0fb4301818b0c7a079c2e185b90c7e02a44a0856702f21fc41054027802e0544055813300d607e41398017002618e40a880ab01821c140b480e90232013c3fa88310f4620cc45887c10526038408d83b70152035c3e180070112021401387930f3a03c43e987f10c0e182c08586cf03de034c0bb40278232013c074810301de04ec013806d88761a3c065406b84e6005c009863902a202ac3b8401781d201ac0628017025e0b949bc882d1f26469409d80e900d6031414d82f90876032c0b584ce80d7110400b812f02760414254844b019646943ee8fe708a20fd408b8426802f005c09580c0802f005402780e905260be423f80cb089603a4062868b002d01860fb813a80ab118403e404d9c7e05fc7ab402d8ace25d200fc68b094a018400f86bf022e013438984571189007e1f280e907ca0f6c06d83e507ce03040168065032a00fc027829f003e04bc02a818a803f0f941ed83e7018200b400f819500ca02f412a804f053e00fc07382ff063220b47fd88c90063089404b401f87ca0f9c0ca802d01820f6c036806b006202b400f80fe80d7041c00f812080630f941f3819507b600b4060806d00d6028c14f803080db0f941f38195005a0304032822501d2013c04b926323da02ea016c3e507ce0f6c1178195005a006c0cb80c1017a028c018c6691ca500b6228822f07ce0f9406083db045200c40cb866900da00b405088bf02a900b679988330f8201dc4178f99005a22fc04680710d16052203bc52b02a501c6799882f1f3220b440481c105f622fc3a1845908aa0ca405990ed0702049c8d6807080db0444080811d022a055c24788f880c345f432891bc80b3472498640439e8a3d540bf8e3c8023003c1a8400585f60012004d10701cd00060558151013203a40048011015602fc095805900c2000402181610b9608cc056884d0291010e074812b0086018602c80e9001202ac05f822b044e05842fe878d00ca04fc798405981d200240088409015602fc02c822b044e023c0b0813d00ca114446d88b100ed016604c800900b2172c06d405981d204ac021c0010022123435d40098156054403f808f0456025c05f801102560024021812500c2048a021c043060e016403680c480b3047c02c864c8013002404c809d00ce04ac0e0850d015e04940728086815f026409586a3025d027604c80bf00fe023c1198011001203a4180804307c6123403282990312124479985b30cfe20bc13687ff028a41d495a926c813302fc01a407f82fa02fc008848d01d20bf47ad803480ef02e4320405991be1ea44698f9303f2210c0b340118156054407480110256089c0b140118196)) (q (ReplayFast.packedGroup 6 0xd4002802b006e006400b8003000e002c010930d262a47242584007802a004c02440038a8e000a002c035003a0004003801f003227bc0048004800f007c0178009006e001c00780cd00420164258400f803e0154004c02b003200f400f8009001e012c37e8026801f0064757815a801300649a840078032000400f8023013e4cb42f68007007a013475d93510751001e0008023265a003c00c8037000e007c018802b00660024014801b04d900ce015905509e60364117908880130024986803a8047006401b80070002007c018802b004600cc1dc80fd008219ac1368edf005200ee7af8f53030a38ea019c02b01b23abc1b08551009600ca011c019006e007c98a8022806300ac01d80a3265a086c027810d0082037c885902505860364844819f0ce2010c079803f0101001e00c8037006a007400f800700a200c44088047008900c601880d880a3014402b4045806a014c00c8eaf0e0a00ce14680278102009a018c0c900a9001e00f8001006a0064003803126a2204416e4031806a007c00c805c805b00d400c803d26a2204401340078062001c0168705003200dc2798c6f006a41f4300801f004203f40208fb5011603d40798f710e0a0202003c035006e0064018802d0e0a013c0868033058a0b0c170910b20fa31bc022802f05160084382910b18de01047da91c9000e3c9c727800a800f3ed48e4804100721c148858c6f00be001c03d80ce800f1c1414d82a118be04dc003405f93ce0a6c0944031800200d401880190096017601c8005822e001202dc01f00a9015e9a8802080ab3d8c7ab81851c7d009629084cb004900f600c8037002300f481284e70021014e01b894c804b00947aa40138a86000a002c013000901460ac8004809f0424002404d9fba0012025c0b1000901262998004808f255c002403f8f72001201ed143000900ee7468004806f11140024035889a0012019c781000900c63bd8004805f04b4002402d87be0012015c44f0009009e7a28e3d030e3d82012c1851c79008e7488020803f1354002401d89a60012001c59d0006165200bc59d0006005a00dc0fd0041006621e8004802f00540878594802b16740018fda8027134c7ab4007894e0bfc7c3906c800706e4009851d0036000c28d85170a3216242c684e70332001c7908f411eca3c1401e85130fca3ec400a8e931c6e39cc03a802b0032012200ac01b0a2e001c28d858d0029001e009801b0a3a146c28c85890b1a008c7eb921d0ec207e4003801d002e066400f80430fca09dc29f8174800f1624011921d03f23f5c3aa80130ec2147400d80030a3614642c684e70a0606649a89021000e106c023802d004a1fc43f98ffd10ee05340178513004e3d0a017cf251d523c9c29f866f04f61b6a016cef91e123a6c785870904f2018a012c17302ee14fc79382751d85008e28e801b0006146c28c858d09ce140c0cc80251d264d44003841b004600b40158e691cea0c94730402d9df23c247838e9b083e3c2c29b82790a1100ae0298e391e4601d420f8f6a80471fc47fe814d00461fc47fe814d004e3c9477c8f231cd23aa42d081ff00ae107c793402784ae426c74440258a3a146c28c858d033200943f88ffd003d009628d858d0332005c00e80251ea214ec84c8eb2804b223c704817f1d61008e9ba8f148027000400d851b0b1216340ae8013201e00860268f468027006c2c4858d0b1606640094017802e386a00fc003000e0024289801d9e2a3c640bf8e2480271474001851b0a32140c7a38f0d26da00f40a687e51f620074009801f243a07e4105841f1ead007e01180a71eda031c0298e78803b3ec428c8f6f0a2e3da428e8003026a139c2818ebf1eda14ec2d08053123e39e43378e931ee23d5c9bb81a48037163485340198ec23f5a00ac0151e81005e77f817f1e0100567a7817f1c6d004e299806f243900367a38e3f030e3d8a000c131000100267a98e3b02fe3d0a003c003216e00f4716400580020014073800702a203a406080ed012e002401a822502f5001e00280e70182005401f8009006a03a47c484ab011e006c0cb80f70c3600c2002c133001200d400b80050442025a002c01d0032036c0608009006a005400683b7002e004c117808f02da03140cc80a9007e013c07480e105f615b4416882f1066202440987c11162071c06a8ce30c1a17040038005237a180c1028073005e0d8c12f87f70d0100160608015007e03a42b68833116220b47fd8809001200d40068067002e004c117808f02da031439f86f5000a04ea009c013003b003403383b7015212e406080e9032e25dc0b686e5071a0a3404b809102a1006600480350182005400680670026007c07482f30fbe0ab441988b1105a3fec404816d018a227439f80170032037c885801c803f12e404d401d811e019c07480970c6200140304019801200d417987df011e05b4062873f00ce03a4193813b0442001404b4013801a019c1db80a90182005402780e902a200ec04b82fb08fe032c1938ce30026023c010802501c6180c02f815f088e061484e8f188027004c00bc019002e023c07480c1002a013c032829f055a20c43d18833116220bc7cc8009006a030c179804b018a391401685b30cfe1a3c04987528033030400b8021011e03a400a804f00ca0a7c15688310f4620cc458800d00ce) (q (ReplayFast.packedGroup 1 0xac000801500b5000600e801f1ee2006401a80370002004401a801f003a000c0064001800600640008039003a007c01a802480070074000801f005e) (ReplayFast.packedGroup 0 0xe80010d7e00b401a801d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31855 : (runProg 6 (evenMask 217) (s31855,get4 s31855 0) p31855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h64 h76 h78 h80 h88 h96 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),Z4799,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),Z5471,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R (R Z6747 u64 64) u68 68),Z2786,Z2786⟩⟩,⟨⟨Z244,Z3760,Z244,Z244⟩,⟨Z1383,(R (R Z5098 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z5646,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2950,(R (R (R Z7240 u40 40) u74 74) u92 92),Z2950,Z2950⟩⟩,⟨⟨Z525,Z4028,Z525,Z525⟩,⟨(R u29 Z1564 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z5864,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3050,(R Z7597 u40 40),Z3050,Z3050⟩⟩,⟨⟨Z969,Z4253,Z969,Z969⟩,⟨Z1856,Z5322,Z1856,Z1856⟩,⟨Z2663,Z6412,Z2663,Z2663⟩,⟨Z3304,(R Z7848 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1228 88),Z4846,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2208,Z5531,Z2208,Z2208⟩,⟨Z2817,(R (R Z6829 u68 68) u92 92),Z2817,Z2817⟩⟩,⟨⟨Z296,Z3810,Z296,Z296⟩,⟨Z1426,(R (R Z5115 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u45 Z2385 45),Z5696,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2983,(R Z7328 u75 75),Z2983,Z2983⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4142 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5192 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6000 u40 40) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u108 Z3084 108),(R (R Z7707 u40 40) u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z997,Z4372,Z997,Z997⟩,⟨(R Z1947 u40 40),Z5360,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2682 49),(R Z6528 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R (R Z5063 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5571,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6869 u68 68),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z343,Z3856,Z343,Z343⟩,⟨(R u29 Z1483 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5740 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3000,(R (R Z7374 u40 40) u75 75),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4167 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5229,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R Z6166 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3180 u64 64),(R Z7743 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4502,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z5379,Z1974,Z1974⟩,⟨Z2746,(R Z6599 u64 64),Z2746,Z2746⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R (R Z5081 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u45 Z2304 45),(R Z5598 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u88 Z2882 88),(R (R Z7060 u40 40) u75 75),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3880,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1500,(R (R Z5152 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z5781,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3030,(R Z7531 u40 40),Z3030,Z3030⟩⟩,⟨⟨Z930,(R (R Z4187 u14 14) u78 78),Z930,Z930⟩,⟨Z1815,Z5272,Z1815,Z1815⟩,⟨Z2642,(R Z6244 u75 75),Z2642,Z2642⟩,⟨Z3242,(R Z7806 u40 40),Z3242,Z3242⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4754 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2071,Z5410,Z2071,Z2071⟩,⟨Z2770,Z6680,Z2770,Z2770⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1173 u24 24),Z4813,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,Z5499,Z2136,Z2136⟩,⟨Z2791,(R (R (R Z6771 u40 40) u68 68) u75 75),Z2791,Z2791⟩⟩,⟨⟨Z259,Z3764,Z259,Z259⟩,⟨(R Z1408 u92 92),(R (R Z5102 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),(R Z5653 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2958,(R (R Z7269 u40 40) u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4126 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1568 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R Z5890 u75 75),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3056,(R Z7609 u40 40),Z3056,Z3056⟩⟩,⟨⟨Z979,Z4273,Z979,Z979⟩,⟨Z1871,Z5340,Z1871,Z1871⟩,⟨Z2667,Z6432,Z2667,Z2667⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u88 Z1234 88),(R Z4855 u96 96),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z2212 u44 44),(R Z5536 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2828,(R (R Z6834 u68 68) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R Z1437 u12 12),(R (R Z5120 u14 14) u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2395 45),(R Z5708 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z2988,(R (R (R Z7345 u40 40) u75 75) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z776 u75 75),(R (R (R Z4146 u14 14) u78 78) u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5203,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6020 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u108 Z3092 108),(R (R (R Z7711 u40 40) u64 64) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z1004,Z4401,Z1004,Z1004⟩,⟨Z1954,(R Z5364 u96 96),Z1954,Z1954⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z5068 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5577,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u88 Z2870 88),(R Z6893 u40 40),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z351 u103 103),Z3861,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1487 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5745 u96 96),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3006,(R Z7390 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z904,(R (R Z4171 u14 14) u78 78),Z904,Z904⟩,⟨Z1756,Z5242,Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z6184 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3197,(R Z7758 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4540 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1993 39),Z5385,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2750,(R Z6612 u40 40),Z2750,Z2750⟩,Z3413⟩⟩,⟨⟨⟨Z160,Z3718,Z160,Z160⟩,⟨(R Z1355 u92 92),(R (R Z5085 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5604 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u88 Z2886 88),(R (R Z7120 u40 40) u92 92),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u88 Z395 88),Z3885,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u29 Z1505 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z5802,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3034,(R Z7542 u40 40),Z3034,Z3034⟩⟩,⟨⟨Z934,Z4198,Z934,Z934⟩,⟨Z1822,Z5295,Z1822,Z1822⟩,⟨Z2647,(R (R Z6264 u40 40) u75 75),Z2647,Z2647⟩,⟨Z3258,(R (R Z7811 u40 40) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z4758 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2076,Z5419,Z2076,Z2076⟩,⟨Z2774,Z6684,Z2774,Z2774⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1180 88),Z4825,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2159 u44 44),(R Z5510 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2796,(R Z6800 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R Z269 u14 14),Z3774,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1412 u75 75),(R (R Z5106 u14 14) u78 78),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2357 109),(R Z5662 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2964,(R Z7311 u75 75),Z2964,Z2964⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4131 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1592 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z5960 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3074 u64 64),Z7625,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z984,Z4294,Z984,Z984⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5347,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2672,(R Z6448 u64 64),Z2672,Z2672⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1243 88),Z4866,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 Z2220 108),(R Z5541 u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2836 u103 103),(R (R Z6848 u40 40) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u39 Z309 39),Z3829,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1470 29),(R (R Z5124 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R Z5715 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z2992,(R (R Z7354 u40 40) u75 75),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4154 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5215,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6060 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7726 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1011 u24 24),Z4412,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1961,(R Z5370 u96 96),Z1961,Z1961⟩,⟨Z2731,Z6564,Z2731,Z2731⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,(R (R Z5072 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5585,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2874,(R Z6987 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3868,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),(R (R (R Z5142 u14 14) u78 78) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),(R Z5750 u96 96),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3011,Z7495,Z3011,Z3011⟩⟩,⟨⟨Z920,(R (R Z4176 u14 14) u78 78),Z920,Z920⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R u113 Z2615 113),(R (R Z6204 u40 40) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3208,(R Z7772 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u93 Z1083 93),Z4620,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5398,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2758,(R (R Z6626 u40 40) u64 64),Z2758,Z2758⟩,Z3422⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3733,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z5089 u14 14) u78 78),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2317 109),Z5612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u113 Z2921 113),(R Z7137 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3980 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1533 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z5809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3042,Z7552,Z3042,Z3042⟩⟩,⟨⟨Z954,Z4208,Z954,Z954⟩,⟨(R (R Z1840 u40 40) u44 44),Z5303,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2651,(R Z6284 u75 75),Z2651,Z2651⟩,⟨Z3263,(R (R Z7817 u40 40) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z4763 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2081 u103 103),Z5438,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2778,(R Z6700 u64 64),Z2778,Z2778⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,Z4835,Z1186,Z1186⟩,⟨(R Z2187 u74 74),Z5522,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u39 Z2804 39),(R Z6809 u68 68),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z289,Z3797,Z289,Z289⟩,⟨Z1418,(R (R Z5111 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u109 Z2363 109),Z5669,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2973,(R Z7323 u75 75),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4136 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5188 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2550 113),(R Z5980 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3079,(R (R Z7697 u40 40) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z989,(R Z4328 u96 96),Z989,Z989⟩,⟨Z1924,Z5356,Z1924,Z1924⟩,⟨Z2677,(R Z6512 u92 92),Z2677,Z2677⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R Z5059 u14 14) u78 78),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R u108 Z2270 108),Z5552,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2840,(R (R Z6859 u40 40) u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u39 Z318 39),Z3849,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1474 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2424 109),(R Z5735 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z2996,(R Z7366 u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4163 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5220,Z1734,Z1734⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7732 u64 64) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1022 88),Z4458,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1969,Z5375,Z1969,Z1969⟩,⟨Z2738,Z6584,Z2738,Z2738⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,(R (R Z5076 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z5592,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2878,Z7029,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3876,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1495 93),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z5758,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3023,(R Z7517 u92 92),Z3023,Z3023⟩⟩,⟨⟨Z925,(R (R Z4182 u14 14) u78 78),Z925,Z925⟩,⟨Z1789,(R Z5263 u96 96),Z1789,Z1789⟩,⟨Z2628,(R Z6224 u74 74),Z2628,Z2628⟩,⟨(R Z3233 u64 64),(R Z7786 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1105,Z4716,Z1105,Z1105⟩,⟨Z2067,Z5403,Z2067,Z2067⟩,⟨Z2763,Z6664,Z2763,Z2763⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1370,(R (R Z5093 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z5620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u113 Z2934 113),(R (R Z7151 u40 40) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3996,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1554 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z5844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3046,(R (R Z7580 u40 40) u92 92),Z3046,Z3046⟩⟩,⟨⟨Z960,Z4232,Z960,Z960⟩,⟨(R u108 Z1849 108),Z5314,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2659,(R Z6360 u92 92),Z2659,Z2659⟩,⟨Z3295,(R Z7842 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z1148,(R (R Z4767 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u45 Z2096 45),(R Z5454 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2782,(R Z6734 u68 68),Z2782,Z2782⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),Z4800,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2122 109),Z5476,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,(R (R (R Z6756 u40 40) u68 68) u74 74),Z2787,Z2787⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨Z1401,(R (R Z5099 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2329,Z5648,Z2329,Z2329⟩,⟨Z2952,(R (R Z7249 u40 40) u74 74),Z2952,Z2952⟩⟩,⟨⟨Z528,(R (R Z4122 u14 14) u78 78),Z528,Z528⟩,⟨(R u29 Z1565 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z5866,Z2522,Z2522⟩,⟨Z3051,(R Z7606 u40 40),Z3051,Z3051⟩⟩,⟨⟨Z970,Z4254,Z970,Z970⟩,⟨(R u108 Z1858 108),(R Z5329 u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z6416,Z2664,Z2664⟩,⟨Z3311,(R Z7852 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1230 88),Z4848,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2209,(R Z5532 u96 96),Z2209,Z2209⟩,⟨Z2818,(R (R Z6830 u68 68) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R Z297 u78 78),Z3811,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1428,(R (R (R Z5116 u14 14) u78 78) u96 96),Z1428,Z1428⟩,⟨(R u45 Z2386 45),Z5699,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z2984,(R Z7329 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z750,(R (R Z4143 u14 14) u78 78),Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5196,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6008 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u108 Z3086 108),(R (R Z7708 u40 40) u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z998,Z4374,Z998,Z998⟩,⟨(R Z1948 u40 40),Z5361,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2705,(R (R Z6532 u64 64) u92 92),Z2705,Z2705⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2279 108),Z5572,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2867,(R (R Z6873 u64 64) u68 68),Z2867,Z2867⟩⟩,⟨⟨(R Z348 u103 103),Z3857,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5741 u96 96),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3002,(R (R Z7375 u40 40) u75 75),Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4168 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z5230,Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R Z6168 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3181 u64 64),(R Z7745 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4516 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1975,Z5380,Z1975,Z1975⟩,⟨Z2747,(R Z6600 u64 64),Z2747,Z2747⟩,Z3397⟩⟩,⟨⟨⟨Z147,Z3688,Z147,Z147⟩,⟨Z1342,(R (R Z5082 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u45 Z2305 45),(R Z5599 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2883,(R Z7084 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u88 Z389 88),Z3881,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u29 Z1501 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2502 49),Z5782,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3031,Z7533,Z3031,Z3031⟩⟩,⟨⟨Z931,(R (R Z4188 u14 14) u78 78),Z931,Z931⟩,⟨(R Z1817 u103 103),Z5278,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2644,(R (R Z6252 u75 75) u92 92),Z2644,Z2644⟩,⟨Z3243,(R (R Z7807 u40 40) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4755 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2072,Z5411,Z2072,Z2072⟩,⟨Z2771,Z6681,Z2771,Z2771⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3538,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1174,Z4814,Z1174,Z1174⟩,⟨Z2156,Z5500,Z2156,Z2156⟩,⟨(R u39 Z2793 39),(R Z6793 u68 68),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z260,Z3765,Z260,Z260⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5103 u14 14) u78 78),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2334 45),(R Z5657 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2959,(R (R (R Z7271 u40 40) u64 64) u74 74),Z2959,Z2959⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4127 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1569 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),Z5942,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3061,(R Z7610 u40 40),Z3061,Z3061⟩⟩,⟨⟨Z980,Z4277,Z980,Z980⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5342,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2669,Z6436,Z2669,Z2669⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1237 88),(R Z4858 u96 96),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2214 u44 44),(R Z5537 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2831,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨(R Z1438 u12 12),(R (R Z5121 u14 14) u78 78),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5710 u96 96),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z2989,(R (R Z7351 u75 75) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z4147 u14 14) u78 78) u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5204,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R Z6024 u68 68),Z2574,Z2574⟩,⟨(R u108 Z3095 108),(R Z7718 u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z1005,Z4402,Z1005,Z1005⟩,⟨Z1956,(R Z5366 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z5069 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5578,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2871,(R Z6907 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R Z352 u103 103),Z3863,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2473 108),(R Z5746 u96 96),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3007,(R (R Z7396 u64 64) u75 75),Z3007,Z3007⟩⟩,⟨⟨Z906,(R (R Z4172 u14 14) u78 78),Z906,Z906⟩,⟨Z1759,Z5244,Z1759,Z1759⟩,⟨(R u113 Z2612 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3205,Z7761,Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1994 39),Z5387,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2754,(R Z6616 u40 40),Z2754,Z2754⟩,Z3417⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3719,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5086 u14 14) u78 78),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2314 109),(R Z5605 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2887,(R Z7122 u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3886,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u29 Z1507 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3035,(R Z7543 u40 40),Z3035,Z3035⟩⟩,⟨⟨Z936,Z4200,Z936,Z936⟩,⟨Z1828,Z5296,Z1828,Z1828⟩,⟨Z2648,(R Z6272 u75 75),Z2648,Z2648⟩,⟨Z3259,(R Z7813 u40 40),Z3259,Z3259⟩⟩,⟨⟨(R u88 Z1133 88),(R (R Z4759 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2078 u103 103),Z5425,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2775,(R Z6688 u64 64),Z2775,Z2775⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1181 88),Z4826,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2164 108),Z5516,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u39 Z2797 39),(R Z6801 u68 68),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z277,Z3793,Z277,Z277⟩,⟨Z1414,(R (R Z5108 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z5666,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2965,(R (R Z7312 u40 40) u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4132 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z5964 u68 68) u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7688 u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z985,Z4296,Z985,Z985⟩,⟨(R u109 Z1905 109),Z5350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2673,(R Z6496 u92 92),Z2673,Z2673⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1246 88),Z4902,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u108 Z2223 108),Z5546,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2837 u103 103),(R (R Z6855 u64 64) u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u39 Z310 39),Z3830,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1471 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R Z5716 u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z2993,(R (R Z7362 u40 40) u75 75),Z2993,Z2993⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R Z4155 u14 14) u78 78),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5216,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6068,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7729 u64 64) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1015 u24 24),Z4422,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1962,(R Z5371 u96 96),Z1962,Z1962⟩,⟨Z2734,(R Z6568 u64 64),Z2734,Z2734⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,(R (R Z5073 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u108 Z2289 108),Z5586,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u88 Z2875 88),(R (R Z6991 u64 64) u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3873,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u93 Z1492 93),(R (R (R Z5143 u14 14) u78 78) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5751 u96 96),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3012,(R Z7500 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z922,(R (R Z4178 u14 14) u78 78),Z922,Z922⟩,⟨Z1763,Z5255,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z6212 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3209,(R Z7773 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z1091,Z4652,Z1091,Z1091⟩,⟨(R (R u39 Z2000 39) u40 40),Z5399,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2759,(R (R Z6628 u40 40) u64 64),Z2759,Z2759⟩,Z3424⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3735,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1360,(R (R Z5090 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z5614,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u113 Z2927 113),(R Z7147 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3984,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1535 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z5810,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3043,(R Z7556 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z957,(R Z4212 u96 96),Z957,Z957⟩,⟨Z1845,Z5304,Z1845,Z1845⟩,⟨Z2652,(R Z6288 u75 75),Z2652,Z2652⟩,⟨Z3291,Z7835,Z3291,Z3291⟩⟩,⟨⟨(R u88 Z1137 88),(R (R Z4764 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2082,Z5441,Z2082,Z2082⟩,⟨Z2779,Z6704,Z2779,Z2779⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,Z4836,Z1190,Z1190⟩,⟨Z2189,Z5526,Z2189,Z2189⟩,⟨(R u39 Z2807 39),(R (R Z6810 u40 40) u68 68),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z292,Z3799,Z292,Z292⟩,⟨Z1420,(R (R Z5112 u14 14) u78 78),Z1420,Z1420⟩,⟨(R Z2381 u78 78),Z5670,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z2976,(R (R Z7324 u40 40) u75 75),Z2976,Z2976⟩⟩,⟨⟨Z724,(R (R Z4138 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5189 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3080,(R Z7699 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z991,Z4336,Z991,Z991⟩,⟨Z1943,Z5357,Z1943,Z1943⟩,⟨Z2678,(R Z6516 u92 92),Z2678,Z2678⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 Z1252 88) u96 96),(R (R Z5060 u14 14) u78 78),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5554,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2841,(R (R Z6860 u40 40) u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u39 Z320 39),Z3850,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1475 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R Z5736 u96 96),Z2435,Z2435⟩,⟨Z2997,(R Z7367 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4164 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5221,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6100 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7733 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1028 88),Z4460,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1971,Z5376,Z1971,Z1971⟩,⟨Z2742,Z6588,Z2742,Z2742⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3679,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R (R (R Z5077 u14 14) u78 78) u96 96),Z1327,Z1327⟩,⟨(R u45 Z2300 45),Z5593,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u88 Z2879 88),(R Z7055 u75 75),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 Z381 80),Z3877,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5147 u14 14) u78 78) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),Z5774,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3025,(R Z7518 u92 92),Z3025,Z3025⟩⟩,⟨⟨Z926,(R (R Z4183 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1812 u103 103),(R Z5264 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2633,(R Z6228 u74 74),Z2633,Z2633⟩,⟨(R Z3234 u64 64),Z7789,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1114,(R (R Z4751 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2068,Z5405,Z2068,Z2068⟩,⟨Z2764,Z6668,Z2764,Z2764⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,(R (R Z5095 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z5633,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u113 Z2939 113),(R Z7162 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4000,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1555 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z5845,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3047,(R Z7582 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z962,Z4240,Z962,Z962⟩,⟨Z1850,(R Z5316 u96 96),Z1850,Z1850⟩,⟨Z2660,Z6392,Z2660,Z2660⟩,⟨Z3298,Z7844,Z3298,Z3298⟩⟩,⟨⟨Z1161,Z4771,Z1161,Z1161⟩,⟨(R u109 Z2110 109),(R Z5459 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,(R (R Z6737 u68 68) u92 92),Z2783,Z2783⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3533,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1171 u24 24),Z4801,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2128 109),Z5489,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2789,(R (R Z6766 u68 68) u75 75),Z2789,Z2789⟩⟩,⟨⟨Z250,Z3762,Z250,Z250⟩,⟨Z1404,(R (R Z5100 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u45 Z2330 45),Z5650,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2953,(R (R Z7257 u40 40) u74 74),Z2953,Z2953⟩⟩,⟨⟨Z531,(R (R Z4123 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1566 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z5867,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3052,(R Z7607 u40 40),Z3052,Z3052⟩⟩,⟨⟨Z971,Z4258,Z971,Z971⟩,⟨(R u108 Z1861 108),Z5330,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2665,(R Z6420 u40 40),Z2665,Z2665⟩,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1231 88),(R Z4849 u96 96),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2210 u44 44),(R Z5533 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2820,(R (R (R Z6831 u40 40) u68 68) u92 92),Z2820,Z2820⟩⟩,⟨⟨(R Z298 u78 78),Z3813,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1431,(R (R Z5117 u14 14) u78 78),Z1431,Z1431⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5701,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z2985,(R Z7330 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4144 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5197 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6012 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3089,(R (R Z7709 u40 40) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z999,Z4375,Z999,Z999⟩,⟨(R Z1950 u40 40),Z5362,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3641,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1286 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5574,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2868,(R Z6876 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R Z349 u103 103),Z3858,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z5742 u96 96),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3003,(R (R (R Z7376 u40 40) u64 64) u75 75),Z3003,Z3003⟩⟩,⟨⟨Z883,(R (R Z4169 u14 14) u78 78),Z883,Z883⟩,⟨Z1752,Z5234,Z1752,Z1752⟩,⟨(R u113 Z2603 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3182 u64 64),(R Z7746 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4520 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1976,Z5381,Z1976,Z1976⟩,⟨Z2748,(R Z6608 u40 40),Z2748,Z2748⟩,Z3399⟩⟩,⟨⟨⟨Z148,Z3708,Z148,Z148⟩,⟨Z1351,(R (R Z5083 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u45 Z2306 45),(R Z5601 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u88 Z2884 88),(R Z7087 u40 40),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3883,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u29 Z1502 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z5785,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3032,(R Z7540 u40 40),Z3032,Z3032⟩⟩,⟨⟨Z932,Z4190,Z932,Z932⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨Z2645,(R Z6256 u75 75),Z2645,Z2645⟩,⟨Z3245,(R Z7809 u40 40),Z3245,Z3245⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4756 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2073,Z5412,Z2073,Z2073⟩,⟨Z2772,Z6682,Z2772,Z2772⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1177 88),(R Z4815 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2157 u44 44),Z5501,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2794,(R (R Z6795 u68 68) u92 92),Z2794,Z2794⟩⟩,⟨⟨Z263,Z3767,Z263,Z263⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R (R Z5104 u14 14) u78 78) u96 96),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2335 45),(R Z5658 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2961,(R Z7285 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4128 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z5946,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3067,(R (R Z7611 u40 40) u64 64),Z3067,Z3067⟩⟩,⟨⟨Z982,Z4280,Z982,Z982⟩,⟨(R u45 Z1879 45),Z5343,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2670,Z6440,Z2670,Z2670⟩,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1239 88),Z4861,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u108 Z2217 108),(R Z5538 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2834 u103 103),(R (R Z6840 u40 40) u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u39 Z307 39),Z3826,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 Z1468 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5712 u96 96),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z2990,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4148 u14 14) u78 78) u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5205,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R Z6028 u64 64) u68 68),Z2575,Z2575⟩,⟨(R Z3100 u92 92),(R (R Z7722 u64 64) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1009,Z4404,Z1009,Z1009⟩,⟨Z1957,(R Z5368 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z6556,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R (R Z5070 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5579,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2872,(R Z6951 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨(R u93 Z1489 93),(R (R (R Z5139 u14 14) u78 78) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5748 u96 96),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3008,(R Z7490 u92 92),Z3008,Z3008⟩⟩,⟨⟨Z907,(R (R Z4174 u14 14) u78 78),Z907,Z907⟩,⟨Z1760,Z5245,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R Z6196 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3206,(R Z7770 u40 40),Z3206,Z3206⟩⟩,⟨⟨(R u93 Z1077 93),Z4608,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1996 39),Z5388,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2755,(R Z6620 u40 40),Z2755,Z2755⟩,Z3418⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3722,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5087 u14 14) u78 78),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2315 109),(R Z5606 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2893,(R (R Z7127 u64 64) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z406,(R (R Z3978 u14 14) u78 78),Z406,Z406⟩,⟨(R u29 Z1509 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z5807,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3037,(R Z7544 u40 40),Z3037,Z3037⟩⟩,⟨⟨Z941,Z4204,Z941,Z941⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨Z2649,(R Z6276 u75 75),Z2649,Z2649⟩,⟨Z3260,(R (R Z7814 u40 40) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4761 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2079 u103 103),Z5426,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2776,Z6692,Z2776,Z2776⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1182 88),(R Z4827 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2173 108),Z5518,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u39 Z2801 39),(R (R Z6805 u64 64) u68 68),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨Z1415,(R (R Z5109 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u109 Z2360 109),Z5667,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2966,(R (R Z7321 u75 75) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4134 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R (R Z5968 u68 68) u75 75),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7689 u40 40) u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z986,Z4311,Z986,Z986⟩,⟨(R u109 Z1906 109),(R Z5352 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R Z6500 u92 92),Z2675,Z2675⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R Z5057 u14 14) u78 78),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R Z2241 u75 75),Z5547,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z2838 u103 103),(R (R Z6857 u40 40) u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z314,Z3831,Z314,Z314⟩,⟨(R u29 Z1472 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),(R Z5720 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2994,(R Z7364 u75 75),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4156 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5217,Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z6072 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7730 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u88 Z1016 88),Z4444,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1963,(R Z5372 u96 96),Z1963,Z1963⟩,⟨Z2736,(R Z6572 u40 40),Z2736,Z2736⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,(R (R Z5074 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z5588,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u88 Z2876 88),(R Z7014 u40 40),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3874,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1493 93),(R (R (R Z5144 u14 14) u78 78) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z5752 u96 96),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3018,(R (R Z7514 u40 40) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z923,(R (R Z4179 u14 14) u78 78),Z923,Z923⟩,⟨Z1765,(R Z5261 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6216 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3211,(R Z7774 u40 40),Z3211,Z3211⟩⟩,⟨⟨Z1095,Z4664,Z1095,Z1095⟩,⟨(R (R u39 Z2001 39) u40 40),Z5401,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2760,Z6656,Z2760,Z2760⟩,Z3427⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3737,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1368,(R (R (R Z5091 u14 14) u78 78) u96 96),Z1368,Z1368⟩,⟨(R u109 Z2319 109),Z5615,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u113 Z2928 113),(R Z7148 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z469,Z3988,Z469,Z469⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5163 u14 14) u78 78),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2513 113),Z5815,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3044,Z7559,Z3044,Z3044⟩⟩,⟨⟨Z958,Z4216,Z958,Z958⟩,⟨(R u108 Z1846 108),Z5306,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2653,(R (R Z6292 u64 64) u75 75),Z2653,Z2653⟩,⟨Z3292,(R Z7839 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z1140,(R (R Z4765 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u45 Z2084 45),Z5451,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,(R Z6708 u64 64),Z2780,Z2780⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z4839,Z1193,Z1193⟩,⟨Z2203,Z5527,Z2203,Z2203⟩,⟨Z2809,(R Z6812 u68 68),Z2809,Z2809⟩⟩,⟨⟨(R Z294 u78 78),Z3800,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1422,(R (R Z5113 u14 14) u78 78),Z1422,Z1422⟩,⟨(R u45 Z2383 45),Z5671,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2978,(R Z7326 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4139 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5190 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5992 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u108 Z3081 108),(R (R Z7704 u64 64) u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z992,Z4356,Z992,Z992⟩,⟨(R Z1945 u40 40),Z5358,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2679,(R Z6520 u92 92),Z2679,Z2679⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5061 u14 14) u78 78),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5556,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z6861 u40 40) u68 68),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u29 Z1476 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z5737 u96 96),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z2998,(R Z7368 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4165 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5223,Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z6108 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4494,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1972,Z5377,Z1972,Z1972⟩,⟨Z2743,Z6592,Z2743,Z2743⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,(R (R Z5078 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u45 Z2301 45),Z5595,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2880,(R Z7058 u75 75),Z2880,Z2880⟩⟩,⟨⟨(R u88 Z382 88),Z3878,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1498 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z5779,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3026,(R (R Z7521 u64 64) u92 92),Z3026,Z3026⟩⟩,⟨⟨Z927,(R (R Z4184 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1813 u103 103),(R Z5265 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,(R (R Z6232 u64 64) u74 74),Z2639,Z2639⟩,⟨(R Z3235 u64 64),(R Z7804 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4752 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2069,Z5408,Z2069,Z2069⟩,⟨Z2768,(R Z6672 u64 64),Z2768,Z2768⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R (R Z5096 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z5644,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2942,Z7165,Z2942,Z2942⟩⟩,⟨⟨(R Z483 u12 12),(R Z4008 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z5846,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3048,(R (R Z7587 u64 64) u92 92),Z3048,Z3048⟩⟩,⟨⟨Z967,Z4244,Z967,Z967⟩,⟨(R u108 Z1852 108),Z5317,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2661,(R Z6400 u64 64),Z2661,Z2661⟩,⟨Z3301,Z7846,Z3301,Z3301⟩⟩,⟨⟨Z1166,(R Z4788 u96 96),Z1166,Z1166⟩,⟨(R u109 Z2115 109),Z5468,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,(R (R Z6740 u40 40) u68 68),Z2784,Z2784⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3534,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1172 u24 24),Z4810,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,Z5498,Z2133,Z2133⟩,⟨(R u39 Z2790 39),(R (R Z6770 u68 68) u75 75),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z251,Z3763,Z251,Z251⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5101 u14 14) u78 78),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2331 45),Z5652,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2956,(R Z7259 u74 74),Z2956,Z2956⟩⟩,⟨⟨Z532,(R (R Z4124 u14 14) u78 78),Z532,Z532⟩,⟨(R u29 Z1567 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z5868,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3054,(R Z7608 u40 40),Z3054,Z3054⟩⟩,⟨⟨Z972,(R Z4270 u96 96),Z972,Z972⟩,⟨(R Z1867 u68 68),Z5335,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1233 88),(R Z4852 u96 96),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2211 u44 44),(R Z5535 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2822,(R (R Z6833 u68 68) u92 92),Z2822,Z2822⟩⟩,⟨⟨(R Z299 u78 78),Z3817,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1434 u12 12),(R (R Z5118 u14 14) u78 78),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2394 45),Z5702,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2987,(R (R Z7344 u75 75) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4145 u14 14) u78 78) u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6016 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u108 Z3090 108),(R (R Z7710 u40 40) u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z1003,(R Z4378 u96 96),Z1003,Z1003⟩,⟨Z1951,(R Z5363 u96 96),Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6540 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2282 108),Z5576,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2869,(R (R Z6882 u64 64) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R Z350 u103 103),Z3860,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z5744 u96 96),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3005,(R (R Z7387 u64 64) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z894,(R (R Z4170 u14 14) u78 78),Z894,Z894⟩,⟨Z1755,(R Z5236 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z6180 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3195,(R (R Z7747 u40 40) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4534 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1989 39),Z5383,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2749,(R Z6610 u40 40),Z2749,Z2749⟩,Z3412⟩⟩,⟨⟨⟨Z151,Z3716,Z151,Z151⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z5084 u14 14) u78 78),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2312 45),(R Z5603 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u88 Z2885 88),Z7089,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 Z394 80),Z3884,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1504 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z5797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3033,(R Z7541 u40 40),Z3033,Z3033⟩⟩,⟨⟨Z933,Z4196,Z933,Z933⟩,⟨Z1821,Z5283,Z1821,Z1821⟩,⟨Z2646,(R Z6260 u75 75),Z2646,Z2646⟩,⟨Z3255,(R Z7810 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u88 Z1122 88),(R (R (R Z4757 u14 14) u78 78) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2075,Z5417,Z2075,Z2075⟩,⟨Z2773,Z6683,Z2773,Z2773⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1178 88),Z4822,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z2158 u44 44),Z5502,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u39 Z2795 39),(R (R Z6798 u40 40) u68 68),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z268 u14 14),Z3773,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z5105 u14 14) u78 78),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2337 45),(R Z5660 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2962,(R (R Z7291 u64 64) u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4130 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1591 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z5956 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7622 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z983,Z4288,Z983,Z983⟩,⟨(R u45 Z1880 45),Z5345,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2671,Z6444,Z2671,Z2671⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1240 88),Z4865,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2218 108),(R Z5539 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2835,(R (R Z6847 u64 64) u68 68),Z2835,Z2835⟩⟩,⟨⟨Z308,Z3827,Z308,Z308⟩,⟨(R u29 Z1469 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),(R Z5714 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z2991,(R Z7353 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4152 u14 14) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6040 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3105,(R Z7725 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z1010 u24 24),Z4410,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1960,(R Z5369 u96 96),Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z6560,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z5071 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5580,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u88 Z2873 88),(R (R Z6984 u40 40) u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R u93 Z1490 93),(R (R (R Z5141 u14 14) u78 78) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2476 80),(R Z5749 u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3009,(R Z7493 u40 40),Z3009,Z3009⟩⟩,⟨⟨Z908,(R (R Z4175 u14 14) u78 78),Z908,Z908⟩,⟨Z1761,(R Z5247 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R Z6200 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3207,(R Z7771 u40 40),Z3207,Z3207⟩⟩,⟨⟨(R u93 Z1082 93),Z4616,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5389,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2757,(R Z6624 u40 40),Z2757,Z2757⟩,Z3420⟩⟩,⟨⟨⟨Z164,Z3724,Z164,Z164⟩,⟨(R Z1358 u74 74),(R (R Z5088 u14 14) u78 78),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2316 109),Z5611,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u49 Z2895 49),(R Z7129 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3979 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z5808,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3038,(R (R Z7545 u40 40) u64 64),Z3038,Z3038⟩⟩,⟨⟨Z953,Z4206,Z953,Z953⟩,⟨(R (R Z1839 u40 40) u44 44),Z5302,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2650,(R Z6280 u75 75),Z2650,Z2650⟩,⟨Z3261,(R (R Z7816 u40 40) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1135 88),(R (R Z4762 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2080 u103 103),(R Z5432 u96 96),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2777,Z6696,Z2777,Z2777⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1184 88),Z4828,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2176 108),(R Z5521 u96 96),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u39 Z2803 39),(R (R Z6807 u68 68) u92 92),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z286,Z3795,Z286,Z286⟩,⟨Z1417,(R (R Z5110 u14 14) u78 78),Z1417,Z1417⟩,⟨(R u109 Z2361 109),Z5668,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2970,(R Z7322 u75 75),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4135 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z5976 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7691 u92 92),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z988,Z4320,Z988,Z988⟩,⟨(R Z1920 u103 103),Z5353,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2676,(R (R Z6504 u40 40) u92 92),Z2676,Z2676⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z5058 u14 14) u78 78),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u108 Z2269 108),Z5550,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2839 u103 103),(R (R Z6858 u40 40) u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u39 Z315 39),Z3842,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1473 29),(R (R (R Z5127 u14 14) u78 78) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z5723 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z2995,(R Z7365 u75 75),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4162 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5219,Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6080,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7731 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1019,Z4450,Z1019,Z1019⟩,⟨Z1967,Z5373,Z1967,Z1967⟩,⟨Z2737,Z6580,Z2737,Z2737⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,(R (R Z5075 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z5591,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2877,(R (R Z7015 u40 40) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3875,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1494 93),(R (R (R Z5145 u14 14) u78 78) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2481 80),Z5756,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3021,(R Z7516 u92 92),Z3021,Z3021⟩⟩,⟨⟨Z924,(R (R Z4180 u14 14) u78 78),Z924,Z924⟩,⟨(R u39 Z1770 39),(R Z5262 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2626,(R Z6220 u74 74),Z2626,Z2626⟩,⟨(R Z3232 u64 64),(R (R Z7775 u40 40) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1102,Z4706,Z1102,Z1102⟩,⟨(R (R u39 Z2002 39) u40 40),Z5402,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2762,Z6660,Z2762,Z2762⟩,Z3428⟩⟩,⟨⟨⟨Z194,Z3738,Z194,Z194⟩,⟨Z1369,(R (R Z5092 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z5616,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u113 Z2933 113),(R Z7150 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,⟨Z1553,(R (R Z5164 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z5843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3045,(R Z7560 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z959,Z4228,Z959,Z959⟩,⟨Z1847,Z5310,Z1847,Z1847⟩,⟨Z2654,Z6352,Z2654,Z2654⟩,⟨Z3293,(R Z7841 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z1146,(R (R Z4766 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u45 Z2090 45),Z5453,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2781,(R Z6712 u64 64),Z2781,Z2781⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,Z4844,Z1200,Z1200⟩,⟨Z2205,Z5529,Z2205,Z2205⟩,⟨Z2815,(R (R Z6817 u64 64) u68 68),Z2815,Z2815⟩⟩,⟨⟨(R Z295 u78 78),Z3801,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1424,(R (R Z5114 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5675,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z2979,(R Z7327 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4140 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5191 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z5996 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3083,(R (R Z7706 u40 40) u92 92),Z3083,Z3083⟩⟩,⟨⟨Z993,Z4364,Z993,Z993⟩,⟨(R Z1946 u40 40),Z5359,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2680,(R Z6524 u92 92),Z2680,Z2680⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R (R Z5062 u14 14) u78 78) u96 96),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5569,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z6862 u40 40) u64 64) u68 68),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨(R u29 Z1477 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z5739 u96 96),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z2999,(R (R Z7369 u64 64) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4166 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5226,Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z6148,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3158,(R Z7742 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z1042,Z4496,Z1042,Z1042⟩,⟨Z1973,Z5378,Z1973,Z1973⟩,⟨Z2744,Z6596,Z2744,Z2744⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,(R (R Z5079 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u45 Z2303 45),Z5597,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u88 Z2881 88),(R Z7059 u75 75),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u93 Z1499 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z5780,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3029,(R Z7523 u40 40),Z3029,Z3029⟩⟩,⟨⟨Z929,(R (R Z4186 u14 14) u78 78),Z929,Z929⟩,⟨(R Z1814 u103 103),(R Z5267 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2640,(R Z6242 u75 75),Z2640,Z2640⟩,⟨Z3237,(R Z7805 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4753 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2070,Z5409,Z2070,Z2070⟩,⟨Z2769,Z6676,Z2769,Z2769⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,(R (R Z5097 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u109 Z2325 109),Z5645,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2946,(R (R Z7207 u40 40) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z524,Z4012,Z524,Z524⟩,⟨(R u29 Z1557 29),(R (R Z5175 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z5863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3049,(R Z7589 u40 40),Z3049,Z3049⟩⟩,⟨⟨Z968,Z4252,Z968,Z968⟩,⟨(R u108 Z1855 108),Z5318,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2662,(R Z6408 u92 92),Z2662,Z2662⟩,⟨Z3302,(R Z7847 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z1167,Z4789,Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z5469,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,(R Z6742 u68 68),Z2785,Z2785⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31855 ok31855)
