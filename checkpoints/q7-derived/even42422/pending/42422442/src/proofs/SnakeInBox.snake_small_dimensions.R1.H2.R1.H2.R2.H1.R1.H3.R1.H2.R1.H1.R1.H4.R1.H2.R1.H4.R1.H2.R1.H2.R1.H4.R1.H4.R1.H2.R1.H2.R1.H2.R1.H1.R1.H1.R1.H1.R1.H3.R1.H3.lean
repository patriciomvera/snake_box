import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 12617752716) (lf 702645113075236888) (lf 12617752716) (lf 12617752716)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (lf 108203214782563847118569510)) (node (node (lf 79791760605869320014209028) (lf 107212585271320) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486322021408760414342) (lf 963853891463200792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 8855401024664405458996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17114718443)) (node (node (lf 96216999387275) (lf 95668451377198) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142112669538808283150) (lf 9371846795140289593372) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 1008923972597448790) (lf 16309215443) (lf 16309215443)) (lf 17114603713)) (node (node (lf 47832447000599) (lf 6641530507245635469328) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 8855401012569777553438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 101165136543766) (lf 1826911) (lf 1826911)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3277175) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 6420241640352802766872) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 139649520484396) (lf 4228309039) (lf 4228309039)) (lf 132506789388489)) (node (node (lf 6198790635083801870468) (lf 10940022812) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (lf 16175177961)) (node (node (lf 1187857) (lf 1080969471201927232) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 6420223629252828135454) (lf 3557187603) (lf 3557187603)) (node (lf 134154915709076) (lf 78074452492296) (lf 134154915709076) (lf 134154915709076)) (lf 3375365)) (node (node (lf 118208171532435) (lf 6641602564839673528336) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 7895990182247599030312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 118758396592166) (lf 17114587295) (lf 17114587295)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 9371729699350954491928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (lf 68727060930667)) (node (node (lf 15944059559941) (lf 963877533244899358) (lf 15944059559941) (lf 15944059559941)) (node (lf 7181033515) (lf 774704906136551452) (lf 7181033515) (lf 7181033515)) (node (lf 119310502109321) (lf 1144014369366966326) (lf 119310502109321) (lf 119310502109321)) (lf 16443547829)) (node (node (lf 12013707411) (lf 1144031964036055126) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 9371720695450234617886) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 101164197019656) (lf 119311441649815) (lf 119311441649815)) (lf 3375377)) (node (node (lf 48929945346057) (lf 819734305340571664) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719529) (lf 117659019165736) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 108864805060676) (lf 1990891) (lf 1990891)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (node (lf 56628003266567) (lf 7379562404179991855128) (lf 56628003266567) (lf 56628003266567)) (node (lf 1728707) (lf 1144009971320455214) (lf 1728707) (lf 1728707)) (lf 62129856897071)) (node (node (lf 95118293082253) (lf 819749701120606252) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 9371756723147742019612) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040648847) (lf 1080969472007602240) (lf 16040648847) (lf 16040648847)) (lf 1112522164304265398)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 8264961087021922041886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 134149814779916) (lf 14564384969) (lf 14564384969)) (lf 3473693)) (node (node (lf 119309428007061) (lf 1080943083728535568) (lf 119309428007061) (lf 119309428007061)) (node (lf 417835) (lf 7084360466799689891884) (lf 417835) (lf 417835)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1138821) (lf 1138821)) (node (lf 1288081172555022350) (lf 6715326495137909162008) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (lf 15638257831)) (node (node (lf 92919001325703) (lf 734173611149213724) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 9371954879332323426328) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 123157382692916) (lf 127008023060679) (lf 127008023060679)) (lf 140203773452463)) (node (node (lf 9731956871) (lf 12080021539) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 963856090486456348) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449555) (lf 9372026971011221946454) (lf 16443449555) (lf 16443449555)) (lf 17047486656)) (node (node (lf 47832447049751) (lf 85771570872336) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8855446048566051340318) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 91269531746326) (lf 8523604055) (lf 8523604055)) (lf 3375405))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 8264916047727113371672) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (lf 1080992019110461640)) (node (node (lf 7379454317793767399558) (lf 1144003926019784732) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 711654511353249820) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 8265105215404137693238) (lf 48933166948361) (lf 48933166948361)) (lf 7986896947)) (node (node (lf 1224988445433233416) (lf 1144019869408149568) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 92369580261406) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 90169080578056) (lf 65426915254343) (lf 65426915254343)) (lf 3514795)) (node (node (lf 118209782210711) (lf 94567664025616) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 8264952085320225423400) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101313240) (lf 1622086) (lf 15101313240) (lf 15101313240)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 774698303698001936) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 9371846805035894243374) (lf 175926223028284) (lf 175926223028284)) (lf 68726792429613)) (node (node (lf 9887652990688889487364) (lf 13087522846) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 972888033719779464) (lf 109964048269376) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826975162455)) (node (node (lf 945853788350218387) (lf 15033172035) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 78074720927756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773)) (node (node (lf 10330428896601853558792) (lf 105562780467216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 123156577386536) (lf 106115288703129) (lf 106115288703129)) (node (lf 8929278100447367282850) (lf 135253218738246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 734173610880778264) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 105563317338136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 9371765743541136310324) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13503584177088541573222)) (node (node (lf 10537246853) (lf 1008900885470511148) (lf 10537246853) (lf 10537246853)) (node (lf 130304812884133) (lf 100066027552796) (lf 130304812884133) (lf 130304812884133)) (node (lf 15973531790) (lf 1144019866925105216) (lf 15973531790) (lf 15973531790)) (lf 1711436585126035516)) (node (node (lf 10268876933) (lf 6641512492847125954576) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 7896071241543333707806) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 90169483231246) (lf 15101272265) (lf 15101272265)) (lf 3408159)) (node (node (lf 972878684850667668) (lf 1143993478646038544) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 16443547845) (lf 118760409858116) (lf 16443547845) (lf 16443547845)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 104464276177038) (lf 8264852997332330070040) (lf 104464276177038) (lf 104464276177038)) (node (lf 12685058205) (lf 9371909854331165917228) (lf 12685058205) (lf 12685058205)) (lf 16577781927)) (node (node (lf 92918464454789) (lf 783715955829489692) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 10201563160) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 1080962874937835572) (lf 1646665) (lf 1646665)) (lf 1974385)) (node (node (lf 96217938911371) (lf 864791194952532022) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 9371954881531346681884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443400341) (lf 131956428636256) (lf 16443400341) (lf 16443400341)) (lf 3162371)) (node (node (lf 118207768879251) (lf 6641539514444890226704) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 131951999451166) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 7969822184643240591382) (lf 1843423) (lf 1843423)) (lf 3359023))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 24741763391493) (lf 6641611576436974796824) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (lf 1080992018976014504)) (node (node (lf 5033287691) (lf 810737553727979550) (lf 5033287691) (lf 5033287691)) (node (lf 1044928033423917192) (lf 8264898035527627112476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 8855446061760190873654) (lf 57730333745161) (lf 57730333745161)) (lf 16577880243)) (node (node (lf 79724123619464) (lf 13422362691) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 6641602572536254922782) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495)) (lf 3326217)) (node (node (lf 7896026205551489900690) (lf 7895990169053459496976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542185) (lf 7896071247040891846696) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 1949806) (lf 1925349) (lf 1925349)) (lf 3473729))) (node (node (node (lf 1543626759) (lf 819744752043212816) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 9371756720948718764056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 963865986091106350) (lf 12953559225) (lf 12953559225)) (lf 15906726061)) (node (node (lf 95117487743115) (lf 1144001175226966046) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 9371729701549977747484) (lf 1417261) (lf 1417261)) (node (lf 1486246156182241290) (lf 8855401031261475225664) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 140204310421719)) (node (node (lf 29139004465157) (lf 16107462768) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 91268860657676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326231)) (node (node (lf 10330573028832560971784) (lf 109960827043856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495992472) (lf 11275305000) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852630117) (lf 101166076067876) (lf 7852630117) (lf 7852630117)) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 819744752580083736) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338443943) (lf 8265042148516679974936) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369576645) (lf 105565196386356) (lf 15369576645) (lf 15369576645)) (lf 140203907735787)) (node (node (lf 1171471) (lf 94566321848355) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 8265006121918684200988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583899665) (lf 123158724870216) (lf 7583899665) (lf 7583899665)) (lf 1720444884026638398)) (node (node (lf 12147990677) (lf 7895891089861657165840) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508503) (lf 864777998195752990) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 127552879132686) (lf 778333) (lf 778333)) (lf 3522847)) (node (node (lf 1286173) (lf 6641530511643681980440) (lf 1286173) (lf 1286173)) (node (lf 104466222563498) (lf 7084369473998944649260) (lf 104466222563498) (lf 104466222563498)) (node (lf 7986815079) (lf 130857453863016) (lf 7986815079) (lf 7986815079)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (node (lf 999903581552427150) (lf 9371657641756916432920) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (lf 13282160193960349040680)) (node (node (lf 92919001391241) (lf 963856087936163868) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 6346391615862070296604) (lf 57728185999369) (lf 57728185999369)) (node (lf 5973286983) (lf 1144013269855338548) (lf 5973286983) (lf 5973286983)) (lf 1657386792662171752)) (node (node (lf 10671480967) (lf 963875879145463872) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664227982) (lf 10469998620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443285653) (lf 16107143280) (lf 16443285653) (lf 16443285653)) (lf 3227907)) (node (node (lf 100615582834823) (lf 86871082516496) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 1144001175227432990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 127554355527716) (lf 17114587351) (lf 17114587351)) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88255274414894044227608610) (lf 8264925054926368129048) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 7896071250339426730030) (lf 17114325175) (lf 17114325175)) (lf 15906726059)) (node (node (lf 93468018966667) (lf 900809546275553310) (lf 93468018966667) (lf 93468018966667)) (node (lf 3154485291) (lf 6641602571436743295004) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 131953610063926) (lf 128107668906183) (lf 128107668906183)) (lf 68727329300533)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 129751499767816) (lf 119311441748119) (lf 119311441748119)) (lf 3162383)) (node (node (lf 1253401) (lf 810727106085814288) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 8265042157312772997160) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925351) (lf 118759604551736) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 79187223900077411688054791) (lf 963877532305375248) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 30239724216359) (lf 8855256894083166552088) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 9371954891426951331886) (lf 614467) (lf 614467)) (lf 15906676909)) (node (node (lf 11610988683) (lf 11275624488) (lf 11610988683) (lf 11610988683)) (node (lf 11068316684945203691532) (lf 8264952078723155656732) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15839297676) (lf 123158187999296) (lf 15839297676) (lf 15839297676)) (lf 140204310192311)) (node (node (lf 10268876947) (lf 1015875) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460757) (lf 8855247890182446678046) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348761) (lf 108861046964236) (lf 53332287348761) (lf 53332287348761)) (lf 3490073)) (node (node (lf 119307280507017) (lf 963849493416689680) (lf 119307280507017) (lf 119307280507017)) (node (lf 516157) (lf 7379481350381815316524) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549)) (lf 3539287))) (node (node (node (lf 79790579942186610048679940) (lf 10200834072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427527) (lf 9371846792941266337816) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (lf 132507192058031)) (node (node (lf 25840603750407) (lf 963865988708352046) (lf 25840603750407) (lf 25840603750407)) (node (lf 1433647) (lf 9371810766343270563868) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 13422788680) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 17114718399)) (node (node (lf 17044108140563) (lf 9371630615761105649680) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 1818834) (lf 101165002326036) (lf 1818834) (lf 1818834)) (lf 3260709)) (node (node (lf 10478164998020038557708) (lf 7895909108658213191704) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (lf 7449927719) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 103364630315148) (lf 9371648634557661675544) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (lf 16040927463)) (node (node (lf 84122371432583) (lf 1143997876691820568) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 9371909843336049639448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 117659824472116) (lf 14430052551) (lf 14430052551)) (lf 140203773485231)) (node (node (lf 9731956875) (lf 1144009973803499566) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 8265105201110486532124) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 9371954913417183887446) (lf 14430134419) (lf 14430134419)) (lf 16175079617)) (node (node (lf 30238650327059) (lf 6715317483540607893520) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957927) (lf 117658348077086) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338135) (lf 108861718052886) (lf 6510338135) (lf 6510338135)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 6641602569237720039448) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 1144008871808827436) (lf 4228309023) (lf 4228309023)) (lf 132506789388457)) (node (node (lf 7379382255801213173892) (lf 10469531676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 8264852999531353325596) (lf 128104447402121) (lf 128104447402121)) (node (lf 5973286981) (lf 864791192335286326) (lf 5973286981) (lf 5973286981)) (lf 132507124990184)) (node (node (lf 1140973581) (lf 12886237248) (lf 1140973581) (lf 1140973581)) (node (lf 7717953587) (lf 6641584558137745408030) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 78074452492296) (lf 1761367) (lf 1761367)) (lf 3416479)) (node (node (lf 118209782145171) (lf 6715389541134645952528) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 127554489745446) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 7084360455804573614104) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 7896107279136445759534) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68726792478765)) (node (node (lf 24740957921293) (lf 1008895937332641822) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 6641611578635998052380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 7896107289032050409536) (lf 128106595131529) (lf 128106595131529)) (lf 134706416615604)) (node (node (lf 14161191059) (lf 1144031961552699459) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 7895990176750040891422) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 7969876220142187741192) (lf 135804116164807) (lf 135804116164807)) (lf 3408145)) (node (node (lf 48932092846103) (lf 9371765723749927010320) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719513) (lf 963862687556223016) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925315) (lf 127556503011396) (lf 1925315) (lf 1925315)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 7896071238244798824472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1459221259681833026) (lf 7084369478396991160372) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 69826572574767)) (node (node (lf 10537279629) (lf 864785690750451747) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 7379517370382741323804) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 9372026958916594040896) (lf 16040845455) (lf 16040845455)) (lf 1144050110474928310)) (node (node (lf 99516339658901) (lf 139648916504700) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 100066161770526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 91268860657676) (lf 14564384921) (lf 14564384921)) (lf 3490077)) (node (node (lf 119309428007049) (lf 9372026932528314974224) (lf 119309428007049) (lf 119309428007049)) (node (lf 1414164371881738282) (lf 7379508371979579588652) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 1288081174635470870) (lf 7084261376612771282968) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559213) (lf 8855401020266358947884) (lf 12953559213) (lf 12953559213)) (lf 16040911047)) (node (node (lf 110511187370119) (lf 878288799225069596) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 131951596797976) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1008905280899776564) (lf 15503909063) (lf 15503909063)) (lf 16040911023)) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 9371909845535072895004) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564352149) (lf 14362312790) (lf 14564352149) (lf 14564352149)) (lf 139654084690112)) (node (node (lf 84023517546404981246148614) (lf 702640715028725776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 101165136543766) (lf 6376054815) (lf 6376054815)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 94568200896536) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 98967723868206) (lf 8523341855) (lf 8523341855)) (lf 1080992019110461608)) (node (node (lf 7379454317793767399556) (lf 1144021518205829148) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 9371657643955939688476) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 117659958689846) (lf 57729259970569) (lf 57729259970569)) (lf 16577896691)) (node (node (lf 79724190736521) (lf 1144019866924638272) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 756691607138664478) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 91268592222216) (lf 48934106488855) (lf 48934106488855)) (lf 3547567)) (node (node (lf 118209782145159) (lf 774698309066784784) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558569) (lf 7084369471799921393704) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 1769560) (lf 876647) (lf 876647)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 774708755769425936) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 8855247886883911794712) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 8265105211006091182126) (lf 175926223028280) (lf 175926223028280)) (lf 13429734148749317144620)) (node (node (lf 9887652997286160605194) (lf 89620801880094) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 900825486912454720) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826975031351)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 783713204902936606) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 81373255860236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277077)) (node (node (lf 10330573011789929414664) (lf 864770301614358544) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101716973658265) (lf 1008898683830009896) (lf 101716973658265) (lf 101716973658265)) (node (lf 7852597349) (lf 127557845188696) (lf 7852597349) (lf 7852597349)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 711652308504789016) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 864774699660869656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646789) (lf 7379562419573154644020) (lf 1646789) (lf 1646789)) (lf 13503521126143666995246)) (node (node (lf 11610988677) (lf 11544059948) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 819740902410338332) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728398) (lf 8855401035659521736776) (lf 15973728398) (lf 15973728398)) (lf 2089087)) (node (node (lf 12147957909) (lf 6715299469142098378768) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796967) (lf 8265006123018195828766) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 1163278) (lf 15101272217) (lf 15101272217)) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 5829873772398985314328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 118760544075846) (lf 16443547813) (lf 16443547813)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 122056462221454) (lf 8855148807692109463576) (lf 122056462221454) (lf 122056462221454)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (lf 15503777959)) (node (node (lf 110510650499205) (lf 819744752848519196) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 139648178307096) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899528773) (lf 9372026952319524274228) (lf 4899528773) (lf 4899528773)) (lf 7584211053)) (node (node (lf 10671480971) (lf 12215148598) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664260774) (lf 131951865233436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449541) (lf 15033401440) (lf 16443449541) (lf 16443449541)) (lf 3187075)) (node (node (lf 87421443301511) (lf 6715326490739862650896) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505322663) (lf 1080950780309930014) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114603743) (lf 1343524) (lf 17114603743) (lf 17114603743)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 7084333434206809341976) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 8264961095818015064110) (lf 17114341567) (lf 17114341567)) (lf 7449976939)) (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 92369446043676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 123157516910646) (lf 119310502125765) (lf 119310502125765)) (lf 1108019665060905138)) (node (node (lf 9731948684) (lf 13423370312) (lf 9731948684) (lf 9731948684)) (node (lf 16308953267) (lf 7084324430306089467934) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 108860778528776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 8265006128515753967656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 1998964) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 864780748316999696) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 7084369463003828371480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 9371909855430677545006) (lf 106115624304824) (lf 106115624304824)) (lf 16175177957)) (node (node (lf 9731940491) (lf 774711505823563816) (lf 9731940491) (lf 9731940491)) (node (lf 59926403964965) (lf 6715425576528734748700) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906414733) (lf 117660629778496) (lf 15906414733) (lf 15906414733)) (lf 140204310421687)) (node (node (lf 10182836929063844724740) (lf 16107044931) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1146892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385)) (node (node (lf 84122774184073) (lf 900799098633388048) (lf 84122774184073) (lf 84122774184073)) (node (lf 833265998702641304) (lf 139649252048936) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7315693637) (lf 127554355527716) (lf 7315693637) (lf 7315693637)) (lf 3408215))) (node (node (node (lf 40133852274697) (lf 864780748853870616) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 8855337958876459368472) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490495621) (lf 864790092823658548) (lf 13490495621) (lf 13490495621)) (lf 16175194347)) (node (node (lf 17043571204107) (lf 819750800632234030) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062952877763674252) (lf 8855301932278463594524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096273) (lf 131954818023496) (lf 7584096273) (lf 7584096273)) (lf 14093884494345342271550)) (node (node (lf 12147925125) (lf 8855121781696298680336) (lf 12147925125) (lf 12147925125)) (node (lf 30239992635415) (lf 9371810767442782191646) (lf 30239992635415) (lf 30239992635415)) (node (lf 761939) (lf 135249460641806) (lf 761939) (lf 761939)) (lf 3178789)) (node (node (lf 1279055281468375052) (lf 6715317487938654404632) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 7969885260326791331908) (lf 7047274535) (lf 7047274535)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8264898033328603856920) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 1080958476891324460) (lf 4362592303) (lf 4362592303)) (lf 108807456308923179341512744)) (node (node (lf 110511187435657) (lf 1008895937198424092) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920724715757726105608) (lf 6641539521041959993372) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7047028807) (lf 7379562420672666271798) (lf 7047028807) (lf 7047028807)) (lf 132507192107241)) (node (node (lf 11745222791) (lf 1008911880586788928) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154915823812) (lf 139654083887216) (lf 134154915823812) (lf 134154915823812)) (lf 3260675)) (node (node (lf 118207768879239) (lf 711647914283483152) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 7379472340983537303592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038111) (lf 134151425392676) (lf 14967038111) (lf 14967038111)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 8855220865286147522584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (lf 16040943787)) (node (node (lf 1155085) (lf 963857187447529502) (lf 1155085) (lf 1155085)) (node (lf 3020251147) (lf 7895981168451274506268) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125705) (lf 9372026953419035902006) (lf 119310502125705) (lf 119310502125705)) (lf 1675403390463279156)) (node (node (lf 3422724115) (lf 117656066375715) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 8855211861385427648542) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881991) (lf 134149546344456) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 31337759301653) (lf 9371756716550672252944) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719541) (lf 8855337967672552390696) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990887) (lf 127555697705016) (lf 1990887) (lf 1990887)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 9597689991) (lf 9597689991)) (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (node (lf 680003) (lf 131953073193006) (lf 680003) (lf 680003)) (lf 1080994218402152620)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 8855247889082935050268) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1933452) (lf 1008911877969543232) (lf 1933452) (lf 1933452)) (lf 1144050111280365782)) (node (node (lf 99516339626131) (lf 1597564) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 118756651761676) (lf 48934106505241) (lf 48934106505241)) (lf 3375389)) (node (node (lf 119309428007063) (lf 9371909838938003128336) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 15906709733) (lf 127554489745446) (lf 15906709733) (lf 15906709733)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 8265105198911463276568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687883271) (lf 900818889842688052) (lf 56630687883271) (lf 56630687883271)) (lf 17114734831)) (node (node (lf 9961376916589078724614) (lf 1008901984982138926) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 25841409253391) (lf 7896107269240841109532) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761491) (lf 139651399532616) (lf 1761491) (lf 1761491)) (lf 1148553160883421374)) (node (node (lf 17044108140551) (lf 5829873768000938803216) (lf 17044108140551) (lf 17044108140551)) (node (lf 93694038668630720082395158) (lf 900806795214782494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 118757188632596) (lf 8389402717) (lf 8389402717)) (lf 3309861)) (node (node (lf 103914386137229) (lf 8264843990133075312664) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (lf 7986798663) (lf 3342691))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 6346391613663047041048) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 900814491796176940) (lf 8389107757) (lf 8389107757)) (lf 16577798375)) (node (node (lf 92918464454791) (lf 1144003925751349272) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 963869284625989684) (lf 15503794375) (lf 15503794375)) (lf 16040943791)) (node (node (lf 87420906365063) (lf 819754099167117364) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852366) (lf 8855401011470265925660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309182611) (lf 131955757547606) (lf 16309182611) (lf 16309182611)) (lf 17047617760)) (node (node (lf 47830836371475) (lf 7084252365015470014480) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957911) (lf 963857189998084126) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523620447) (lf 118757322850326) (lf 8523620447) (lf 8523620447)) (lf 3457321))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 7379472332187444281368) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 7084360467899201519662) (lf 8523341879) (lf 8523341879)) (lf 128108474212521)) (node (node (lf 7379454313395251101828) (lf 13087506460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 8855148809891132719132) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028805) (lf 109963377180726) (lf 7047028805) (lf 7047028805)) (lf 7986913395)) (node (node (lf 1140973577) (lf 12885450816) (lf 1140973577) (lf 1140973577)) (node (lf 3691405331) (lf 7084306415907579953182) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254355) (lf 81372987424776) (lf 65426915254355) (lf 65426915254355)) (lf 3449251)) (node (node (lf 100615985488007) (lf 7379472327789397770256) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 9371729708147047514152) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348696) (lf 1507384) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 1335363) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 7379508360984463310872) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 8855337970971087274030) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68727060930661)) (node (node (lf 24740957888517) (lf 10940039198) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745468587) (lf 7379481341585722294300) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 8265042170506912530496) (lf 128107668906121) (lf 128107668906121)) (lf 2023543)) (node (node (lf 12013723795) (lf 1144031966183538774) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 7969885227341442498568) (lf 118211661586583) (lf 118211661586583)) (lf 3457297)) (node (node (lf 48932092846101) (lf 7379562399781945344016) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107875993) (lf 9371909852132142661672) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925283) (lf 118760544075846) (lf 1925283) (lf 1925283)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 107212048400400) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 8265006119719660945432) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 100067638165556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 69826438324271)) (node (node (lf 11611021453) (lf 864785697394393132) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125925) (lf 7896026204447548293148) (lf 130303739125925) (lf 130303739125925)) (node (lf 15973728454) (lf 12885917760) (lf 15973728454) (lf 15973728454)) (lf 1711436585663037500)) (node (node (lf 10537345173) (lf 139651063988348) (lf 10537345173) (lf 10537345173)) (node (lf 9002857884217955877012) (lf 9371765731446508404766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 134149814779916) (lf 123709622509721) (lf 123709622509721)) (lf 3522845)) (node (node (lf 828746454143238280) (lf 9664692240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 130854232637496) (lf 15906676933) (lf 15906676933)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470862) (lf 7379409281792660979736) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559197) (lf 117659287601196) (lf 12953559197) (lf 12953559197)) (lf 16040911015)) (node (node (lf 110512261111943) (lf 756694358065217564) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174537) (lf 1080947481775046680) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 9371954894725486215220) (lf 14430036103) (lf 14430036103)) (lf 17114718383)) (node (node (lf 10671497359) (lf 12080144436) (lf 10671497359) (lf 10671497359)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443400389) (lf 139652339056726) (lf 16443400389) (lf 16443400389)) (lf 139654084690112)) (node (node (lf 87421443301523) (lf 9371648630159615164432) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 1008893186271871006) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523603999) (lf 118757322850326) (lf 8523603999) (lf 8523603999)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 774702707113295896) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 810743598760230958) (lf 12953575607) (lf 12953575607)) (lf 1049465172316979368)) (node (node (lf 1006739467) (lf 756694358199435294) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 6641584557038233780252) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047159881) (lf 963870384137617462) (lf 7047159881) (lf 7047159881)) (lf 16443662547)) (node (node (lf 79724123619464) (lf 13422362659) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 9371702681051725103134) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1114120) (lf 65426915254295) (lf 65426915254295)) (lf 3490055)) (node (node (lf 6715326495144419672198) (lf 9371720687753653223440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 8264961092519480180776) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1900648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 878296495001272336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223011896) (lf 8855401021365870575662) (lf 175926223011896) (lf 175926223011896)) (lf 16175177963)) (node (node (lf 9887652997286160605188) (lf 107212987924510) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258696) (lf 9371846814931498893376) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 13798732086116386390070)) (node (node (lf 29139004465171) (lf 123156242071648) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 9371729702649489375262) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 7231790286609372577804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 10330573028832560988180) (lf 9371810759746200797200) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 9371954888128416448552) (lf 106115288604825) (lf 106115288604825)) (node (lf 7047258181) (lf 134154915053656) (lf 7047258181) (lf 7047258181)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 810731499300347928) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 9371810764144247308312) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369576645) (lf 7896071253637961613364) (lf 15369576645) (lf 15369576645)) (lf 13503584177088541573166)) (node (node (lf 11611119757) (lf 11543273516) (lf 11611119757) (lf 11611119757)) (node (lf 846771849111306380) (lf 9371765730346996776988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7584096329) (lf 117661166649416) (lf 7584096329) (lf 7584096329)) (lf 1720444884563640382)) (node (node (lf 99516339626117) (lf 7084234350616960499728) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 8855301933377975222302) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564270233) (lf 101164599672846) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 972878684850667656) (lf 6346382606463792283672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 810742499248603180) (lf 1564843) (lf 1564843)) (node (lf 15369543845) (lf 135254426697816) (lf 15369543845) (lf 15369543845)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 122058542669974) (lf 86871619387416) (lf 122058542669974) (lf 122058542669974)) (node (lf 864795044384964764) (lf 1008900882853265452) (lf 864795044384964764) (lf 864795044384964764)) (lf 62129453998121)) (node (node (lf 92919001325701) (lf 864780749122306076) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 1143997876692549656) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 12080611380) (lf 57729259987013) (lf 57729259987013)) (lf 7584211049)) (node (node (lf 11745222795) (lf 12214362166) (lf 11745222795) (lf 11745222795)) (node (lf 1071952929991475342) (lf 1080949680798302236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564237461) (lf 139653010145376) (lf 14564237461) (lf 14564237461)) (lf 3195139)) (node (node (lf 100615985504407) (lf 7379409277394614468624) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 10604216350) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321375) (lf 101166076067876) (lf 15101321375) (lf 15101321375)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 7379481339386699038744) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 100067235512366) (lf 12819292335) (lf 12819292335)) (lf 7315742763)) (node (node (lf 11476770955) (lf 864780749256523806) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 756690507627036700) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 1008906380411404342) (lf 128106595147973) (lf 128106595147973)) (lf 2007157)) (node (node (lf 9731948680) (lf 1080981571400237142) (lf 9731948680) (lf 9731948680)) (node (lf 16308920467) (lf 7379472335485979164702) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 7896026205551489900678) (lf 8855247882485865283600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638497305) (lf 105564391079976) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876163) (lf 2015350) (lf 1876163) (lf 1876163)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 864770297789153296) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 7379517368183718068248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (lf 132507057823917)) (node (node (lf 95118293049483) (lf 864783498371137576) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964941) (lf 7379508363183486566428) (lf 59926403964941) (lf 59926403964941)) (node (lf 1933508) (lf 963875881695756352) (lf 1933508) (lf 1933508)) (lf 140204310323415)) (node (node (lf 86321931657363) (lf 16107724912) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 7896017198347805163550) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 101164465455116) (lf 1777753) (lf 1777753)) (lf 3408153)) (node (node (lf 101715094462613) (lf 9371846788543219826704) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 1144006672785571880) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7315693605) (lf 129753378816036) (lf 7315693605) (lf 7315693605)) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 864774695835664408) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360903) (lf 109961363914776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1876165) (lf 9371810779537410097204) (lf 1876165) (lf 1876165)) (lf 132507192090799)) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184725470248976) (lf 1080973870054113352) (lf 184725470248976) (lf 184725470248976)) (lf 17114783983)) (node (node (lf 6641530511650192507012) (lf 83572547584016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 7896107270340352737310) (lf 65424633258023) (lf 65424633258023)) (node (lf 1558297154291384394) (lf 82473304375316) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3195173)) (node (node (lf 1279072875734867988) (lf 7084252369413516525592) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 7986864231) (lf 8560262135479863541828) (lf 7986864231) (lf 7986864231)) (lf 3228003)))) (node (node (node (node (lf 1597579) (lf 3162487) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 92369177608216) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9372026947921477763116) (lf 4362592287) (lf 4362592287)) (lf 132506789404873)) (node (node (lf 110512261177481) (lf 1080949679992365084) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 6715326497336932417564) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528713) (lf 8265006136212335362102) (lf 4899528713) (lf 4899528713)) (lf 16175194349)) (node (node (lf 11745353871) (lf 1008911876090257472) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 1144000075715805212) (lf 1466419) (lf 1466419)) (node (lf 118761350267028) (lf 17046683772) (lf 118761350267028) (lf 118761350267028)) (lf 3293443)) (node (node (lf 118209782161559) (lf 9371657637358869921808) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 8264916056523206393896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2089183) (lf 1359910) (lf 2089183) (lf 2089183)) (lf 3178809))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 95667712540696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 8855301942174068244526) (lf 17114325167) (lf 17114325167)) (lf 130857723322538)) (node (node (lf 15944059559947) (lf 963859941058854942) (lf 15944059559947) (lf 15944059559947)) (node (lf 7181017131) (lf 8855211860285916020764) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 12214829110) (lf 128106595147913) (lf 128106595147913)) (lf 13724936101522781798452)) (node (node (lf 3422740499) (lf 117660831416406) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579221) (lf 94568603549726) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 90169080578056) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 48929945346069) (lf 8855256889685120040976) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974313) (lf 109962437656616) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892547) (lf 130854232637496) (lf 1892547) (lf 1892547)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 819738703387082776) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 11677958190) (lf 1614019) (lf 1614019)) (lf 1957999)) (node (node (lf 95117487743109) (lf 1144006675268616232) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 98966515908636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15839297676) (lf 9371954901322555981888) (lf 15839297676) (lf 15839297676)) (lf 1144050111280365750)) (node (node (lf 10537312403) (lf 17046986878) (lf 10537312403) (lf 10537312403)) (node (lf 6936804533563976614036) (lf 810734802667208734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287234073) (lf 127552744914956) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 101715094446217) (lf 123154966773776) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 8264925065921484406828) (lf 516147) (lf 516147)) (node (lf 16443580645) (lf 135251071254566) (lf 16443580645) (lf 16443580645)) (lf 3391835))) (node (node (node (lf 79791760605869319544422404) (lf 10201096216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707362447522) (lf 8855401009271242670104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 9371846808334429126708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140203907735727)) (node (node (lf 9961448974183116652550) (lf 11678277678) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049810471) (lf 109961632350236) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990867) (lf 1144024264971616328) (lf 1990867) (lf 1990867)) (lf 17114734817)) (node (node (lf 30238650343447) (lf 6346382602065745772560) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 9371846796239801221150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 134150351650836) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 10537304204) (lf 8855139800492854706200) (lf 10537304204) (lf 10537304204)) (node (lf 4094074925) (lf 864785694777147436) (lf 4094074925) (lf 4094074925)) (lf 7986798631) (lf 3424615))))) (node (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 1288063580368977934) (lf 6641539518842936737816) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107741) (lf 9371846803936382615596) (lf 8389107741) (lf 8389107741)) (lf 15638257863)) (node (node (lf 110510650499207) (lf 1144021517937393688) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174565) (lf 1008889887736987672) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 9371909858729212428340) (lf 13490512007) (lf 13490512007)) (lf 17114718439)) (node (node (lf 96216999387271) (lf 864790095440904244) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 1080981566635507798) (lf 14564352197) (lf 14564352197)) (lf 17047617728)) (node (node (lf 47830836371463) (lf 7895909104260166680592) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091751) (lf 9371909846634584522782) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338079) (lf 135249997512726) (lf 6510338079) (lf 6510338079)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 7895981166252251250712) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 7896017207143898185774) (lf 4228243487) (lf 4228243487)) (lf 132506789159081)) (node (node (lf 7379454317793297612932) (lf 107212853706780) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 86871887822876) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899512329) (lf 9371846809433940754486) (lf 4899512329) (lf 4899512329)) (lf 7852679219)) (node (node (lf 1140957193) (lf 105561438289955) (lf 1140957193) (lf 1140957193)) (node (lf 7717969971) (lf 8264898036627138740254) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587159) (lf 82472499068936) (lf 48934106587159) (lf 48934106587159)) (lf 3482023)) (node (node (lf 118208171532423) (lf 8855211853688846254096) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 7379508369780556333096) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321433) (lf 1605700) (lf 15101321433) (lf 15101321433)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 734173610343907344) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 7896017195049270280216) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68727060930605)) (node (node (lf 9887580933094851559428) (lf 10603749406) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611234443) (lf 7895990175650529263644) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258756) (lf 8855337980866691924032) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 69826975260759)) (node (node (lf 14161207443) (lf 15033720928) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8855220868584682405918) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (lf 3490065)) (node (node (lf 48932092846089) (lf 8855301925681393827856) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703145) (lf 8855446054063609479208) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990819) (lf 127556637229126) (lf 1990819) (lf 1990819)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 1144003925214478352) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 8855301930079440338968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 819754096549871668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 69826438291503)) (node (node (lf 95118293049477) (lf 963864884028997667) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 8264961085922410414108) (lf 130303739125901) (lf 130303739125901)) (node (lf 14899789966) (lf 139650862661696) (lf 14899789966) (lf 14899789966)) (lf 1711436585662906428)) (node (node (lf 99516071190661) (lf 5756068777307456864272) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7379562407478526738462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441666201) (lf 82472901722126) (lf 119311441666201) (lf 119311441666201)) (lf 3359007)) (node (node (lf 972861642219094152) (lf 139647641436176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 15906676901) (lf 135252279214136) (lf 15906676901) (lf 15906676901)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 7895918115857467949080) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685058221) (lf 963864886579478572) (lf 12685058221) (lf 12685058221)) (lf 16577781959)) (node (node (lf 84122371432581) (lf 878296495806578716) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 9372026936926361485336) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 131953475846196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9372026984762366017710)) (node (node (lf 11745239183) (lf 1144013269854748707) (lf 11745239183) (lf 11745239183)) (node (lf 131404458745999) (lf 1008892086760243228) (lf 131404458745999) (lf 131404458745999)) (node (lf 14161584277) (lf 1144031961553010774) (lf 14161584277) (lf 14161584277)) (lf 16107962560)) (node (node (lf 100615582834835) (lf 6420178585559972954128) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 9371954882630858309662) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101321431) (lf 135249997512726) (lf 15101321431) (lf 15101321431)) (lf 3506477))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 9371720692151699734552) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (lf 1080992019110232232)) (node (node (lf 2885787659) (lf 783715955963707422) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279962468516) (lf 7895963154052764991516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028745) (lf 9371909859828724056118) (lf 7047028745) (lf 7047028745)) (lf 16577880275)) (node (node (lf 79724123619464) (lf 13423108168) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 6420241643651337650206) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 101164197019656) (lf 65426781003799) (lf 65426781003799)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 6715398548333900709904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1933420) (lf 1892581) (lf 1892581)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 819734300642795536) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 810731504132325400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 117659421818926) (lf 12953575609) (lf 12953575609)) (lf 132507057873069)) (node (node (lf 86321394720907) (lf 1144003926154002462) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 783712105391308828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 8265105220901695832128) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13798700558169410289718)) (node (node (lf 29139004497941) (lf 1144037463741677664) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 6715425577628246376478) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 90169349013516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 10330573028832560988168) (lf 7896107262643771342864) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495992488) (lf 131952670539816) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7047258149) (lf 91270471270436) (lf 7047258149) (lf 7047258149)) (lf 3244369))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 7896107267041817853976) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (lf 13503584177088541540398)) (node (node (lf 6346382602072256233604) (lf 13087637548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 7896071240443822080028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510157841) (lf 9371909869724328706120) (lf 6510157841) (lf 6510157841)) (lf 1720444884563509310)) (node (node (lf 10537312389) (lf 7379382255796850196496) (lf 10537312389) (lf 10537312389)) (node (lf 65424767508519) (lf 105563719991326) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905540248) (lf 134149948997646) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3490079)) (node (node (lf 972878684850651272) (lf 6420169582758764707864) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 9371756731943835041836) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 129757942218856) (lf 7449944167) (lf 7449944167)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 122058542669966) (lf 711652312329994264) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (lf 13282160193960349040712)) (node (node (lf 110511187370117) (lf 900805692213190684) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 6198817663272125448220) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 139650057355316) (lf 40136939708425) (lf 40136939708425)) (lf 7584194665)) (node (node (lf 96217938911367) (lf 900825483422752832) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 9372026939125384740892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449493) (lf 1144037459111149664) (lf 16443449493) (lf 16443449493)) (lf 3219847)) (node (node (lf 118208171548823) (lf 8855148803294062952464) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 139648580960286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 118758262374436) (lf 1827031) (lf 1827031)) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 7895990173451506008088) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292319) (lf 7379562416274619760686) (lf 12819292319) (lf 12819292319)) (lf 16040960235)) (node (node (lf 11476787339) (lf 864777994370547742) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 9371702679952213475356) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 9371954895824997842998) (lf 110514274869385) (lf 110514274869385)) (lf 68727329415221)) (node (node (lf 9731932296) (lf 14362632278) (lf 9731932296) (lf 9731932296)) (node (lf 8929043885775664726162) (lf 7895981169550786134046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 127552476479496) (lf 119311441748167) (lf 119311441748167)) (lf 3326221)) (node (node (lf 7896026205551422750854) (lf 98965710602256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953443865) (lf 9371810772940340330536) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 108863999754296) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 900799095143424016) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 8264961083723387158552) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1008901982364893230) (lf 581699) (lf 581699)) (lf 16175177901)) (node (node (lf 10537246859) (lf 1008898681950724136) (lf 10537246859) (lf 10537246859)) (node (lf 59926403915789) (lf 7896017197248293535772) (lf 59926403915789) (lf 59926403915789)) (node (lf 1605772) (lf 9371909865326282195008) (lf 1605772) (lf 1605772)) (lf 140204310323383)) (node (node (lf 99516071190675) (lf 1335420) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 107761535320076) (lf 53332287348809) (lf 53332287348809)) (lf 3424537)) (node (node (lf 101715094462601) (lf 117657408552976) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845361676440) (lf 7084333445201925619756) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7852564517) (lf 134151425392676) (lf 7852564517) (lf 7852564517)) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 1080947480969109528) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 900803496679899160) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613957) (lf 7896107282434980642868) (lf 1613957) (lf 1613957)) (lf 16175194343)) (node (node (lf 25840603750411) (lf 900815593925050414) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 864776898684125212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 9372026963314640552008) (lf 1728595) (lf 1728595)) (lf 17114783935)) (node (node (lf 1237015) (lf 684626316519211024) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 8855337962174994251806) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 1212436) (lf 1827027) (lf 1827027)) (lf 3227941)) (node (node (lf 1279072875734867980) (lf 7379400274593406222360) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 7449927751) (lf 8560262136579375169606) (lf 7449927751) (lf 7449927751)) (lf 3260771)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 756688308603781144) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 11543740460) (lf 8523358271) (lf 8523358271)) (lf 132506789404841)) (node (node (lf 110512261243017) (lf 1080953531236483100) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 7084261378811794538524) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 8855301946572114755638) (lf 48933166964745) (lf 48933166964745)) (lf 16175194345)) (node (node (lf 6420178585566483398790) (lf 1008913531800387648) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 6346436652957855711262) (lf 3691421747) (lf 3691421747)) (node (lf 134154915823764) (lf 76974940848136) (lf 134154915823764) (lf 134154915823764)) (lf 3326211)) (node (node (lf 100615985488019) (lf 92368640737296) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7084333443002902364200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826975) (lf 101166210285606) (lf 1826975) (lf 1826975)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 783709906368053272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 105564793733166) (lf 17114325151) (lf 17114325151)) (lf 1941613)) (node (node (lf 24740957888523) (lf 963857187447791646) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154468875) (lf 94568469331996) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906181) (lf 139650191573046) (lf 128107668906181) (lf 128107668906181)) (lf 16443662517)) (node (node (lf 10134659219) (lf 1144031961552699427) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 774706005648179230) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 91268592222216) (lf 135804250415303) (lf 135804250415303)) (lf 3326223)) (node (node (lf 31337759301641) (lf 100065222246416) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 8265105207707556298792) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892515) (lf 134152767569976) (lf 1892515) (lf 1892515)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 9371765728147973521432) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 139649654702126) (lf 1630403) (lf 1630403)) (lf 62129856929839)) (node (node (lf 9731940485) (lf 810742494416699427) (lf 9731940485) (lf 9731940485)) (node (lf 11068532865973856059404) (lf 810733703155580956) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14966907023) (lf 131954281152576) (lf 14966907023) (lf 14966907023)) (lf 1144050111280234678)) (node (node (lf 12147925139) (lf 17046683715) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 9371756724247253647390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 129751768203276) (lf 15101272279) (lf 15101272279)) (lf 3440925)) (node (node (lf 119307280490633) (lf 131951059927056) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 95669054717996) (lf 516139) (lf 516139)) (node (lf 15638241477) (lf 107764488110136) (lf 15638241477) (lf 15638241477)) (lf 3490139))) (node (node (node (lf 79791760605869320014209030) (lf 89620399226904) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486285992611741450374) (lf 117657945423896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194287)) (node (node (lf 87420906365067) (lf 11677491246) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 900805695703154716) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 123159664394326) (lf 1728659) (lf 1728659)) (lf 17114734785)) (node (node (lf 47830836387863) (lf 6420169578360718196752) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 8265105202209998159902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 1228822) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 12617752724) (lf 85772107743256) (lf 12617752724) (lf 12617752724)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (lf 6912794663) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p29850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c29f839e9c7310d471c482387060fc23a8c6cf10461d42746c227072a3a327a0c2270716184413e4f3f8b3e1392792c2271e490e4e3ae844284d3087c1344267843e0e4c17f82669e7b04540114f258c223c92401c7311006186a79dc68d1d453ce609c81bd03153c560358f148a17142c2bc4f3789be15e2414c45f00d6151c24747f38c6619ac2d6880d10521fca39cc8270e711e0e3c187a910251e7e41c879f07c5077e0ef8f35807a028a799c4331c251f1602b87c51e3d36661138d989e6300f405047c58f8a1e0a797c40b05d93cb62ee86050c551ee61f783108e9b10b41cb83e708a5119e01a813908ce062c3dc88270e993cae319864a9e533b8c7744f158c0e117c25c8f149e3316fc0114ea1870a0fc223fc45706f211fc78f8f190f8511f622f860509723a821c9c5f708f90e3e1c7839307e1208e3d488229e4f20a43f985ac8503089c14040818c0e12d42ef862c80ff01fc00080809e4b0e2c1404e9583aa3a52791c0bb026d3c8608781349d8b1d1c3b447bb9d8a1eea78fc21f0bfe09a2133c7c31e32099a3e2c7a90f8a3b2a78ec43f1e37168410a4f198fc61e022a8c5c10d1d14f629e85398a7215e22a7c54f0aee154278bc5630bf713ec2a6447f8bf614c423f439f8c1e0184247439d873a0fac1cf473d903e1cf278ac541091d3c4e005800703593c4600381ae8e9f20443a7436785561314054436386ce0f9c1b14f0f8b0a10ac786c6ef1e17385c1054f098b2e120c2a44e718b1e16a26ccc06d1ce134ee0b2851e903b06d4639840517c106d61fd83f507ee2fb20d8c1b5002606c2366c6cd103a36641498dba903b0a5c14c8d948d9b34dc69782951a51185e2f885cb0d4a185c3ff8827103a1b32692cd251a760d2c6944f07844a01141264d7b883a161c7544d759aea35ec6dc81bb1b0935d67838d79038635d2783c1c5037a3602782c13f02e93c0e2b485a89e0320c43c6c8170f193bfe15c83049dfb17b412a4efb8a1e15e277cc0b301dd1aae35586c28bd31aac2f486c29def0f9477ac595042d3bce08980229de310d41cb4eef827e06ba2d8c5af0b621a3a41fc83f0609200e3d488029ddb1794730423b843a00bc16b823a9dd705c41b04ee98166047a371c5970af11b7e36f85bb0dc520b61f1882d1055390e72185789dcf05740ff4e79885e39e2772c59109c93b8e2cf82149dc3210c3d3c3e30f6e1e9a76fc37f1dbb20f43cdc8250f353b6e33d87089ceb10ec73a4ed98df210bc3474ed78b2a16a276ac4fd0d653b4e11482c700453b4621784529d9f042409a4ecd802a1722765c5ff08fb115c23e481b9022206a764c2270c1a1722763c59109cd3b16414872e9d870b141884ec18b921abc2bc4ebf8b461c3a75ec6030c5520b641c879e888b106c2224723905a1c8c75dc7e70b493ae61fc84469d6f0fec372446588aa11926a6c02f006e353275acd931b5a0a2c6ce4eb3843a08ea758c05d01451e7622a85cd094a119239ac0cd0e6a1dda3bec5910b511ab6356857887730ee43be88270f393abe16280b7023d38a621b8e289d533aa42d24ead88d6135a755c42302fa082a74bc41b1d2d3aa62248ea78fd61fb43d947178e4a1daa055c225007e17ac1aa82a504a502a6055800701511c5600287170e293a9641b87e48eaf20943ab4ea3887a1bea750c53f091d3a7e05b8307023d3a7630786ab071a1b8274dc33307e13a6619583989d2f0fec2244e95827e06ca749c45d044a012c0114e9189f615e23dfc7e30f7d1dd641487749cd71aac37047679cd61d9a741ce830ecd3a3e32e831685070a0c30686110df53a3630882809d17089c1414e89827e06b2743c11d062d3a162098e029d0720e43f24e8182de05740114e7f82b205a40114e7d8b821b0a73dc11d1cf30b1418b4e77879a395273ac59f023a085a739c2270c260a0a39ac81f0e691d2e408874a900f207c4034e718c260a02737c7470fcd1e2e417878a9cdb38843f34e6b907220aa3ebc7ed0fad1f5637f8d188e4b1c943ea4e69881a0802733c7bf0fc61dea732c40b1c91398e3dd88291001398631b865a9cbf0b141894e5d8c0a18a2318c2c50cb20914177462f8c5e16bc3184e5b8ec620ca72cc0bb0c7e392240ac0711a591c9e39388149c77100c71d4e57906e20aa72ac40b08a5394e1e684529ca30f247084e4f87420fbc18d4e4d81d20802725c22904560fc2724c2c505e5391e71984468ebb1eb43a3c82f0eb91ca639487469c8b090420782ec9c87051c10a4e4188c215e271fc14b0d6a147a71ec64705bd38ee2bf86470dd138e61958e37858a103c1f84e358afe07d2719ce210f5938c6208816303fd38be12c8d9c9c5b15fc3734e2b82d607ba714c1950429389e413877c9c4b03d46b547f190861ed6222872b8e561ed2389c7130fe216b241fc6f1107e1e4e40b87928f2320e43c84e23827e008a710c82f1059387e20e84491c3b083470dc7ab1c3320e43b34e1790821dbe3f6876e906f20e441b4e1581760bca709c3c71c2310242294e0f881e0bba706c4491c1720dc41c87aa9c1303b420982009c0f106c702c3f90892030c3d981f70ec71ca43b147438eba20bc3a14e0382ca07fa226c5c10b7208540cb81950dc1112e22683d9089538062be83f903e937fe2c38dfd883a082a6fdc09f03dd37e61d684190895) (ReplayFast.packedGroup 6 0x166c0cb8212a077166c0cb8214a07310dc0d282109d0715f481a8e6f0b49122630e8489098d0f6e10682e19d06169216ec2e107b60b7281bc56320413c3e27d859709061584784854b0d8a05dc78750358806030c0fb4b738b0a161c5b9503384da0c52818c0f1026540be0428134a04f0fa4813502d87ee3fca815c099026d0c661e2827305590c5618c83ed062940a60b281fca00710448015027821e19fc18b502581320ad2811c26d0739401e36c9006a043059428e501f84da40767a58312a037382c377501981c607f280bc79106014056308827ca027140c0a45011891a139a807c06504f540366cc84e8a01720a43e88398a013198c8025007833a0e6a802c42b0b1a1bc2801c16304053ee60a58fb8a00310bc72845518b7615427ffc26f04ea0f4a747c0f11d1d3ff62f3824e8f2b1dbc3ca4ffb84b20c027fcc26d06253fde1f483e507ce09b418986f507311c9e29f848e8d330ae441588310f221e34393830305b60a2c34c4ff581c639a27f9c2b905bd3fc613a8ef09fdf1c743e54fed8da61b5c327c6550c9e17227f5c08f026d3d6e20f86ee8faf10b47ad45358fae14d27f4c3c108a53f8606e8fe09fcf0b14087868d087a0c5a7f2c24106b93f8e33186f09fc303440114fdf820602e27eec24105593f6e2d485930e0d3f66362817707393f5e13983969fab38cc3744edd9dba1bba7e9c0e5026d3f463cd876a9f9f09f4739868709d13f36306827c9f9719f421e831300ca0c5a7c8c4131f213f2641b86f09f8f19fc1894fc589fe05227e1c275020e0c427e0c4070afe3efe31f86e89f7b058c1b04fbb84820d7a7dcc6b506c13ede12c837c9f6b05ac1b04fb38ad61df27d8c06500453ebe2ca8e289f3310ec7cc4fad88561bbc7d5ce1704193ea605d863f05e53e9e0a781f49f4b0d947d1c3ef05dd3e860b881fe9f3f1e8c4204f9d885e0c5a284c5090af13e6e36586ee9f33042c77a4f9782160c5a7cac60904f91f5e3eb88409f2717ac1274f9181c208023aac7470ea93e3e21683bb1c213e36024824c9f1705dc362839a9f1309b41884f878bc2093a7c2c7450ed93e0e0e98eee9f0317847bfc03f04a1388e0318e229ec701ec1f84f5f80ca3d7a3f0c0650fc1200e02282508cdf0124337463b8bb23d8a14ec59b042d094e14e82528bdf10b4728407b8c760b3a013c0270bde049c34a880300f514de29d85370af119be15385e106a6094a336c3471efd16ae33685ab0cdd3dfe2eb823c9efb0cac1cd46138c2609fa7bdc71101931ccc0644eb183b23ac201ac035068a08f27bcc40f1c913dde2f082508dc713ec3714f758aee16a23f5c6030fd517b62f682529ee7102c22983ed05e53dc62f682509edf01740eb80a09edb00fc1264f6b8b2e13aa7b4c061097a02927b3c041098602927b2c41103fd3d8e01b84649ec3195c3514f5f861a18347454547827e151c77747e1861a1f823fdc023033e047a018c7fb00613d7621b839a9eb70f0c22947218f1a1c827acc5a50f421f9a7abc32b06b93d56308827e9ea715644eb4f51859a17227a7c57709d51f3654585591a0913d63e684f49cc71d1c7004e4f87d2080271ec3850365374e35786e09b9f168410b4839814e00ec099479d82be0522018c0310f391c6638c80fc905f10340ff482788620842412c43704211fae34f86288e7b1fac6e847198e7a1c623e6c7cd0f7917962f284da904333b40c48ca4903f168410c4817886a393a408c3ef07411ff62cf82128ff7398c2e647f98b2215ba2e6c5cd0c351fde305848e8feb15dc27347ed819e008a3f5cdd3051e373a3f1c59109d51f86306827e8fbf167c21f82168fbb1d2c00247db8b3e085a3e8c613091d17de303848e88cf06f423342678bee099a141c22705051ede2028e3c88ff015c23f4239843a08e211fc21d047d08f610e823c88c71154231446988aa11a2135c21f04d5098e10f826284cb087c132448188ae12023b8c7b70ee11d963db87648f471fb43d140598fda01623d4c7ed0fd51d663f6875885871ea4161471f8f521c7a39fc7a90e7d1cde3d487368e631ea4398472d8fc61cb238ec7e30e391f0e3f187c28f0b205c3c24745902e1d12300c8250c011e8641787a08e3720bc38d47a590721e923ccc8390f3113e640884f88653204419447cf902220823cbc81f0f2d1f3640f87ce8f0f209c3c34711904e1c42300c7fd0c0116b63fd85ac8f971fe42d647c98fee16b23e3c7f50b5915d63f085748f4b1f6c2ba47a38fbe15d23d0c7dd0ae913e63e884f889a31f3426847978f9213423c3c7c709a11cb63e584d087c71e941f147218f460f8a38dc7a107c50ca63cb832885871e1c16140598e5a016201cc7210071001638d80048e331c6400247118e22001238ec71d00091c7e38f80049ce3157c738436783c60d9a78fc0571e3d0e7e22f839e9dfb089477e423b8baa08ea765c0571d9535360198d4c9e9b10bc72a4e9f80ca3a7a167c229059d09fe113827e84fb089c13e4255844a0952129c22504a5093e112824e84a30894128427b844e09ea247c45f091d0cde1158336849b08941264e2d880e38b2746c0691d193cee2ce8f3a9053183c4144e7380da39ca7a5c3ef07da0e6274ec18d0045151e07f802285ef151c74e42f185e20fa417b4f498cfe1a8a7a3c1751e8b00640774f438976)) (q (ReplayFast.packedGroup 6 0x114101515f81ea109c8605129a1060654894827ea2ab38dc66c4fcfa01e3f3a88acd6d201e367a886ce5b1c5938de25a8c891a2a1c3c71b9115221a45528aec78d0ec14436886867922b236928add0af15cd443687883fb08921eb43a38e31221945665e483ab1965455e7db83e10601455671b8d15191212d4387911522a344f46d25115a22a44ec895867b22a245348a9c59d0822058c83d8202a2a30cac1fd840f05c611243d68fb916190b8e20784390656058c1f8835d05c6080a8a7c06904fd44ee2d08e28a02f106c74b82b9202e1eaa88ac43907f619ec88a859d0df61b6489d5115a1a21b5c3699115216d453662a8c13161a15fc703514b82b605b40114e378e1e345471b91498cfa451e2ce86af09c9450e60983fb19662c3420c91428cf3189c33c513d99660eb4542513587de0c4a71bcd15096a322471b859d1e7644f489f8c13226a45161fd8b8b161a10748a1d0af22831d74224513f832a086289ecf3b0db20fec73a913b971633fc542841d2273422c89bce1b0891432631390c8a26b0cac2088fbb02c60d742f591339c824422898c46b09b144be31086a2a25b18848654eeb88223baa71bc32b087a38da895c41b083a2d12894c065103d373e14180651b9d449e12c8dd8a24b06040e64f5187de0fa47a84a7b94f60624508512387de0fa41af51218222008a88fc1570045447610a8e430365446e52b8ca902fe2d8288cc35f06c2012412847598eb21eca73dc43d1cf5445e1968022896b12d466c437386020dcc1035113880a15fc8578e5b0dd112d66449113096944564a3894b209d444e31f8fa107f60e8c22587ad1c421ba42bf8b0ca1971b5c86544b59a2a1c3c2ce867b09ca1a8c25a84d4a2230c4c8808316a21f183c370510d9826442e8578b0c8d5f3a8c2bc860f0d5e150c3705109887a1b5c3698f519c963d441f85107883a10645b05105808a3dda878c41b21e1440e0328f24a203019414050ff8eba112a87ed0f91ad543ee33d859d08723fb437d50f9976630ec64e900f1c5d3a5674a8364a1ef354c87ac1231ad543ce7578ee91c8943c620c8c32a1df049c6a944c788ba117c26350ed81ea0832875c189040d43a60b58364a1cf315407a8b8a8b6716cc2d786e085eb0bd41b24777900e1dda872c3f11c960b242e450e384960bc2870d0651d55437e207843d058a0bbc1a68e36a1bb34b46ce90db80be09ea86cc0b7059d435e235856d0a4143561a683f0a1a702ec26d50d18b4210fc37d50cf8d76206c3e450cd82e2080a344c6890b91432e36985c8a19309b404f82b2a18f0b2431e50c5871a0852861c67d218540862b69020a187189c35150c18b16083285fc0ed09b542f620980ed05e542ee07a817d040d42e621b83f0a16f11ac26a4fa188223e8285ac1890b16082a840c40f048242041b250b3881e05c4858c0ed040542be2bf9034a15b3dc4128803f099d42ae2358520a153121c27450a79c7615fc72d9034a0f30edc22542f587de0bd283bc6730cee17227aec32b1eb919e604f90788ceb19d433c85c8a09b0fec826407d809e01f2018c4a500613f8e2148fe2a0a7175c83b50078872401a18cc089063140de27d90369f7b162c8294fad8b1a3eb27ddc4111f793e9e1ff8fa69c7b103c7dd4145828a38f227cc45b09f10ca6111832885870884161479788b21e5a268c45909a11cb622c872c8f0f11643c3509d8b1a42727cdc4251f3541fe203907e9f0701747c142538bc2094a852c4311de93e062068e028433167c10c42eb8bce0baa7b8c04b1ee11f461548f8080db01b43e84efd80963bf2851c431207542860ff820101663a0284fc8350e563a5a84ec42b0ddd3ee6203857f0e8e38840fa8fb91c59426e1368ef09f3716247cd509987ee110a84bc58d1c3220dc10583710ddd086621d811d0431425627285790c1e150c24750938b0a16922f2c5e509ad400e0709002a123038c814508f8b0615f42d2482583522092376c8370dda0dd43cf508d8756112a3eec0ad005a1f72845c58b02fe082a844c10d025d421e2cf9085821a085a752c5a51d4a1bba7c4c4351f11420e0ca8437072d42061f783e704820bba7d8c313062e02cc7d84fa3881e3e8c1af507f8afe07da83ec65705e541ee2758ee900ce139283cc2410569207e21f881e86d7106415c844307c60dac18042eb808a0bac12a453f8a7e1b7a83bc34b04791c9e3078726a0eb018c0db426780ae099a766c0171d9900d62ec8034a0e739b4374507189721392835c04520d5417e2ed905ea0df206c35d506d808604ba835c5e705d6094234ac5f90d2a12941458030a0d3163410650678afe101c37450659c36111a309c06d0c250a5e3d68442804f12bc2e78297004d418e3c687b08fbb1f740a9506188be139282fc6a10c553b2602084d68d37176c31b869b0cb539f6304862a8e5f39f432d40798e5e01e23e1c563091d12ce259848e8f0318dc76441c784920bb203ec28d038e01f2240c7810f86120282ec51306c9416e2bd90598b0e0f6a82bc777100e192a82ac41d088d414e0bf8208a0a309b41e282b2a09f193432985c8a09b15ec72386e8a0971e6c3d741a78afa3e9a0d0c1a1034e008a824c5850afa1e82823c2cb062d411622e84d4a08710dc2cd81a9042941062c1858519ad40fe2be9034a07b10dc0ca82108427) (ReplayFast.packedGroup 6 0x468e11c840f08a633628d0c03b0145467e2cb84e4a33b052c1ae518ba0fe1d0c0944da38b1610ac7cd81891e1534ae213918a851f34ac147828d1a6d34ae6d182991a5546660ca91992105466e2cf8dbd09d5450e2cf82152286085a8ccc39b0c2209fc0328210a32f08e466c519580e633128c9c05d03653ea62038fa89c2f0b141888e5f01e2197470b9068a323017c140518f84f6403c0348210a317198c8768e179c2e40127ebc1a51fad08e62208238a30f16247f151839e263dba743c2c51d0d45c60548d2c9d0f10ec743437f82fa0dfa11ccfa10471437e2cb84390db246227f6cfcd1fd942ee2c68eaaa0af1fd42a54bb980e201cc5dc4fed9ce6403c2744f4188320eb42234dcf82fa35fa588d0ed171908e68b6823894e301c403a8a70847308e46e783a308961eb43a3870f1e82345c8b88b109e83195c86f4dcf847202bc71c91509547168421f8dce8eff2a1c62b8b8d217632d217ecaa3196908e638782fd0e1219ec6d882411b260a1434882d10672195c6d786330baa08e2334c3fb0dcd08e682b823885fb02bc8c187ab1c321a44090840f067246148c3912b1b4a0f541b4832b1a2a10e42ce867b1c960fc46d886fb056e0b1c36c8f41071a0bf48c58d9d1afe0fe42fc80550f3e04f435383290efe203c135866905fe18cc6b58daf023e005c7f6518d8db21bea8c5c7ad1c421eac70c82fd1c5a2a1c680908b1719461e057918707aa345421b85a1042a0e348c4c67b0df5461e0578da5230b2a141db8bc8a307315474b8d12a3032ce48768bdc9d0f19fc743517f87d60cb48becdbd042d45ee32e9144a2ef165c03651738c9a18f28b7c16b06c51bce362865d0de5455e05d824105e1450e0c68dbca267195c17850f18bce0d92816c2cd0c793f2e831902c9f7703d41b94f8b8186354a792cf3b222218441894e37848e0d725c4c61121a12c0e2ce84ea815f02bc6894aa39796096462b40afa2da02ba4a7c65721a502be3878e31015d202e2ce867b20f503065d180f5164d02be05783bf228602bc1df83cb01820b148b9867f1f9610f44a78f3a81833454057859d0cf613ac58183fb07460efc87883cb08861eac70c80f1201e2e2c10380c11b3a0de465940c199660fec87884430f562a8c3d68e2107f643c43d58e1910161ba45d18ab1164e03041b94b038b3a0e8c1df83cb087e085c87880f1160632ca0edc1db04292c0e33d90d10d8a0fec22187ab17922a8e8ab8c54929f3c9472f42e385c62ce2057c0af0e1d0b8e5c490a71545098e65890a715cd02be8b6826302c6104405782e316060cac7dd835d044a17ac33f8e37129e080c0228251213640cc0c78f3c9c6f16748998f3a96070b8c8a4870884c702bc17183fb04c6107c8b7832b089210d43d587ad1c3220dc3a3913f22b616343c1d09d1f16082a2d5c59f0cfe45da131c2e30672048471b8b0322de0cac21a909b03320674805867f04da0da4142869105f236a46d88d9d00ae16ac3c18262a2f305ac1968ef2a2df02bc8a1508d85b2401e1168362960702bc17183fb211a0cac5818e9d0e8e1eb4224841d227e2e3a581c3fb0cfa401c89f8b030e8e1eb4224841d17152c0e1fd915b083a11243d58e190b3a2c0c2c5820d228b03c42754b03a2de2c0a846d145179a32dc74e875d211945168bc9145182545e633e85a122ef047427551758456445a8b9c3fb16222f3465b83ab22e210641c95171a0fe02ec32b8f789d1f40147479068815f02bc8b6c6eb0e1102be057870ea2b3396c83f4e7b9c421d1c2bf907f0dd202ec31f8f7891af1a3473d40af91ae1a44171915916220be4057841d08322e3c89f8cb6815f0fec057515985c638e433e843d1cbe0b142078f3b0c224444120865705dd3ea67108747081e15fc7dc907f0dd20fbc7d448d7881e235a057c0af0891454e16483f086e738643c883730f3d43b62c690ec8ddb1bb41814e9d982e42bc58842c383263a72057c57f081e0b443d6916d0e8e388483f8e2d0dd202bc2e882c2a253016c05242e385c61c2284ac64705720b6a17ed095159101be0a5806f03c90b8e387867b05fa0b8c1959007227644a40909152a25344ac1fd84490f5a44a43a39158a2531eac3d68e190e8e45c2171c2fd0656401c89482e306563154895840f07f611243d587ad1c323ee484a5129881e0cac86886d7225209047d1c16b06b90bf617e8fa2a2e3456c84a915f22df42bc604515b967242bc551515997ba42bc564514da2b62fca7d1ce3122993bce0c68fc49b7b046477942fd82420ce43758e3706fa439c62a812107f60ce43758e3706fa0bf4878844885fb103c46b87ab1c321eb471090f107f6202c17e86e90dce090431f86b51f450bf68ac90f1222a36f417e916ea2af1e643c882590756455a84acaa322be2c0a840cf4309c934ee2b184fb1a75235e0b190b0901715c42bf820d15450df62d090d109d6046484a40c1857e0b041f082210c7e1eb471087470f561e64168869107f615fc71681f520fe1ad42e8814b018242043259159100a0dfc7db837d00aa04e446b87108c6b15fc37442c38c6a0b0c405864aa2df0fec224840f161a45b63d687ab1f7245ae18e879ea2d3109c10651679c421ba279ec11b1e7945962bf8407221a07d2890c55503d9045e08b9120a2c70cac208916182c63eec1ae85eb04a2))) (q (q (ReplayFast.packedGroup 6 0x46061fb8448839b1d5c0e648038bd6200c1ae437581ea43b47d687690eda1c6c3c9837506012d1689583f708921eac41b8e19168a316451c908b20d240146258c3381e219747b54b61a2560fdc22487ab106e38640908c330572465c5c78b611f361bb41008b7f0cba165c83d4c33968a316451c90bb18651e0e2c6842b0f051d063a08b8a80533e8401447839c3220dc3c145eb86ba17ac1b0517f886e0e628b9c59f22fd45ae03581b29faf10dc7eb50b9865642e260acbf9182a305c1fd825f1c3646028aece191f790f8e3b783e2a1e70b5438d500786be179c88c4fef8ed61d5c0e44f8580e22f2a3a0c0f521e6465c5e4874100e204a26ddd0f3171a345c5e590ed01ea01c47c28128996320dc84e4b1184ae0e62376c4290f221bb2014cb0d1a2615fc0148c551c0e45ca3c4c63f09b5097e20f8448805346a401283391622097c66d8c3b17f2101c06182b9215e1e246dd915d07ca00a407880f50fb62daa014ccdb0ec21d140908029025245548ca425f9a2631548038409235245cc06182b919620cac8ae425d84be09747f75007a2d6344a3c4c4030eb61e240f9900705b14576201835f06c208b40a5915ca2d7315420491a9080e45cc06182b9215e1d6c3b0878d05b208b41af831d06561e7c37f91a299630ae40618403215e1d6c3b0878d05b21edc1168cb106be10848b5515da2ba07ca803c14b200d423602d80a09d3b011c77c4b11962233626ddc31d06561e7c2108c9c962346a42048b1118aa45cc20182b91f6a3a7418e832b1a260ae413184210f3d2c4637f840918aa36ec5884e9d8186100c3c4816b21192c468d4802521e645cc20182b91f6a0c741958e9d0572100c3cf871b0eb61da48578b109d3b345c74e8b8f232e1d6a8dcce33089146568ca8a64a36f3ba40038ef8a36b10fc2d082152367168433d90d11052139248ec0f106d7167416fc67b09d500a621482b90eb61d843a387630f221e7c3a2878d0f5a0c14180822302520b7c16c86670cca013c14485d5005208f43b98e2704d20c9c1b5891d0e2546c67198e2ca35f01c45d151ad8b3e13aa708c4311c2146a68b986b5161a443468951a3884210a465b519d8b3e38a28cbce191f7643b465b51858ec62102886d10d215d45768ae82d8a2e7009460951158862394287ec26317e5376e14a8dda85c70b8c5c650f98186462a879c42708522e3a873d0d907e12c3e60a80c3161d0dce5e58b9d15622c9c20282b906e642ba6ddc43108a519c63389172851f0a3c6dd9115052234ba86dc0c3156132d665a914d196e2d843ad84291c3243b21b9c3730eb541f61478d2f1b3e0a446dd501582ee07327d8c60323511d563aa81d09e1b32745d98c3b21f243f471780f504f62dac785c1930ff93b2e116919c9d5f1a2c1408310998b02bc66c4a11a30a336211cc58d08560cac1cc8dcf02c71b140bb8f0c804b08e40128163085e336240ac67f0629058e11c802502c610cc66c42999b7a1ff2146c4071c69058e11c8cd9004a113c3828025085a058c739843107da103c090828d04820bbc350869d056a2054274428d804a10b40b1843121b60a620b1c02507da103c382816304820bbc35082ae82c71c140128431085a105c1f68d13081e28446198bad16c232dc07a90ed0ed21db43a387451d5e33140b182031b4a367405d828d025133165d683ed081e295c0388cc502513abe5738cc520fd39ee327863d8c7a1722662c0bb20f928465e48e2f18a9205602d90f28f8310ac2c68f0b200900960129196838f048403a9155198900960e38eaf1d96089c01282c5081e1f048d185bd0c1a439c7d882ed06a6080a0e3d0151d5e0f1c1e48ecb004a0b1468981212346184430682791cf2071c0788f3b179220545088e7b1511468e0128eaf07760f1c76582c522223c4c33f8704a1cf056c7b250159cea00920e3c40f1a46071a73dc42b20d21da473d8b0c9e271a3479d861122213b2e0128e5f0cfe009472f868d0e09385e2158e169cf7101c73d41c7838e0282757cf4d0049373e1958396804b08e48d1802519b2359e1e483c7077609ec8078069231e32cc54290e7171605f46b340258472009466c4d2780e2349c02e805b0421349e12c8d3e804b468c1dd83c70792009469380c19d5e03046198a391b9e2d12060cecb00b635ac06080f51c5e2d82757c05d00c646ba693c40f07760f1c1e481211e26405469382ed1d5e43da693c1211dd2348c8d68ba3186628e45a2807102fa349a80ac3c9078e0eec78981210492028480a8ecb9d96286c5d68dcf164d3c4e0908f13035a028400c811f235f40548d6cecb018235aa012c0250b3e35ca765ce2f102a295a6b9c21500c6085a3e0c40f02da039c101423f8142348c01e8202804b3b8c6b991a3078e0eec1e480251b3a34b46c98289179100961688339024202a405084910016009402081b3090636746c98da71b523b2c2ec87c10eea08fa8d5c577042935ce8d18121078e0f2412480a11ae6405217fcd9d1ad60bfc6d850159746205451c4d738242468c1e383c9049202841dd8d2d179238bc0388a569ae33ca41084d238076028214cc25704fa405413d900f0c1201a469190e70531348e5d680c11ace44541b88d728533348c88a82991ae13af675e862b2353181437d51a79d5e3ba4179519f8906467a8d2c3ef05d9) (ReplayFast.packedGroup 6 0x407619f82d886af09b47c4831507de0d5a806c43504da0f04806876f1082427480286c50cba4072806c3c108561634057820b01e205dc7ddcfbb1f113f4674b8e1f0f5a15c48b34fcb841205dc811909b0dea44d27ddc3ef21351d7e33f9032839b07343af4f4780863d1a662c40719893eae05d87889e1b0cc484d430b89fe13f419b407b861601ea1f0c75b0ec21e7c3c683e106760b623a6c1950e993b7e21286cb1dbe3e6a777c14d02a21c7a397c5e30e5d1e0e70c88370f060fbc5fc4eaf858a2b9c41d876917f116ee2ee862b0b761b0a747c6930dd1396631f84d89c6b195c26d4cc58e8e388471a83491c5932c63049100993b1eb460bc419088d2b9e203857f0e8e38845734bf988563a3a5f9c03d02e92ce621190b495cf41fc72c86e88bdb1d1c0fa404b809617b252bc5dd0d8527ee41987631f4d247e00580130141246e022804306b91dfe3658cfe8d130494696468399621eaa25ac3f705b50b36341868884c7069440f4239803a003c07741c78b1a10ac105415b8856425a057c42b20d100a630e8485099500860148e75004100961b9803f06b90086689802114ae1c3a010ca570efe0ce40908021077e0ef401286eb096a098a012ca570e11008652b80290efe10d41958339024202bc01286eb0cfa45540ad826d21360e641898a3913f61b641f482cd035e3bbc01085eb2195056e09080a91422056a012ca5700521dfc21a832b004a34547d081c716722dac8ad84051029071e0e38783080a1d6c3d590af04be2bc20e3cbf9182e0fec20e84490f061eaa057ca5700521dfc21a832b015e247c48d8b6b047219f40e3826d21360e64189818f0da61b5c1f482cd047a17240b385ea838f02bc19c82390dd600a40128bf91766458c0e38af10186462c078859d1acd08e60578029086a0cac0128cdd15ce2bc4208916104da08e2573c0af19ba00945fc8029086a0cac85787830eb5295e7c7877e84c7098c8b8477f9f421dfc66283a3004a295c5f98c9d15ce453252bccc50efe0e8c0128c1314ae2dac8ad8ae7a20e1d7484c4a5799b2108c84c87ad0e8e442a40ac75d04bd1dfe0148cc50efe3b8c382477f878e0f242048029004a04846098eaf14ae34b43bf823f00be016c40a477f94ae34b40908ae70efe3e2a757c3c9078e2e2c5e48a85024205f40388d7f230634b2662ccc51d5e3c327c2d13d19b13c368a88cd882b7056c6974cc59d5e3312771c68d228d3b262238e1b21753abe0148dbb88123b426b3c67f09d5358e08e84e69a4f168408e8d238d1a13aa66dc2cb01ae02e265ac5e10bba0d8a5eec48317b930567b884d897bb165c82b4bc7823a20525bfc18102fa2dfa5dcc65d01e20c525d6d00d062917062e085b90dc12e762b084fb168b11ac28e4b0f8c221b82564c7f10de10d5e37a835694e30b2c05c4a398452089c18949fb84ea3fc40318314847b3cf411e491d8b321bea3a0c411219a05c440145f99fa20dea1bbd005085616347d5437386ba17ac128435786120e62060c0c11df10d4e27d856108d6146a1a7c5db0c560bf62dc865a85c706940cf8022816f02dc0348310847b0c548238275004505b6212858d213a0ddc10540c1808601141b140b79d5e0c5a014c0250052048405b83bb077a0efc19583390e121bac21c82631a5a02a425a80c118ae10441f8823f0022017c02d82cf0d020bfa060c1210efe2c3c6a940b785c61c3c01480b706e61044060820302da0d4c1ab82e31ac61bac19c82fd1aa636cc6c982850bae00bc62a823d0eea200433d8db1069e0dd60938d2c869f0a143488121053e0aac6ce834f1b5a17e402d861b0922028a1b9c02505c602dc48e8d6301821bac01483391aa635ac58784b5236a04842ce867b09ca019c093811f1a5a002405142e3818239a405b8433004a00a41e387410182354c1e48b0f1ace43f417187df01e20dd471790db16890b8e6a98b0f21fa0b8c2118d5318aa048c71783728e831bfc05b437598ae2f74564837521f10306060870f005202dc06087410b4210fc10a8d130dd60ce425a91b28e830484405434f8cf60bfa17ec12104c634b486e80a9096a0bf2131cbad096a056e5388bb91435030605b843300520f1c1e48409004a392c1318e4d01ae07fc0ad834f07e20b3c2e185b9004609f48be80c084c702dc21986ff00520f1c1e4802502421dfc6968b9d175a0dd44fd82631ace429c7178bc686eb46bc51c40b7816e102438440b786ea1c2203dc0b700f50dd61ba802500520f241e387411aa6080460a8b9d018627ee4fd80711561305621881211a5a3b8c7648f6e8e8300943a08c13018639a4586437586ea1c225d6cf85150d1dfe691803b002203ba1bac0bb06ea1dfc7b2816d02b610c4725917c973b28a40388b9c94af295c0388bac8eff009401480bb06ea465c1e3877e96c33b8c02e8d22968b10c45f98b9d231e38ba3bfcd2718250dd6012802907461d046b183752256112c60a87ab0f5a0fdc5a28b611c321d1c15c8cb50efe3eec8ad437598762fe466d8c9d19ba2dac8d182b9080a0dd26b1c029015e0f2c7864741804a00a41e483c718aa304c54282b91b7610143a04d3f9f964602693c431024231545868a8519662f248c780c300e209646938d631a4634fa8cbc029079233128cac5030af138de208816d1c6d45f62cf8e4122f9)) (q (ReplayFast.packedGroup 6 0x46c17b81151e7610f42ce867b147206fc74f86111d1a444419584e50b3a19ec8308d35099e11cc77d8fc5004506fe33d859d09ca1bfc01587bb02360bdc33d86a3087a397c18986391eee3cec2ce90610dee483c41481bf02d636127bbc46b099d1bde2f390ad0ded0bde21e859d0cf61bfc3508fb105ee0a0486f912d0bee139217bc67b0b3a0bdc2724b618d7e43a217bc59d0cf6418421e8fb1147240b472f8b6106260fa41f78f3b1eee05ac71581e705ee0d927bbc67b087a0c4c2ce8fb11ea6483c31683d50d82448a7a9c67b087a0c4c1f483ef1cbe40b451c859d1f624184310912d0b920f5435f911896c317847bb8f710b9205cc35f85208f7700ac33d859d08e21eec40584e51d5a179426d8d352252195c12880279b2636b46ce8db11aa6009c69647bb80561a8440584da88e30024003811e809f3d4c4ba402b887e167410b867b00561674272867b00631674868843f0061009e0278026806320a410a402b8cf6046408e8fa50b3a4184868843f0d2200ac238803122f240ec71480972336171c2df86e080630284239803f16c200c2238c02b0cf6167425e84e4805710fc2ce82150232044c33d90d10dfe00ac3dd84cb099a144c23884730ada158428a8fb707aa06cc1b1832d23f93ede862819f1d260d8a3ddc02b0b3a19ec83090d1087e1eec2b68e29099e3edc23985c722851eee241802b087e16747d08215023219ec86886ff0f763edc2d983d503660cbc35f800b02be0d8c8fec361081e09423ddc67b21a2183c369859d0cf6418435185d31d5a413c0068ef88ba7103c8fe402b8b3a19ec08c811d1f4a1a84272843f0b3a085424881190cf643442418081097200ac7db86bf0a4205ac0af81b2805710fc2ce90c51b5e34b46d58d9d1b4e36942e9802b00fb118c3dd807ca1cb103c872521783de07b40ab81b6a42b027409a511f8086447a909d20f1ce53f3e11382ac9f4b16747e78f5508721bea6e9c40f1f49150e79b860f0a86374a8fec4391c9643ea8adc03d223e029a86ac3a3088d36865b791fd1651366621c86d322b534d669a8d989a930fe41fb83fb158134866a48d209b0b079c0df4d498246049468f4d219a92049c6904d35a1be01b2344c6891ad529562c382e104151b3686586fa86a30d4486a41bf81520f5436692111b9636146d08d351b7212bc1b681bf14a9484650e855d17791bde03386f70c1e482c368848ea41f19ec2ce90df0872123c36b86faa1df43bc69640319b3a369c75a8d531b5a17cc018512f8ca644ba30bcdb51b3a36cc6d68d7f06f2185a906c0670c1e150c247520b8b9228e476645438a863cda904c48f09c944b633d84391472167437d90610d4640b48965207850e364a902c0f511e9480e2ce86af20f5445e725911707e138ce719844aa17f195c85f51b987f646e43344c2fa0b247d42138423185d48060718200a3ff30142ae8a2ca3fb0eac5b151f788360fdc15c91f7230147ee832820ca3f3109c82c51f78f3e1eaa887c41b1d2e460459f4fb7a33e443c2724bb188423eda5d5cbab17622c942c5842307b547d62c3841d07b547ce53f855714e947c62ac8cd2a3df043410951ed821a40f23ccc4270f3147ae07284daa3d3026409a51e7886e421a8f2c41f083a2e3a8f1c10d0fbd4786213908aa2e301a42a54635880e1d1c710907f0c6a02ec8b850858b3e10c484247999c321e643cf820705f60dea72bce570dd127ee2bf89fb1c75477e18f91bea2373c1c7c6820294f729ec88d437f88460dfa8eec5db1cc1476e1fd8e1ea3b33a7c1c74ecda3163b342e45075a3a641d25bfcd9f06f2360253dcb7f14f53d8e00c83311ec53a560738161040539ae1c681a122e639ac74a51d783ae08528eac91f232500fe01f80a0a3a70064009811e9d9b3b3400e811ea3a308ac00f8015035e0e828e7c2af055a027c31443378d620cda8e3c161238d3c360c78f0c8fe31fc47cd43e187d6200a19ec3e1067a07e2858c41321613abe205842f1d5d47361d88cd8a1db10a48764783886a1e0a8e5cffd1e0e3bf426e4fef9fde082a8e4c22f1b25471e07481fca38b06a410c51c387ea11228e0c3fb0dd13c2e6de8f0b00453b063078ec0978f09b45e346ad8b3e1ab483b437f8ed61e6c1bf51bf85720ff438d50bd8cae42f21bfc31f07520dfa0b1c43504da10ac2c6909b02c60e62372ce210dca46f63c5871b06820b6a86ece610c6e4372588c7690eda1c6c3c9831d16220c028ddc59f235f392c7268e4322f9458e1d990ff1f4d090e1219162a3530e9483251a384da0f148415197998a1da28c7c1470af1463633d90d0a317006c00a811ea3071d3c0c551718c7e0bc278bc6d91e2d458e07582eca16b336485a8cb29d9310ac764515b86660e628aac26d086a385a8a8c26d086a397a564c41f1591141628286b2a26b44d4378514d8afe44f23bfc77f19650cd619a83f097f3386441b8bf89fd310b47f451478906133289ac407226944f61d983931f4d44d641d88430f6b33143da510b844a089c15750fd848603ac17850dd8b5e1a3a729c4311ca53b7e0c08edea1b70cc41cd50b5874a322265bc419083e32da84bc6d91e750c6e70c8837015e4014078831aa0d3162c681431b8cba0c6a82bc14f1aed408e21c918c8e43189c235856d099d0cf61a2833d0e420b621f0c3fd07c1) (ReplayFast.packedGroup 6 0x1a7c2744f198b2e152a76ec1ed069a0cb4274806b0e4e3dac7c79216836f0cac0db4ed580d6123a73dc011000e03ba5f8cbf11b462fda31ec22b0c7939ae549855d19f5273e7b5848e8c7b0fbc197863c86ab0d544b78559139d37ce7b884d49a8f1c9c1e48d45865a13a46a1cdab0d122c7c241804e9a7f17241648e7a932734fc6a18d451a8d25c620181f48ce73f243f2434d8b3e0cb401385a30699138e753844a869b085c2188708865b0cb433f86770ce6138c1a6869d09aa11d476686ad89fa15e21a6c971081e1c9c21884530e4e10c408c8113065a1a744b8840f1aea138c33b80270776085426a8475208a1ab423b907722ea0d347358ed4931f4014378898f0842264a6bac2251ae925c6196869d12e12ff626684cb0a2a144c22e847322ea0d824b8cfa101810d562ae8970865b0d542d18bfd004e1c247a68bfd0cae2ff42d1840f065a0d548d3806309aa136c83d846b0b2e37cc2b7851503c937ce7158df29d4b384462391f916f12ff65fe83551d3f009c2d18dbb0e112ff67d0832d06aa03c401385a3236e43bc75687091f1e1b8c83a802b163e2ff274ec57b0afa262a708c57b0afa2bfa5fecbfd1bef15ec4ecc99b13b227046d189e897fb14344cc4621880e2ff2196c3551c221c9a0afc00b065a057c1b944bf882243321aac4bf1ec20d542d180270e4e0f2422783bb078e12fc6fb86a31f42194c32686211d1b1b8c2b746219d5a11ac2b091b7047200a436f911124160fbc3104df79eee1b8c6f94df5809e451c58f44bf8e4e0f1c1e485a30d4237d426a8081097e165c2b74df589aa020423585971be70d6c6d54b1f963e27422a0c4ff0ded0d5601385a306aa14161e48708869b092c1a642919a5a36b41488d9c86ab168c01385410e120f1c32b8df2869b103c089822504920d341aa81a11b7a454c36f85048a83167c2d18727089e0eec10a8df51bee15bc2a084e49bef167c10a8fa1023215840d9800b1df23ab26fac727077604741e3900f1bea1a847bb81be9beb1c9c1e38df38b3e02043514da19f721f9a6c2c3f903ed34fe69f8df5092e37da6bac22905dd351624a8d449a7f12842558df284bf0fec12f49718aae25c269acab7015e2a5a65ac42b20b117762ee85e106bd0e062128edd070130be70d91809757107c8dc4b61885a10bc7394ab5974a47e45964a5f804e1c224d8c5851d49141628285c88e4f009c31cc5a30e11150e208917506c20d7c112914a8a1b161c82c85a50856108c3f28caf22ba297a013c59d0cf6009c275450982ee2952123c173048e417455a40c189aa3a7426d4027804e19ec2ce80c10212040c83084e50a1214340958b608a1b19ec2ce850909ca418409b80df0dc626c42bc450989ca418404e8627090a1a8c2bc84fd209e089411382b086fb07dc83f840323fd03060138fa10cf6167428684e500ce03041be85090e4e3cea284c67b0b3a139423ed07b09ae141c79b437d8b3a19ec83084e50c4e3ab489786a31016193421e8f3b14723b02060c67b0b3a139403390d106fa14242a1847d1d5a3d841de80c08c2f08947e7450d8cf6167431c84e500ce483c28691b52405143633d859d09ca019c31c920f004e1bac34884db09ae48343508efb0a1a3a8c37d90d10dc6484c1f583e520ea0d941b082a50c2d2c7e2ae8974956b05cc3cec247009918e60138fa10cf6189c7b08ead1df20f7601d8f76804f19ec2ce84eb004e040c084859d0cf641841ee86e309ca15e42478b6109fe16fc260c0df0045020626a808109c90f7631c802707ba04ac26084d68def0cb43ce43dd9f42009c08686ff0c7215842aa867b021e1bdc081810901e204dc65a86a320d63ad41ee85d38af615f455a43dd8c7e02ec2ce867b20c20f7420785d301ba0b9c6178bab222e3684595841720990f7669a83dd163e47d42138b9e963f2c7c59291f7164134d682c8b1f164a34fc5904cb58c7219ec2ce90708c7319ec2ce84e50c72009c084867b020616748308cb50dc6037c79b89b19362123a65ac0270cf618e408481030b3a41845b0c6e309ae3cdc2478477136313fc78c47bb8bce3dfa31cc67b0b3a1394013863902563ab231cc6391eed14362868f368c731a8404084d485c3161c17082088c2310742244471935e2ce44d841bf9b5636b46968d9d05224842013c02706d500ae0b581e4804f06fc015867b0b3a009c23890811e7511c623884e5097644a2013c59d0cf641840df8027087a3cec08d8a390f761a8c31c861105021b4c82746399472418418983ef07d218e4272850b0a1243c476047bb8cf6046c79d859d08fa1392310c6bf1da9009e33d86210dee00ac238859d20f6009c35185e71ec2094230bcdad1a5a12bc30b46218c4206fa37bc0651f4918862ce867b09ca19ec2ce80670c0e12e4371920886b747cc2ac855d19d906fe3dd811b037e2d8479d86ff005619ec31086a106b6440c74681e91aea00fc6d28a1d1b5a0a546c9435b887a28e479d859d1cbe0c4c1f783e90c7213942ce90610dee0d6c7604b6182d605cc05046218cf610f451c811502363cec2ce90610d4640b47d8862122060a0489690cb22b632d2310c43d0b3a19ec3518fb1205a28e408a811b20c2397c18987d107de0fa469a86211ea62d849054d358c5a456c1adc6c106c90bde7b8851d06b6146a0dfc02b0f76)))) (q (q (q (ReplayFast.packedGroup 6 0x3d026f4c32b077610b41cb4dcd8852137a6cbcdcd1b720d1c6cb4dc58b0a3d6a298c5311bd50a76218829c902710bc761473f90261cfc07e44a39b8a128c22f845d1b8a12646e04dc588ba37a46e2435788720d5a6e2c45f1b8937a62498de89ccf10ec10b4e5b8b22418272cc5910af1391e22f845d1c8e370424d8dc29c8f124c2528dc69c2b16f42da86289be737cc1464dfd8656103c7f24df78b1637f26fac22104461c6a4e7c45f0b3e0434273485990b2169249ac41f088d23063a38e2120fe273c83348598b0a160c2c3858108be23044a284e509ce19ec086893509e621626f9ce5b20cd37b633d84e49b971ad46e4c14b22c9363622e904509ae18fc6c3c0bb1047456483345319bda14c46c6461b870e208a2e7c5cf0c35360e20286470af61ba26a3c40d214112b62568dcb09363712294c5291b0614b46e445298a5614a46c344ad895a12646e34d359b5a0a546d24bfd880e391c8334bb78b461c125d2c6931e55202640486a520dd16b677785ac8c33117c76045cb8b9618625cfc6930c660b5c3254b61807a41b2366c4350d992c862ca843104290ee61dc8f1e956f195c8f54ab580b6028a538d1411c0119b620f85892036097a234c66d1cce11a24ecc17d0846295217ac40f04820bd24e7c0bb1cb1264e1468ec5041525e67d38ec52115246e18f8ede8ff739443a6c4330e091c9e19583bf1f691ace20587d68d0b0fec3238fd5230119ce343859d09c918f615c8ee11fc518861ff81f48c3f273c27445d3885226c2015c02b0e4d151e1e1874c8a230f14864450d87f21882269c42321d513361e28f0c88cf056477940338066414a0d3c3ff034d115608a8a7087b71a14816434d80c6151a197c0630ff50a3e22a8466810301ac805402b81023fd40154247917a156443441bf87f20d32040c5a314be00ac09b80e5065e0a3c350869f048e0f1c0df90b701020d6a197c02b048e0f1c1dd8135026e0a3c350869f01e202ec84281bf004e0cbc040c59701010cbe197861f0fce14343a38b3d1a8a2a9a147c247078e0eec0158135021e403c0788137210a06fc013828f0d4613846f98eb50ba61442147d06b1d6a174c1ed84d3051d0df60868134848f091c01580e516410a3e2aa84cf2421091e123869f051e0acc35980270b461c247c78f5e851f091c33f869f0cba06fc0158027051e04dc09a80bb01e2043427087e120fa038c4bc89d90ba618f42d286730aaa1bc4266883b10821d1c3b7837d1a6919ce20f8429173d18f65db8bd5174a2adc83f875d1d2d137e2c286730b490a3e123867f0d3e06fc0158027210a04d47c780f109c21f8414784df0a230f6c2aa84cd2421137e7fa85d286e729e42ab8a82848f1c9c01584090d66137c3508247026e114c1f58b6112360acc1b990070a223cda123c4df0d4200ac359810f01e2421412381bf099a04dc2698ff509ca165c1ad89931d49137e35986a30c7a137c55a862701012ad601586a30c7a181c359810910071b8c24746f794561564606463d80561acc0818109210a10240df84db09aa411427280470aee165c7c7917503621bdc749835f0a320d7230fc57b0afa2bac58e8b091b462aa21f0c4050dcd091e2d1802b037e1acc12383e114be1a8415981030212043c204861f1f1e39ca1f0c727048e1a8401586b3020604240df85a30812187c26f850b081204dc1f0845287b725e455a8b2908560f6a30fcbfd1d19091e01385a30e1200ac35186b3020604240df85a30812200c30f86170c4e188c2b7859709f6418431e84e51e2a1bdc011891b048d200e20486a31642114c1f585dd2232145c4014d45880607da590c137005527663f287e70fde20dc3a3872b164240145ea907f156d263e3a38d84930f461470049798b0a161c596462188061882359c135005511c61fd9166837f009c2d181bf0e110e4e65286cb19d90d361c981f6837f0f24715840900560f2422983eb026a03c420b9085004e3fd42aa816b0ac607941b0820f02ee1ad40df832f841e1694196c57b0afa2c62107c5850b0e160c5c341bf8fca1f9c70c8e21041e2a9c7168b9480573e84197802b0cfe19740df8555069a0cb401385a30d121c247c78e9d130e26642d287e51c3220dc4c789791d56270a197ce31037e158c01385a30e1200ac33f869d037e15541a6802708120f247c78d45130e1acc19789d90afa101c4cc85a50fca1f9c70c87470a7e3ee4238907f13520c7421390f29a8b0cb434449db81ea47e24c3c5850b0e2672359cdf7065e276420386e910661ea42d2908f0b0a276a309c41d211514fe3a3907f0176103c17983ef1f7114167dc907f07de3852197c987131a260c6d1897a8057009c2d187090c26141401581bf065a009c2d184090776113c2748f4f0d46117c29f8e4b0dc615bc242904f065e1afc3594505804e168c2828612964b107475c4613804e168c384802b0c260acc196840908a62d842744613804e168c384802b065a36ec274861320fa1a244cf4b2196422cac74b8b249a8701b427444b981ea45a2015c1bf065a3d4c78a8d43005612e26a1c0270b46141425cc1bf065a3d4c25c85a31ed615ba0dfc32d037e350c34f86891b5638ac6fa4d43837e3b746a241bf865a350c7bb8f531a8e19fc39383bb078e0f247e681be9a87009c2d18505065a350a7bbc4cd1ea7) (ReplayFast.packedGroup 6 0x252c73a888d06ea0c6c44490290dc61b6c8e84375844a0f041ba8f688637248c1fb841d08861eac18d88a920521b8c4428f7f12810c6e21a822704520c6a446c0bb044e08a444688ad11ba39a421588d521320c6c3d5494b886a089c114868d06250dd62e285b71296442a1b3c8eb06ce0dd469480bb226134a6090800d002a028c69482d7024e34e2694c2251a513da66d78f6785ae364a1bac3670b8a16dc1ba865b0242003400a80a101460e8c313910a86cf0d9c8374d29824e34a21b3c0bb2051029646980a4851f10b42068e4a814b04841b48da500ab089c6ce82251b26089c75a8285001a00541448d2d1ede0d9c05280a11ed23d9c6bf8dab092207746d48da700aa14ac6bb85d9051d234e1138225240e3672446c8d301862232837c8a1018623aa836c67d0df541ae1368e988f0315ec58a4317862e1e0418850618b2e120c273505da0ca082a7f8c32b1fe1416e20e91370971414e21d8ef4a09f05fc2ac8a548ffb04343fe50458876042c108420782ee081a73cc68d1cf140b62ac85a4801f03fc007501b881a08047ea81fea0171b5436885c8a00f15648474ea79d4e16927f2c57d21253f862b8820c9fab2c847e690a49f9f161c25c4eb387f63f542244e3f886246ea6eec4831e31200616280d5022a02e239fc73f0cd51dd61fc875d09451d660e88759088d1a1e70c8dfe8d03107c134c3f52299000640087ff0eea389c759800104d10dc63a38e21051a38fc373436f883e26c2174c6870d021722172c2e505d20fc21b6c37106da377204bcd8f06de3622045c0970116008a7e6c0b30086003a7e4c21707ca08027d2d0ff20693e5e1eb8da49eab053c1d990ff03e518de31b860b0b911d0e094874303ed18461fd86109ea320ec42087470ede08343eec28d0fba41fa711c58d1c453d063ad882b1e213cf62bf81bf1f562ff278ac46f01d2135a788d07f1e173eac8334e238856386441b80af0de203c432e87e28333063c0cc84c0801f003c7114d47801e351a366c00f0d99150e00785429de7003c8724d3f801e34fa771c00f22e93b8600791169da7003c88f4ec9801e452a171c00f05c53b0e0078f0a8587003c1614299801e0a6211ec00f04790b3600782cc9d03003c83b4e7f801e450a733c00f22e5398e0078f3c9b7b003c6de4117801e045a72dc00f1ea1395e00790ca9c8f003c8844e41801e43ea70bc00f21411e0600787808c9f003c3274675801e19d20d0c00f034138560078e7e9bb7003c8274cb5801e3a02401c00f1fc10d36007834c865f003c19745f1801e3b4a2e4c00f0b91008e0078022896f018425b88028b9717c42e547238af616143914c178d3a136a4e7cf55073609ea4b2c8330ec6069a4b0c3a5182d177e2ef85db09a9256e1d68ec892ab176c4a542a38c120a8c8c8494b8d42196a4a2d1bf0f5924f634e90dc8287050c72183e503fd24d62c8868d1d463b8c3f184e50dae1b6408d848e8a7314e410a4933883a0fe42be891da28207da477c3b31efd233677d84d6914f3a5c70d90ec911f10cc48e488787de0fa41ae44c1801e034c26047ed801e036c3f6488180163c42432c3b10895216620f9180909b042c81e473d883e16142bd8fa48c7b15f48498ea70945187e73187e68b870fd41d984468b7b10ec7cb45b587f635ea263c59b1155128e1fc8934801f003c7048ef285c310b4170446187763a6222fc5851fc511762178e5e861f038417642e187763df2145c42b21150a1e39e828b050e376a11cc4290c79007607a905a802f043c18a400f88be11740078017003a026c2b684c8803b117400e823909ad0076007801708ba1184810401791de0c3c22f845d09aa18fc27480f109ca167479f800f233e005c4b0894b12aa131c2aa801d119a15ec202907310b100762aa84a3003a221c1708880894724f44a282e18af632d200ec17f0aaa0b842bd895a802f1a442e185b508ba3f32007c933001e3854723400fa08a003c4268933094615544b0894b1dc20c3c2de8017003a259445389cf0afa187c46680f119690076426863f12c2252c2bd801d10661ea449984a30aaa39042c085a4803b1ba48338405111d003e426800f08ba007407784d6909b39042c0845d09aa18fc7618933094615544b0894b09de213443284050af61c8e39186e89bc310343eb4d63813604da263c6a1098d25861878e5a851737641458de091930f0c7a6430f88ba0c3c26a48ab8216399a452ce5720090c3e34e830e911710748c0430f9e2a0c3a431c41b08910c3e4aa85bd0b861a3c6b185b508be218c2c8904509ce0c3c186865b1f9e222c70b88aa90c7218c279894a90c716f42e1868f1f9219744318d630aaa117c22e810f09ce135c2c880e31296258446488a5085615f426f4d8d813604d2445cf41111522ae4b28d8d11553f3e22e80ed09ad358e22f859f1ac53f3632d84d49f933c543be87049f6f10342294fb582161f7a7d2c3fb1d513dfe3098e1b20a93dde20d85831ebf15647544edd88263b727a0cd8d11993c562ce8e409d7310f475c4f0d9d4e111a779c8a51b1a256a777c42712f13b8622f859d1bd93b7e7d086c29dbb03847244ec388ba038c26b4ec181c612fa75cc67d062d3a96071820286c310241b04e93887e40ea24bc4971a6d3a3604d81ee8ebb1d740fa436186560eec1b04deb87f6)) (q (ReplayFast.packedGroup 6 0xfe410d8faf118a415482e8bfd0f7e1dd40df87ab02ee061c2e88e19106e00dc106909d200a242c05686c90d8e18cc2d6436592ae089c11583a3073a0e640bb838d07ca10dc1b188c51216465c1054363845608947d141d3914225740e984a30f5620dc16b41d3844a255c49b89131f360eb4365883b06c6074c3a390af11d50d8e1d1887b1226217c1d5837511b10b5e49b8f9b12250b4e3d58e19106e1dea01bc227045608941df8dcf07ca3e8a019c033006e0e8c450844b0f5a1d1c1468956806700dc1d1828f044a00cc38787091b26112c3d687471c420b4c16b802712990b5e83f906705ae009c47442d3804e226a019c22b044a052c1b283f3006e0ef41d18339050a364c6d9844b00661eac3d687790e8e388440d88a11b6608946c985d70b8a16fc2db85c711d60b4c6d790670cb61af437e86a50dba36d2169c5d7001a089400d82d705a621bc83f80ef0d7a1dcc353879e806f21cc44285bf0c2e02741128363006e145425b8dab1b5212644974037a21616fc2db86290d4208941428d931b4a36cc6d78da70baa00dc23448858c2e442c147800d002a028c26286271fb61c3a439c22522dd2146006801b01de224c4288f8b11c121c67b48d5f10df3d9c6a947738832106c3b9831111e520b62c38eaa905315ec33447bfa362111a3bdc0af177240123b9c41d083222ca347c67d0625176635082b08623089c114843b062115de2c286f08a87030c0f945198b7e16dc113800d002a0894051862905610de62bd91b886db10fc725407d80fa241448883b310e10a3e147842d0a8614642178431002a007c2bb83c7079206b411388d9118a23f443d825902fa362204bc5d906da025c6c5436d86f20db46ec45d99bce0db46c74577844a0a3c1f2851904560d740a5835f0d6a05c44ab91651141150e147842d122514c615c882c8a330a3c4758433085a255c489851912b914a628385788a331014217890b11fa0ae420b831f0f4e210c7cd86e3126d0a3e14784511c95145e2948530851f0a3c47544a98d261bc2147c45306360a3a232c5bf0b6e18aa147c4650812103446c85c72216295c450890b001a089400d851706ea03bc254885f01860a3a28bc00d003e05d482b887a8953359416b8dd68623042c18844659c96102425484648a2735041448dd8895b0ed443d44a9921608948e488ea88cb236422885c5221625546d743b981de43ba1cfc2290456102c1f8438d844e005400f822b035e45fc0d941d1868a07421bac0990c2d0d6631a8c9c852f1d1c7108f1084cf106420d88f283f7107420f88ce83a716247ad8635107507461a39164823f1c6c14b40a587fe44f203ec07d07520e94439407d90de0eb448340358242003400a801b014a074401a86b500fa150c0e9407d921600d435a826706a6048411280a503a200d4147807d023e099c35a809f002a007c1ac81fb040a06bc1234359898a442a123c5bf044e171c1158397073a10e436d41fb801a006c07782251b2e1df485581fb1c9610dc123428f9a9e0d1c6aa4267824200540e88227045601f400680a3210600d41478eb1033a099c21a83990b7e171c4a586da84cf089435a8d970242462c133835901ea22e445e85570efa230a1acc8f711f2155c3be88fa851f0744113822b00fa048400680150146420c01a82251de2462c13388851189099e6b683471ad101f608f81d10c2d00d60e8811f014a0a3c01a8439086e10d403e4247848e230a03ec12123160f9413386172216124414285c50b7e089c03e4267824216dc00685c70036099c3618d211f4203ba133c00d002a006c0518e0303a703bc6a9407d8c4e12f43478d9d1ad636c41338da8806b0a3c0e8811f050a02940908227001a08ac112801b06d20e641cb837501de353c6a88d5500fa145c2898d4b1aae35342ec80350ee61dec71387bf1e3e11946ac8491105101f60528121001a006c147837501de08a41b4811f03a208ac1138399072e0fc46aa8d51044a353c1428d5b00fa352c1a281c510f606746fd81ef073e0ee46ac407d86b214647828d5703a600dc2ec8d1f095201f21bac5b70b8e3b7a147c01b001a074409080a51ac203bc147838d06ea10e421a918b1ade12b490288b4895b255c4ae88c5114e23f21bac01b001a00542a182251b3636fc114822b06e90e3600d800d002a150c1128d9b1b7e08a4115843706eb0fc40fd8d7d068a242a0e8c11f0b6e171c1de86c303a10d9e256892e83a30484006801b014a047c1de83c1078a354c077887b11d6255c4858923080a07441b3892f0aba156c4a38e71126d0d9e2aa846b0a3615dc27d8f03126e15644a341d1874607441b38daa83a304840068015044a028c49780731a4a052c0fd81d10eae392c3d7841708850d9e2b48561128e24dc2c1857b1d4e112a08fc8d9023e0c6e4698da4823f2364090836900a9029605288eb018602ec18d811f06ea224208fc31b01760d9c05288eb0186048408f87df1ad603d444483758b3a0dd208fcda50872005400d811f1e3616dc112838d21a219ec7308f6886370294090831b040a462c87a488581ea23f218dc8eb018602ec18d83e5086e0804444431b91d6030c05d831b0b3e02ec8378375919a07f218dc2271112233c73488cb116a40a437191d1117a1b1433640a591d6030c1b380a5017616fc11385c7086a) (ReplayFast.packedGroup 6 0xab200fc8d9006600042ca85bf0b6e089c112801f239e01f63bc81ff07ca076c76b401f8066000401b870723c62364000859503f5000601988d9000201f40d680e311b200cc000807d035a007c37e85930b5216dc2e28229044a0c3c32d81fd005f145426c401f845200cc11288d9000201f40d6830f0b8a16dc017865b12aa007a017c07d11b200cc00081ad01c636bc1128d9311b200cc000807d035a04840f88d53045600bc39a823a84570894438401fa21606b401b801f1d820f4200fc1ad044a089c158809d0b7e00541158439003e0e8436c856f091e0d9a00fc015003e437c0d741ad835a164c37e81fb9e0614620d6c1ad006e1c3a03ec00111b200cc03e9091035b0d948c5836a80fb00dc2db85c70e1e0d8c361856b02ca3dd428f4001806600dc38380331f4200cc01b85bf0b6e171c3618957000223144918db503f61b6c69d887b12ba4274421872b0b86242a000c033006e01f41b485b70b8e1b0c6d988c5124607ec1fd8449000223ac01a81ad10bd00061138d9d0bfa08946c985d70d2200cc1688413000235d42e586a11b5906b611287ab0f5a386471080e310de04cc8e080f11fc101f648985bf0b8e1b746da807d0b6e171c36188c51a7625746d1893680fb089c00a801f00fa06b41e88b7e806f3824147403391b217142df85b7044e171c1128033051e34e420580bb1aea18fc44d839f10b610c422782af0d42223476c86f91d9a12dc17f8823120100ce450892311b200dc133800d003e2244019817512160fe41128d931aee0d140a7834b0f7e21fa019c229044a00cc32b8e0e80670fe42d684490f5a388401987090d6a38b4013838c84cf16b44918267006e23642df85b7044e089416b82af06ea473c4508d930e121a7c35083651b6236bc2ea868e85af228416b83a3044a0fe44a3857d12ae06fc5fe83591ece23aa16bc3c51225099e01b88d90b7e16dc113822504ce473c1d183c512460b5c749870885af22841fc84470f5620dc4a382d712a225748f184f310bd099e38481d18b7e171c2d08e931c521b848c6403791b200dc0e8826708321dcc4284267851e099c006801b11ca22544888423084a22d44948fb5062203bc7c5426784ce1a9a0e8c28f006a074435e8853193a185c1b288f5084e478c45a4617851e00d44298617077a105235ec28f006a0744006801f083a1af444488af108e0d9430b83c5077a21a40ba905711611af620d828f006a074447e83118b8a16dc006822500363ed41b2884b01de196c43841d183a2107c0fd86bd0622219a0e8c853125210ac21488b5062223d201bc1d1006e248a0e8c417073d00de20f841b082e00dc22081d112c634fc48041d1914216fc2db85c70456089431a8d930f5a3bcc22581d1121534fe1b2870e9a7308a41128f2f051d34a67558e1b1bf122161fa88849a4b038c2cf810d1f91348607184da915f106c20e88ae9a3f20dc22f4c9d8872392a5ddc58720b52e7e41b8e190b1a2e7c105436388220d8a5dcc57b1d652e7e7ec909c8a9b13ec2af854c8a27089c11285131ba101267b880490a41295e1248ee28e3304e402887108c770144056871889eb18ec34984f494731b8c0364819900e20624a6c5991d211dde1e186de8367002c00381b28bab175411d8777173d252e2028e330dd125062ac84de925f1f9c803491b834e39bc8034907883e161489a404b80961362482c2e30431240e1fc8ea8833b16640ce46698d6a20ac33448fb87f644da0dec3f90f561eb470c87471bfe06f40fa423d886a08f2477c3f511dd23e61d4891a833b067478b48f7887a41b2230c42d08c123ce1f68e5a91d3194486348e187fa46f219ec4030679097610f825c91bb35cc88e423d947208f246ac43d1e25234e7408d3e919f101484a48cb8456399a461c47709ad22f627784f3177522e62cb8d66801f3c6c00787de91670b1485e48ad8af62f42454cf0d0b49229e0729132913f0f94843489b845208ac21983f088e311c43d64893887a0fc21b1c3cb06c50c3e209830e85a70b4c82a46f98df236c2448c5ad0e1d1be644886f90e0d22462e285bf1db12236114822501ca0bb230bc5bf0b6e442c30b809d0c510e7e1cf828e910b10748d48b3890e70fe420e85870892048c70e4365844e08a41b2485b885e0e7a422c3f914e11de60f08ed68d7b107c20d89028d4f244421088f48d1f0fe422487ab0f5a38643a381f70ae215f446188fb0972216a2d6c037124512de448889f0cc622a224cc6630f810e3601b894c86cb10f434742478aae423a10dc87b075a244a01bce7106ca255c01b88a10dfa086c79e841d083223147d7891284370e8c49b8951071a23ac10d890b198a0e943b489131f5e091c46281771bed0e362bf8685214e107420d885f071a231210dc40f04350d961b2887a88d30a5c3d64365914200dc4ab836509320db437e857f12a211a4475840f22c6242a234c57f1f4a11a224cc36d0afe0ecc485840f11d61bf44a890a708d31a1442f841b071b3e6447e4365802a007c0d7887b06ca0e8c1d6824712250d9643d83f9126e3dfc462435f877a41aa10dc22b044a074e1af8dcb06b900de45083f90b7e086c2e386db03a6257420f884512ae24dc2c48365006e21ec34084a317fa1efc3d585d1106e1bc47ad86330d921b1c86740378b12255c2bf8845083e))) (q (q (ReplayFast.packedGroup 6 0xf9481491c701ae11ac34788bf1286168414c82148d1f155c498466988b6116429087a50cd117162a986e31272155c2ac868f0b8a1b343bc468f8af6161449c868f0ab221ac7c085c5116d1a3e22d84591f3e1a3a3bcce6903fa059443a46cd8d9a113c43a46cd81ae03a42aa82991f02380c0b2891707ca46ac5a244ada032038c8e3815509591a4e24280368d1f10ac36645c58b0a15ec2e2407d857201f22a9c553069625642bd85850d1d154e349877089c313842a9477386ca08523b8c939129a257a3acc6fb0cf61c3a39ac8f70e1d12b610083e50e6a08440c984ad05311cd608280ff00191c5e49084f5122d1be670191c707ca08aa370c43104551b7621d811704211b6e35384370422067c1a284ad0b591a9e08290388d270d2c2c1895908b611642bd8f588d1f116c22c8f588d1716848da8f150c2f15e427f82248a2b14543ef45b78af616922d6c03503f9146612b90168a2b041428c4457881a10c48d7434b9292003e007892506961c044af434b9ce224e428a86170b6e115c1a585c91f0224c434788c70b5a21f230bc457114516de22b86170a290d2e73885890b1a22641a588be88af3ecc28a8e710b9224c449c887d0d2616242db88c7164205dc4ac857f08ad18b67118f408a2b003c492445788b6115c28a456580e61d622a6cfb10c5100c63ef84e10061146607f8035203102d62c7854c801f18b44af85930b5218b44af80b508b611644ac800f114615fc28c85651272478c463858b0d4d1466316895f016a1724498855f0a32478c463400f8c5a257c05a85c91262406490083e52122157c0b78519001e231a316c77d0ad61df42e48931016a157c49c85190c9e231c8f389148a3324e443e86930a3102d64ac83fb1ce224e443085c912621b6c2ca82050efa155434586fd12be107c3168589114615ac7d0887d121a01cc05a88f90eb22b2448a814b0cba10dc0fe87e31c8603a411246db8efa157c3be85551272231c28c856b10f91b362fe86bd8a5a4272353c7a51e811a2e2e4893110c213c44a945458b22086408e87e309ce1a2c76a85450af11a4e49c868f8ab621f2327c6eb06d2193a33ac6df1b69028e03080a28a33162c28c87170c250abe0aa82ae8c9f1b7c3658db48c6f42dc31f8d871d5918b62bf841f1c0a0fec22d84590b121e943ad87ab10560a3483f84471d2e1b9c8e080bb069223fc31f88ed1ef2243230ec0bb1d5902d61db83ad0766236c46388a3121a02d448a45158a2a1f4c29946198bb21ba230bc34b114517f622d84590aea1dc410545f781ae03a4030800c8bb318fc85b45d78a5a19b22eac63f1cc9172e8cf86f51e1117262b4877c825f026c09745c7813607aa2e2c45b08b215d42dfc72b04bd0a6e117829a8b6f162c2d6c5190fb21dc4145451988b6115c0bf8532882316748c440b5897e0cac20883bd1c6e42e405a85190586150228cc32b077a38dc7eb800c823f107c15c83f7023d011616283e706620bbc72480450019145622c845b0f41144e21a901e89eb11ac2b69021216e135c27f84fd006e035c045861d099d130626083a9075a31c2260ca4d074a29a225bc0670bed12b61a28e4f017112a62ca82c3042911962cf82250287050c2bc444f881a38fa1cfc8371c3219fc2d58b79015e071c84e80f102ee1b146b384e91ed645dc40b8820871b195c73243758af60d6c2d2436d8f5620dc20f858509522ee21b3c10b062900060008904801f0004007436580023f32045c00101150666000819886c7000431b42e980020ba21acc00120150d360008fd48697000480d434580021fb2197c00109810c6e0008d4686230004366430f8002234a171c0011da50b5e0008ec8859b000430c42c380020b8a157c0011d850a6600082c2851f000414c426780020b3211dc0011d0108ae0008e7e845300048be42278002398a112c0011b79045e00081168437000472b41fb800239020efc0011c2d0746000864e835b000433a41a18002068202ac0011c2900de0008dda806b000465a40338002200a011c0010699007e000832e802b00042e4400d80460006000800d002a0da402a801f00020a142df905f044a16dc316849108ca1a7c0908d93006a36bc6d884c309ea369a00dc6930d2e37c200ac00d006e006c000828507a900362df85b7044e00041128287050a18b4248862b0d3e1a8400d800d002a00cc2898dd11bc6379405084c3024213d46ef4033803621ec0008229044a0edc25689231216383c147401b80020c6c00082850b7e16dc0068229044a006c019801f20be18b470781ad03a203bc01a84c309b107462df85b700020a1400f862d013600d20d6ce31006700dc0198922806f113c1cf4033806600d60008227044a364c6ce82891a5900ce2208001050a0f3c1b4805500020a142df85b7044e089404d862d1d69007e0008225044e3ad2000c1ad003e168c0008033006e077c0fd81d10e120db4208885f006a0f4410d8da483a300cc000801f006e168c38481d10e1d07ee01b85a308260db438441df806600dc491407d885220fa00fc9470066000446c81ad003e01f42ca8ed7044e003400a82250af23c0c28380a30bb213520d6c001113e4804019407d8b2a06b403e8374835b06b41f281ff0ef2089c00a8225055e0ab431381df1dad06b62ca8227044a085476b81db03b2) (ReplayFast.packedGroup 6 0x135a43fccd3003a216e41788558b22214e285877c8a9b176c2a6468b9e9e13fc11346438afe3e9a00ec01d19fd0dd671088e11d6d00fe20991ba803b29fc685803f003a0dd442d85ab13ae214c277857b0d1621bc3d587ad0f1638848e0863f0c8642dc62146438af6470431f84db01761924321882907f6219c2c2885490df3a5c12f8c5290a713bc85f8c0110a62f6a345c68b06d5217e20c8c3090b7342c1ba83fb13ae00fc00e84f309de33ac2cf8f1510a6313408e82191a4e336c27582c31a12197465c8585075a2b22429c41b0bb22ee2410c3b71789202620d8c5286eb0dd466942f581d216b201fc9d710be216c00e8e75189e00744eb83751a16217c404882110a621bc203857b08363a5c0528379177229c43d686b50c7e052c3a38d85017600fc2798c80807f10fc2d08d7305ea0bc401f90ee90df275c2bd8c0d214e381c62648538fbe16844eb8cd1214e2fdc30b80eb118520862798b049013208443f886f1012214a437c4f319a1217e6858375003a217c53189f910de15ec448486f9cea28da42fcd0b06ea275c00e885f11122c1c46b857b19a621bc052841b189d225620d80a4911321fc73a82d10af622244048c531123106c74b8bb90f5a18fc3a390d31b0920262bd9163080e161420f8bab0e7a097c5388bb90f5607142e8883715922e944048dc49113101c8208889111b253c83f48898af61d1c3b287e7106a16942ae8619198521fe5778b0b10fe0fec2bd8e970e7a1eb42ae8e210c322bea42fc85f160e39d4203857b1112030c6698e071eaa009c61348898af62fdc5ed841b014a009c5f2487f9cea2b1a42fc87f1cea15ec42f888918a6381c66b4889a15e1d1c3d687610f1a444c321910d0ba21d6c06184070b0a097c42a8c3890bf101c2bd8bf717b6304420d85851d52157442f487f8af62bbc585841f1d6613bc31f90b715f521f618f8bb086eb0dd467f483f9cd2393477380d705861b721bac83f06e921ee3a3886a86eb342c00e89d706ea1c1243ac5a50f0b0a5c3f34375889e34342c28785160e195c43587470fce18dc1ba486ba1a641fa434c63706b51e1658385850f092156007883708520ae43cf86f10dde0b6411186a90cce0d0486748518afa2c2200eccff003a2144685886917062154435870e90e70eb4870486f804e320a435c67d07f610742c384490f56386410680f1160521a600e870890333cac40c86ba90cf42dc677485f980218dc85b8abb0c7e3e842388be48b7f16fc3f74855803a334a428cd0b1706275c428885507f62eec62748558af630e407a842723e24162428ca63146e212e1fd8bba908721cc499401d99fe007441fc6ff053721544eb401d93ae00745c1829b0e0920862798b05222613bc41f429b94fe0a6c459829b085e3edc20685871a1615ec6868c0d080a3e847738e6903fe010c41087e5105618641ba48219c3220dc5fc877b05963ffc006429b8536342c6868eaf160d0a6e14d8587160e1e1660691131d0618fc85b835a85372c246878c0f207e1d6c3b08e190f0a42ec0578cad01e23e3c806867f062a32145e18257076a01c414d431b95ce1f9a00ec9d7003a342c5c1831b0af613cc07a842710bd0c6e2798c4c803b1bfc53f884b13ae2e0c421842b217e007418d81b1104235fa18dc40d1f1e200c88d845b10ce03d46b5831b00b62142433cc27045e2e82421cb8310862a044fc8a37150643b4423c2970ed1210e5c1820f1a16343442188471c321f941ba8637160d210e7c788430ed21d1c64181a7160d21860768e6486af09b41ab80f11f95217e3e6905890b713cc53e485589e63412429c4f31a1121465e08c0d190601c41178d3c90971bfc6864847a1da42ec6184843a1da313a41fc5d919d520860be8caa803b2f6c60786f7003a2cda254d00f04f601a441341d1840207fc02180b3886e12a40598ef4808b07440224803885a0f047db437f86fe3aaa0e9c40f04820cac0e947f3883e38347f147ed8c6e0d523acc05101ee0a363a3828c8aeb03b4756428d801e101c2bf828d03ee04e40168f7a82db10ac70c883702da1e7a024c24d1f2601220b1c32b077a058a1b6c00f0b1a10ac1fa84490f5620dc37886ef0bea0de45dc836d0d6e1ae43f9445ba236364a22cc36d04bd0b8636282e086971da441d909d038e1b140bb82e0801f003c4a68758801f0d2c49c858312b2003c203834b0afa116c22c85748fb310e436c84cc8ef31f9c3a38e210ef11f4e04c81308aeb15d43d1876510661de23acc75912bd171e2b685c68eb30d2c2c2800f0afa116c22c87a310661d643b289590f7f101c3bcd07f0ee73eac3744771a00a30cc0574759801e0d2c2be845b08b216142ba47178b3e043427544e1a1a213ec2d084e1103d1b3636c88f68d1f11d423b82e907e7185c275400f801e0fcc4a444cd8b3a1d6214ec4310b361dcc14e4203882603841014089812a1334044800c88e311c42e1466989f641845a283651d590fce1f988a28b8b035c074800c8aa7123478c43f392b2154c2e283f310fa15643b845fd8c8e252a1f9c5530b8a3e041f9892b129a424448c88550aae13cc38b43f39c060fcc0b2857b0aaa116c22c86690b0e10742fe87a502ee1eac86a81e88cd3380c1f286692076253446846699c060f943348583117e471c115466982ca15ec2aa86691c06)) (q (ReplayFast.packedGroup 6 0x39cc8b8481b8ca242da29cd0670dd2100456d43358862166c29c4015866a00522f3c2f30bce0bb211fc05d047d203e20083ff15ed1ede33f8bac8d831b043db406b89f6152403585fa901b107c20c8b648d9b166436648098af615f457b466b88ee03ac26c46698ac213ec3348ddc8c47188c7b044ab8cf6467a250c7e70fde1cac33544979c3220dc057917b2009125625084ab092a125a255cdc7095634ca250cdc11b86128469847e189ca1794174477789e62e4233cc77701b200321e5c3cb0cf11306162889281db42c407688cc835706ac2608ca0835713043f041a38356068c00647e194b60ecc63247cf8fc20cac1d046518cb2194400a47778eee00323e5c41f0b851ede23a851a8eef17c405c474f906a1cac308419187ea2582073c19b0321035606a80e68e5b3ec482f419183220032233c19102aa07a2147d03b07d6065c233828e8ce71214339471d8642047a38cc78b07ea106c15c901d237d039e073800c846f08d411b847c8d9f15b45a246bb8e9e0012358c071076a073a347c4351ff112ce16284b28cd70fec6629054871f0e3c3588b0e8a8b17442a2446d998a128a1edc3ff03ed047608e8d0a8457102c72941d58ad616a208ec11d1f6608ac22081d4845733fc0ea83fb04560be44eb846d07b6083c43f84f317720de422484ef0c7e1eac43388370ba2371437886a50bea18cc335880d101e22c43e78221117605b436743db88da0754115870f0e320f6a236ce7504550f6e5dc863f0cfa3cec2ce83db2292359c36b821b09aa046c272846d091d0226311808920a108ae67f8cd3023a275c38786bb13ae1cb4115871d0d1d1cb64eb822b0b4238a4396868f8df21a3a115c57b045621bc3d687471c42470431f8e0910d62c1a38ec41f101108ae1fd843f0b423c74714872d1772112431f87ad0e8e1c74583907f017608ac8d9846f09b11cb620d885e8e3b08ac2098e948d770fec6278bbb17051a3e583857b1c0a30322a2c8071e550e362d086ad0d1d0bbe71d829b9e021eda129c5c51cd107560ea8cd319fe04744eb82531f0213bc58389d7181a444c31f90b719d9094e14d811d20020b142058657071a0bbc075867f1e92094c22e45058dfe083a259c68d11aa117223fc72d0f9511f638e87ca83ab047414d8cd303aa33fc08e89d708fe313c2598b8308fa3032259cf81160d11fe6278e090cae275c5838b831f9e21ec3b441e18e8e14120eaccff13ae12cc0ea847f189e0f0c1e484070dfe078223fcc4f13ae0754259857b0dfe10c44eb8e511b4a34342148c0d0572030c19e8c8283c334342148c0d057240fc3ad879f19560c7c64141d58966151458383c9079a103437f8e690eee20bc6da815503aa07840ee85c5104e0194033845b1afe36ac6968d9d1b520a2424f847e8a8b2c1c25cc4311f6d12ce218840b08a6167c11591d701d643ba23ec3111f9d0a6e14d8cfe86233b1481f425f88ea135208ecd0b14fe007441189d708fa047425c831104be21fc8c088890f55097e608825f11361eaa188c3fb0b261bf460683110f5a1d1c25990af15422c1420e86850d1a15c427580f123b512ce2c9868d0af224d478a868a86231c64224411d803a208c23e83110d76047443f8e0907f611243d587ad052e2c2c7118aa0823b12cc32e8e09058a151408e8f8910360a5c3d6844b04be208240dc3fb16162abc20f83b7159215c42ec8eb28d770074411847d06221aec00e847d0b2a047410c84e7231e45aa35dc3fb1c12206c35d88a31e79206e58588a115411aee20f8419195d1abe2e886bb10361f22259c11d0fc50c46357868d0b263a8c47486d70622196477287e30efa046c25984d48d5f1a342c986af1dc922be1208e0e9143256c572487f883e10745c348558d9e1f3c3e44719883a2e0a25cce7508fb208c00e8719097211f442a8b4310fe0fec22487ab1c461bf462948558dfa314c12f87ad052e050c563447d8b221bf442a8e97116e1eac44d88a108fa16a2450c2b913ae3a5c3d587910b22106c450907b0cba0c1407a8b8291430ae474b87ad08360fec26d84bf0c7e3acc1ba857120b62d5242ac8b7160e050e2ca8855028607fc0fe85c502323bda25cc719104600744638c4f13ae22dc25c88af15422aec32388a08973275c74b87ab0f2238642c8887f18162e0415c80f509720c142b8865d1d6641ec3c448af90fe303474b87ad0f160ae432387b706ea228445748c78e32208c22089d7003a23446268bdb214e2b1c463870691a3208c00e88d108821c1a468c8b7160e231e21f88c58b2a050c42a8d730b8a07f245fc64b100f201c3e3447d88fa2c2a38ccc4f10461c6445bc4691d2d1c667048b06801f003c38c463b801e18ea45ac00f1ea11f7600787dc84bb003c12e4005801e001238fc00f0e3d1c4600787108f8f003c3e347cb801e1f2a458c00f1e4d1f2600787c88e27003c389471d801e1c7238ac00f0e2922be05d84bf16a9228e1d68caa91430fec07a8fd090ff107420d8b42904721fc4118cd2913f3d140d7489b966e388c6084899885e102c1628ea11e99208e00e8b0710461c047a088899706388c6864823a14a1df444c80bb104618fc26a804711123be244cc77d0b2a224629484d688fb2a842c6842b0b22275c56390ed0ede2104378865d09d611f477248898b2a15e430b850701d6) (ReplayFast.packedGroup 6 0x2e1c097821e860b40ac60a412f821a167c8f787fd031a064c273832f09d604bc3fb421f970e3b045c3821f021a46b455f865d083622243d588370aee2c6a181c6371449087e6a48053883604840868053184228ac10f81c58afa161426f8ac90aee07144c340538afa106c10282b9111221143d587ad0f221d1c6c2802d017e2eec029821f8cba46b2029c303060a087c0294bbb82761e7a5c3cbbb170e30aa5ddcb87177626da5e0c57b0afa2b7a5ddcb87083632545dc863f09de42dc63c4bb18e8e2ec2255c4ab02392ec65f58c95215e2b725d6d1571b092e863f38246970f11045bfc5a314be1c3a5b2c657216e33e25b0cc1f207e2c625aace210c312d365488535197910ee1d5843a968f15f420f8e0496872c74611903f13d1206620f857b07f6160c22491b917721eac41b85d10cda1bc43638818966f15f48598a00920715f448148878b0610641fd857b075a221a025c0e50cae012c453424b96c23c120a2c14504960fc21c0c6cb0701217e2b1885e9653038c0994b0f8dae1b4c581c03709b52bbe0cc8683065d2ae63a386428ca347ac35686508dcb10043724aaf8f1a20c471d4a7189b63bb426b45f9831217e426949cf831e436a4b1c41d1d2e1eac3d68e19041a1d641054961883a257e2bf868492bb3eac83f495b9f8247aa1bac3750f59255e4ab8cfe872f273c1cb473b83663c1207dc00702e9014e029873b01f503261f683ef078a0e5a007c00f01910a66047829892b3079404c802492a319fc00b48718202411a341c33102b23f1223ec0f901ee11f2251c68309451bce26c8efd10e10c5e2158e19106e02bc0e380f102ee40cc3798316904b10dc3538211104a04ca3b8ce19106e1dc2302cf071eda04b22eec09b0ada07ba230c3bb065617743158e7d0c0a11823bfc77f1a2920960cf832e8eff1b7c3bf8db488df04dc4a8832e88ab04342cf84eb06c6139a000c10b104a167c10c84eb034a067c273832f0fee115426b846f0001255e2ad8cf0896b12d47d582d88fe3163483447198e8e1c640f947958f2a3bfa3dcc4410c191cce2ce810f1a4518363068c88818f1ccc06347158572222483184b4862f10d418b43a18f720e8207fc0ff0132059c0f240b7858a02da21dc41f0fe102de822884d0876042c0c68193016e00cc3e946fb81060032306d1cd17910dee21c8e991efa183437d40798e2a01e20b3c15702ce003212ec407063e053435b83490d721c6c1bd82c104b9159e3b38b3886fb0b1c7ef42238ace2f720ffc74b02a5068611082230f3d04fe3658a5a81b7100420389f0819f165484387fd021a479c1f28fc903fe036c067813f0342464c1be49538cc622924a8c109205d0dc6203837092970eac52d494588360e9418f894510fd25261d2831f023d251e083868d2151250e08681329273133c30384c8926f04e43ee4935882613021c8c3911c8d07361d481cd1f4d0b3e2bd904e8497092c16748f78af6470240fc7a907290d5e1e083568a6b15642c284250d9614d42b989b08f4f1d6c3b28837106a3a3c80246db8eae1ac229acf9b030214d2161c4290ba61e9c36386c9065107360a781cc83bf1a9c36d80ff03be16b401a83e701b60d141618fc4847b19fc11e43958b0640b21b3c5a111ee19f40858367072a207a124c40b04921f3e1dd8f56849701ec125435788660d5a259cdbb078e12ca125c5c121a10926120840f21720b1c21c832b22a6092c124821b058643443e7881e926724644d948878ab222a2070c0e1077a09047228887058e0b5c04282731fb90ca619487c8807f10dc01f493182fe073a29ac6cb0a6924ae7cd89be8e771c5439d40b7821602dc822491182122442494c42b209d24967cd8b629247421467349218856413c5834919884e413a48bc7ab23012456366870e837b107443941bb87f215f42c3841d037a169445481bb14a9244e7108d8291eb39b46c1426791ea099a488c087026924360878bac9217107c5cb415d82de057408081070019204608385e784de0c5218bc26d10223e220e1c43508260b140708edd1d36179c18b41bd87f2242c0de90550eb6070c343490b9c020fe40de81c520a924164458ab892030fdc54c48ff8076029a47ecb29045e2cf23dbc10f0f6d23d601985e691db42144c448eb8852477a472c6ff163523868cf8b7891b733f42ae8a9491b3157462446558caa438a469cb790aba285230fc4070c3d1836306914e8c3f100454d45519e661c1213ac275147906ee0dd861e855f058415741bd8afa06f21b1c55106c5193e291864e901f0fd4407480d883a2032468c6e3023923361628f8886bf10d41af48c7883a417245dc41b083a2d22458c41b083e10745a648a3883610745a348a18af60fec454489b8afa0fe4454489390761da43b8474b8e960012444c41b230121fe1fb844490f700cc09945b1842e0fb405c43638b620d8a2fdc50d03ed0116162804489c315842fd41a983521b64270486f8fce07867108fc103c11d363318dcc8c63102c3a645f188163fa2176c9e1133640244f442758aba311a138c5f105d9090e2c3837e802b0b14318824304e20054113404584ea01141f8486b8af6276213bc6570e09011619982770089219e13a881290bf01540f748278b32408a3a6c74d08a52086020803d0a390ace15982ad0bc21faa141c5990506))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff61e484091f022b3446887fd048e18dc62347fd8fca1f9c70c8fb916720cac61a4781830608323bac01d169230fc13a8c5d1c622b340298637188e155c3718c4e8307014449b81f482b7161c70c815b1bfe08340df877503061e020ffc02d03fd09d613a8c2a8f0300b431d45b58c7e348213ac01d0b6a28f43c08ff5159a1ff413a863718b91ff63c08ff5159a15f45a48587081227642d28c350ffa1f9a45fc63f23d51e0600f86e30dfe3e3c12f46bf89e6316a2dac01d0b6a30fc51e8ec1169206ec56645b58b46297c00f448991761122226c46b06a6122435f803709a9014e2bd85b4803f316c27989b2803b014c00f801d1856445461f4081a33a097a00ec053003e00748428c3e803b007c6158081089a007c00e453f89e62b2a00eca3d003a1b8c29f8e091366234420487810fce317c5668535186a1ff619583bb1f72317229fc9b30dc63e843c087e70e8e14fc566478189e62b2c8038c4c803b28f42d186e3003a113c62e857b072a1f9c3a38e210ffa2b3229fd03f17bd113622686ff089a007c02980271849113622690850101097e12f8c4e889b007c040844d146230b42bd844f15861b8c61387850729113662e8a3d0af6168c371801d1f420e543f3844d0cae2b3429f83bb04bd11362ac8583159a26cc7418bde84bf1b7c6da8c5f0d9630d2040c01f00a630fa03ec66300f9007e00f90850f01012e02588a7054a3f4a00fc01f136e007c43d88bf003e325c00f88d101021b8c8ce82498dbe36d43658c648103007c5268249003e02047048c9511a2097c3f38e210e8e1ff456e425f872a401c2bd8ade8493007c4db801f149a092400f80810b46232c371801d0b061564226825e9197020445fc053003e1bfc638444d8af60e543f387471c4211343fed07f20ce02ec31f87fc889b13cc56d4081803e11344db887b1c12234464b8a4d0d22156464a808115b921ee2798c8e8f03007c0298c70889b007c12489b7149a325c226855d192a31e431b8adc889b161412f857b0b4a2ec43f3425f95be3a0c5f6424980a6007c2278c7080f70a1c7b6907c80571f7c2d0843f21b201ec22690d0803f00ac00f843f1ca21e020d9c5d31391007e01591e3003d05164a1832f04bd007e0158781028a1f7c0898f1d036609240b9801e8367168421f86e311b90516015878110f625d44f28fa11d3a16843ef8f1d02263e3c21f8d730812168c4c4894d003a06cc0a283951196368243dc02b004e3e8443d88bf09e62a3245fc0270f9121ee015878110f61f5627987d490f700ac2d08781004e1f7c78e81131f1e10fc7d08d730812168c2bd894d003a06cc0a28395119636843df47fd871a13723e4ca8b1456429c4ff47bf89e62c4a3c0c02b004e3afa3bcccd30aae3322015c02b222a18e23b9c64f137d1abe664821f8c6e3392040c4290afa26c426f86c70d92199410f402b80a6020401590851d822bd2015c08100a600aa33bc64f197900ae0158fa115e9194611291ac8ba713cc66f459b9f4227fa015cbb70dc610c47098f8f0b3e00ac8ea82148a8b08ec27244f98d9626fa21dc4f30f02169214ec45f16250806417829d04010fce7cd8a5286ab167c11d87168103014c040892308524214672857d0e2e1b8c32e886909bd087e2c28e83043d0c0e3e487c709f21e5c7ac421f8b0a15f42d287e71c42137c20387230dce37d42a2408181021b8c10f857d0dc60c0c08e908f0fce1d1c71087bf1a390c0e08e855905862a5210fc4290b0a15f408e821f09be174c2d286650cce198c36387e71c42346420387230dce37d4357421f823a15642ab821f06aa18dc4bb421f89e62a3431b8a72810315f402986e30102047410f83f3080e0c0c3bc908e87e7167c6118657053308ec85b84eb09ca12dc351421f88521a442be811d0532101c181908f09be174c39187e70cca199c363821e860715642ab83030cae167c1a2c23b0cd60fca14cc59f047613ac60f86570cd6185a040c11d01020a64201857d0586423c3f387471c421dcc6a242c38ab2155c31b8a788533160c4f48a950ab23a0a09dc4290572100c2be908f09be174c39187e50fce1fbc33286cb0c921e7c3a38df5058604ec0fa40818852167c08e85830572100c2be823b09ca0a64434908f1d06174c39187e50d8a1b2c31f879f139226fc85b831d08620eec0408f5c8533047414c855915210a662c18e8313c9087e7108df50dce174445f41938cba1c5a029c21f18562e1c8f18053043e2e1c2cd8441021a47bc8f687fd031a064c14c91e910f60d14556881d15c22b5c21d8ad28b372e1c029857d07f2106c14c80bb12390a6684383ed0ffa42247ef829885bf168408682de80a7014c8f18b8680a7014c10f8b870836166c692810d0b3e13ac56f8ae113e22b5c32e857b1281166e20d859b1a4a043483084eb15be2b844f88ad50cba15ec2ae84de80a72e1c2cf810d09ce13ac30583f90ca2014a131c10504c5097e5878c1721a1087e5c3812f170e3b0410f8acd043e1b8c1fc857d147a313c80387e70e8e38840fb80bb09b6317431f88f6847719dc356823b006e097a353c099005503fe21b832b207a0efc0ca91990d4e03fa10fcb8723c6087a4a1c19f0a81207e2be86f706b6222431b87b31a16207c54842c7858e02e210fcb87043e03944a149878af6155c30c89f6843f) (ReplayFast.packedGroup 6 0x5cc2bd8851157e2ba457e8405105a1d9c30c48518aba15642aa857b170e13ec31b837110e23292282cf8f009e1bfc19c8275085e05cc12f85050b0e15ec2d287e713b20a5c57645058b0e15ec2d287e5106e38643f389d9085624a45fc81c7015e1dec802909d056e05e4078830906523dac57243298bea388471686a51c42101c8338e2d1bea1e7c2e886330651097e7c7804f0dfe013c45386e30a0a1f7412f4173809e05cc7c78850921b19fc8cf48518dfe214447341739f1e289c0278b19183e1b8c0b98559170d05ce45386e30362150419c8275163215f42178a670cfe05cc4864a998aba33e2533c58713b22bac74189c0944f229c5ca4a0589e613b44e949ed89da29da438c769105920466688da319c51e7609f8a7e8c5724e426781018c56176c85b40b98596040406980b882e721c4408832f001a11dc0b980910f39013e027833904ea1ccc5db465b821e4182027c65b0dc6013c27987cc8cb7168c3878dab1f1e2edc371833904ea168c2b78f3b216e17042d9865a84f33e7418a827911e5071620f81c492d713f401b45ed8bda1f9a1f9c3f314d925764e08d83134504fe29186df1b6a04fc549494380be028247dc4030afa07d2457c30d17124402453c3391cea09d2170c2c3140509d613a8f8f05c11f262bd857d14010b8600e815705c21f2450a887794b6368c54947c98f920b8413a8157003a3fd450a8a5b167238643f2886f90ee229a3e4c2750dfe0b840ab82f7003a3e8450a886f1c321f943e488a70af62cda453c5830a4616943e2c7c515211f2654887c912e921de2bd8a9090df2ce47e7896a90d30424081832f11860032170c15704ea0bdc00e82e0903f16742bc42e1903e0b82428cb4d1a39207e48c857d0af620267d08b1885c33e3c17086ff0fbb2d8c29a8b9685c32e542bd83950fce0b848598297154d0b862bd83950fce38845c88d83167909d600e815704ea0b8450a85231522014c7d087c590d227fa170ca6904eb0b840ab82f7003a15642c187dd083609d40bf8919211606ec2b9857b0eda1dac70c87930e4a1eac299888920f222b47d089430cae090445788a7056e262c27780f51a520c063e2830084eb1f7420d85590b063e8449b83950fce1fbc3a3872b20f2202432b881f04ea2a9a40fcb2b175a2aa2404d10f0fbb2dbc48c8fa110110b860ab82f7003a0b843ee8a691f42285420d8583103e2a442bd83fb1d2e23ec3d690c104161d1c7108df50306261a40fc053120628023eec7dd1c12207c48c81bb0af62c5427984ed131638440728eac903f15642c18937072a1fbc395841b1d2e240c55447dd9c12202448c839516e22a7c5b687e7080e1d1c71081f70dd202ec31f84dd08d613b45b342e182ae160c17b801d1f420b84428841b1a9211243d587ad1c321d1c710886f2182082c07c8185103e21dc4fe87dd1519207e20d8d4908921eb43a3881f0af61a146fa818313d9207e20d85830a46280440f890290df21bc509485193ea299c53584ed0ff718dc53042e19f420b842bd857d126e2024560842705c730bc30942e192320e543f387ef1c421cac8878b6d1666360c5b841578ff61b8c4ae8409003a055c46882e10792281437f8851041e114c68583eb082e2e0c5838fb90ed21f9c105820d0b4a05dc078855503da04cc0f4808301a20b8a12fc851170a2a6455041578ff61b8c4ae8409003a0b841e4811d0dfe3944685820f07d6105c5c1825f160e3ee43b4820b041a05dc078895902ae297a170c2f7003a257437187fb144e2e0c37f8ac3084e161c4288b870b4a1f9c3a38e211e2229540bb8a811a1e27644d882e119592b0e3718a27160d2a665c38874944f2574473c6e3127d1fee17b801d12ba1b8c2d188e70ff62e0c49f885111a203942138a27170e40c482c48e7803a0bdc4ae86e31706239c6828c0d127e21441e48409160e2b0c6854a27927e2c1a473c01d05ee257437188e7170524fe7fa811c91cf2a6408e8121127e302c4738a27181e1dd42ae8637180124fe5c3893e9587100c15c84271c7620ac41888330f3e1e343b1831d119e3b2c0fa493f8afa161c2d287e70e8e388449f8d451e16341a49fc11d024215f4213874d158624fc3ba8d0e970f0d6c31b8d0a958715f42c385a520b21f9c07887471a8a02ec556c59d14e213aa54cc11d1fea2c1455d8b09053613b405d8ead15f5297e09a813301060cba529c98b0df713cc58a408f811e1bea518c36503d9232e4658aa491a7155422688d285370ae414d8d828f030fe42c3841b1112245c3d68e190e8e1e046ff4a2d880e161c82c8a550b4a39bc0c14a05a006234213ac89b074609d24aec6e31d7e0bdc4cd811d1d8221440138d0b07f62c1c686909f102a25748e0499b8dc6334a4a9c2b91ff5250e51681bb158125063718b82926f15ec2be8aa892033aa4481890090a315ec4284923966a38ec5bd491d967e030c4cd48cb9532360c554486f93d6281471d8a168ffb191c20289528eeb15f4213858714aa41642d2805101ee1f9c7108e3b05191a9e2cb901085ef07846154275881e21bc2db425f9ca20fac1e484090d4e45820f0c2750eea0f242048c5d003a2d243fe82f70fae400c7288acd0866078462f889304bd0bde3fe83c9081205ac2ee8c4709da316c37f85ef1ca2097c1f5856309f60d74715809905ed)) (q (ReplayFast.packedGroup 6 0x4bc11c812f1f3620ec4758e75136508e68ce89be842f1e14123407d8df208e42c1812f0ee210c42cf8e75233a085c28f80f10a0a268c4de807d135d08e63bd812f1cea00741ff82390c9e13cc68d4239863e160c4f389b313be08e44d447818aae27423bdc12f0f7e26223b8c5a30e151d9e0128adc8e93106c48147358aae33ca393c7f3180d1b567cd8cbc8c933e6c57445dd9f36382c0c845c7963614263658ae887d71f943f388371c423e6c4ae8cb887c3156450a434b9cea0072188c0b914be041c183c32f1fd6003212fc869036f13fc40f418399d2368c651413b8e4619240584025860e009419c825f02ae160c00e81e1126e060c5ca8aa7080a06dc09d8b6f083607fe39c8ea882770ce4027816b079217745bc855709da04ec5c886ff172d06de2c1873483070ce43a48025860e0cb4012415f89ea277a012c33904be055c0af802503c2109c027816b0a4606e40c181b7077e07fc0dc81b70aae33e458c83110b8e066475641b7884e148c0db81ff880a1b5444487ab0f5a0684710878105ad06de67287711979060e19c825f02ae057c2ab81e1084e013c0b5858303721dec3e2415f809e38c4196804f1c620ce412f81570b0616943f7872b0fce1d1c0f0842714aa06143f2905901f203dc012804f0372057c4448af50a1a060c4b88d45124e07fa0afc4270672013c0dc8abf0a1a060c0fa81f711e207fa012c33904be0784213804f02d6055c291801d1f0210241e483eb0aaa0cb41a5850903d20264041815f036e00921a5c339009e3e0412f815707d60cb42ab840903c2109c0b5858303720d2c39386b50f8a0c4458c898907c21d9c8af47c5983e2afc20386c11c590d2e7c0832d0aae06e41a5831115d226246d184f311ca2c4a188c4270b060c4420189e513a21b0430c434b8aae0d2c3bdcc030d6a435a1f5c04f1f020cb419c804f0792102412f81e1084e05ac52a81770ef625641f584528ef70ce412f81570b0616943f38e2103c2109c4ed804f08123e040dc877b0e4e1ad43e283e113c91f164d5897d109228b23bdc42714aa06244ed89c10ef6213c516477b884e29544ed818913051dc659c8e1b11110c46188915e8e93097c00e8b3c8e8326642798b9109de13d45bc47358e6a1ce62ab8b950c6e2de239ace8313311b0641588331c321d8c36046d58ef218dc57a46d18c6e1de2343c57b083a161c48b81830d0d1b0610581839c3208340d081828d5f10743f7872b23011a968008ebe8ce318dc60145e793ca13cc68c45678dc61de2297c55715f9147e65d84f3138514260f781e50aaa1422282c4f31971088e5f88bfe84432c2c1118b0082b715f4421841d02b608840b640fd908615f420e8587230221143d587ad1c321d1c6ff820d1a8a014409c80c5017e054c07e87390e9112fe2c2841f1201120e2cb889309ce120c66644b391161dc43d544758cfe2382226c1c70c7602ba1eccb3919710d6631b89d086a31764889434b957e307c5fa85671c590ca673a8b3c860f38c402742d78aae0cb458c861915f9097e027825f07922dfa16ac189118d097e02790011d3e3afa0ecc1d91e3905ce2d08734809f05cc013804f067209d471c85a30e1e013c0b98339096609d20b9c04f067209d416285a3176e195c7078709058a10bc1a88dba82e3283c2ab8a0c816316943f28e190fce10ac26f89b1015e071c6fa86330bea1b1c29787c71eb202c43cb404f84be05cc7d087c504be1554027833904ea13ec22686c102e239ac33e85991d461b4436a835911e619c20b8c25f0aaa05cc16a8fa114d235240b842d5809e1bfc12f855502e6229c50a8a9114562a4c2bd840502e20d6c53f86191b4638841a58a5a82e32a442bd88a7142a13ec4498e2106e21b9c4ff86b502e2147a12fc1730672097c16a8fa10f9229a4548887905ae27fa16ac04f0dfe097c0b9833905aa3e843e4830708562a4443c8a2d13fd0c1e3e48a9514da220c50182d7883a28b216ac25f02e60b5c16a887714fd0b565488a930af60b5216bc33904ea0cac1dd82d70af61f2454a900d0e810b5e1dd832b067209d420485870b4a1f943f387831c422a5451783e11f721ad47758a0284bf05cc12f42d5867209d42c385a50fca20dc70c842f17f21dec18483071ed5097e4538a1482e73e8416a825f02e6013c6a485a3114e156419c827505ae161c0dd841d10e62ba458386cd0e110b5e4698b8285ab3e840b9825f0aba1abc57a425f809e0ce413a825f0b0e0b540dd841d07b215ec1fd85b7114227648fa904f14aa1f9c1d183b701e205dc7108df511ee20a423a83291eca336c16b8ff1197e2ebc33e85e688eb17441b784df0bea1a94319885486532ba4194816315650f6612f82d503762022194cae916361b3458342d582e6013c16a802719cd0b5612f8587065215ec2d287e70fca38644ec81730856137c4d881c702f23e84710874706722bd416a8bfa865305cc67242d5865241fc16a906684bf013c01388a7172e289c0b988a70e7a2dba0b9c25f02e609e62ac88e682e73e3c0b9857b0a0a161c2d287e71c421f9470c825f009e0ce413a88a70b4612fc0b886e3127e06c48278fbd0a820f6407885c50dd21b9c31f86b5216e15bc28f852109fa11d40d682788a0b3e3c02788a70a0a009c5cb4505914e1bac3ee894084bf3e3c282855d04be) (ReplayFast.packedGroup 6 0x1b8c14b8ba116d102b62ab813a80f303dc3338665064608da014c00f06d6003c03c8153027a02b404d846b0ada3ab485b80290992034c01b84fd061502b637183f90afa06e40ad8183102a35ec6c280bb09b61f4c31f80ad03b208e460782bda13e1ba20ecc3f9004a2f943438c84815b0fe440a85870aae0764056823907622e6a056c3f9004a31ec34380ac83071b8c2c38d0d0e92155c67d415b8dc600ac4588c5f189e0bdc0ad857d0b0e311c61a82470aae1f9444d84df074619745cf8a3909d104f603c81530dc600ac4588b1b159a2c1c0128abf0b0e0fdc15c88890f561eb470c883703421e7c3c58dff041a40146e2813d0d5212d40c380f70cce199411b8adc82a700ac03c88b1001e065c04ac1530dc6083c5c18b49012a2de20a9c09b08d615b449c8845029642dc4b58b44812b155c3a44079801e47a409a813301062bbc3db400f801e054c03c80950b3a1b8c27581830ef102562aa82d50acd00b661b8ccd0ffa332a007c153012a161c03c8121004a0af42be85a50fce1d1c710800f1a8a0cec05d84db0c7e14e4670400f8b0e15f42d287e70e8e00944718be117ae0f6c3108427005a416452a80f7001d0cee04a8587057a15f42d287e70e8e351405d8aad0242025415e80c500f2339a062c5870afa16943a680c48307026c235856d216e1a6c2674139830618dc2ab8ccd1b46326a062c7e51c32071c3f387470afa100c47d8d45018a04e419bce190856068422642bd80f22bd204ac02b16de01e615e8c1900f202540a982bd1626009419d83f9004a0cdc3718c4d190222243d6871901763ab411043378aaa167427583370e690cee19d86e3189a320411c8d08867715542ab8c8f06760b5604d846b1d5a42dc26480d306c63d3c16a433b99ee08e462242bd82a6025403c82bd067611cc24384ed094618dc4a68c0e89471b8c600448788e615542ab859d09d6300c19bc09b08d60cda239c3f90b0e121c239906118221fcc5ed447387f2161c2768472890f0fe42c385550aae11cc04d846b09923ab424380d3065e13fc16a44738e4e2f6219dc095057a15f444587ad0e8e361405d84ed12c23ab467c42bd957e222c3d68e211b062c620ecc3f903b1088639a8d048427009464741d9918e14b425141538b461ccc38540ad97da18dc5f14095805602545c8802b032e2cf42be80ad0b3a13ac53880bb1b0a1d1c3b287ad106a22246c18b4a815b22c48c086850f562d2c68f8b98812b00ac5c8802b012a04bc056841f00561ccc5cb412f80562cf2056c57d23021a143d687471b0a02ec75684ed16f5025601580ad083e0252056c02b004a2a6c1fa84490f5a388446540958e662aaa03cc1210372009404a82130b0e1074056812f0afa2b2c44e8abd15b60ae44a283f7230232e43d587ad1c321e7c3c58dff041a0c8402880f7096a08d4117833b115a01e404c83c51a5d04be04a8213015a04bc0a940ad883a02b42be822107ea11243d584ed1c3220dc6ff8177057a0764276859d09d6384404d846b0ada0cde85b91dd099d0af68048acc844302b42be857b004a2b7a109c0950056084c55288a31206160c3718b808427025415e802b04260fd419b87ef04421cac4318b2e866f00ac0cb908f09da1b8c5ba86371709088601587ef0e5622245a44213804a084c5984095812a02b4110857d16250886056857d157e02b42be8767083a46043d58e1909da37fc0bb82210e660762110c41d23021eac70c8dff02ee13b441b80b91b8a4014362865d09d63dac7a784e904420c2e2b682d484432bec442822085ab2d142438054844345dc40b8ae283b308845808885013611ac2b68ead15da13242438aee82a7009456d81d917d102b62c385a50fde1cac3f38747083a29548fa81b9111604bc0288025120a237c7008d85005a04e40a980ad0e950256015893700560b5425f8733005602545be863717310ba630e8d8485ab00ac2768b90857b15f40cb42bb80562dba159ce19106e0a3e35e81c6847308e41fc857d083a161c44488150f5621140fb8e19106e06840a8814d017e37fc10686ef0a5a03e435d8f38847325240adc3f90322056c3d5418b874a0b520b6c83700a21bc437785f504721e7c0c5816d06461d4211cc2bb057a1cfa0c5c16d0f3e0c840c5421385ee106c3428b5c83b3161c2be86af0b49065e0158aa6825f0fd46bd4095897e2aaa03ec0bb07b501360268f87092901ee23985211f260132015c07d087e009404a913b1a4e0e3440f86ff0dc200ac185816907e2114403d852103de1cbc01d84dc80f7025403e85a10d5a04bc37f8d27087e009489d881f061600ac1f8845115460e340ec856d0062139401282e9056613542ed807b117a267a04ac6f90dc601f421f85a1004a168c693838d103e1ab427f8415099a1c3c1b5809509aa1b5c01b4113a36a1c3a04ac5c1066e439a03ec12f00fa0254851811c812b01f4097811d0ac613ec0cb8553004a084c08980552086079c0f4828f012a0f3a03ec6f900fa08e43bd850909de19c428f8c048f8b308c31b8c068ef708e43bd8509207e13bc3ad88371f361f1431b919d19491f168ce8cbc8a131dec8ce85230a1219d23bdc239163613bc349ccfb0bbb18dc68e451f8b3e1ab411d84e50d2642da282c5ab003908e611c812f13510d2e4e585dd138108e609789e70696))) (q (q (ReplayFast.packedGroup 6 0x156002807b0dfe00ac5cb8169013200141e68585005600945ad91e92056034c0f682ad04ae019402a885f15de07945c18b6302ee0c7c1c041ed9dfa0bac26a416980f600ac0128b5b0dc605a45cb815f16c61edc41d88eb169105a60cb82ba80f700147c0802b00f607b40b48aa5132e0d445c941ed80f600ac0b4899709de2dda0b4c07b000a3e040158aa71332429c5ca407b80562e44002802b004a0ba404d856d00f60f346fd81ed02d20b6416a82ac85b33bf412a8625099d01ee2b6809b1f0201ec16c8b95239218dc54b42e9805613b45bc407b849a3c1c7c6807a85b32a6c31b8b5c85ab05a40ac8069001a040c90a42bb90d2297a0c1c1831da10a4e01289b684bf13b44cb4239884e0bda0f7ca3103dd08de04d8a311d19088e5de91c918f1060e1f48182843f0acc41542178b0e17b42d241b395c2243c3ba8c928307043c7ce415f972e24945c1415b8dd623920a9c587004a325456e84050b4a1f9c3a38e2103ee1ba405d863f060a3d9a09ec42b20b214b47d6402d8b0a00b209cc3f7111235ec15987aa812b2d741178b2a801f160c4e589c50af6155c2d24005800a003c04a8139139213d42778cc88273025400781b2812b04e40028095027a13d42778c02827b13cc60c4139812a003c4d44095812a04e444587ab1c32161c20e820d01e2168c1b5870e8273025420e800f000a04f42bd86850272222c3d5837900a6386427786b51bfe34ec08e85d702b504e6371841d0af61a142c3811d0272054c2db413d812a001409e8587083a222c3d58e19041a03c441b83f720b6059468e857709e619742778f4f0d9e311c1cf8cf282b7346c27a8cfa82730fdc3f287ef0e56222409c415382be1e0209ec00f13c904e641b90550746279c4958783136502560158005001e1d02016c41f1151003e8488005805a02542be800f000a03c40158139027a1b8c0a9859d0cf613940ad91b71d5a136c2f2864d059a104420b818282b719ec2ce84e500ce06dc79d82270c1e11dc24784d709aa15b41ee864d12a9054e0158005001e025409c813d0dc615f40788bfb02a61da4057815b0c6e33a20a9c747052e40d44e5413d96e218dc09e4139812a15f4007800501e2043c10b85870dc621a40cb81b7025e083482c876902720a5c66a402d812a003c002802b005a2db46708153138e13bc31b8cc682a721a40cb81b70dc6204464f402d812a003c01684f3139613b40a9402d842e001400780950afa043c07e8869032e06dc371822309da00b210bc00f0575060e3bc9058825f10ac2138c4081fb040c084886900aa11ac2b684ff0a3902fe2b681ec812b2bd4007c095001e161c07e8004812b025401580bf001e0fe42be84890f5a1d1c6c28297123902fe0978095001e15f401580bf0f5a1ecc3a387a91b0a40d405d8ead132a1b8c123811c817f02fc0158095001e00140788025042e0644432867f0236060c10f8f3b0b3a2d8c36b86d30db213942478037216d087e20f899d165a2034277851116f9060e2be8182842f0fe42be8991018640d48c08fa50e861d841ef84190f1a0b645a784ef05262d4c2888b22830738144cc40bf8056025400780bf133102560078005012a161c07ec0f1083a083470c87ab083a0fe42244095800a097c07e802b1162060c04a800e83b30c440cbc18f0d05060e00783f9000a00ac087818316762cbc20d84490f5620dc22f8869036e2d020c1c10f07f215f401584890f5a1ecc3a38e210f52361405d8b911b061b8c7568b85048e248a07ec10f0009003e00280f1032e161c20e820d1c321eac4458abe800b00140078bfa805320ec3b487e7051e1692007c02b000a03f41b58b73005215f40078b6f030640d4741875b0e8e13bc70c8837090604741478ce68307003c00289c882a718dc4e240fd800a003c0d9402995ea00160148005108600ac01280fd06d6054c5a0841f10860fe42be844909de1eb459a874705d1054e421857d1c0a3e945a388b1101a2d7c33f903307622cb207ec02b017f210c3bb400582a600a42be800f004a00141b580fd135a268405f8d850dc602ec4eb8ead13562694250824681fb0dac1fc857d004a060c07e40bf8b0e1d6c3a38e19106e1f9c4498dff1b8a02fc2d24183883a0fe422481d90f5a0a5c4f440fd86d626ec20e8d7b08921eac70c8837092e37fc6e28597017f14b44eb4005801e00144d3802909da01464d28637135500160dc800f0052054c07e81830b3a10742c383f90afa35ec422844902a205343d587ad09d638643a38dff041a361402880bf0dea06846da863b000a14b44a29182830700944da8961137103f601280fd135a26844d3858707f21fcc20e857d108a11240a8814d0f561eb419b898e81fb06e401280fd0306076620e858707f215f46bd8845089208e40a8814d0f561eb470c81a10e8e37fc106863b1b09060e2be89e311161eb43a384ed1b0a18744ea40fd8b0e0fe44dd89b50fe603f20a9c02b001e2662014c029032e054c1b5818309e62af20c1c58707ee416c2ce836b09e6348c5654153957e065c014888b0f5a1d1c0a9857b16c1054e0cb800f1636161c1fb841d1d52222c3d58e191bfe20dc6e284b30a5a0472014c989001f003c1b5802b00522dcc0a986e3043e15f43bc85a50fce0a5c672415b99d2333410b8cd682a700a457a413d96ce) (ReplayFast.packedGroup 6 0x1bfc3df429b85b60a6c10586e3023a1bfc3bb839d8af613cc4ed86370e690b6e14d82db0416262216dc20b05b62664371820b023a21743ba83218c6e1e0216dc20b0dfe277a14dc7d504162792106c20d210a0a6c00280f88537001411ac6ff1515083637f80c7000a3fd454580f989e625d2063c00501f2031c51e40f9800a2852063c005004a29340028025055e036c51584270b0e1f2415c8a8b09e6191c6c1829b0dca20ac41888330ed21e7c0d0878d0ec6083419082db01ee03e411a833f0e22188406342af800a2a42112c991137215ec48c41618fca38641ec41558ab224c206ac609073900468588155055e058400880d482c3167c0b08155055e08942d843dd9dfa135417584d6874f1d1c1ed439f89f2279a1c7cfcf01ea109c3ca41af80ba06ba1c0c3f5076211121bec10f11710de633f8951021e350a1b6cce111de32421b1d0b716010d461d9841b11410b7e8f182de85d327f43f989ee85bf42143b882bb85760b7c174835106c63fd42ac85830af616943f28e1901fa31c407e861316b50d8e15d82df0ab2160c1a8857b0b4a1f9c07e829715b90d4615d82df067703f464a431181fa24a45ad42e98a0a0b7e17480e305be10042bd82bb0ab2160c2d287e71c421e2437442e986221bfc1744323954e2464566431185be100415d857b0ab2160c2d287e71c421ba431f8d2105be15ec15d85590b0616943f28e1912360d54182caa705162c6a16fc3110dfe339415d831105be145418242df86220aec16f891b155223bc37f8af685bf0b7c188c2bb123618e4185cff516310c164778b9485d30aec48d835505b32a9c4778af4857704e47fa82bb05ab082c4ff878510dd0b1e7568a7684af107c105804f1a4218fc5dc8a4e8273082c0278139149904ee2bd85830275062e2da8eb28273082c534825702720a3c07183f50b06082c2d18a150316296c21c8b0f09990aee1058a90851f082c4ff8a91142a12844374139841629a409c82f904ae082c549887915220db450a4139841629a41058a3d04ae2a4c1478a91142a15ec09c90bf14550a3e1058a9313fe107c548822310dd095e692825684eb042c59442578416148c12b8fb5021620943ce4257841628f4534820b04ae21ba025c0e50cae012c7b9425987ea1fca12bc9ff0836088c548424f84162852126c0d1003a281a123c41d0afa155c12384a11459088e1ff87e70f6a1fba105c20b044508de710895a84472edc55b800484132dbc2368b94831b096410441058fbe3c74082818d006640aa10fc3cf224d082618f83a70411082e0db82ba8413108c2fc4201881211820f6c59f0c2d0786457900e82db10844a9412f883a04ba0b4c40d0401056e08486a681ff213407f41598b0e1fc20abc2f718510126168804881fb06e402740d1867209d2066c33902ad032e06c82c6818b0ce40f0405581a20df2028c59d0fc100ae1f7838e8007033400180ca800b03f44688051018a0154002804900561bfc601863709e6306a015c02b0b0e031402a857d009200940ac8ead017618dc3e28bed07b61d6c3a382b31d7505662c3857d180e30143c285a5052e20ec3b4828e82a711ac31083db029602ec0ad90d70bc61372028c0c501fa015402480508057031402a802b00922cfc31b8b3481fb012407e8c03018b1b8c0248c0d00aa012412387e7052e307a02ac049000a3e0455f404982a6015406284030afa0124002802502b242dc329863702b6052c10b81f50eb61bfc371811d056634720adc56d21ae2d1427e86c282b3054c06280490c6e179a069c4f313c9031606280051f02056c02480d3080a15ec30c882b106e38640a980051f0242dc31f805516361c8c14788d082a7012407ec0fd1b1903160028f81162603140028f8102a503160028049013615b40628ead079a08dc90a415389e62622062c46b0c5502b66c1821f0189012602a8587000a01240a980ad13a213cc81f8e830eb6056437f8cfb056623420acc6e3044102b602a8153009200140ac81690dfe161c27784030afa279c05688d082d313b427789de82b313bc02489e482a700147c08afd009200147c084ef131101361f48bf8809301542c3800502d215f402483cd013240ac0f691e88093009402491cb0445012602a81690afa00140268587004a0124104824d0ed21f9c2d2824702a605641e186ff0d2206e43db816d0dc632aa0b6c4030242108c18f820d041603c409980bb1a8a1d6c3cf82b902da317a0acc6ff049e0564215842718bd05662aa8587041a082c078817703d2056452f424f885e409c768424d88061d1c7108d451ece1ba20a9c16900aa15f40028f81004a054c2ab82398dc6320a104c025192a47245e84169800a3e0457e8005009a1bfc002816901a601547c0857b07fa161c58d86e3015a2c1a0b4c0051f021d9a026c00500aa161c02683cd013205a42be8137026a07b605d80f11a8a1d6c3a38e190fce08242d28177224101360268cf3009a0094109804923922f3a024cf071f1a0122026c05502d22edc0dc802509da01340f691c9177907b601291ca809b100c2be858718f6360c39982390d81012677e824d049e3db4024804d000e16bc3e14169800a3e0458980051f0213b457e40d3800a3e0458c407b89da2b5202ac055000a3e040158b950c6e2a9a02ac05500562664032c4ef16f1)) (q (ReplayFast.packedGroup 6 0x89e4db884315b9084e00f806b18e1080e2c3820b0242106c4368a4b149e15ec3428bb912c618fc69089f083ff01ac52641c381fa26da0b9c01f1d7d05762c3898912c6279209cc06b136d049e3f3846b1181045607484648023004400240d39c120012063c66915f901ae371811500d6031c200857b01a6145408e83950fce3884374863f071a135208ac6e300d6031c200857b01a604541d981270e660ecc08e84e30729049e2bd88bb209a111c31f87b30f520e54690811c822b15ec00f85a319a62dbc48c80f9187d031e0698115172a14544f284f31a3213bc0638cf8822b01ac00f8ce507ea168c2c388ef037a342c3ec8cbc8217080c0ae81c281f316740db870f1ace0454113811b05e9034e371806b01a603e400f812702162c1c0dd91e31705042e1d9857b0b060aec2ac891b110e0b641ca835116262ba43f78acd0bfa1cac0858abf20f22334559412780d6034c07c857b003e168c08e85830ab2246c44382d9072a0d444c48ae91e3a1fa456684f302ee1d5c0b98b1309de1ac436986d7006e2bf48618ab281f3007c57a891b1335034e035801f0b46034c1968b1912360294685841b0832317448a8cbc80d701ac70480f9024e04e420282df051d04e600f8a68824f03e409c801f11a227fc534886f0fce1fbc662872b089500ae21e867d1cbe00ac79d41238b0615ec10940f981f2007c03585a3058a06dc38786571d7219ac11340f980d607fc00880f90272082c03586e3023a0b44121805909e6316c2778657216e311a02cc583080215ec20d8e9709e61eac3d687b31d6646e475487471c421ae435b82d7108a07dc0d08151029a0d0c05e812702461c6c160864b100a1e1c38987110f4a11ec130852700b1090e2c1857b131226cc20d822304270c842d241ff80d63a1407c813904161b8c08e88bb0802084c0ff8b4910862b320ffc5830af6212c0ff8aa6842726644c4885d048e0d6207cc01f00d630fc07c8e8515e903e600f820b027201ac37189c904262dbc2798cdf0cae03e2109c57b0da2276a09cc06b1522082c069813913ca062c46b8c5c831713bc67c8e8507ea218c3d6874706720cb40a98b188273034c10589e5172a210c7428b1881a7007c672406b800a007c03582af0af6034c3998a69147a106c0c540d3855e00140698a2b0272349c51e4139803e29a42bd841b0d0a3acc545863f01f342dc8da40d3855e10042bd8005003e29a44ba8a150e9e13bc30c8a74818f3c540f6836a80d700144ff806b1cea01ac00f8733000a29a44ba8843142901ae00289ff00d6478c00f80050f9228f44ba8a2b1c0e29a2035c0c70d22007c00289ff067201ac1e881ab1b4901ae0028a8b003e00140698a150b0e03e421c85a3067204e403586f30ca619340b0c21b099901ae00287c9003e0ce420a80bb0bf61d1c3f385a50aaa29fc21c85990db2209c7b1806b065d03e621c801f0b461334063880b161d034e0028a2a803f007c39980d3003e235c07c80d381a60a4c27980d30dfe084a069c0d31cea007a069c0d301f3005400f40d381a613cc06980f911a227942bd839511ea26a2069c0d301f2007c37f89df02c204745c885871e76425c362837f1971058600f86ff02c20e54277857b19ea3ab4346881f01d21a2a0b0c6ff172205fc2ac8583003e1f943f481611c321d5c1ab86b1179d034e07c86ff01a6090a14dc3c11fee3fa2121cd1913be1134589423589e62a2a07cc24301f208d2121c01f000a0056162840b086639e479d868d08ba23a400a91d911a9007e00f81b901a2090c7fa829b06162b7222bc63718ed0c2e64a82390f0a401a14dc30b0536090c7fa84118dc62c1a185c01f06160a6c12186ff210a069c3b2883520ce18fc0a791650d6a10042bd81b9082238ec22b86e323d61bda22bc14f042e13b45c1835316f110462bd8b910822157410b430b8536007c121830b210a053c1ff857d172a085c54c86691a150a6e1219085003e115c1218ff50535115e00f891b04863fd456790850ab2160c5548427123205fc84585730ed616740db872510d214cc23c84e68487090c468444d834e1d9441a84ef082238ec33844118c6e33ca121c01f04860074208844d080215ec22786ff12360e543f38e210dd218fc58990b709e22bf2226c7d5082111163348a9888431ab4339881a8823090c2d0801f003a23441ecc91b08ae2622121c243003e06e406886ff071f21ec4db42438486007c37f85e707b213cc1c743d98dc6047448d82db1c1225ea16dc57b1265090e00f86ff04860b6c1c784f30af626cc4cc891911cd0e3e2bd81b913be316c5c889db06471b8c3e642db8dfe179a121c01f0486034e06984f3135226244b28d828487007c37f8d19053604744ef82db0cba223c41386c51722090c65c42db9832316c1c78b90853715ec106c91b0645007e14d9085041a13cc00f8974841b08d400fc6ff0416007c14d86ff041a44ec551822b05b613cc105913b133e38bc4df42db997238bc5e7429b853628f41ec8ff50536034437f82db082213cc7fa8974882315ec5258973080210421ecc29b147a0a6c06882db01b61f2437f83d909e610465098fcf09de1da45aa8a7287b30b6c14d83d9080b1b8c53f43df93f218dc53743d985aa25d216dca9105370834704829b05b61bfc35f42db841626ca14dc2db0536) (ReplayFast.packedGroup 6 0x48400f8a8f11061dd416182258dc62a0a0bdc0790af6109c013820b01a205ec48c801f030e1b8c58541878af6007c7fa8d210c7e061c23886e319ad061e2bd801f1d6631d20bdc57b084e082c00f8a031fea3484536863f1d6501e6013820b01a201e40bd8187049a0aec11286e31909089615d81a70e8e224c6854187844a061c2be820b01a209647d38c8519223c3c2768c7a84b31d6c3a38837112640246834225830e082c5408a8d1e1e27b20c3c57d1232082c0688a4d0afa00a43a3852304160f6c05d8ead06b615f448c874d151505ee03c80270afa082c068801f02f62a5464c8d0f07fe053c10b866911b505ee2be820b003e2464549407980f2009c0bd82bb044905ee0bd8079004e061c112c6e31611061e0c391e10ede210414e4187841627fa0bdc07902d7007c58d4079804e082c068816b030e038c1268ff5057608942138587217e136c3718c0f036a18fc49d8c850e2a0ecc4638ac923f61c7408f817b00f1093615d820b044f1b8c54042258dc633520c3c02702d6061c10580d1044a089c07185870dc63ab412383f50fe6341a123cc8109da31da0c3c1870dc63fd466a4187830e089e7fa820b01a205fc3e0866306d908962c3820b151a0964101421394fa096452341879fea082c535416b804e007c0b582bb0dc6343a0b5c027041603440b5818683ff1b8c6434187804e038c371818683d7038c7564187803e342475684ed19dd05ae071801f02d6061c64984ed1d5a31f20c3c20b003e23bc5478ead09da29e20b5cff501ef007c67440cb8dc6208a032ca0b12362d42013c065004e23440b58aa70af6160c39c8874807310a42c18e970cda240c40c87ad0d8e1b2429289072092199401c406591a205ac01380cb01ee034c0688e0907c22cf45ad83fd0e4618fc85b8064830b2dbc59e8a1516b60ecc1fb8559005905ae0138b9481ef009c04540cb9332009e0658185004e03dc468857b02d600a4494829713dd05ae17b801f15a2246c52040f785ee007c5678c61147e036e0d3891b0e8e224c627402791a2009c065818501ee05ac7e7876f1082161c21386f10cca03d47d685f50ed2388406886c7030e15ec4ed89290a4a036c3d08039130d061e065818501ee3f3c70c87e5030e401c437418781962c620b5c8d1003e13bc0b5857b13b62464170416b9f9e1da43a3801f02d62d0a0c2c0cb11a203dc0c282f700d631742bd8401005238842778619052e2b120c2c0f7000a23440658587004e109c7e780f50ed21dbc42084ef030a3eb437886c90d8e19940c3857b13b614943d080390cae42dc29740399c421d1c203907f1c5a419c6fa8038830f2d9400241859f9e13bc3b48005003e05ac32b829706c505ae00f8cfd02bb195c85b40f7819603dc4f240298b0e00a207bc8d113121e1409140cb8196034c468806b147a24a42bd8c5c8197032c46840cd803e2a4a065ce09000a009406580f7019a293464a857b062103367e780f71b4613bc3b587250eae1db43c987691c42001407a84270b0e04f42ac891902fe15cc2bd85330d62033460f413d952229d42bd84010c3103de002801f152624642bd8d1c819b0ae418040cb92ea0b6c4f240bd803e339a01cc0bd0ba211fa013c027172213cc01c40c587ea218a045c01f172d00e64cc8027804e009406280cd0072022c8598d19073a2c4a045c9df0073009c27980c5084e0ce4066802501fa013c2c3816b02723f8c33188410f821dbc0bb8187030a02bc2a080f12166032c74e874d09da15544c48039079207ac0458857116a274a01cc02505a2272442e815c804f009c07b8c5a804f00e409e8d2b004e06ee2bd8d18804f00e47e7876f108204f480280f51f5a34ac3b489db09de0c8c33286670092034c46886c7191e38843a384270376100437385391bea009a0ddccf514a605ce03e8eac827b00e47e787690f16007c07b8c93027a15f458b84ef19ee15d485b8ead183a18fc05d83fd1fe504f67e787690e8e007c4ed84ef19ee19a47568d09017615641ed8a8f01a62c5a07bc4f3007326cc4db803900ff1b8c4eb4039827205cc4ef80038af624a420084270b0e3f8c33187fd0e9a20ec41e8841106e1f0445284ed0a5a14ac2938e211bea061c0c2813d0c8a190434b87a30dce03dc26887970d6e0a3439887370e3e1ef43e3800308c6180417d825b0e3601fc1a18341007105ce00f89e105da198c41d87c10e8e05fc4bb80051d0a3a744c583db0c3a281209cc01f13cd01ae00f8c5e804f1ae44038ba4803f007c0138172805700944688583009e26fc0c48a55118e1e041d583cb133d007e035801f1a4e007200fc06b16b6161c1098173003e0aec035802b07f604e40de8c8321be319209cc20b03fd00ae0358c94803f01ac5ad8213003e00ac468841d00d604e442181bb044a10745f682e3149d06ee20e806b037608962bd904f149906ee0b9806b11662b7a09cc969059e26e200fc02b02e601ac00f82f7042606ec40e813910c61eac3d98e190f523f3c5ae824d0af613bc1ca84ab16a506ee03582f70426106c01588d10b06089470481bb1782091c30f8f5f049908961128968805701ac109802b044e2d6a015c28f000a05cc3718413005624d2147c06b05ee084c06989b716b6091e425824684c31a3421e8f248377293c5ae81bb15bd091e4dc884315bd)))) (q (q (q (ReplayFast.packedGroup 6 0x22c0018059089e00b42c285a50afa0312045c003001e0164227802d003a1f943f388370e8e117c0d38b1280b3000c2cf80110242003c0168429003a016435686e3023a246c2ac808b04763cfc275880f008e18fc32b80370e462b042428af715fe0ecc38a8565067e047a045c585011610ea062c57b0df5022e3f287e70fde20dc3a3872b08be069c3e58af280b3000c2cf8059009308ec0244059801e016400881210dc6047427981bb07290166001859f005a10a42c287e5106e1bc432e804989d607b407488c2807313948ca848b0af217142808b028023000c008908500fe000c0078011210a167c1ec801c8023004400183550072003c016858500060074468891b0ab226141a8898a8073000c69288d10006349401c857b13c900e6001800f003a00b469283950fde1cac3e589c88023003c016842900060074008857d034e02943ad883708be337c84289de8023000c75f844f11d9003e00780390242004437189ff023a21bc3c28a90801f003c0028003007200b48ce86e10242234432784f3197203ac71a4039801e000c8428975001e000c842802d233a1dcc468400f805a10a42c28003003a167c0078039009203143d588370de2197402c857b1d6618fc275804789aa136c02381ec80b3000c00e80c50f5a1d1c0088a010afa0f6c27780bb058d0126008800f007227d453584ef0ff500e60078121002200b421485850006007402488d100b215ec279808b018a2eac759866d0f5613bc35b86b90c7e1b2441b80390de2199479588050e2642dc44b408b801e0014001859f01a2174a02cc005000600740c580050006167c06884f319c1003e008802d0b0a000c00e800f00b2100404582df0e2e197406d890706aa0ba206dc6e314c5022e001801d005a004400780590852259c4b682231fca1b8c3f640598022003c01685850006007453583f50fe625dc16f87170cba2b241d2835514fa410c52c400f80b2022c00740d18cae0d12045c20b11a2000c121801c801f082c4688985052e18dc3f3800e80b300b4105800511a2000c2cf8585003a01641fa87f313be195c335834b0476065c328405984162722008c003089e01640458003003a10040088a6910c61eb42778e210279022e0018011152101660018d25002225d2016c0590242234400f802d0006167c0458059003a01e4200857b12360e543f38e210dd218fc1b1857909fe13c458b823b09b6135402386508117000c22780590242000c00e8079003e00b4371811d0b0615641a88ce680b301640458003003a00b403c8441003e06e484286e31046246c4c640598116000c00e802d00b20d5401680790af6007c001801d0b3e043438b84550dc6139c85b860b1daa084420b80d11616029466b40d185be000a045c003089e000c00e8079080215ec00f802d1a4a1b8c4e68f77023901ee2be80a480f3007c68e40599d3a007c4c68895139900b6066802d00060014115840b003e2f4c3eb8cbf095238ba016c20b11a20124001801d00f2009c05e8059005901e600f80271526000c00e801f041601e41fa813910c61eb43a384ef163a33f42be817280f3001400180f70456467400f8bd5000612a47178cc0805b082c09c402781a60332001c0031692000c013820b01a22d6c001802d0dc624dc0018b83005a083403c402d804e082c068800316b6009c03c802d085201ec2008d21036618fc2ac872280f700b400180270dc601ec15d8b8480f7161403d83f50fe62e4203dcff516e101e6013820b00062852016c08b0007009c001807900f6036c2bd82f7005a1b8c10140db841604bc4f7857b02421b8c06d8a37147602b40148237144104be1058ff51466116451d80db84160aec3718a3680f701e400182f700f6036c0018acd004e1b8c03d80031fea038c7568c5105ee0aec4778c3d09da30da016c6e308560bdc8278ac71fea038c61c8ead07ea0ecc621855d005901ee0018027041628f203cc00305ee009c105801f148231842bd840100f22b440a782170c6e236203cc01f00060bdc013820b148231842c38ff5025e31041d988a10aba07ac6244003804e082c068807902f6000c03d857b1252161c3718203052e1f9c2d2855d08ad080e2bd8929080e069c0a78765042e20d42ae861919d901ee10586e300f60aec53f407b83e20b540f8820b14fa13b41ef400382f601e4013820b01a2000c03d82030dc615ec49042038af624a42138ff51a4206cc85f86e30c7e207415e8c6c80f701e40bd80270006082c068857b1252080c1098adb15ae19a403d421381c61b8c7568246840715ec4948427080206cc3718b050cc61ff445288bf157506ce200857b1fea038c69086e31d5a18fc39184710aba330a001c20b01a2000c15d8203080206cc37189f88407082c06889f11fea095c52141b38af6082c7fa8d210c7e1ba4710909f1126298a001c587041606cc001820313fa27e433484ed13ed080e1058ff50dc6084c5314003880215ec1058121000600a44fe8e211f7e34820d9c20b13e2080c7fa8a4282f701e4013820b01a206cc15d817b049a161c15d857b003e096414b8c870fce19a42d2855d18f10936105801f044906ce03c8027041603440bd857b049a24640f88121003e09640d986370aba31f212cc4070af6007c0d3814f0eca085c41a855d0c321b8c677424d8416) (ReplayFast.packedGroup 6 0x9dc73240538072003c84787ef0e56007c65f819119cd00e60078583002200dc01c800f0022193c57540398af616943f288370c91007601c801d00be014a03cc00311a2102c18d908e80bf0ffc2be800300be01942c287230b4a18fc3f38747034e0f6c05d89751cca01ae7418a2a80cb007c31b89e709de33ea02fc57d0006017c2c285a50fce1d1c0d38a9080bf0ffc2be801f152a246c0a7811d042e47145cc4053809a15ec00e80370b0a16943f38e21002226244ff84010e4613cc58980030dce1ae435b85ab0b0a16943f28e190022007c182807b154d01360088b18803b007401cc00300721614029804d0afa16943f38747034e017c20f863d06de088c26f83a307621b1432e8513143d017e2be85850b4a1f9c3a381a71c420044407800314d61c8c71688d10d7202c473a806480a700e4026800f211e1fbc3958053083e470a029c04d007215f4007908f0fce1fbc3958e2100061614008880f19ca1c8c71686b9016244fc104404d80720044026873d163100e601b805311a2007c01c4053806e003c84787ef0e561f9c00f8ce71a3a3314225404d80222bd201cc91b152500de008816a806b10d4162840b1cca0fc407580d90662045c433800c804f00444ff401d800623240024011803a03f400880270ab208e2013c035000609d401b8003004e00d201bc04d006e004400e80fd00722d6422c8b5c807300dc026841f0022007407e8053007215ec8c087ab0dc638643098c8480a7382402680370022007407e8be908b22fb2026c035000609d400e80fd002200dc00f8c9900a62d7a01cc03707ee107c2c28ea8806f00d47fa8011003a03f401b80351fea004400e80fd18e6007c63a80e31c1220743c48722806f15740f58c6a806b0124008801d01fa2d6c001801d006e00d401c80110676007201cc57b125200e201bc0370022007407e887a806f00440e1801c806b004400e80fd006d0046001803500f2000c008802781c60df47568378802301e40018039004e0074026841f0b0a00441d9855911422e52026c01f00222e5a01ac5ab00f1004601383f5003a0ecc0018587083a41548fd87ab01e2336c03580e302620044169805f006a3a941f2804c802301e40018011003e00740358027083a23bc07e81871a1d01e600f802708821dc2035c01d004e23bc4684027800601e402c808100fe022c013801d00d615ec02c80030ab223e41ca87e90eae2d8c206882f09723934773814b0746405436e407f8116007402c800300f222cc07e807f012a103447e845a812b200c02c408b80d6009c00e857b00b2000c03c8929010101ae00180790022016400e8ff5004e047447c8cbd003a0164035800300f222cc07e807f10062cfc206911b012a364a035c06b00b2007401388e70006156447c828b125205fc3b587570d6222b48068cbc8103004449f407b8b0a16943f288371c3210ac05781c7200a42740d080f302f217d4319830280f3016400e827900b2009c00e807b00f232e429a88e680f31b8c001801d00b201fc03d80791fea009c08e8b91051640340bf876b0db62f3a03dc4f300f3016400e827900b23fd40138585000601ac2bd84010b4a1c8c31f886100f205a403f83eb023901e62bd863f003a1b8c85b811d1252097c4ca406b80b23fd44f240598b46007c3844027803a06e403c8027017a3fd403580cb080200742bd801f0ab20e543f287e70fd220dc71087570dce1ba431f807b00b2020441784b9197e052c1d191248103148c00f815e80b30e543f487570ab2007c02c89d900e642dc653407b803a0e543f487570fca38642ac8003003e01fc5cb817f1f7a1ac4078875f17a501ae05e8ff5027101662ac817f00b20552013c0bd1fea01e400e81b9004e032c200801d0af6007c1ca87e71c421ba431f84f3216e13bc67b40598692072a013cff5003e00740dc89e301963fd42bd801d003e0e5470487e7122626b200ec0d3009e2934040801d0242000c0138039823a004633f8010804f009c0698058804f0204069801d0242000c2778027018a0472013c03900d6022c2bd84410102000c03d85ab004e034c027818480f7034c013803900d6022c2c285bf0b6e0acc3d5807a80d70204069801d0242000c035811d09de03164868a7480d7022c2008039004e034c00e800309de01ac515807f027a285441582b30275022e0698a908073000c01c8081803a034c11a407f881a20fa03dc41f230228aa035c0d314d1016600f813e809339d400140458c9e2d8a01cc413100219fc21a80451cbd00de00f8c96805b29dc22c8a72803b00747fa802d006e082c0018a6914fe2a4422c837d151500de10582bb151629a422c8a90805b082c066401d81a625d2008c5971ed6046c01c400f84162342001c011001e000c1aa88d0802300b400e800f0006167c024400f801e1afc008401d801e000c00e891b159900460018011210a00dc016800f003a25fc48d807e802300dc0168011001e000c00e86e300d6246c29f805880d730e4563841f00f5016600e891b05be25fa01bc01f0006168c227870a805b003c51e8003001e1b8c00f8080802301ac007c0110242003c0168003003a167c02c844f01161ab4371823b023a13ac272891b0ab2011c31f8037090a03142008722818b13bc57f408b8022048400786e30116156408e408b8022)) (q (ReplayFast.packedGroup 6 0x7e0018d14803b00443808d1c8023000c689400f80063362002c10f1e42196c0ad88388007000c73a8005009e003c0128003081e007400f802d0022009c573883b1249009e0298011800a00940278003002200b400f857b003a003c2078da300522b9c574401f803a0014027800f004e007c0158045005b00140128e39000500ae2be8005009e003c1058025000640042158da31c7232841fc88430055009e00e8011155200140128003009e003c0088da31c722baa00fc005009e1a94001401d800a013c0078003004a103c00e801f15ce1f9c032908e803f0074002804f0416000c8008011003e26345558af90e9e23dc31f84ef06c5007601b8005009e082c0019001003e27a45cc884319d100160018005004e0df400e8005004e0aec6414027800a009c842802d006a00e42038049004e001400e80030e2e19740e286e3000231b429a8c62806b00e4013802d000a082c00e8003003e324c528804d098e00d44978c86809b007400280390006009c00f8c7503fe007c1058a51110e00046344039800a009c84280390092009c0168005003a31cc1fc81930389012601380050416007400182df098e291a013c02d003a009c5ac8b5d09da18dc5a940278dc600b42be8049004e24a400e8c8280930014105801d149900d6016801d0006007c3a38e2120fe360c83380bb0baa2fba002c00300d616ac02684ef00920164220800500f6208c035801d000600d44868b52806b013402f8079006a40fc3a3804900b21104002807b1126208a01ac04900f2013401a801d0c6e13bc5f1407b80f2017c2c2807d009a15f401a806b003a24a42ac8e8300f501f603c8049009a00d4002801d144613bc88985d9148901e600e801100f22b5c4c0806b000613bc33f919f15a901e600e801100d600144f88bc10006017c49485ab1535017e01a800500d600740088003003e26ec5708a5117de40fc3a387e70cfe401c2778c87233e31f201ac059000a0074468807d006a01e402f85570c6e291201ac07f0022007402c806b00062f044688005149e24a429a865716ba00d4633407f80fa0164002801d003e294402f8c9880fb004400e805900d6000c5e088d1000a007c57089f1125214d432b8a9b006a2b4a03dc5051661012600e8c94800b007400f8005001e1b8c02c840b00920164002802d003a007c64c806500f101ae00e838e80bf23442ac8078809b00744db40498fae092201cc01d003e3262016c011003a2b72013c01f192e0076013804900720074001837d0c6e0de4001401d80720124013801d005a15642ae86370dc6069c1ff857d003e33bc67586810f4e330c8428b74805b012401c8027003a18dc371820b005a155c2768a7c805b082c0268121000629cc53782df02e200b40568a611d5e2892026c01f06e500e60248027003a00e42ac86e31a1500e6105803914ee155c11340398416089c2be820b003e2a5416f8039142d0126013801d0416013201cc2b300923ab2013c01d0aaa000c02f80270afa00e4035811d09f601ec31b8371163e13bc2798cf3112616ac23a407b888a2a42035c0110a4615641ad8a91024e21ba01cc027003e17747354027802200e4013811c80bf016400e80110006001400786e30816155c196805f00ca01ac7578ae710761f9c7cd812309e618dc1108b79194a195c01a406b99f2054c3ad88371f361f5c65e4065801e155c00f869280bf004400780050a5e262427990b70cae2c4a026c011082200e62ac89fe804f00e401340498eb601f201cc55d018d0076026857d00be16142d287e70e8e069c3f283ff009200e400e820b0006007c0328425063e137c3cf865d056e16f412740659412131c3ce404d803a00e402f804900ca007c0018011009a14d458384c7154d013654e84c7009a2b9202fc01d0006007c01b857d00be069c3a387e70b4a160445586e3041d017e00e80490416000c00f8a1905be131c541404d8b8e19d2024c01d02420134024858700060be42be83ff042e16940a8814d0fca1f9c19b83a68093007402680390092004420888f915d1013601c801d04160044026857d07fe085c0a780cc809b007c5018aed10d62c7201cc01d00060be409080390b0a01342be83ff0b4a1f943f3874707b618840a8814d066e069c000824e809b0074026805e80cb082c008800313d60b7c26389f880bf017c001404d803a00e4026820b002227fc196892880bf0004029c011154d012610580268073007400180370afa00e4105801f152a08942be820b0006007c15d908f05be2a3c3f38a190e8e388425083db20ce38ec53680bb0c7e39945174039834e1d1c3f385a50dc6007c000820e803b007401c80530b0a01242be85a50fce1d1c0d3805f00ca01e4035897480cb16142be85a50fca20dc52e8f9b11a1017e2c2857d0b4a1f9c3a381a70fca20dc00f805f198a18f41f988d080bf29ac52e83a50c790126024804d80221042024c01d00a601342bd85850b4a1f9441b803900223e6c4f9892900922a72029c01d007200dc032857d0006007c54a8cc1039a27640bb8219173100e6001801f0b46001400780390afa423c3f3874707b602ec02f800f0072423c3f2883700a63e6c3f3807b198a18f4650407b801e00e484787e5106e1b54029c0390afa003c84787e70e8e0f6c05d80050006007c2d1805300bf) (ReplayFast.packedGroup 6 0x17346a78efd1aad038e78e80630fbd036e071812707f2036a071c3f507fe038a096c09f0e41048e0d28678820f0fd4061871881bf053c0618d771e8e354a036c26d086a3fa414d83e91f8e1c1200bc77d0ad239c479080df00c201b43fb801681bf043c7634005855618ba000c001000a043c2c88f210efa3d0c27340019f1e00dc000804501be007c083807d000a1b1484e883b0e8e00440ec8122820f041c002842f1f6e0e2c4a841078e0a037e00286f501be0e2c00b40df800a1bd40c140b9809a191c06640a7806e04341da8052800b0014008810f01720f0409681390e0a05a40fd8383020e0f0c2bf8407026604d405d80df065e029c27f8149029607e43b288350c3105a61e08f8f0712204c18a86050d3e3ad40294139825a02e41e18f8f086a114437f813902d204320ddc1bb009905a601b80cd13f60132096c12d000b02e41e083c3021e00143be8ec71e4207143f14139858a080c2608e9b0c360cc41338312825b3fd403e410781720f0c7c78fff020e07ea05cc0b90305048e321810c817307fc10184351f6e3e3c76883e708160e641cd826d061a181405c820d025a092c029820f02d2084c0918139191e191c6d78d930d3634d2109c3b51b2a35e4117814f157d05a609891c902d1083e302869f1a6a364a096c199139e023c096420d8266082e1978147828e3962104cde31baa0a546f74203886a3f0a0ffc3091e9507ee21a83a083df0f1c1ae41eb83d6034421480c683d7107c20d80b683d30fe43ae886283cf21f4825838083bb478c0ee41e388360ae41ba887e83bb4214348870a83af0ef46fe41cd8cc640243e083770eb220ea0e5c21b0731070e0e18bb4838f0edc1d78ca0838b018425d87f683870edc1d68bae8377191c6f940afa10a1a4405741ad958a3e445ec41a7883a44dc8604193825607ba0bdc04d045e00da0bcc045089e01f20b9cd791a5e247c5f941119cf61fdc76340e18b221df429484d4819316447818ee51daa011c044c5af05f9008e011810c8093008c08680390e1e0224070800f032601ac024807d004e0fe443187ad019200da044c08901c300e40bd4089804604340078039003e107c012806b00fa1c340c9803701c201340618089004e0ae419e857f0021022602683a3011201142c683170eb642bc00840e18e1a0e8c07080270112455402240e188360fe422487ad019333140084089886a09b40ca91a31f76032419981111ff202240d64079836e21a41b54023837205cc0bc83a3001e0ecc01b8021004a038438481b902e61c3c00783b3006e0084012817906560e8c21c80790cfa0d9c84d86cd1ff222041f4802280f3003c1d9803700420094760802700fa01340088079001d008e195867d04da426c1af86cd07220c5401185ea81c300441958e3d081e090407086b51eae372403e40dd881e0fc47708a5701ba069a0d9cedb0d45069e1f391a48343039409b8055011e47ac0db827683373674696829105123af42f08d928007000c895419380061ee20c8c00312ad062e0018a7a830f000c8f24185800632da0bdc003216905e60018f848043000c0104173800628420b8c003220d05ae0018ca882d3000c51441658006315a0afc0031811056e0018cce82ab000c67f4153800634020a6c0031a0504fe0018b56827b000c5b5413b8006299209cc00317cd04c60018a48825f000c63f4127800631ba091c0031915047e0018c8c8237000c544411780062a1a086c003150904160018a1a81fb000c5df40f980062ea207bc003174503ce0018b2681d3000c5d940e780062f2a071c00315e1036e0018ad881b3000c5e640d780062ac2069c003189503460018c3a819b000c68840cb80062e32063c00319b903160018b8e817b000c68b40b780063162058ce3100d502be8f18706815b16542bc40958cae43f2045c6b31cee10cc040c6e300b101f60018b0c80f7003c032c00300ca3ecc58680030e1201ec3998c5480f7000c689807988d22222032c07b00ca3434001808119fd0196001807d00f63ecc5868c131a2a1c3c0018065171602dc89d810518aa42d46598aa3043e2f22032c003110a32cc00184391a26133433d81fb0da61b5c351830f0bc2188c31a806500f102062c981d480ff026c317407d80f62b746418c95192e01f48f18b5a80fb24245f581210b16258c7f38c2a80f71bac7d9870880f31eb4592406b803a0474035807903ae078c0ee8d3b1c0640a481b83e70bd2404c2fb854e80f3007408e81650ac6471c0f381fd01ae039a035c01d023a0594814856308ce07a40cd85c480cb000c306405f800633c200ecfb31f02007202cc0030efd014e0018bc8809f000c659401d803a03e4384404d8006304a024c67d087a09b41e285131b320c4c36b82cb011223ca022c0031715007600e8e3118563e0437c8e31003a0124022804d07f600ac5ad404d9c6231c2024ce31003a3252022ce31003a26da01cc0030042277201bc0031911007637c801c806b100418f83e309a500767d9801c805b15ac7ed401d80062e2c00e802d004a000c2c5840120b63152016cfb3005a003c00185231bc21bfc3bf402d9f663e04387401d98ba2e5400e89e507ea00ae2c5905a8053106c832915e804f000c62a401d99ca00743818010803b31745ca89e5003a34ac68c40258006277200ec01d19c9))) (q (q (ReplayFast.packedGroup 6 0x69a001c0031cea03ac0118045122a036c03e800f164a1eb40288297022d014659287ad0e8e01447bf81238c8604ba075c0030e6600e2028c0cb1efe054a001c02300220434028807d01d6048c001857f014a00da091c57f027a1f640914051a3ce014403e857f004a03dc0078895004d049e0a780f6824704ec06881271dde056a075c70f007203ac131814481d7003c001807d01d6143401c84470f5a437c09182970195048e28684470f5a1d1c3d58e1902462ff483f863f017606cc09b81330fa203c47b390c102bd048e0b2811723c2054a075c00f004e004403e857f0836103c21c8bfd037e18fc05d82f30caa0b240b0408f8106023c00c810314bd023e0b380eb031e0664047813681d70efc19581e512b202641f28396819307c403981ce8183167c87e857903da13fc0918210815f02bc0ee8044815f05f4027405180a22a2c37e810c80a31a4437180630e1e1a442d0843f1cb2478c3be8d730b9200c405786ad071a01442a691a10181018e086870115261c0c0318b2110b62a444ff862d1429018e086859100c606c421888dc80c7018c42d80c90efa1644448842d02da102c22983850a52135417383f0819310b42c8877d0e0242940cf8e750452396429480af09ae03ac49e80c880c742140318147035d018e09a813700c6082a101c2b905dd06b60248059001e01f40d68044803b007408e41ff8cee34720e0cd2f1b7207046c0416d910239ec44f414d816a3652082c07500e6041208dc16d064a0c9c23e40c5829a031405b91e1023503f607e8f7f01e506b659287ad09f606b20fdc05302f6364a00bc615002d01d603a801683f313c400b41f7894e005a0fac4a5002d07c62ad801683df127c00b41e1893a005a0ecc49b002d0756249801683a712c400b41cd895e005a0e5c59d0841071e21c81ca838b113c38740578bfe015a0e1c40903dd01962208064837b048403541ad8afe0dc207dc58d062d015e02b848104d5004e00980fa834b2204782418d880e14c471d4189858a102c21783f080e701cc00b417983e205e2048caaf119d00360488085001900ce019827082a3130c0a84183898a00120a8c2a90c5d006e00d8dae8107020c76741498dc6167c14c411180e2014a07bc021006d03b61cf89d681cf3e9c0a7875481b3013c08683a9006d035e06b81c7129629a206bc1c3143901de03b8016819f064408640c18996125400b40b582f6014a057c50709a9017e25680ce806b0ef40e9402d883e170c3d5883707661634477909d005a231a017c0c109b604443f1402d82ee1b1405a811c802f00b467d80171992107c01780d715f900be02f802f02862de2017c02f19e600b467d80171992017c71190bf0f56222c601402f80be16440168cfb002e33240178b791c461eac0768859180500be00b8cc9005a33ec20f805f1cea311c3318e0918060fdc8c082b90f561bb446284371949005e02f80d919f200b467d80170242017c0578b790b2a2c842d4802f105620dc73a8c47230e14f408e402f80be02bc5bc8595005a005c2278afd0b52429c6018b21005e226419a8034805f017c0578b79005a33ec2278afd0b2a16a4833863f005e38b435a8b21188e14f46768035230e3ebc1b0883b14ea2ae463c402f869a00ba057c02d19f6005c6958c47015e3abc7048afc815f017c00b85911806429c57e8853105d005e02f89d1015e005c62340af99f2274407380af16f200b467d892d02923fd457e40e780be03663818cf2805b036402f870119f200b466483fb16f2107422487ab0f5a386414b8afd016229d430988d081b3017c21f8d27188e231457e87011992106c06bc3f908921eb414b8cf8805b017c3808cc9005a035c5bc402d80be39c4676858b00be039c57e80d919f6164c1fc81d50dfa29d46798cf9037a00b2073c05f1d82424463c8a751ce223bc67640d999f2035c5bc862d00bd035e057835519e500b665280af01ae1a44220802c81af2de420e80d701b229d40738e971116170c0d68c031f2238e456a40e78f5638643098cec81b310741fd811d0b1603644b78e1f005611240788a350f56164471184eb0d1a29e206cc41d07f644e206bca7501ae1eb430840d7883a3cf42bf83fb0e8e07d41db83a302961074134895f18063ea45d381d718f1022e09a8689004900d636f8db5072633ea00ace0901ae022c00a8035008900560d086b3011600540d280d90049035e359808b002a06940d0802501ae0366013804501ea1b8c0c640d7850a0b14130408ba14610c400a828508161f5c22980590dfe16843ef91d703c2060a00ac1c5002a022c06c8e0901ae068401280f301ce43b40a8876881cf03dc75780e682a30a5c00840358022007c757807c802b06840e280150022382403e8035038a05442f880f282a306840128035078610cc2058189023a009c029842701ea05448af4189833a00d20a8c57f080e1da43a38e210c6a07dc3748245017618fc17982b70592086c58840359c1207140d281a1004a1b8c08e804f006e01f40088045004e03d459c84230b16062401a87690ed6264c15f8e210f36054412e8e2c838b08ac02941a5834200e20c6c04f004e011401b818d02a9066e0d08024830710cc0cd416988121f3a0a4c57f0ffa073209cc3690d220be424882850c4e09b46ae8d510be6099471387ff0b9e) (ReplayFast.packedGroup 6 0x10c0188131027e0a2c371812e8063010c00f863f0052004c0128ff500fa419c41987630dc6190c031401f8062007c00c8045007a01f401b83ff00521b8c0218063029e136c05d81f30eb638641458154808700a42168013004a00041e1808308a60f9c0218103032e0c1a021d1e9026606641cb403d805200f42068803223607ea01ec03d1f1e00a201ec0130052012c012403b80263fd40124029801e00a401cc01f0063004c03c8024805311048b640218032011200ec0130335006600c80390101006600991e30049004e0368013003200e437f80808033004c00e8029079a369400c8015004201f41ee8d93006e00440268347221900a60098021003a00548e581fa803b004c00c810d024e00840908d77007a05d40a0801d0312009c8e98e25008900760108019021a03dc03e812101be013200cc0131f020434010806d0026103437f801d024200640148803014e1b8c08e815902fe3b9c417814b02de3fbc11e8427004d00a603680130dfe01642cb8029091a1512014c40d1dce094a00cc1790025002600480070061004e00c8013009200a40048031807616b2014c06d008601ec00c82ab03661a74014802100da04840188013008601ec1e8801900ae009c024829f05560a9417f87091dd216740fe8efb1aa636b46c98d9d1b621a546d34057847a19fc77383e90d1d01263718043003200a4086808d032215bc6d54043806204840248029021a006401083d7015a0114090891f0086027c08e40438242148c27d856110420284846894300c201746b68d9f1b6e360407a817d00ad0066090802900620084086804900320f5c0568d2f00e203e407480f3024a0fd420e905501fa1eac2b08e19040e070200cc029021a00640398d2c80331a240908029004201b431390ef00320bac0d9806c80330ad415883d1070e09b413983891e51004e0098689002600a4010804300da04340188121024e01ec1eb8d7702ea00641e891d30cfe45441dc401380520084021806d021a00c4090812700f60f5c6bb81750032004c1e8807d1e6a02c48e9867f22a203bc02680c3027102c60368029021a048409380211aee004c79a90f702ba3d1a021c029021a00f40938d76807b00f402190ee80f704840248da4806301b4384867b21a201b401c86e30b66170438485a1059a16846f640298042003c0de807d00220484024844b0f5a1d1c06a870900da01ec01485a1087e04840248da523ae34b40ed8dab002206f403e907f017604b432b82f10062074c0f782a71b8d00a60de80db00fa0484024806d016200a4008817108861eb43a3888d01a902c60de812100f6012405883c51b4902c6090801100b2158c0d6407b80a6003c058807b0e1210fc0368039024201242668e870d8a009c07b81e7009d02c6007807b037a1c2409080db00fa01240368029002205c42bf84430f5a1d1c4a78d8480f7003c0de807d0242030406d8049016201ec22187ad0e8e004406ad0af0099030609080492396053204fc1af02fe360203dc18700720612036c70f00f63e0403e870f00f6005403680cc80f7043438780c1013e049c010807b037235dc06a804500721cec78e40d580b200e402240c18372027c090820500f604740bf8021024e35fc0d28d76813f01ec0dc844f00de05e400e840d0042048403d811d037205fc40180a7105e052c0e487531c323ef40788689047e35fa03dc705019a07e427d85610b95007642d81210dc60074031807100a6200c227885b02421b8c00e806f831606c46bf405f80a2035431440518bbe3972023c6df01da36d201cc03900a21bfc02f803900a24214012844f00fa06a40238063019a049c21b8011214e37cc026863f018101b600890a70099017e01c8051210a009422781a9008e018c09387df1e3a038c6bb8f3106ca43ba028c0390fbe014401c8029231a04640db85c5161d014601c81c50051011e89d8038807f027c05f40398e0a05240288039007e09dc7fe81fa807f00fc13b804c807f00fc1e0863f089e014403e8025086e100c061804700be065410880f100da1e3c16e822d0a8e354c18c826d1ae101b63b1872903e601bc094405f807e1b8c0314047807e113c028807d080618fc01280c3008e1d843c68ff3007e01b4013404780fa049c2a1403f803e01ec028800f007200dc01f807d0d02004201fc00f00a200e401b83f50092017c01386e3007e0474026858900222b240f1865d0c7e011c8d6405f80be2f1c386405f80f606e40288049004a017c093803907ae04440b9407ba33a0432028d0431cea42140f5807b03be01f4007801104d2014401b407ba10a077c08680ff00f502c601483ce80d7177c3f5405f80be01ac760803880d7349403540ad804a02a40828d2e80d7113c02f806b00923e5a035c4ad00d5017e02f80b1089e02b40e883d501ad02b677b811503fa02b426b40d781ae3692056c50f0159049e093807c817302e400841178a761fe2089cd3103c23702064c181019103ae0758d31020f07d469b40eb839a07dc6e1408f80521c22032c0651b8607546e3406583ea07646e04051a3ce00e2014c00f000600a40d087d900ca1ccc0474029801e000c03e8025007201240ce811d00a20fe401b8027083600a422180450f5a041c02681cb02250146001819d023a167403e800f07f21a3489f8045228a)) (q (ReplayFast.packedGroup 6 0x11a027c019000501360358028809701340f081cd1b8d002e005804a80870184021804ba342135a018c03109b5007600e8019002e012c00b8019003a02a40038d31009e18bc083404f8032005c00e80a9000e008e69880190036005c02481f51a6e12dc01181170475012e025897500ea2872026cd3703b234ca025c07700e6267a00ec01d0096139c01c88688097005c00c804b007a21a2025c1350266018447f40498092044a002c0051a1501260fb81d51a65011603085370fed010e030800e807313fc01c40338c0e00ca01fc603006500f627f8f368077142c0fe400182860002016c02d000100be017800080733964000403781c20002018c0b3000100a67728000804f414c00040258dfa0002011c7e3000100867818000803f163c000401d8b4e000200dc55f000100662b58000802f15a400040158b220002009c703000100462d48000801f00043be800709ae002c09587f70fc5002e00084d702563b1a003c0010b2214a2002cd1d0d9632f2001c77d00031b8c001800108821c22000c0210006002c003801f019a004c01280170002056c063817f011e126408580d08003005c0108003000e06e400f80cd0032004c0128001002a00143ad8e19106e0314845900901a500160058017002600947c8807d000200840028007001e05fc0918152801f000c00280070096190c01840038036001400381b90032004c012800f00fa000c00080270dc601142138011003a04bc42391e0803b00442bf800712f2055200dc6e3002f006400381b900dd00160058013004a03940028e4507da384c0244005803e00143874015884e10ac05b4005803e1c1400980250036002c0298433002a3fb40728017000a04cc08480dd07de3ad417284da8037002c00a840f000a007c06683bb065610b438291530b3a0dec37a821b0cb2006a00bc00b0026015401240158016004c0128fe70051002e014800b00261ccc012400b804e004400c8045009a007c007807d019a38ec4158791001602441188233043a191c2018427031a1a646f9865f0cc2052c08d822d009205ec0b4804e80170064007807d009201340038011008a00f4029814b029e002c01b400f80760122003c10d000e004c84880248017007c0668427031a024418e822d0385001e086807d00160054002801f019a004c0128011009a001c1e180010bde009c048822d204a02d2003c01f002a02e400783c92002010c0038052801f0064022804f0846007c00a804d019a004471d882b080e00dc18f818d0f3e009c15b801f00260094382810f0d1a3e72005c07d003e033400c801d0022011400789610099001e002801f001609f413d85af0112001c12882088017001400f80cd00260094143907d01361eec00b8dee800b001401182a1003200e4005802900a206c40c5803f01b2362a028c01f000a182401980490072008c00580190866158427d828304de01447448b9c80a3177c00f80050c1200cc01f859909c21aac1a9403f8092010c011403d803e00f40084039809200440118803007100f60dd80cc8073007c0028609006618dc03e4023803e004c3828025000a182401980231f2a251c1404023800a18240248013004a000413f801f122200ca005c0050c12007c0058033004609b408040338bbe18a2011c0630016001430480490786008c8a780be8047002c009802500920f0c90a8d630ada064a005c0050546007c304800b0bbe18a400980250542008c7908e8a804701a401f400b800a0a8c658808a800b002c00280490072008c00f862f007a054426280ab0cde1482002c0391c12001404780050072008c005801f002600942168f8f1caa18bc2dd81830e0a12f4261859d0e5a0bc409587f50a35001601480390092005420580230016007c00c8013004a10cc72a800503060f4c25e8093010e00cc02885990a061cb42a585491d123cb46e94051803206c42a04023803e1c142ef801f00260094005809d0c52180c2dc805101320aac01c801900da15bc067802300be015c0e340238032062c0d88d91007a008a01cc00b003e004c012806300b200e42ef82ab013a18a402886030c0e007c02e870500db007c447870e80bb00640d8856f00b900e601c801f216e18ba02cc00b0fa2007c02c805f0e1e37a40fd405f803e004c01285df0556027402f40598016018c00f801900260094382870f087201b42ef82ab013a1fac028888f00b101b60098025003e1c3c382800b003218bc10084bd0126130c26285bb00da3e0c290406d802600942cc86d90346152408187f480c7007c0098025013201fa02ec0970a2e05aa02cc39900af0cc40d7404b803e033400c813f023e12640ab4031803e033400c80cb017a12640b2400b802600940248ff50062014c03e800b00920044203804b00ae005401383a3003e033400c8013004a0f041e38045006e043402780af063e190c3cc875a80af01f4013804d0022007c0668013004a3c8c101404b80263c840124029803e1c12005c00b055a00c4029400b802600947e98013004a002c00f802900861c3a024c01f0e1d010e00f85508017178400980251f0e0954005846e807b007c3184039803e0d3a018c285002600946ce8d2d0512364c014c13701ca441200fc0290dfe02040148f8f002200a400980251fea01f400f863f0032419c4158e190072) (ReplayFast.packedGroup 5 0x6005c00a80010a52006c002800680030004014800e800f000401940058032010a000c015005a00040108073000900060098001009e29a2000c01500420004008801b003d001600a80210022006c003800a8003003400a8011003604740048005004a00b400e804f1526107c01189ff1c1206d451591810f56000450a802b01f628f2011c04f0b3600260128008803f005401680730a52002e005804f0086008a005c0150a89002600a8021002a00240168005003a013c0058a931a3a01cc2bf8035192e0ecc07385550021002e002801d009e002c01a88b7003e1a0451e8657012a45540188a14803f007461591550cae02540188b5a8017002c20f801d000a00e40278a91014a32540eb801f029607a2005c02d07f2001400e85710afe195c04a8031172a416c8aa8c5c80130054016804f00a6002420f800b018638148c085710afe1eac3d88a91106e1d1403986f122f604a2005c005009e307c515868117d6002c45b8bde801700740b1832880132a4c6108d1d00e615fc87c8e051c0e03c4028802718bd001600a8021000a195c01b4005801a002401680390dc6047401286df000a36d42e3802f0c7e444c5fa4009888200e40278a5b002a0034008802d009e008400d8fa1001601cc0d583d11b6e34bc00480a2800b1b7c0028db4805b003401c89bf002a003401d804f003a004c016803d0022006c012811d007e01044ba800d083e26244cc8269211626dc70c8035122e26a2020c00d139100b6006801313920034027803d0076009401f83fb12ea26640068fa1005a26da01fc00d13cd00ee006802513ce003400989c9002a003420f9043023a162400e84370fb603c410a819f02ee35cc01e804f002200842aa800b12ea00fc7ad86c5008226242e2803a808300342bf80a5136e0ef401a835f1d3226a428c89b2807f005441e87250a6613dc2bc403d801a279201cc013001a0da401c86e3008d00e60068039004a339c32788d080731b8c0068015023a013c1b480250f3a0eb40ff8deb0f5e1d5c01080c8803f32f462e8e3919290036029801d007a007c01c800c803f00f4001803f003e040c02284ea807b00fc09a8067026e00f4197403f807e00a4020403f807e0194024804b02563d4a025c6a1007e1362024c03f0091010601f8064803b0074001403f803e15e42838002803f000c027801f0ff1003e0038064801700fc0078479009e0054273805b156a0104005403f88f2013423c804a801f00fc00781e103aa34c201fc0070005003e001801d010a003a014c03f005100ce024803301d5014e00b800280a310744854047804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29850 : (runProg 6 (evenMask 217) (s29850,get4 s29850 0) p29850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h24 h60 h64 h80 h88 h102 h103 h104 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R Z4919 u126 126),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R u29 Z1507 29),Z5467,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2600⟩,⟨⟨Z167,(R Z4116 u126 126),Z167,Z167⟩,⟨Z986,(R Z5045 u126 126),Z986,Z986⟩,⟨(R Z1791 u39 39),Z5639,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2827 103)⟩,⟨⟨Z329,(R Z4414 u126 126),Z329,Z329⟩,⟨(R Z1169 u24 24),Z5156,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5855 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z522,Z4755,Z522,Z522⟩,⟨Z1386,Z5299,Z1386,Z1386⟩,⟨Z2382,(R (R Z7296 u16 16) u80 80),Z2382,Z2382⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4952,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2666⟩,⟨⟨Z188,(R (R Z4178 u60 60) u124 124),Z188,Z188⟩,⟨Z1024,Z5067,Z1024,Z1024⟩,⟨Z1828,(R (R Z5660 u60 60) u124 124),Z1828,Z1828⟩,(R u128 Z2877 128)⟩,⟨⟨Z353,Z4539,Z353,Z353⟩,⟨(R u29 Z1260 29),Z5194,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6733 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3329⟩,⟨⟨Z551,Z4800,Z551,Z551⟩,⟨Z1412,Z5334,Z1412,Z1412⟩,⟨(R u109 Z2424 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,Z4978,Z920,Z920⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,Z2736⟩,⟨⟨Z258,Z4232,Z258,Z258⟩,⟨(R u29 Z1057 29),(R Z5100 u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1859,(R Z5707 u126 126),Z1859,Z1859⟩,(R u106 Z2992 106)⟩,⟨⟨(R u65 Z440 65),Z4690,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z5221,Z1316,Z1316⟩,⟨Z2224,(R (R Z6818 u24 24) u88 88),Z2224,Z2224⟩,Z3392⟩,⟨⟨Z574,(R Z4847 u126 126),Z574,Z574⟩,⟨Z1444,(R (R Z5405 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u113 Z2515 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4039 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z955,Z5002,Z955,Z955⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5586 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2794⟩,⟨⟨Z287,Z4322,Z287,Z287⟩,⟨(R Z1121 u24 24),Z5126,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5748 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z496,(R (R Z4728 u60 60) u124 124),Z496,Z496⟩,⟨Z1356,Z5253,Z1356,Z1356⟩,⟨(R u106 Z2270 106),(R (R Z6943 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3455⟩,⟨⟨Z607,(R Z4899 u126 126),Z607,Z607⟩,⟨(R u29 Z1477 29),Z5432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2552 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4925,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2605 113)⟩,⟨⟨Z175,Z4122,Z175,Z175⟩,⟨Z992,Z5050,Z992,Z992⟩,⟨Z1799,(R (R Z5644 u60 60) u124 124),Z1799,Z1799⟩,Z2831⟩,⟨⟨(R u103 Z333 103),(R (R Z4457 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1187,(R Z5181 u126 126),Z1187,Z1187⟩,⟨(R u106 Z2165 106),Z5859,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z531,(R (R Z4765 u60 60) u124 124),Z531,Z531⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨(R u45 Z2394 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4961,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2675 u124 124)⟩,⟨⟨Z192,Z4186,Z192,Z192⟩,⟨Z1031,(R Z5071 u126 126),Z1031,Z1031⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4550,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1278,(R (R Z5205 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2197,(R (R Z6779 u16 16) u80 80),Z2197,Z2197⟩,Z3337⟩,⟨⟨Z557,(R (R Z4810 u60 60) u124 124),Z557,Z557⟩,⟨Z1416,Z5347,Z1416,Z1416⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4986,Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5550,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2752⟩,⟨⟨(R Z270 u38 38),(R (R Z4244 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u104 104),(R (R Z5714 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3016⟩,⟨⟨(R Z455 u77 77),(R (R Z4699 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1323,(R (R Z5232 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2236,(R (R Z6886 u16 16) u80 80),Z2236,Z2236⟩,Z3412⟩,⟨⟨(R Z586 u16 16),(R (R Z4856 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,(R (R Z5409 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u113 Z2521 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R (R Z5009 u60 60) u124 124),Z960,Z960⟩,⟨(R (R Z1737 u38 38) u42 42),Z5597,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z2808 u39 39)⟩,⟨⟨(R u102 Z291 102),Z4350,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1139,(R (R Z5135 u60 60) u124 124),Z1139,Z1139⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5752 u126 126),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4738,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨(R u106 Z2279 106),(R (R Z7068 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3462⟩,⟨⟨(R Z614 u80 80),(R Z4903 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2556 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4932,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z5498,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2616 113)⟩,⟨⟨Z179,Z4134,Z179,Z179⟩,⟨Z999,(R (R (R Z5054 u60 60) u124 124) u126 126),Z999,Z999⟩,⟨Z1818,(R Z5648 u126 126),Z1818,Z1818⟩,Z2840⟩,⟨⟨Z340,Z4470,Z340,Z340⟩,⟨(R Z1195 u88 88),Z5186,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2172 106),(R (R Z5863 u60 60) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3317⟩,⟨⟨Z542,Z4771,Z542,Z542⟩,⟨Z1402,(R (R Z5307 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7346,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,Z4966,Z895,Z895⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u1 Z207 1),Z4202,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1038 u88 88),Z5083,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,Z5698,Z1838,Z1838⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4579 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1292 93),Z5209,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R (R Z6783 u16 16) u80 80),Z2209,Z2209⟩,Z3359⟩,⟨⟨Z561,Z4820,Z561,Z561⟩,⟨Z1424,Z5367,Z1424,Z1424⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4002,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,Z4990,Z932,Z932⟩,⟨(R u128 Z1645 128),(R Z5575 u126 126),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u102 Z2770 102)⟩,⟨⟨Z276,Z4251,Z276,Z276⟩,⟨Z1095,Z5114,Z1095,Z1095⟩,⟨(R (R Z1894 u38 38) u39 39),Z5739,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z3037⟩,⟨⟨Z476,(R (R Z4710 u60 60) u124 124),Z476,Z476⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨Z2240,(R (R Z6933 u16 16) u80 80),Z2240,Z2240⟩,Z3430⟩,⟨⟨(R Z591 u16 16),(R (R Z4865 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1462 u124 124),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2527 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3703⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,⟨Z969,Z5016,Z969,Z969⟩,⟨(R u106 Z1752 106),(R (R Z5605 u60 60) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2815⟩,⟨⟨Z300,(R Z4361 u126 126),Z300,Z300⟩,⟨(R Z1144 u88 88),Z5143,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2049 40),(R (R Z5780 u60 60) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4745,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1370,(R Z5266 u126 126),Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5443,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2577 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z776 u77 77),Z4936,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2650 u60 60)⟩,⟨⟨Z184,Z4167,Z184,Z184⟩,⟨Z1009,Z5058,Z1009,Z1009⟩,⟨(R u40 Z1823 40),(R Z5652 u126 126),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u103 Z344 103),Z4531,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2182 106),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3321⟩,⟨⟨Z546,(R (R Z4781 u60 60) u124 124),Z546,Z546⟩,⟨Z1408,(R Z5312 u126 126),Z1408,Z1408⟩,⟨(R u109 Z2420 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3572⟩⟩,⟨⟨⟨Z61,Z3881,Z61,Z61⟩,⟨Z905,Z4974,Z905,Z905⟩,⟨(R u93 Z1592 93),Z5536,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z4214,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u29 Z1044 29),Z5089,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R (R Z5702 u60 60) u124 124),Z1852,Z1852⟩,Z2964⟩,⟨⟨(R u1 Z408 1),(R (R Z4683 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨Z2219,(R (R Z6788 u16 16) u80 80),Z2219,Z2219⟩,Z3382⟩,⟨⟨Z565,(R Z4836 u126 126),Z565,Z565⟩,⟨(R Z1437 u60 60),Z5377,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2511 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨Z113,Z4028,Z113,Z113⟩,⟨Z941,Z4998,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2779 102)⟩,⟨⟨(R u102 Z283 102),(R (R Z4302 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1116 u24 24),Z5122,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z5744 u60 60) u124 124),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z3044⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1352,Z5243,Z1352,Z1352⟩,⟨Z2249,(R (R Z6937 u16 16) u80 80),Z2249,Z2249⟩,Z3437⟩,⟨⟨Z600,(R Z4892 u126 126),Z600,Z600⟩,⟨(R u29 Z1468 29),Z5421,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2532 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3724⟩⟩,⟨⟨⟨Z162,(R (R Z4109 u60 60) u124 124),Z162,Z162⟩,⟨Z981,Z5020,Z981,Z981⟩,⟨Z1765,(R (R Z5614 u60 60) u124 124),Z1765,Z1765⟩,Z2820⟩,⟨⟨Z317,Z4398,Z317,Z317⟩,⟨Z1148,Z5147,Z1148,Z1148⟩,⟨(R Z2107 u42 42),(R (R (R Z5786 u60 60) u124 124) u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u128 Z3246 128)⟩,⟨⟨Z513,Z4750,Z513,Z513⟩,⟨Z1380,(R (R Z5274 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),(R (R Z7191 u16 16) u80 80),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125)⟩,Z3493⟩,⟨⟨(R Z696 u13 13),Z4915,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2588 49),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z722 u77 77) u110 110),Z4920,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u29 Z1508 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2602 113)⟩,⟨⟨Z172,Z4117,Z172,Z172⟩,⟨Z988,Z5046,Z988,Z988⟩,⟨(R u103 Z1796 103),(R (R Z5640 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2828⟩,⟨⟨(R u103 Z330 103),Z4418,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1170 u24 24),Z5178,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2122 109),Z5856,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z524,Z4756,Z524,Z524⟩,⟨Z1388,(R (R Z5300 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2383 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4953,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5508 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2667⟩,⟨⟨Z189,(R (R Z4179 u60 60) u124 124),Z189,Z189⟩,⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R u40 Z1829 40),(R Z5661 u126 126),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u40 Z357 40),(R (R Z4542 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1261 29),Z5195,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R (R Z6736 u24 24) u88 88),Z2189,Z2189⟩,Z3331⟩,⟨⟨Z554,Z4801,Z554,Z554⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨Z2435,(R (R Z7417 u16 16) u80 80),Z2435,Z2435⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,Z4980,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),Z5545,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2743⟩,⟨⟨Z261,Z4234,Z261,Z261⟩,⟨Z1065,Z5102,Z1065,Z1065⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z441 65),Z4691,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨Z2229,Z6841,Z2229,Z2229⟩,Z3393⟩,⟨⟨Z575,Z4848,Z575,Z575⟩,⟨Z1445,(R Z5406 u126 126),Z1445,Z1445⟩,⟨(R u113 Z2516 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4040 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z957,Z5006,Z957,Z957⟩,⟨(R (R Z1733 u38 38) u42 42),Z5587,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2796⟩,⟨⟨(R u102 Z288 102),Z4325,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1127,Z5128,Z1127,Z1127⟩,⟨(R u103 Z2023 103),Z5749,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z3050 u124 124)⟩,⟨⟨Z497,(R Z4730 u126 126),Z497,Z497⟩,⟨Z1357,(R (R Z5255 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u106 Z2272 106),(R (R Z6959 u24 24) u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3456⟩,⟨⟨Z611,Z4900,Z611,Z611⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5433,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2553 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4926,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5495,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2613 113)⟩,⟨⟨Z176,Z4124,Z176,Z176⟩,⟨Z993,(R (R Z5051 u60 60) u124 124),Z993,Z993⟩,⟨(R u103 Z1808 103),(R Z5645 u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z334,(R (R Z4458 u60 60) u124 124),Z334,Z334⟩,⟨Z1190,Z5182,Z1190,Z1190⟩,⟨(R u106 Z2166 106),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z536,(R Z4766 u126 126),Z536,Z536⟩,⟨Z1395,(R (R Z5304 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2395 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4963 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2676 u124 124)⟩,⟨⟨Z193,Z4188,Z193,Z193⟩,⟨Z1035,Z5072,Z1035,Z1035⟩,⟨Z1834,(R (R Z5695 u60 60) u124 124),Z1834,Z1834⟩,(R u113 Z2921 113)⟩,⟨⟨Z380,Z4551,Z380,Z380⟩,⟨(R u93 Z1281 93),(R Z5206 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R (R Z6780 u16 16) u80 80),Z2198,Z2198⟩,Z3339⟩,⟨⟨Z558,(R Z4811 u126 126),Z558,Z558⟩,⟨Z1418,Z5352,Z1418,Z1418⟩,⟨(R u49 Z2495 49),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4987,Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5572,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R Z2757 u38 38)⟩,⟨⟨(R Z271 u38 38),(R Z4246 u126 126),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u93 Z1082 93),Z5111,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),(R Z5715 u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3018⟩,⟨⟨Z459,(R (R Z4700 u60 60) u124 124),Z459,Z459⟩,⟨Z1327,(R Z5233 u126 126),Z1327,Z1327⟩,⟨Z2237,(R (R Z6902 u16 16) u80 80),Z2237,Z2237⟩,Z3417⟩,⟨⟨(R Z587 u16 16),(R Z4857 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1453,(R Z5410 u126 126),Z1453,Z1453⟩,⟨(R u49 Z2524 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z962,(R Z5010 u126 126),Z962,Z962⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5598,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u102 Z292 102),(R (R Z4358 u60 60) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1140,(R Z5136 u126 126),Z1140,Z1140⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5775,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z3211⟩,⟨⟨(R u106 Z501 106),Z4739,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1362,Z5263,Z1362,Z1362⟩,⟨(R u106 Z2281 106),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3463⟩,⟨⟨Z615,Z4904,Z615,Z615⟩,⟨(R u93 Z1489 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4933,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2617 113)⟩,⟨⟨Z180,Z4142,Z180,Z180⟩,⟨Z1003,(R (R Z5055 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u40 Z1819 40),Z5649,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u40 Z2843 40)⟩,⟨⟨(R u103 Z341 103),(R (R Z4502 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),(R (R Z5187 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2176 106),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3318⟩,⟨⟨Z543,Z4772,Z543,Z543⟩,⟨Z1404,(R Z5308 u126 126),Z1404,Z1404⟩,⟨(R u109 Z2411 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z896,Z4968,Z896,Z896⟩,⟨(R u93 Z1583 93),Z5527,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,(R (R Z5699 u60 60) u124 124),Z1846,Z1846⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4580 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z5211,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,(R (R Z6784 u16 16) u80 80),Z2211,Z2211⟩,Z3372⟩,⟨⟨Z562,(R (R Z4823 u60 60) u124 124),Z562,Z562⟩,⟨Z1425,Z5368,Z1425,Z1425⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z4991,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),Z5576,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u102 Z277 102),Z4254,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1102,Z5115,Z1102,Z1102⟩,⟨(R u102 Z1969 102),(R (R Z5740 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3038⟩,⟨⟨(R Z483 u42 42),(R (R Z4711 u60 60) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨Z2241,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2241,Z2241⟩,Z3432⟩,⟨⟨Z593,(R Z4866 u126 126),Z593,Z593⟩,⟨(R Z1463 u124 124),(R (R Z5416 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2528 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3718⟩⟩,⟨⟨⟨Z159,Z4078,Z159,Z159⟩,⟨Z970,Z5017,Z970,Z970⟩,⟨(R u106 Z1753 106),(R Z5606 u126 126),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u103 Z2816 103)⟩,⟨⟨Z302,Z4374,Z302,Z302⟩,⟨(R Z1145 u88 88),Z5144,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2050 40),(R (R Z5783 u60 60) u124 124),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u106 Z505 106),Z4747,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1374,Z5267,Z1374,Z1374⟩,⟨(R u45 Z2298 45),(R (R Z7116 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3488⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4909,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u49 Z2579 49),Z7734,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z830,Z4947,Z830,Z830⟩,⟨(R u29 Z1555 29),(R Z5504 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2651⟩,⟨⟨Z185,Z4170,Z185,Z185⟩,⟨(R Z1010 u24 24),Z5060,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u40 Z1824 40),Z5653,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2867⟩,⟨⟨(R u103 Z345 103),Z4534,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,(R (R Z5191 u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5870 u60 60) u124 124),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3323⟩,⟨⟨Z547,(R Z4782 u126 126),Z547,Z547⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨(R u109 Z2421 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z4975,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5537,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2720 113)⟩,⟨⟨Z247,Z4229,Z247,Z247⟩,⟨(R u29 Z1050 29),Z5096,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1853,Z5704,Z1853,Z1853⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u1 Z414 1),(R Z4685 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,Z5218,Z1309,Z1309⟩,⟨Z2220,(R (R Z6790 u16 16) u80 80),Z2220,Z2220⟩,Z3384⟩,⟨⟨Z568,Z4837,Z568,Z568⟩,⟨Z1440,Z5378,Z1440,Z1440⟩,⟨(R u113 Z2512 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z943,(R (R Z4999 u60 60) u124 124),Z943,Z943⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5581 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2782 u126 126)⟩,⟨⟨Z284,(R (R Z4303 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1117 u24 24),Z5123,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R Z5745 u126 126),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,(R Z3046 u124 124)⟩,⟨⟨Z491,(R (R (R Z4724 u60 60) u124 124) u126 126),Z491,Z491⟩,⟨Z1353,(R (R Z5244 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2251,(R (R Z6939 u16 16) u80 80),Z2251,Z2251⟩,Z3451⟩,⟨⟨Z601,Z4893,Z601,Z601⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2549 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩⟩,⟨⟨⟨Z164,(R (R Z4110 u60 60) u124 124),Z164,Z164⟩,⟨Z983,Z5042,Z983,Z983⟩,⟨Z1785,(R Z5615 u126 126),Z1785,Z1785⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z322 u39 39),Z4402,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1160,Z5151,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5787 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3263 u125 125)⟩,⟨⟨Z517,Z4751,Z517,Z517⟩,⟨Z1381,(R Z5275 u126 126),Z1381,Z1381⟩,⟨(R u45 Z2332 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩,⟨⟨Z714,Z4916,Z714,Z714⟩,⟨(R u29 Z1504 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2589 49),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,Z4922,Z724,Z724⟩,⟨(R u29 Z1509 29),(R Z5471 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2603 113)⟩,⟨⟨Z173,Z4118,Z173,Z173⟩,⟨Z989,(R (R Z5048 u60 60) u124 124),Z989,Z989⟩,⟨(R u103 Z1797 103),(R Z5641 u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z331,Z4422,Z331,Z331⟩,⟨(R Z1172 u24 24),Z5179,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2128 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨Z525,Z4757,Z525,Z525⟩,⟨Z1389,(R Z5301 u126 126),Z1389,Z1389⟩,⟨(R u45 Z2385 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3512⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4956,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5510,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2670⟩,⟨⟨Z190,(R (R Z4180 u60 60) u124 124),Z190,Z190⟩,⟨Z1029,Z5069,Z1029,Z1029⟩,⟨(R u40 Z1830 40),(R (R Z5669 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u40 Z360 40),(R (R Z4543 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1266 29),Z5197,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2192,(R (R Z6749 u16 16) u80 80),Z2192,Z2192⟩,Z3333⟩,⟨⟨Z555,Z4803,Z555,Z555⟩,⟨Z1414,Z5339,Z1414,Z1414⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3963 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,Z4981,Z922,Z922⟩,⟨(R (R Z1628 u24 24) u64 64),Z5547,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2745⟩,⟨⟨Z264,(R (R Z4242 u60 60) u124 124),Z264,Z264⟩,⟨(R u93 Z1070 93),Z5105,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,Z5712,Z1864,Z1864⟩,Z2999⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5230,Z1321,Z1321⟩,⟨Z2230,Z6849,Z2230,Z2230⟩,Z3395⟩,⟨⟨Z581,Z4849,Z581,Z581⟩,⟨Z1447,Z5407,Z1447,Z1447⟩,⟨(R u113 Z2517 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4044 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z958,Z5007,Z958,Z958⟩,⟨(R Z1735 u38 38),(R (R Z5595 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2802⟩,⟨⟨(R u102 Z289 102),Z4326,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1128,Z5132,Z1128,Z1128⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R (R Z5750 u60 60) u124 124) u126 126),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u106 Z498 106),(R Z4732 u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1358,Z5257,Z1358,Z1358⟩,⟨Z2275,(R (R Z6979 u24 24) u88 88),Z2275,Z2275⟩,Z3458⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4901 u60 60) u124 124) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2554 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4927,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2614 113)⟩,⟨⟨Z177,Z4126,Z177,Z177⟩,⟨Z997,(R Z5052 u126 126),Z997,Z997⟩,⟨(R u103 Z1809 103),Z5646,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u103 Z335 103),(R (R Z4459 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1193,(R (R Z5184 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u106 Z2170 106),(R (R Z5861 u60 60) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z539,Z4767,Z539,Z539⟩,⟨Z1396,(R Z5305 u126 126),Z1396,Z1396⟩,⟨(R u45 Z2398 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z4964 u126 126),Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z5519 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u1 Z195 1),Z4190,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1036 u88 88),Z5075,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1835 40),(R Z5696 u126 126),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4577 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5207,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2199,Z2199⟩,Z3347⟩,⟨⟨Z559,Z4812,Z559,Z559⟩,⟨Z1419,Z5358,Z1419,Z1419⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,⟨Z930,(R (R Z4988 u60 60) u124 124),Z930,Z930⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5573,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u102 Z2763 102)⟩,⟨⟨(R Z273 u38 38),(R Z4248 u126 126),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u93 Z1083 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u104 104),Z5716,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z3021 u60 60)⟩,⟨⟨Z465,(R Z4702 u126 126),Z465,Z465⟩,⟨Z1335,Z5234,Z1335,Z1335⟩,⟨Z2238,Z6907,Z2238,Z2238⟩,Z3422⟩,⟨⟨(R Z588 u16 16),Z4858,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1456,Z5411,Z1456,Z1456⟩,⟨(R u49 Z2525 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,Z5011,Z967,Z967⟩,⟨(R u102 Z1750 102),Z5602,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2811 u39 39)⟩,⟨⟨(R u102 Z293 102),(R (R Z4359 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1142 u88 88),Z5137,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2047 40),(R (R Z5776 u60 60) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z502,Z4740,Z502,Z502⟩,⟨Z1368,Z5264,Z1368,Z1368⟩,⟨(R u106 Z2283 106),(R (R Z7071 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3464⟩,⟨⟨(R Z616 u80 80),Z4906,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5441 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2558 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4934 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),(R Z5501 u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,Z2647⟩,⟨⟨Z181,Z4146,Z181,Z181⟩,⟨Z1004,(R Z5056 u126 126),Z1004,Z1004⟩,⟨Z1821,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1821,Z1821⟩,(R u40 Z2846 40)⟩,⟨⟨(R u103 Z342 103),(R (R Z4503 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),(R Z5188 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2177 106),(R (R Z5867 u60 60) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3319⟩,⟨⟨Z544,Z4774,Z544,Z544⟩,⟨Z1406,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2412 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z900,Z4969,Z900,Z900⟩,⟨(R u93 Z1590 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z226 65),Z4210,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),(R Z5086 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R Z5700 u126 126),Z1847,Z1847⟩,Z2946⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4680,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z5212,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R (R Z6786 u16 16) u80 80),Z2212,Z2212⟩,Z3375⟩,⟨⟨Z563,Z4834,Z563,Z563⟩,⟨Z1427,(R (R Z5370 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z4992,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5578 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2773⟩,⟨⟨Z281,Z4270,Z281,Z281⟩,⟨Z1105,Z5117,Z1105,Z1105⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R Z5741 u126 126),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,Z3042⟩,⟨⟨Z486,(R (R Z4712 u60 60) u124 124),Z486,Z486⟩,⟨Z1348,Z5241,Z1348,Z1348⟩,⟨Z2242,(R (R Z6935 u16 16) u80 80),Z2242,Z2242⟩,Z3433⟩,⟨⟨Z594,Z4867,Z594,Z594⟩,⟨(R Z1464 u124 124),(R Z5417 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2529 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,⟨Z979,(R (R Z5018 u60 60) u124 124),Z979,Z979⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5607,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2817⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨Z1146,(R (R Z5145 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u40 (R (R Z2053 u38 38) u39 39) 40),(R Z5784 u126 126),(R u40 (R (R Z2053 u38 38) u39 39) 40),(R u40 (R (R Z2053 u38 38) u39 39) 40)⟩,(R u128 Z3242 128)⟩,⟨⟨Z506,(R (R Z4748 u60 60) u124 124),Z506,Z506⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7173 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3489⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4910,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2586 49),Z7748,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3850,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4949 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5505,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2660⟩,⟨⟨Z186,Z4173,Z186,Z186⟩,⟨Z1019,Z5061,Z1019,Z1019⟩,⟨(R u40 Z1825 40),Z5658,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u103 Z346 103),Z4535,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,(R Z5192 u126 126),Z1254,Z1254⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z5872 u60 60) u124 124) u126 126),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3325⟩,⟨⟨Z548,Z4783,Z548,Z548⟩,⟨Z1410,Z5322,Z1410,Z1410⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R (R Z4976 u60 60) u124 124),Z907,Z907⟩,⟨(R u93 Z1594 93),Z5538,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨Z249,Z4230,Z249,Z249⟩,⟨(R u29 Z1051 29),Z5098,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1854,Z1854⟩,(R Z2971 u42 42)⟩,⟨⟨(R u1 Z420 1),(R Z4688 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1310,(R (R Z5219 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2222,(R (R Z6794 u24 24) u88 88),Z2222,Z2222⟩,Z3385⟩,⟨⟨Z569,Z4845,Z569,Z569⟩,⟨Z1441,(R (R Z5379 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u113 Z2513 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4037 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z953,(R Z5000 u126 126),Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2787⟩,⟨⟨Z285,Z4310,Z285,Z285⟩,⟨(R Z1118 u24 24),(R (R Z5124 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5746,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u106 Z492 106),(R (R Z4726 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1354,(R Z5245 u126 126),Z1354,Z1354⟩,⟨Z2260,(R (R Z6940 u16 16) u80 80),Z2260,Z2260⟩,Z3452⟩,⟨⟨Z605,(R (R Z4895 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1473 29),Z5426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2550 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩⟩,⟨⟨⟨Z165,(R (R Z4111 u60 60) u124 124),Z165,Z165⟩,⟨Z984,Z5043,Z984,Z984⟩,⟨(R Z1788 u39 39),Z5616,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2822⟩,⟨⟨(R Z323 u39 39),(R (R Z4410 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1161,(R (R Z5154 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5788 u126 126),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u128 Z3298 128)⟩,⟨⟨Z518,Z4753,Z518,Z518⟩,⟨Z1382,Z5276,Z1382,Z1382⟩,⟨(R u45 Z2333 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z4917,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨(R u29 Z1505 29),(R Z5462 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2590 49),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4924,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),Z5472,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2604 113)⟩,⟨⟨Z174,Z4120,Z174,Z174⟩,⟨Z991,(R Z5049 u126 126),Z991,Z991⟩,⟨(R u103 Z1798 103),Z5642,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z332,Z4426,Z332,Z332⟩,⟨Z1186,(R (R Z5180 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u106 Z2164 106),(R Z5858 u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨Z530,Z4762,Z530,Z530⟩,⟨Z1391,Z5302,Z1391,Z1391⟩,⟨(R u45 Z2386 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4960,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5515,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2673⟩,⟨⟨Z191,(R Z4184 u126 126),Z191,Z191⟩,⟨Z1030,(R (R Z5070 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u40 Z1831 40),Z5671,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u40 Z366 40),(R Z4545 u126 126),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1267 29),Z5203,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2193,(R (R Z6764 u16 16) u80 80),Z2193,Z2193⟩,Z3335⟩,⟨⟨Z556,Z4809,Z556,Z556⟩,⟨Z1415,Z5342,Z1415,Z1415⟩,⟨(R u128 Z2467 128),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,Z4985,Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5548 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2749⟩,⟨⟨(R Z269 u38 38),(R (R Z4243 u60 60) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1076 93),Z5109,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),Z5713,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3011⟩,⟨⟨(R u65 Z447 65),(R (R Z4698 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5231,Z1322,Z1322⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,Z3397⟩,⟨⟨Z585,Z4855,Z585,Z585⟩,⟨Z1450,Z5408,Z1450,Z1450⟩,⟨(R u113 Z2519 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z959,Z5008,Z959,Z959⟩,⟨(R Z1736 u42 42),(R Z5596 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2805⟩,⟨⟨Z290,Z4345,Z290,Z290⟩,⟨Z1131,Z5133,Z1131,Z1131⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z5751 u60 60) u124 124),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z499,Z4733,Z499,Z499⟩,⟨Z1359,Z5258,Z1359,Z1359⟩,⟨Z2277,(R (R Z7056 u24 24) u88 88),Z2277,Z2277⟩,Z3460⟩,⟨⟨(R Z613 u80 80),(R (R Z4902 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2555 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z750 u13 13),Z4931,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1531 93),(R Z5497 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113)⟩,⟨⟨Z178,Z4132,Z178,Z178⟩,⟨Z998,Z5053,Z998,Z998⟩,⟨Z1815,(R (R Z5647 u60 60) u124 124),Z1815,Z1815⟩,Z2835⟩,⟨⟨(R u103 Z336 103),Z4465,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1194,(R Z5185 u126 126),Z1194,Z1194⟩,⟨(R u106 Z2171 106),(R Z5862 u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z541,Z4770,Z541,Z541⟩,⟨Z1401,Z5306,Z1401,Z1401⟩,⟨(R u109 Z2409 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z894,Z4965,Z894,Z894⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u1 Z200 1),Z4198,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1037 u88 88),Z5082,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1837 40),Z5697,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4578 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z5208,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R (R Z6782 u16 16) u80 80),Z2205,Z2205⟩,Z3352⟩,⟨⟨Z560,Z4814,Z560,Z560⟩,⟨Z1421,(R (R Z5360 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z4989 u126 126),Z931,Z931⟩,⟨(R u128 Z1639 128),(R (R Z5574 u60 60) u124 124),(R u128 Z1639 128),(R u128 Z1639 128)⟩,Z2764⟩,⟨⟨Z275,Z4250,Z275,Z275⟩,⟨Z1091,(R Z5113 u126 126),Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z5738,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z3023 u60 60)⟩,⟨⟨Z471,Z4708,Z471,Z471⟩,⟨Z1336,Z5235,Z1336,Z1336⟩,⟨Z2239,(R (R Z6932 u16 16) u80 80),Z2239,Z2239⟩,Z3427⟩,⟨⟨(R Z590 u16 16),Z4862,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5412 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2526 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,⟨Z968,Z5015,Z968,Z968⟩,⟨(R u102 Z1751 102),Z5603,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2812 u39 39)⟩,⟨⟨Z294,(R (R Z4360 u60 60) u124 124),Z294,Z294⟩,⟨(R Z1143 u88 88),Z5142,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2048 40),Z5778,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u106 Z503 106),Z4741,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1369,(R (R Z5265 u60 60) u124 124),Z1369,Z1369⟩,⟨(R Z2293 u124 124),(R (R Z7079 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3465⟩,⟨⟨(R Z617 u80 80),Z4907,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z5442,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z4935 u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,(R Z2649 u60 60)⟩,⟨⟨Z182,Z4149,Z182,Z182⟩,⟨Z1005,Z5057,Z1005,Z1005⟩,⟨Z1822,(R (R Z5651 u60 60) u124 124),Z1822,Z1822⟩,(R u40 Z2852 40)⟩,⟨⟨Z343,Z4515,Z343,Z343⟩,⟨(R Z1198 u88 88),Z5189,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2178 106),(R Z5868 u126 126),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3320⟩,⟨⟨Z545,Z4780,Z545,Z545⟩,⟨Z1407,(R (R Z5311 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7404 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z4973,Z901,Z901⟩,⟨(R u93 Z1591 93),Z5532,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z232 65),Z4211,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,Z5087,Z1042,Z1042⟩,⟨Z1848,Z5701,Z1848,Z1848⟩,Z2953⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4682 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨Z2217,(R (R Z6787 u16 16) u80 80),Z2217,Z2217⟩,Z3380⟩,⟨⟨Z564,(R (R Z4835 u60 60) u124 124),Z564,Z564⟩,⟨Z1430,Z5372,Z1430,Z1430⟩,⟨(R u113 Z2510 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4009,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,Z4997,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5579 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u102 Z2776 102)⟩,⟨⟨(R u102 Z282 102),Z4295,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1114,Z5121,Z1114,Z1114⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z5742,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,Z3043⟩,⟨⟨Z488,(R (R (R Z4722 u60 60) u124 124) u126 126),Z488,Z488⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨Z2247,(R (R Z6936 u16 16) u80 80),Z2247,Z2247⟩,Z3434⟩,⟨⟨Z599,(R (R Z4891 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1465 u124 124),Z5420,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2531 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,⟨Z980,(R Z5019 u126 126),Z980,Z980⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5611,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u103 Z2819 103)⟩,⟨⟨Z314,Z4382,Z314,Z314⟩,⟨(R Z1147 u88 88),(R Z5146 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,(R u128 Z3244 128)⟩,⟨⟨Z512,(R Z4749 u126 126),Z512,Z512⟩,⟨Z1376,Z5273,Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4911,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2587 49),Z7776,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4950 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2661⟩,⟨⟨Z187,Z4174,Z187,Z187⟩,⟨Z1023,Z5062,Z1023,Z1023⟩,⟨Z1827,Z5659,Z1827,Z1827⟩,(R u128 Z2871 128)⟩,⟨⟨Z347,Z4536,Z347,Z347⟩,⟨(R u29 Z1255 29),Z5193,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6716 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3327⟩,⟨⟨Z550,(R (R Z4796 u60 60) u124 124),Z550,Z550⟩,⟨Z1411,Z5329,Z1411,Z1411⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R Z4977 u126 126),Z908,Z908⟩,⟨(R u93 Z1595 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2734⟩,⟨⟨Z255,Z4231,Z255,Z255⟩,⟨(R u29 Z1056 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1858,(R (R Z5706 u60 60) u124 124),Z1858,Z1858⟩,(R u106 Z2982 106)⟩,⟨⟨(R u65 Z434 65),Z4689,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R Z5220 u126 126),Z1315,Z1315⟩,⟨Z2223,(R (R Z6806 u24 24) u88 88),Z2223,Z2223⟩,Z3390⟩,⟨⟨Z573,(R (R Z4846 u60 60) u124 124),Z573,Z573⟩,⟨Z1442,Z5403,Z1442,Z1442⟩,⟨(R u113 Z2514 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4038 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z954,Z5001,Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5585 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2791⟩,⟨⟨(R u102 Z286 102),Z4317,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1119 u24 24),(R Z5125 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2021 103),(R (R Z5747 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u106 Z495 106),(R (R Z4727 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1355,Z5246,Z1355,Z1355⟩,⟨(R u106 Z2269 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3454⟩,⟨⟨Z606,(R (R Z4898 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1474 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2551 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3739⟩⟩,⟨⟨⟨Z166,(R Z4114 u126 126),Z166,Z166⟩,⟨Z985,(R (R Z5044 u60 60) u124 124),Z985,Z985⟩,⟨Z1789,Z5638,Z1789,Z1789⟩,(R u103 Z2823 103)⟩,⟨⟨Z328,(R (R Z4411 u60 60) u124 124),Z328,Z328⟩,⟨Z1167,(R Z5155 u126 126),Z1167,Z1167⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5854 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u128 Z3299 128)⟩,⟨⟨Z519,Z4754,Z519,Z519⟩,⟨Z1383,Z5298,Z1383,Z1383⟩,⟨(R u45 Z2339 45),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3503⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R (R Z4918 u60 60) u124 124),(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2591 49),Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29850 ok29850)
