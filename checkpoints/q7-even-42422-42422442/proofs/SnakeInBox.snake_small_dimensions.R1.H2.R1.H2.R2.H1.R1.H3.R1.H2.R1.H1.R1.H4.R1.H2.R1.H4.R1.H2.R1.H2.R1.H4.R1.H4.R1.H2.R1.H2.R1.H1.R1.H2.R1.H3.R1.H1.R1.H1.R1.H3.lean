import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s24383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 11543363628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 101165472088096) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 127557845057568) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 123159664394326) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1044936277746974728) (lf 112713566560397) (lf 112713566560397)) (node (lf 129758144315562) (lf 7969876242132420296752) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 29139004465157) (lf 774708756574732316) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 819740897712603164) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 127552878542862) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1108015266275442796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007063) (lf 1135030262339436640) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495992472) (lf 6715425585324827770924) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866687700) (lf 82470754320406) (lf 123159866687700) (lf 123159866687700)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 138550143057966) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 891820486613844036) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 7674638258362913259556) (lf 1925351) (lf 1925351))) (node (node (lf 10201669764) (lf 10603749406) (lf 10201669764) (lf 10201669764)) (node (lf 855780697969049742) (lf 7895918115857467949080) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028331806735) (lf 1099005861554978824) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 8707746009480191049784) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822122132367603810436) (lf 1080950779504255006) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 1080949679992717340) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1044943974731137038) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)) (node (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 8855301942174068244526) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1062977065475473430) (lf 1728715) (lf 1728715)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 675614713043927048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1044949473765752868) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 589891) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 8855220865286147522584) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 7674584201973245181964) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211053) (lf 7969930296323065118788) (lf 7584211053) (lf 7584211053))) (node (node (lf 118207768879239) (lf 1135002771931029550) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 8855247890182446678046) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 1098959680723746836) (lf 135804116164807) (lf 135804116164807)) (lf 139104597410012)) (node (node (lf 86441664369572614550798350) (lf 131951865233436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953559213) (lf 918839882334961728) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 127555160375328) (lf 15101305037) (lf 15101305037)) (lf 3490079))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 16912449608) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 8707601867903835865096) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 7305793449980110340134) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988618) (lf 16912769148) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638579237) (lf 9298023787849274884120) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 8707745985290935238668) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1062977068696698950) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 1080971125838446656) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 9298113863140357341214) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 7969885233938512265236) (lf 53332287348761) (lf 53332287348761)) (lf 925761)) (node (node (lf 10625612834976808796184) (lf 11543085096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575607) (lf 1135030259721961544) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 107759522054176) (lf 15101321431) (lf 15101321431)) (lf 3391789)))) (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 131952938975276) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 108859906113568) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709823844560) (lf 15570157600) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 91276186993368266130636814) (lf 138553498501216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 1044942874816839688) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 7969885249331675054128) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 918820090991370268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 6715398554930970476572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 6789140487533087719438) (lf 119311307415701) (lf 119311307415701)) (lf 1135041812513849524)) (node (node (lf 119309428007049) (lf 86871619387416) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 8855392013067104190508) (lf 516157) (lf 516157)) (node (lf 761939) (lf 7969741119849947774998) (lf 761939) (lf 761939)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 12080234548) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 127556503429188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 7674674287159932289060) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622125) (lf 819738698689347608) (lf 35737416622125) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 639588115048153100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167116) (lf 9076689898154307928120) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650343447) (lf 100066497314856) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 864777994169024542) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1062977064938602510) (lf 65426780905495) (lf 65426780905495)) (lf 974905)) (node (node (lf 85837127663780156267462668) (lf 10469310492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 9298239972726016966702) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 936838887815544864) (lf 1810525) (lf 1810525)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 12885540928) (lf 59926403915789) (lf 59926403915789)) (node (lf 126457193447558) (lf 828737101985218568) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443613413) (lf 9076734923155465437220) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707914) (lf 13691805772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131953275027628) (lf 810731500642664472) (lf 131953275027628) (lf 131953275027628)) (node (lf 16107839692) (lf 9002749775282748817420) (lf 16107839692) (lf 16107839692)) (node (lf 7584210993) (lf 8707836088069808390212) (lf 7584210993) (lf 7584210993))) (node (node (lf 7895918115861830975622) (lf 1008905279020490804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7896026205547059920926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1044925283435839508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139544861982818492)) (node (node (lf 999903581552459926) (lf 95668115193886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 9298077853035035983936) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 882806686598234144) (lf 16980353237) (lf 16980353237)) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3195235) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 123158993305676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 8707610875103090622472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 8707800042780114944038) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 711652308504789016) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 7896161310237346398232) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 1044953870201716748) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 8707836094666878156880) (lf 16577880275) (lf 16577880275))) (node (node (lf 48930482233365) (lf 963882476215304259) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339638497305) (lf 95662746484776) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 1062977065341255700) (lf 6510288981) (lf 6510288981)) (lf 3187075)) (node (node (lf 319523) (lf 589864) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 738675560167014408) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 972886377069330464) (lf 14967038111) (lf 14967038111)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 105564793733166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 135248185573408) (lf 565315) (lf 565315)) (node (lf 876647) (lf 135247849963552) (lf 876647) (lf 876647))) (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015240155303) (lf 7526974227183351070744) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 8707754990291166740488) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630956) (lf 8707836077074692112432) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321931657349) (lf 1134992876326379548) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 810733700068573212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 1044926382544830478) (lf 134705007206549) (lf 134705007206549)) (lf 7986896983)) (node (node (lf 972878684850667656) (lf 98966247473176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 8855247898978539700270) (lf 516147) (lf 516147)) (node (lf 1007699) (lf 8707745990788493377558) (lf 1007699) (lf 1007699)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 138550545711156) (lf 31339370061833) (lf 31339370061833)) (node (lf 954875284410613892) (lf 1108015258960576620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8929278100447367282850) (lf 7674728330355460833316) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 1008889885857480728) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 675616912067182604) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 1062977067757174840) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84022336846697872777953286) (lf 138549404860456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 6641611579735509680158) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 6789077440436839301140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7852466233)) (node (node (lf 990895282651873428) (lf 100066027552796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 1135006070465953844) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 882796790993436704) (lf 6510321693) (lf 6510321693)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 131954281152576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 972852292208558088) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1099005863434027044) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 14362001443) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691421747) (lf 8264961083723387158552) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 747674511339733004) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 1108013064836268100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026205551422750854) (lf 1008906378532118582) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 864777995108745246) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 7305739396888977145876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1818814)) (node (node (lf 53328528793629) (lf 10603790366) (lf 53328528793629) (lf 53328528793629)) (node (lf 16980091037) (lf 7896161332227578953792) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1062950674377408544) (lf 16980353181) (lf 16980353181)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 14362001486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 7969786148149640167432) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582820) (lf 1099005863568244774) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 6420178592157042720796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 675618011578810382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415221) (lf 9076897076931306881104) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48930482233353) (lf 131948912164931) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362543129) (lf 1080969471201902632) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 792716001010778134) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)) (node (node (lf 1466531) (lf 15033172008) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 85221680873486) (lf 1564847) (lf 1564847)) (node (lf 6510321753) (lf 1098987168514752544) (lf 6510321753) (lf 6510321753)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 116559910174766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 936838892849070116) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1044926384021225508) (lf 1925349) (lf 1925349))) (node (node (lf 83572078723204) (lf 10940022812) (lf 83572078723204) (lf 83572078723204)) (node (lf 7010555477762724118670) (lf 7084261376612771282968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1044953869933281288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 9076861030542101807152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 7527136358968959959068) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 7969876223440722624526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880247)) (node (node (lf 1286299) (lf 112160387203096) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 7822239238048180518958) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 8707800033984021921814) (lf 1810635) (lf 1810635)) (lf 3195157))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 12214452278) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 5534689829625983565832) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 7969885242734605287460) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652997285959254020) (lf 13087719478) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124826914795126824) (lf 6715398552731947221016) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192783) (lf 127552744325132) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 1044943978355015748) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118207768879251) (lf 1135001675037114412) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 7084360459103108497438) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 891794094777696276) (lf 135804250415315) (lf 135804250415315)) (lf 2072701)) (node (node (lf 18144022421519) (lf 10469621788) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 7527136373262611120182) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1107976775717404704) (lf 8389369933) (lf 8389369933)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 14227767368) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964745) (lf 6789140484234552836104) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 7969786164642314584102) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105863866925062) (lf 15033983072) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1044936278015410188) (lf 14430134419) (lf 14430134419)) (node (lf 132506990739632) (lf 8707800060372300988486) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 31337759301653) (lf 954868679756505152) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 8855355976573503766558) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401685) (lf 7305793440084505690132) (lf 5973401685) (lf 5973401685)) (lf 1024065)) (node (node (lf 35736342732825) (lf 117658348077086) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 8855446067257749012544) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 936856480001851424) (lf 6510338079) (lf 6510338079)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 117661971955796) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 9076590792574226530312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 7305739412282139934768) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 1134996726496591896) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 7822131141761518780444) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 882783596853854222) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 1108013066178445400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84122774184073) (lf 1080980466318344259) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 123151745351720) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 936831191234117654) (lf 123709622509781) (lf 123709622509781)) (lf 3449251)) (node (node (lf 88255274414891845003001860) (lf 100067101294636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 882783600545136654) (lf 4362543153) (lf 4362543153)) (node (lf 106389051217826615441096736) (lf 1062963868517138464) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3522869))))) (node (node (node (node (node (lf 90117) (lf 3309881) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 116559775957036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557171377) (lf 101163324604448) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095064) (lf 1098997064119549984) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 131955757547606) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 8707691939896383438856) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1044942877501194288) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 85767141785628) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237829) (lf 1062927584633028622) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664330421) (lf 1108019664321953908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094446217) (lf 1135030259721961539) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857240) (lf 810742496161595436) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905638552) (lf 1107967979624333334) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227913))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 105565196386356) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 936856480001851419) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 7969786163542802956324) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 1335336) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 8855148807692109463576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197556295) (lf 1062924286232985608) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 7674737348549831868472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230218758660702340) (lf 1134993975838007326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 1134992876326469660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 1044953870335934478) (lf 65426915254343) (lf 65426915254343)) (lf 974965)) (node (node (lf 85837127537679366701088780) (lf 131951596797976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 9076861016248450646038) (lf 1728667) (lf 1728667)) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 6789077433839769534472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 8707800041680603316260) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 1597512) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 9297942723055982067736) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078755400) (lf 7969732107153134878732) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 1044949475913236548) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 864790088998453300) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 9297969747952281223198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1107966880112705556) (lf 118211661586583) (lf 118211661586583)) (lf 139104597409980)) (node (node (lf 86441664369572064459407374) (lf 138548935098396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 7822338327135587500096) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 1062946276330831904) (lf 16980386013) (lf 16980386013)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 13690847308) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 9002749773083725561864) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1044942876830105638) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988614) (lf 16912449603) (lf 95668115988614) (lf 95668115988614)) (node (lf 33538930286629) (lf 918817892102406168) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610181) (lf 7969885229540465754124) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 1099005865715728454) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 1135012667535679552) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542185) (lf 8855401012569777553438) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 1044943975133790228) (lf 5973401673) (lf 5973401673)) (lf 794689)) (node (node (lf 10625756950164884652056) (lf 11677319208) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 9298239989218691383372) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1098986069003108384) (lf 1843423) (lf 1843423)) (lf 3440941)))) (node (node (node (node (lf 90119) (lf 3473723) (lf 90119) (lf 90119)) (node (lf 25841275035655) (lf 138550008840236) (lf 25841275035655) (lf 25841275035655)) (node (lf 106115624304816) (lf 15570526240) (lf 106115624304816) (lf 106115624304816)) (node (lf 843877) (lf 134155988795424) (lf 843877) (lf 843877))) (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122169870) (lf 138554572243056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 8707745983091911983112) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792429613) (lf 8707755012281399296048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371656237060) (lf 963856087936163868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 7084333436405832597532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 7674584203072756809742) (lf 134704738771093) (lf 134704738771093)) (lf 1103514964915290292)) (node (node (lf 828746454143238280) (lf 10200875032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 8855401020266358947884) (lf 499763) (lf 499763)) (node (lf 778323) (lf 7305703369191469744150) (lf 778323) (lf 778323)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 116560312827956) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 127557845606488) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1044936279626022948) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 864774695634141208) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 6051171644292049518604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 1044949475107930168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47830836387863) (lf 116559171977256) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 1134993975837786142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 1099005861957632014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986683961)) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295240175770) (lf 7084369478396991160372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 127554354970656) (lf 6510321749) (lf 6510321749)) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 116561118134336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 882780298318970888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1044953871812329508) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 639043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 7084369463003828371480) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430988) (lf 6789149493632830849036) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 9002983993249698086980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551489900690) (lf 1080962874132160564) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 9002749779680795328532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2015454)) (node (node (lf 999903581552459918) (lf 98966650126366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 954868679756595264) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 891813885987192864) (lf 14832803997) (lf 14832803997)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 131955086458956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9002758780282980319240) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1044953871946547238) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 8855401009271242670104) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 8707836057283482812428) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1062977069367787600) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 1080976068271767619) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 864790088797028392) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1108013061615042580) (lf 5973385289) (lf 5973385289)) (lf 3195139)) (node (node (lf 1351843) (lf 13690830888) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 127556636950560) (lf 1826975) (lf 1826975)) (lf 3506479)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 11677532206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 747687708499165220) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1108019656671526944) (lf 942187) (lf 942187))) (node (node (lf 9740205152083657170950) (lf 3473789) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 8855139800492854706200) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 9002902895471056437256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 972874283917967408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339658901) (lf 89620801191966) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 7084369465202851627036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 7969786151448175050766) (lf 134704470204565) (lf 134704470204565)) (lf 7986667575)) (node (node (lf 972878684850651272) (lf 100065759117336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007679) (lf 9297969756748374245422) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 7969885235038023893014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383))) (node (node (node (lf 2483101701) (lf 3440973) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218129416) (lf 105565330604086) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1026932878448541828) (lf 8707493781512778776584) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 1044942876695887908) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 12080930868) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416605737) (lf 7084324427007554584600) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434573) (lf 738667307118886924) (lf 62127843434573) (lf 62127843434573)) (node (lf 61030076637231) (lf 1099005864776204344) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84023517438318590189256710) (lf 810742501865848876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 7084333437505344225310) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 8707538824106122330132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 729145)) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 1080962874132250676) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 891803990382395424) (lf 6241820749) (lf 6241820749)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 138551351017536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 127552475889672) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1108013062688784420) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 14362001475) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717953587) (lf 864774696171208728) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 7305703363693911605260) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 1062957271581818948) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 1080963973643788342) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 1044936278552281108) (lf 1777753) (lf 1777753)) (lf 16510599358)) (node (node (lf 35736342749209) (lf 112160789856286) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1098979471933243424) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 15033172046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1044931879700398088) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638249700) (lf 1108013062823002150) (lf 15638249700) (lf 15638249700))) (node (node (lf 7748434236364146507923) (lf 954846689523949592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 7084261378811794538524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 6124994650483552600078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566549) (lf 1062977069904658520) (lf 8389566549) (lf 8389566549))) (node (node (lf 48932092846089) (lf 138546787237955) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825541145) (lf 1135012667535654952) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 828744798566613014) (lf 6510288921) (lf 6510288921)) (lf 3318163)) (node (node (lf 1351717) (lf 16912449576) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 78073580224526) (lf 1564831) (lf 1564831)) (node (lf 6510288977) (lf 1107994367903711264) (lf 6510288977) (lf 6510288977)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 117659421818926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 828753601303609382) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8707610890496253411364) (lf 1990885) (lf 1990885))) (node (node (lf 9195012228) (lf 10469531676) (lf 9195012228) (lf 9195012228)) (node (lf 855780697969082534) (lf 7526983234382605828120) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8707854109071898083468) (lf 8707836055084459556872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 7305793459875714990136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670533) (lf 878307491057238046) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 1044942875219492878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 1302683) (lf 10201186328) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 972859990266806294) (lf 1827027) (lf 1827027)) (lf 3227925))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 116560447045686) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 666607513789169672) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 1044943976207532068) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797112474035109892) (lf 12886237248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11216124835161333678124) (lf 7084333434206809341976) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843418185) (lf 1107962482066194444) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666798638) (lf 8707755023276515573828) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 87421443301511) (lf 864786790463569966) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 7527082316872943042590) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 972858889278324756) (lf 135804250415303) (lf 135804250415303)) (lf 8389566573)) (node (node (lf 86440483642843358226989070) (lf 116558702215196) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4094009373) (lf 864791189248278582) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 882802288551657504) (lf 6241755165) (lf 6241755165)) (lf 3408159))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125901) (lf 14362001480) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 7674584199774221926408) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 1044931881713664038) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105864873598982) (lf 16107462768) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16308953267) (lf 7896071238244798824472) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 7305793435686459179020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132506722107568) (lf 1044953874094030918) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 48929945346069) (lf 963875879145463872) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543159) (lf 963857187447881758) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603545) (lf 7969876226739257507860) (lf 48934106603545) (lf 48934106603545)) (lf 8389533793)) (node (node (lf 53328528777241) (lf 123155906297886) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309039) (lf 9298167925027583557696) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 972885277557686304) (lf 6376054863) (lf 6376054863)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349391) (lf 123159530176596) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 7231952413996934955016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1044936280431329328) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 1134990677303123992) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 8855148809891132719132) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 891790796242812942) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 9076861052532334362712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462613) (lf 1135023662652096579) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 1135039055815114792) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764505) (lf 972859988789952534) (lf 119311441764505) (lf 119311441764505)) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 105564659515436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543137) (lf 882786899080019988) (lf 4362543137) (lf 4362543137)) (node (lf 123710025179345) (lf 114356591919136) (lf 123710025179345) (lf 123710025179345)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 107756703186971) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 1108004263508508704) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 22541666164741) (lf 3449251) (lf 22541666164741) (lf 22541666164741)) (node (lf 61027123585063) (lf 138552827412566) (lf 61027123585063) (lf 61027123585063)) (node (lf 121510062301381) (lf 9002839845076273135624) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 8707746005082144538672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83417800140907063963435012) (lf 864776894858919964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 954848888546983964) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 78072707809294) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 1108015258624966764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119307280490633) (lf 1135039055815114819) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532897432) (lf 8855247897879028072492) (lf 105565532897432) (lf 105565532897432)) (node (lf 119311374647448) (lf 7674584207470803320854) (lf 119311374647448) (lf 119311374647448)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 31339370061863) (lf 12080185396) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926090784102505085681668) (lf 936856482887630916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 1044931881579446308) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 1597480) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 9297870665461944008728) (lf 1450033) (lf 1450033)) (node (lf 61029271330887) (lf 9003074032256896827400) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127590573) (lf 7969885253729721565240) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 94568939094056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 8855401011470265925660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 972855592220295182) (lf 48934106488855) (lf 48934106488855)) (lf 7986913369)) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564827) (lf 95662746697774) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 792723697592205344) (lf 1663131) (lf 1663131)) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 12885491776) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121538) (lf 8707538817509052563464) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241477) (lf 936838889829171236) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 13691543628) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607917) (lf 6715425574329711493144) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1044925282898968588) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 8707800059272789360708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782145171) (lf 918833285130903604) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 7305649324896429572116) (lf 135804653068487) (lf 135804653068487)) (lf 139104597278908)) (node (node (lf 855771350710796430) (lf 10603528222) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 96764405612576) (lf 15101304989) (lf 15101304989)) (lf 3244321))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 116561923440716) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 7969741112153366380552) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8707745999584586399782) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 16913031292) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 8855355973274968883224) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1044943974596919308) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 9076861042636729712710) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143619751945) (lf 138546787188803) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953542169) (lf 864785690750451752) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 8707754996888236507156) (lf 48934106505241) (lf 48934106505241)) (lf 7584096321)) (node (node (lf 10625756967207516225560) (lf 12214255656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 1080981565829988430) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1107993268392067104) (lf 15101321375) (lf 15101321375)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 98967723868206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624272048) (lf 135247849324571) (lf 106115624272048) (lf 106115624272048)) (node (lf 827459) (lf 135255500439584) (lf 827459) (lf 827459))) (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524510375) (lf 5829873772398985314328) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 9002893888271801679880) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 9002902917461288992816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 1080949679992627228) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 8855220867485170778140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 6789149494732342476814) (lf 134705007206597) (lf 134705007206597)) (lf 1135041811574325428)) (node (node (lf 972861642219094152) (lf 94568200896536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 7084360467899201519662) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 7674674279463350894614) (lf 1007711) (lf 1007711)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 1108015258624950299) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 9002839860469435924516) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622121) (lf 83567715876888) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 6124958620587021942796) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 9076734934150581715000) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447000599) (lf 117658683621416) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 6641602572536254922782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 9076861011850404134926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 958553)) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 7527136372163099492404) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1107975676205760544) (lf 6510321741) (lf 6510321741)) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 117660629778496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 891787497707929608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 8707836070477622345764) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707908) (lf 1597518) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281685166) (lf 819738699897421848) (lf 131954281685166) (lf 131954281685166)) (node (lf 16107962577) (lf 7305658327697637818380) (lf 16107962577) (lf 16107962577)) (node (lf 7584194609) (lf 1062977068562481220) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026202252887867526) (lf 864791188510081078) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 9297978755151535980574) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 7305658332095684329492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2015422)) (node (node (lf 18144022470681) (lf 100066161770526) (lf 18144022470681) (lf 18144022470681)) (node (lf 12684992669) (lf 963875879145553984) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 936849882931986464) (lf 16980353229) (lf 16980353229)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 138552156323916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 7231916385199915925512) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582820) (lf 972868786359828518) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 89620398538776) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 8855446045267516456984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 1062977064804384780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1108019665060905138) (lf 1099005866386817104) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945329673) (lf 116553870327875) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 100060390408232) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9076861015148939018260) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 1368227) (lf 639016) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 828747552714588168) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 1062958370958917664) (lf 1843297) (lf 1843297)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 112161863598126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614467) (lf 747687706351681572) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 7674593222366639472676) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015240155279) (lf 6346391613663047041048) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 1044949471886704648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 1062977067220303920) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 783713201077731358) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 7822239228152575868956) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 7305739393590442262542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13798700558169410289718)) (node (node (lf 237595) (lf 105563317338136) (lf 237595) (lf 237595)) (node (lf 417835) (lf 7084369475098456277038) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1044943975268007958) (lf 1827037) (lf 1827037)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 12214403126) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 639585916024897544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 8707745998485074772004) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217674763) (lf 13087703092) (lf 42334217674763) (lf 42334217674763)) (node (lf 62125695672361) (lf 8855211858086892765208) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412361) (lf 792710503452639244) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 9076861034940148318264) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 84023517546404981246148614) (lf 963864884029186092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 783713201815928862) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 828743699054985236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1693418338862694456)) (node (node (lf 8117414155484147122316) (lf 10469572636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1135006070466002996) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 127554489204768) (lf 8389369941) (lf 8389369941)) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 13690830920) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 1062924286098145288) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 9076861023945032040484) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 15033720928) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 7527136356769936703512) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 7969786150348663422988) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 9076861041537218084932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143619768341) (lf 918839882200670272) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655861) (lf 8855301933377975222302) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 8707691946493453205524) (lf 53332287348821) (lf 53332287348821)) (lf 1024113)) (node (node (lf 53328528793625) (lf 10603839518) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592311) (lf 8855401031261475225664) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1107986671322202144) (lf 6510338135) (lf 6510338135)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 16107044942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 8707655911099364409352) (lf 59928551661581) (lf 59928551661581)) (node (lf 16108036326) (lf 9076861025044543668262) (lf 16108036326) (lf 16108036326))) (node (node (lf 1220629) (lf 963853888912908312) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7526983236581629083676) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 7969669057857863204878) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 127557845237848) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210772) (lf 963886874261880899) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94298575369917379513745432) (lf 112155286896680) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973286937) (lf 882787994900365334) (lf 5973286937) (lf 5973286937)) (lf 3326211)) (node (node (lf 29140078370853) (lf 95669054717996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 738668412469018638) (lf 1581121) (lf 1581121)) (node (lf 6510288929) (lf 972891874627551264) (lf 6510288929) (lf 6510288929)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 123156980039726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 828759096714264624) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 9002758795676143108132) (lf 1876163) (lf 1876163))) (node (node (lf 83572078723204) (lf 13087506460) (lf 83572078723204) (lf 83572078723204)) (node (lf 792729753094504590) (lf 711652309242986520) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 61028331806791) (lf 9002983960264349253640) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091597) (lf 7674728341350577111096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 8855301932278463594524) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 8707745986390446866446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 9002983967960930648086) (lf 1827019) (lf 1827019)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 117659958689846) (lf 15772016811) (lf 15772016811)) (node (lf 98530627489893313900199942) (lf 6789068426640514777096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 8707755005684329529380) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270128132100) (lf 12885450816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11216124835161333678120) (lf 7822203197156533583896) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192781) (lf 6789140486433576091660) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143398363182) (lf 9002902928456405270596) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118208171548823) (lf 954858784151855150) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418983) (lf 810734799580200990) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 127553281196052) (lf 119311441649815) (lf 119311441649815)) (lf 114852565098911132447113276)) (node (node (lf 86441664234464075638292494) (lf 117658213859356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8389107741) (lf 8265006136212335362102) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 891809487940616224) (lf 8389369885) (lf 8389369885)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 15033172040) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 7969732104954111623176) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 9002803832771928522790) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 16107044931) (lf 86871016292486) (lf 86871016292486)) (node (lf 8929043885775664726162) (lf 8265006119719660945432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7969876222341210996748) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 8707836089169320017990) (lf 1990771) (lf 1990771))) (node (node (lf 18143619768329) (lf 1008911876090257472) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772715033) (lf 1080950779504345118) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 1044942875622146068) (lf 53332287348809) (lf 53332287348809)) (lf 8389402689)) (node (node (lf 53330676293661) (lf 131951999451166) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309023) (lf 9298239982621621616704) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 127556502716448) (lf 6376054815) (lf 6376054815)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 131955623329876) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 7305739390291907379208) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8707691961886615994416) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 9297870667660967264284) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 936826793187606542) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576181) (lf 129757942235244) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 1080981565829988419) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 6715398563727063498796) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509721) (lf 127553415413782) (lf 123709622509721) (lf 123709622509721)) (lf 3547567)) (node (node (lf 810742502000967812) (lf 11543314476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362477601) (lf 82471626735638) (lf 4362477601) (lf 4362477601)) (node (lf 123709890961617) (lf 1098992666072973344) (lf 123709890961617) (lf 123709890961617)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 107760394469408) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958062288) (lf 129757942218784) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 40134925950981) (lf 3539321) (lf 40134925950981) (lf 40134925950981)) (node (lf 61026049777679) (lf 131956428636256) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 9076626821371245559816) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 9002893910262034235440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 774704903049543708) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 1107963581577822222) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980596) (lf 9076897092324469669996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007061) (lf 85772107743256) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 7084369473998944649260) (lf 105565532881048) (lf 105565532881048)) (node (lf 123159866687640) (lf 9002749780780306956310) (lf 123159866687640) (lf 123159866687640)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 112162266251316) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 972885279906660420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 9002803831672416895012) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365801) (lf 810731499300388888) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028197523471) (lf 9076861008551869251592) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 1044943977549709368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 98966985670696) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 819741997224230942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 9002983963562884136974) (lf 65426915254295) (lf 65426915254295)) (lf 974937)) (node (node (lf 85837127663781805736280076) (lf 86871887822876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466539) (lf 8855355985369596788782) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 828752495148040224) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 112163071557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 117661100425350) (lf 792708304429383688) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638241445) (lf 9002947946860493013028) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995961004) (lf 7084360455804573614104) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097868) (lf 738667312084975628) (lf 15034097868) (lf 15034097868)) (node (lf 7584211025) (lf 1044953873959813188) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145159) (lf 1008905283517022260) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 7527091324072197799966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 7674584206371291693076) (lf 135804116066455) (lf 135804116066455)) (lf 139104060407996)) (node (node (lf 999886538786652302) (lf 94568603549726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 8855355995265201438784) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1107982273275625504) (lf 14832804045) (lf 14832804045)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 117661435084876) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1044926382142177288) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1044943976341749798) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 1080947480969461784) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 8707754992490189996044) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1044953874765119568) (lf 16443662515) (lf 16443662515))) (node (node (lf 31338296188949) (lf 954875276826345539) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543157) (lf 94562832187432) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 8707800032884510294036) (lf 5973401625) (lf 5973401625)) (lf 3162371)) (node (node (lf 303139) (lf 12885426216) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 9298240000213807661152) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 936857579513495584) (lf 1827031) (lf 1827031)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 100067235512366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115490054320) (lf 135250333057056) (lf 106115490054320) (lf 106115490054320)) (node (lf 827427) (lf 1108015258624950304) (lf 827427) (lf 827427))) (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524510351) (lf 7084252369413516525592) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1044943974328483848) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 9076689893756261417008) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136283283) (lf 1134996726765027356) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 9297942725255005323292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 7969741115451901263886) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 972878684850667668) (lf 95667712540696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007677) (lf 810743595673223214) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 7969876227838769135638) (lf 680011) (lf 680011)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 131953475846196) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276964839618) (lf 1108015261108060268) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 7305793448880598712356) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688745) (lf 918817891967893528) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523156041) (lf 8707529812508821061644) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 1044953873154506808) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 123156241842216) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 675621310113693716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958521)) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 8855301945472603127860) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 792724797103849504) (lf 8389402717) (lf 8389402717)) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 123158187999296) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 936823494652723208) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1062977066414997540) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 131954281685164) (lf 819738700300075032) (lf 131954281685164) (lf 131954281685164)) (node (lf 131956429430988) (lf 1044926382410612748) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057856721) (lf 1099005865581510724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551489900678) (lf 954863182198366262) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 1044926382947483668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16510599358)) (node (node (lf 35736342749213) (lf 105563719991326) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980091053) (lf 1080969471202017344) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 127555697311776) (lf 14832738461) (lf 14832738461)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 14227767374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 7305703361494888349704) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582820) (lf 1062977066549215270) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013723795) (lf 810737553325326360) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 9298239960631389061144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 9076861010750892507148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 9076861048134287851600) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188937) (lf 117653516173379) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543145) (lf 100060793061416) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 747680004065984534) (lf 6510288969) (lf 6510288969)) (lf 3227907)) (node (node (lf 1400995) (lf 14227767336) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 127553751810056) (lf 12819226783) (lf 12819226783)) (node (lf 6510338081) (lf 108859033698336) (lf 6510338081) (lf 6510338081)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 11677581358) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 828752501791981604) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 7969741127546529169444) (lf 1892581) (lf 1892581))) (node (node (lf 83572078723204) (lf 10201096216) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218744414351) (lf 6420178589958019465240) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 8707800026287440527368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 127555160883248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136316053) (lf 810737553727979550) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 9297978754052024352796) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 7305793436785970806798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880279)) (node (node (lf 253979) (lf 10201137176) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 7527091332868290822190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 8707754997987748134934) (lf 1810643) (lf 1810643)) (lf 3178773))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 112162400469046) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 8707502788712033533960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 7674737337554715590692) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 12215148598) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191848) (lf 6641611576436974796824) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843434569) (lf 891789696731185164) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995246) (lf 7674737355146901635140) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87421443301523) (lf 1080958476085649452) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 9297942726354516951070) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 882786895388737556) (lf 119311441748167) (lf 119311441748167)) (lf 1024123)) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 864791188845625398) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 91266847391776) (lf 6241820701) (lf 6241820701)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 639048) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 1107960283042938888) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 7305703377987562766374) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593097067773902854) (lf 15033172035) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12148170899) (lf 864774696573861912) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9002803818478277361676) (lf 14295916691) (lf 14295916691)) (node (lf 132506990739664) (lf 1044949476047454278) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13745439023113) (lf 105558351306816) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 9298023791147809767454) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 9002839851673342902292) (lf 48934106603593) (lf 48934106603593)) (lf 1024097)) (node (node (lf 53330676293663) (lf 116558836432926) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 9298122889031309770816) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 891820483057057824) (lf 6510338127) (lf 6510338127)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 16912449614) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9002803816279254106120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16108036324) (lf 7231952435987167510576) (lf 16108036324) (lf 16108036324))) (node (node (lf 29139004465171) (lf 1080947480969371672) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 711654508266242076) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 792711602964267022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 1099005866923688024) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107210760) (lf 1008922871206674499) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288719541) (lf 117653516124200) (lf 106115288719541) (lf 106115288719541)) (node (lf 103971162662587912732344344) (lf 891795194289324054) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 98967589650476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953509409) (lf 747675611723776014) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510223393) (lf 127557308121120) (lf 6510223393) (lf 6510223393)) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 131953073193006) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 891820483057057819) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 7305703376888051138596) (lf 1876131) (lf 1876131))) (node (node (lf 10201669766) (lf 10940039198) (lf 10201669766) (lf 10201669766)) (node (lf 855780697969082510) (lf 7822131139562495524888) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 44535523106831) (lf 1062977064535949320) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091565) (lf 1044942878038065208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 1008893184392585246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 7822338307344378200092) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 9002893891570336563214) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577650871)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 9076770944255903072278) (lf 1826971) (lf 1826971)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 123157516910646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 8707529810309797806088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 7969930278730879074340) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 7895990173451506008088) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 7305649320498383061004) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 9076689904751377694788) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 1135002774548742190) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 7822230222052832739358) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 1062930883167911956) (lf 135804250415255) (lf 135804250415255)) (lf 139104664527037)) (node (node (lf 86441664369572614550798358) (lf 123155772080156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559221) (lf 1080963973643878454) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 972874282441244704) (lf 15101305045) (lf 15101305045)) (lf 3473695))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 16107044936) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 1044925282630533128) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1044936279760240678) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 16107724912) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 8855301930079440338968) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1044942875085275148) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 9002983994349209714758) (lf 7986913395) (lf 7986913395))) (node (node (lf 31338296188951) (lf 1080969471201927232) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825655849) (lf 8855392005370522796062) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 8707745989688981749780) (lf 6510288983) (lf 6510288983)) (lf 925793)) (node (node (lf 53330676293657) (lf 138549069316126) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 1080987063388209224) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 1062957271447273504) (lf 6375989279) (lf 6375989279)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 138552693194836) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 7674674271766769500168) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 7305793455477668479024) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 89620666974236) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 810733698323644444) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319301) (lf 972855590743441422) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1099008067020685420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507017) (lf 1135024762163740739) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532897460) (lf 7527055302971760164908) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493337) (lf 1062931982679539734) (lf 123709622493337) (lf 123709622493337)) (lf 3178761)) (node (node (lf 1026919682631049378) (lf 112161729380396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 96716463925156082222497824) (lf 96767425511456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1013431976714764496) (lf 1107999865461932064) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p24383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4146371904f8e5e391a826c4dd0a12412e2148e3081a30fdc6d440a38262003c0db80a301a2039468550498cca411e0f6821aa08b19940f68341043540f60168035006240f2821c65f08261e24407882d088214840a5904187e617ac3a7503f8126023c0ab802d006a40f66a38e310a1240ee20c864508693f760f4816106363f74049503982de36a281bce3700be38fc3998e29206e38540f686651f02086c6c2833902c639240498fcb205140de71f8e37206e4062817c661205d40de330805f02e2024c3c48787101e217441687db20621b8c81ac72d1c8d40ce13e820ea063104c0f4865f0422110418a85210e4140be32f81e9205b104c3c087891116203c434882d0882148481650199c6e38fc02f8e492052208c444877f203140b6390902b8dba185433d8e44a053104c32d85230881409e0c480a0a04b0fcc2f581c8a0470044010864f0a0e10d2810cf4b1049407e407882ca03b004400e850b060a048a80dc85d0fb5072e0a98189030638fc6a3852501ce04ca06ac5eb039500262538e44800f01ec70a807d1c6e197c03a8d0b00060004003800904fa035410781b70fba203c41684410a42148c0a5833b1c914066049817182e236a280bc27f041d4056208863b09c610a22a8cfe91a15153e2a7859b0aa1404e03f8f58a023134c2a6500f8c9e141c7e248678832219a806c15d1b51402e019802f198104ce209844102660e6c41450098cb614a42204fb190ba1e1a1a4c17f1f610d1e1a383a10691401e03081b902654016321867281ab07a413e820f01aa400e3eb900191021e527ffc01102913ff60f48229041e3f6c0484445883611121cdc8790f490c4e03c8448861f0c4c1cd830e9e9301fc7a44ffb827a17a42a64ff9822a172c28c4ff78a7611127fac6450cd93fce2ca814f87da1d3a0a5c14f003a052a386c1eb009a07f21b9c37306de2b1a384c70d0c361c227f8c3990ea1224e44987e590fe1f92102c6530409140628085a69fdf029c0614fed8dc61c1a0fbc1e7007209240fb4feb814e031a7cbc6e30e1518261f18f968c0f18242ca86068fff22143ff41b3833206ca26ac4d50dd93fa605380dc9f9f017c7e74fe787c610127f2c65f1fc7104c21f4fe1882601ac2204fdf85aa0eaa7eec2111fb7038c3bf4fd9873e169a7ebcfd714621bcc5154fd78dea1bdc53f4fd5811e1f263e48fd391161e023f7c8810fdd3f4644487ec9f933f047e4808e9f9f104c21f8fcd811e3f2e4118fc991121dfa7e3c9a903a22712421c88510853f1620c804908693f0e52889c1039e27727e0c41303d21f4c41182110e2611027dfc1cf13893ef61b08371176d3eee20884269f731f1c7dbc88910453ed66e08db5043e36aa7d9c1e703ed3ec603780989a6305940ae816f1a613ebe4c481cf13293eb64cf8993025e26227d5c78f0f953ea612b83aa9f4f1b942d34fa58e061d127d1c0e9024103362f583f30ea10326064801301993e862f3871f0e9d3e7e3a6833905413e760cb83dd025206fa7cdc19707be034c0e046fb8dfe1bec31841c9833607227ccc5e31f293e5e11c82bf053d3e561f387509f2714bc7c8c7790f793e3e2e687469f1b1d143a386e30c9218c27c5c2c30db1103e0f580470ca20c0c101440d881e0e6420640a18142004404f4f8980de027a7c3c05308611db6007876d0ed5113603e844c9e6f0afc79b47ab910a1eaa226c41b0a8e199c226475387e21d4a7c2c645085d3e0e32386709f0307b47c04f6988363da27c0c33704353dfe1f6874c8f3f142c2c141058f9e04143b9c7730f3d143636a867489ff13fc28685a69efb07b433282189ef70b6c1d54e738b8e125a225c41b0cc6112a395ce6b0e5639ca7bcc0e90299111e20d84469eef10640f5805500553dd626985a68f33222c3cc4875911221d27b9c65300aa10ca7b8c85d103d3dbe36a82cc9edb222c3e4453d8dc61c82223c53d088d3dae3318f5e9ed314f422547d180a20c1c09147778eee1f42146c291051a0eaa7b3c41b088d3d7e20d84489eb3106c7af47b99eb21ee27b2c4a91ec71dec3df4f618c9a1ab27afc66b08913d76334821a9eb70f340d84f59912a217a0d8c5cb03613d5e20d844c9eab19ac226421d83da19ac10e4f53878210223c7c8810f1d3d461e2840a9e9f20743cec8790f3921c644088708ff31b8c382477d8efa1fe27a6c5c307961d1a7a5c88b10313d26335821a9e8f217c423c895108d20de3d888608ef71dec41b47e1911e1f82426c86510991de63bc884a9e8b213443288009e7b066479e4f43903e21743e74f4187823cca785c5cf1e153cfe3fa88850f653c3630a8f0d102d3cf62e883d103653cee0fa8e249e7308e414d46779b9e38043958e0c8ceb19d430b86769e6f0f042024f3583de07c41d54f33847209c2798c39d05353cbe036809b00260372409c8130f63223c3d84f2d883a107c2d34f2b8ab213442784f2989a214ba793c2d51e4b08e41e383aa9e470f240898f089e4306cc0d783c902453c7e16883269e3b045c0c94f1b8c8619b2433c64f0869038e44487d281c3038400d80e28ed31da443386148fd321fc3f447e7912a1f9a78cc0e900553c5e0cd81ca9e2b134c28c4f1390223c4644a87b88f8321943e04f0f877e1012786c88910cd3c2e0cc80c1079a06ca0d8c199022a06c2784c1990361) (q (ReplayFast.packedGroup 6 0x83c1bf87d307ea22243f682bc8ed7183c305878710ba1f6c829820e8b03017c01a863b011e1604723473f862a0cec6c2816300091c5632d90448e2307b482581ed1c7e38dc02f8fc08cb7017c04986330c1e182c81e808f0f0e21743ed87f10cb638541078f790cd9196e0f6904b03da18cc33782190d7e1b444018277057a3882049ce430c6e38c420c80930cc61122049c60b1c6e017c04981718cca198470a8e49203240f47e4409380be390c31b8e310c6a391c319860d0c16024c71f81710f12203c41690291c921606371858082e305c400045818c1a182c3c48787101e217441687db088240c4290852520ce3852049c05f083240f4283808f086a3e143c4804f101e20b422085210b02170424b859d0c0902167208085012507960b1805b03c90dd60b1865b00090216042864106ea1ad6331867286eb021471b83750cca1ad470a437f86fe0e140a9808d005a00c48058d470922045c21b46df8e4e38fa35ac2271c421aa636886748c271aa4356873f1f510dd61ba8e490cb6017c20986410cde1afc3688e451c4208c41138e291c2a3e040f6821b0432361418a8277201214a4415885d10f6220c35b86130e290dd632086610cde1b447108231044e38a470a8339208d0cde33182ff8c8a19ca0f2c035202a028e7e9808c812b411471440859ed638dc02f8e43012a38a419b8e15044e388405186230c2e1984722867b03ca054c042837505fe15460b88e3e86eb054c72483831b5205946a3830506e90bfe7218e450cf6198472486170c4a188c32f81e908260c542a888251056222c42e886f10d220643ed861504261b7c13b8e4705fe38c421484dd205e1c141bb8739059a0b1c35f82410d210bfe36f8e470a0e40bc3828f8505fe3e3a2a8ce450cf61984724865f03d2104c22085210aa238c42c284dd08521c4478645519c92161428383758e46391a0f2ce490cbe07a402f841303ca38fc81488251046222c44488690efe185404686df006a00c47238e311a8e144c182870a83cb392432f81e900be104c81e808d0f021e24445880f10d220b43b540a39c86028c71f817120ca0cdc70a865f03ca07a402f8413205a0234018900b1a8e0dd4220882b10ba21ec2a880350cde191471845518d7e391433d80cd0d6a129c2a841e582e20c540028d8506764192002c05f0826149422088231052222443c877f0f4a0012051ce430146054c0f283831b5205740b28d851a8e0c140748e47029a14fc3ca41e59c86028c0f286730c8640ae72387958e4639223b5c6150e2211020f2c33b201a3612051d03d066e385432f81e900be104c04687810f121e1c3bf87831116203c42e8889110221a440c876b105a1f6c3d087c51fca110429080a320561c8472490091b0a06041c2814b0b0e0fd40db85ed03ca36a2051c1e9062a084c13b80a31b0a0cec7248e450cf61c4430a40a38a42028c0738d47030e41342c2433780be104c0f686651f02086c6c28315067239248048529104620a444488790efe1e9419b8e3f02c60016046800502690cde02f903d201a023204ace3700be104c11482311c2a38840f686650432416c14982771c8a342c32b843f1046209c44488810efe1e5406c800320720232049ce411ed60cda000c09300020252825ce290672086a81fc411006a10a27bcc6d120a90dd629085251b0a05ec7bc43379c820dd419b4fc182e6024c3c4880f105a086c8148e4908260d046c2852520b21102401c6d107f23882359c41920950dd671b864106ea38a44018e150d6600b401a8031201640f47188d471c7e106424884370a2640d2359c65f03d2017c81f820f0826023c7e787810f121dfc445880f111221a44168fc11c92198481886dd0c2a1acc722503f80be104c3ee87d3101e2224416877f0882024c0478567207a38fa401c05f082607b43328f811b0a086c19c8e4920121c9c4118e3f11121dfc81f437580be1ccc71f903d011e1e243c3877f101e2174444882d0fb60dd470a865f1f823924330905120610dd602f87331c7e40f4047878710ba200c3c4880f105a1e04445881903da19941ba831504350dd632086650cde199481e805f08261b447228e210cae1ca439784411c92391c29083750dc60584833c7210682361219bce411ed60cda82ec411006a10a480a84e520ba391c1828d46a0cb1c9c72450638f621eea830c23d07553f4e7e98818a0bf00d480a505d806a10a480a84dd1c8e190c7cb50458e6638fa32ec1e90cba0c841085037837236a2817c6dd0dbe391c321870a866f390c7208e370826017c81b903d011e1e243c3880f10ba20b43ed902f062a410c70a90451c520ce419b8e4920123612822d04520b3195c722504580be390481e808f0f12203c4168413208a361480481610f0e21743ed902f062a410c70a88030f02222c40c8fcf1c92390433281ed062a104c10c905920b70a4c72284a71a1541661ba8e20a097014c21a43758e5e0fe472383750c861b8c16f870b09ba141c825504580be40f4047878710ba1f6c81783152086385482290498e523922821c1e90cbe0842817c05f207a023c3c4880f105a104c8218d8520123924824902ea0ab3884829c27f1c89410e3bf888920a638a40c090552086385482bc6651f014156822902fa05e3852829d0531c92196c7e090491c29414e330853f0e42) (ReplayFast.packedGroup 6 0x1e0e44487928e7f390433a86d10c8a19cc31186610e7e40aa2c0d0270b011ade123863708ea1daa2c0ce210006390462d805f08a640f471884351a8e160432a86651c2a39140f486b3844e09fc10787d311121dfc6d481650115160615e8c5a8aef21ec15c40e58046039215ece410006114c17f8e3083c707a415e41cb9c5239040e5866103c515463ee880f10f910d632280d4867f1f4c444877f011507962f1860483c7401482741cb8b02392206ac5090d65021644a8805072d00163d288790f09000e72080850006001403c8d0b00e6316c03e8d8500fe385433180570042072c71f80d51c420cdc718906503c61b44721863720ba206444588770d6d078e0f2866e81ab072c71f8163044e00043c3885d0fb603540f041cb8cc64014723813f9fee1e52002c07d00e601fc62d80571c2a38a46c2800501ab196472240958cc63fd2004c643209d00161148fdc8007021402b8e411c6e0024001806f00e201b46c28e151a16197c00280a0801b0f9c205400781ce056c272803f0211001681b81ca800739040428c5b001a154472080850012316c0018e151c6e197c09f8005000e3884006807500ae30646d481651a8e40747238095070a100406a879481af188433740d58a7e03540a54095862a342c32f81e901ae084c04a87dc81af035c685400780ea342c02b822703c21f4c444877f011e40f40038e3e801b001403a8d0b027e316c004805703c6003441188890efe38fc62d808d0062351c8328e3f06760e0c1829034801b003471b41e38f4e38da0f0c1e9044e40ca002cc5b1b0a40340018d851c2a002402b81e11c6e197c2098e3f0a4a1104411888910a21dfc62d8005011a0c840188e491a8e15dc6d441e19b52316c81e80030102361409f8e371c2a197c0f4841300ae004400e808d0f021e243c3877f0f06222c407885d1112220440c882d0fb61e843e290090882392429081e11a8e0cfc0908583033e17b40f181b7025e038413b8212827f054c71b80031c2a197c62d80090826015c7868181027e05ec71f8d47006202343c4880f105a110421a90349e1b054c71b80031c2a197c62d80090826015c6c280811e1a38fc2928441104622244288da9031a41942bbce3f0bea15dc39684dd1c8e190c1828f969e1b054c81e8f0d01190dd633083749e1b061c6a38d8502a6197c20987890f0e1dfc407885d111220b43ed87a120121104724852103c319840f0831506eb1c8430d867283c3039c32f81e9042604c413b81b701c1000e62d807b1b0a3c3471f80771a1600243328e3700ae007c0b181e100060dd410b82771c8a1fc625387f101250dd618a833906ea3922786c07b1b0a403481e80771a1638dc02b81e08f4f40f40f0c08d0f120256407882d001b024c72240099c6e0024050807100de01b468580571c5241140a98e151c52361418d81851b52351c0dc80e7026239143d3901f0125002671b8c5b001202547148057001a01ec03a8e151a1640f481c865f1e19003681e8e2900ae36140f0800d1c2907860b08f48801b38a46c28161207a104c02b8011003a01dc6858da9037202343c08783001a222c44088190f8a0cfc090819f07f6078219fc33f2099024e32b84a71fc5003633290050125002671b8057001a01ec03a8e151c52316c1148d0b02a600043c4880f105a00247f24f0d9ffa035e1438e44801b38dc0c880571c52316c6c28f0d1c2a01dc685866502a6007c81e808d0efe22243c987a11b5206e47bc80771a16015c18a8131001a002406b4f79842e09dc00480da9e9308a40488fdb1981079632286431c6207947234f0d8452197c7ee4cc18636410a564c18505d102167208f6b0109207e0f68f488a3f400c06c451b82f20272174c045012d027e28d85970a3d024e6a38e291c8e0c3c1748ac8810b39040428c5b013e024a29ec03b01ce13940d08106886b14842918e490cc214f204fcc190136027c0248045008606247188d47198238fc6d484e50342296415d89b481a3106421a4093812618cc06847f181b2400441340d19c5219cc3309048812738a404980d11b090aee2e581ae81a3027c0bf9044812738a40498e15063638a404d89e9146a01141b5836f144a291416a83bf0611024e71b80691106330471488691c6200ec33281ed043209dc20986750ce61afc3208e4308ea109c40f881710ba22243f888230126388412380d10575220e021809a857b083c15e887b9fa21f4a434c66505fd200e44487a08fdb129c35c433f8a12142c19f8e308127024c7be476b8cf61a4a35bc6bf1c8a1964143867b0d6d04d607381348e2b198c7b4429385263df236fc27701bd183680d882a891f123c24085a68a8315042d34093a0b6391432b8fe2810b390404287150126183470a82271c421aa436f4257851e095c056823e8dbf39243198e430c6a18dc7238e310ce6188c36f873f8832141c3858f850e0a0f2c7c747158c661c4633086728c1b18cc1bfc6650ce50cfe31d8e46867b1b9c1d540939ed6024a0b8c33d067e0eaa049c60b1c6e017c0b88e3706fe406402f80930c6640f4047860d1c2a1dac710865b8da219ba306ce4900be183481e808f0f12203c41690091b0a3e042c0c7291c510dfe71b805f012618cc307860b0cb638fc3888e150e2a38a439f85811c62106433786bf0da23914710827f0ed6))) (q (ReplayFast.packedGroup 6 0x383c6d182e50342039c08281f882171e743e640b580da3bec7c18d6d1e020a4c73a87851daa00fc2728f85008e010c72a8cef0c7e02840a980b51d6a0b940fc87cd0f3a3e0408540b58c7e139401f841103d209d46d18e0f01ce019c0b487970ee61e743b387cf103a3ecc05a842a9f0b01b404d4f8380da011404d4f818342383a7bcc1130792173c78444e180821e1c0fc84dd09c138fe0dc88671389126e3fe8326892b12542cc849a8dbf038c282887d004638fa287c65f00d609fc24e885c8a0b197c03580e30dbe083a27ec50509f904c60738159026101a6034850e9ee70dec2024f69875620e612d867f1ea9182e01d8471098220ec41c8f4b1f6e182a26ac2d506110b6e16d84d49ebb08f43184f59a042024a7aac0a9047d036e03080da9e93089440a4aeb8ae6157c57540db8372036a79bc0e7200d3c9e41e84c09e430fb41d54f0d8b861d02198c331029939261f184089c8f16fc28b4e458ae6157c4cf4e4387e639062f58f169c7f0c540a6410f821e03ca71bc63b0f0d38c613e820e9c530124710c64508652cd61438b349c2b09f443143eb838a0fac1f782149b530f0c7844d8587ca07126a3c0710135342e2f581c690b3216471541af8b9e06ba41ec83d1035330618d8a3490cf17940e345138a26219a44ac0731ecd223e039844a911729dc3ac8a48911327b425a89f0910b11c47dd460b9f76182c7f148819c76113c719485d90ba21e243fc06f013521ae2f28f1690cb17140d7486381b2400c107485d905a10fc10748599c4a089470c451f850e147c109400f8f3a003a309c6490c2503c679680f0826701a4099485787da3e7a3f6c1991e4114f632b87ec82d305a429e48198832206242ac043012d1ade36286b683c301740f0465b8c82196a40ac06b198106960ca81a48377065c0dd41c1832e070239ec7370e7907ee0f381fa83f3079c0fc41a7832a069a0d4c1950351068e0ca81a2884b1044212442b882210aa0e1c197038506fe0cb81be837b065c0de421383d2084a106c1e9041911062098440841f07a4107443d882610f2221c41308851f0e40a87c28f6f20543db47ad902a1eb2407c86510c51dd640787748f13203c3c4482b90ba20aa3c8c85d0f2120d643f88348fbf21fc3ef47f5910a1fd2404c88f10111dc644787709063223c418480b912a202a3fdc8950ff520f6440883c8f1b222c3c6476791121d9a30ac86b0c29164e42b859290a721642c9480b90a6164a404c8550b250e5e4048396900f202c1cb4771900e0e5a007c771001d1dbe3b7800e8ecf1d9c00747758eea003a62dc6290d55306632f806b093e3f8a15dc1990575024e032809290fb01ac821431388360c4a102c1eb040907de31c81f690f301ac7f248778bc63fc2437c5df1f35216e20c8f8690a30f8c79b444780fa111a26dc4191f0911a603e8f68833b19947c140f3833a03ca11fc1ef047d08660f68218842f07b410b441d883a11a20d6c199035906be0cc81ae836b06640da420383d6080a0ffc1eb03fd08060f58200842b07b410a4431883210c221bc419086d0b760f882dc883f107c26d41fd83d607f20e3c19b038d07160cd81c488671064219442f883210ba146c07b0519212e03d905684af07bc12b429380ee0a4a420c3ed1f41087603f821c904710647b94819891210ca409c383077e0e12406c4d30a91201609b802a84eb05f47c4426f84de0e7413a47dd81ea063a274c593072e13a442d47d380e63d623e2c3e91e4d13a6432880c89c30b7c091443f901e1f72214c5970a910cbe19783aa884f01241a442e9807e104c3ea87dd1116203c40c882d084e10a4220843f09d213842ed84630b260ba429743418026037a146c1ed06823d7210dc1ed04360864197828c8f4f208c444877f01191e963338ff68f4321843cac88f10811e4e16f81088cf3204c1ff450f882619e2078cfa70b4e03c426d45018a1e14023c3c41108511cfe20d807f1ea908460f4821084af19fc12b471587960eaa359c03102da024233cc525088116060f490168a8b164c174c84b110a215a0e5c035011d00267e980908007390400486630836000c0e58c5a827f060c17440039c820024331841b0006401419b8e471c62117c09f8e3e8a8315142a0455180fa1c5227ec4fd0b4d11262e3851885ff198c15ec41b039701cc22440098396015c71b84131c820af462d806f00e201b46c28e151a1607a432f80090cc239147248287094e14a419085808013000c72082bd18b6002471b82ff1c6211448138e3e801338dc0e582bd18b601c470a865f00da342c0378d8500ae104c7208e2906361544710822519821f74407882d001219847228e49094e14a4221400983960af462d806f1b0a01c470a8e29063615440048e208aa338dc0e582bd18b601c470a865f03d201b468580571c8219d435f86d11c8a390c143867b042615443f640099c524124720800903960af462d80571c6e01bc6c280711c2a089466087dd101e21f40368d0b04fa197c00f80211c8219b482886bf0c6219e43f68e44857b072c02b8e370006390422c84531c7e38c481e84351a8e0af432a86651c2a39140f4873f0d66388215ec2bd1c6d1836445886e8b03084c3068442839738dc00181cb0b0238fc22c845118b638c43c2c0490135160600185810e7e38c4229902718b5) (q (ReplayFast.packedGroup 6 0x3c141bf8e0f02ba06e42458291038a001c6538f010c8a3b541178eb5044639d44c489c703ea272c1bc881f1dca114c4e8448b9096368c0038ca702ba0a4c3328f7d042e01fc7728d2d094e0b1c1bd899a884f001c65383f782ba383a15bc007194e0adc73a82271d323c0412f8168856f3c04098c64706fd003e3d38092800f003c00390271d69001e00383f7056d001e0218131000e003c04d834900da368c7078e3f1a590fde09880071e020d340078645086a21a47e284271ada39d41a3857f1b46056418d8aa8856f33bc0988007056e3bbc0078f011daa12542388b75089e3b940398551111e2b246d1857d1ada056455741319e020adc77783f71a5a04c44f680079e02001c74c8c2f0456089472a83eb1ce90fde036888300da001c15b8eef07ee122c3b9c0470135122e74c8cef1caa09bc12189fd096a281a1fbcf011ed63b9415b8eef14ae113c3b942b7801e3c0451580071d32234473a822507ee33046c286bf0e5e0fe478386431e6e34b40368f6b098e3b94035820f0fae1fbc15b8241091633bc1218e551e87011c100448b80da2b24021848b014e3fa47f780df1e120fbc7984f37800e3a646c283f90d7e234473a8cc1044a28ac03181e29b0b0fdc2664cc1800e330474c43f791a239d40038e9907ee330613f8f0487ef001c74c8f01001e36144688e750bf60d342068cc11ed63b940358e0f07ee089451581e29b0b1b247824cc1800e3a6470783f71cea0d34037806d1b460d1c0e38d2d063606e45a248d19e0219944684a2b9e021954468d0050e5e3c1a43fc03904863eca433c03f05ca07e2414c0470691209e033831b0421207627888039086164a3eec651040515362ca854c8fa70f1c79940f3827203ca1f5c04700e2041a0b4c647040104c624f881c80c3010431f876f05ca20843bb81f8801f3bec0038e99001e0184772813107d639540b4802d009201140218ed51ada33bc22884e50486079a3b7c4e50f0d0fae023816990fe003a098c06f000e3a6461781691caa011c04b8eb5044a04c20b4c21f04563c0473a884b1d6901860078f0100de3daa007c00f19de010c7c08da307d634b40078cef00863bec0308d471ce9018629280610086001c74c865f1e0205a4414882d073610fc7a48eb50142054c0c18e0f1e6e35b20b4c525088205a4228855d9dde3b54322881887d7003c67780431f0905a629284550881003e77d800f02d234b20f3c63f1f663d0c3c3416980da02c40038e99013601240238ed51caa09bc12189fd08a21f3478041319e0239d4083c6650c8e02e6823821904061f1410040b58ca6080a007c0a1000e3a640678da31df6003c6b681831c1e3ad41fb81b9016a10344e740b5838a071c43383e50bd22914527855d1499003e0a980071d3202946d180610162039c01b87dd1c1e06840078e5504de079c12188a901721e3c3b7400f9b46039c77d8047081e026c783807309ce3b942a7810708261494468800e800f001c2868f00800f001c73a8071016a34b477781311df6026c0508049008605fc76a849519de383c6d183eb08e206e44e941318262001c73a807108b61dca098c0071cea3c1403880b51a5a04c477280650126129c413900102d233bc05280d904ee3df478047a38daa19c20b4c0071cea056e03888828267194c10040db81b6383a098c0070fa639d2003c13100de001c04d8275008e3ad472a822113d104c67808da3103a05a46b68d851df6056c0738007016a34b432f8525026606e4707409780de05f404b4105868e3302003c0a10f4639540828ed50c7e001c8138eb5044205a46b6803f05ca07e43e38803016a34b4031817f1c1e368c0dc831b02611e8e0b48d6d020a3b5401f8411000e409c75a80b51a5a018c0f480470692368c70780e7063606e40988f010f46191c3b68201014a097c67741059e9e3bbc00390271d6a081c0b48d6d020a395441186530912109c7e28cef1b460d1c15d8e0f063606844d8410582d235b47a78eef000e409c75a900f1e0e012401e863d04423c043228105103233ba003c0071e01027e0398784800f3bec7a78eef016a34b403181e902d235b436a8f871daa11442728ee500e6198c04d8671008e010c3218e5519de3c1c04f82eb014a001c6d18275061e28aa003c03f0822039c00780069f0f3d3c77786d5016a34b403181e902d235b402486450f0a2064338807300de33bc78286551dca368c05280370826129c07385251f071dd441684429e9f361477d8455103a3c026c2c207016a34b481380a11d6a05fc7078da3068e0fec0dc831b146636144e6451f8942196428f416982d23bec5a4c185014105a602281691b4601bc28d41699c1e049c2a98045016a34b40dc81691dde3d3c772854f0a4a3c0436a8d47014239d40c18eb5068e0c6c5a4886709993d3e0228f4e82d3011405a8d2d02d23e067728f4f80e6026a40ec2ff1dc905a609385530872127c292854f14e102d60368773016a01b4050809b005a011c02280431caa35b4677863f103a05a475a82211e020a4c73a4169831209d477d8da31c1e13940b48f4f0f0d207603680b50136011c72a80a11e020a4c73a82211d6a062477d84510f9b3dac772479788d6132205ac06d016a1dce3c28ed4816b02d47c2802d008e01140218e551ada33bc31f81058142409c0a9817f1d6a) (ReplayFast.packedGroup 6 0x3c3e21d85329e0f145c2cdc59b0c053c1609683269ddf17847774f01876a16cc05b81a9820606a277dc5bf0c053bbe2bc86029dcb3d8c0e14ed5906a1ed275ac66705793a6632881fe9ceb10742d34e5587c20ddc78741fd80a207f271bc64703fd38562e281b29b4701f47b34d6d87c20dec2044d2d80ba116432f80911f961102677c99b131e034c4c44ca78c8e3d0a618c059011500060b588670f920002617c0751e3130b632f820e8e2b1c2c38282d50e291f467ea887e82a3142c3e840e580ea03940a84b758096031a5b3c5e30e9d2bb6004901495cf13ac71b476f8062117c3b74aafa04221e20e2c6530389214e7a2852e903308b431e82eb01161f363e481f88c23014430844e18c7e1382373c6e705b902e6329805501711e0e57384b115d91af6424852a8ce3013c21845138c52186438544a3805e023a245c059011d0c1e02883070fb909561818202838b0154068410b821607e2098c46b1f75001e0038f0081b3142442d402d8c8a128a003c02d0ce23a640e28f05000e329c61780d91dca017c098848b08b2114c6778efb1daa09543c0877f1eda038c06d8e750cca01dc2c08e5510fe18f45ba4255886a35b40038ca719de00bc3e6808a82633c1406c8ee50cae001c653805f0ce23a640e281311daa191412a8e7504fe143c1078eef0fb63ec4251808f005e33ba12ac1311daa3c1406c8ee50cae001c653802d0ce2071461780770b023954289803304aa3bba2c0c055020d144e32284a319de3a6472a826f04862d9a252c0530a25128e027881882633c1406c8ee50cae001c653805f0ce23a640e28c2d186200d47e7808f0946129424e87810efe3d2c7b680e31f6e036c2208e750262395431f887f0f0e3eec2aec5b309a20fde23d883510a5078631e887e81b719642c040d99e6e00b63388e991e0a001c6538d2d0502036475a802d01c61e0c0f08e751096368c06d84a7155d00b606c8eb5005a001c65386711d3201640e28f050efe1e2c047808b0d7a33bc05283f71ada15740ab8ee51b46195c253884b1c2a39d21fbc6bd19de001c6538f071daa114c22f83f71dc93c1e016864500a618442198e5508d6090c05e46bd800e329c2458ee50aba35b40258f071daa10d477d84610c8a1af2783c48b1dca001c653845f07ef3bec2a883f6805b001c653802d006600c472a8d6d0c23191c0cec301040503660038ca70ce23a640e28f0501b233bc0ce802d006600d40188e551daa35b432384351df605cc308877f0002118435ec8191ddd18460038ca701c63edc0f086bd155e39d20cec007194e19c474c8f05050201640e28f890f021dfc7b680e310ea078473a86651f0e184435f819d1caa3c6c35d8f068d7b122c04941e18cb2078235dc2e71e91184635d86110d7903660038ca70ce23a64782828100b2071401780a51f121dfc3c18f8701b13e260038ca7011e022c0b9816102d63bec6d18d6d0aa210d477284531da93e1e0038ca70ce23a6402c81c51e0a129c7c38ee51b463dac0b0807f011639d43bf865901c607827c3c4a71dca3e0603e8f6a9e9f18fc7dd4f378cc60c4a213c659005e109a338c6711e6d3d2631e81f89e6f07144f448858c7e2212232c4650d010d1616a83448217042c0844e3f8cb2083a245c007194e122c229804f1da91e763ce87d89c1f0d1c18d8b6c9b0b170c3a34cc18cb20174213c287011e3f6c107437f8cae095624e8fce838b3c140038ca7038a00b4780837f04aa33bc027804d00963b5472a8d6d044608b4117863f1cea3a6475a86650526212c6968da300b2109c04687811e961e1c2758b75a00a3c1a3f8c6d5059d09567808007194e095474c8227045a39d40988e5484ab3c040088007194e095473a82231caa01446b68f6b1dca1434777821b0f9b0594707455d800e329c0ab816d1b46154477d4255800e329c1498f7d1a5a09dc02c80a50fe21f320e2cf05038a33bc12a8f0106ff157472a8647000e329c3388e99044e0dfc73a4671800e329c33a86710daa3b9422b8eee8abb001c6538223045a3c0473a8e990cca1574557caa91dc919c60038ca7066e143476a845d1ddd15760038ca708ae114c7778ed5056f1b547fa4255800e329c15b8f0104aa3954111822f1cea3ad442583f787ee368a12ac007194e30bc323820304020f1c2ae8da3155e39d411482271d6a3a6412a8670955f01ec08346718aba368c0a98c2f05ea0eac2008335070915760038ca702c2055c75a83011ad90ade0038ca7005e157477282b71a5a016404687810f1a3c040038ca7014a19c472a82231cea2aa603f8f6a8ce3198c0038ca7005e30bc3238201048202f423584331daa11c477786710daa3a641138e75145701fc08342b7800e329c78082b71d320a4c73a82231caa234632386b48fdf19ac10c455d800e329c10d8eef04c634b47808007194e30bc15b8e99052639d411182291caa3ad432382030402097412a82f507560a542008f6e856f001c6538c2f044e08b473a8e5500ee041a131c02f001d086e32b805f005e12743d38fe2838b3c140038ca7185e0adc72a8223045a08bc0198f011cea3a6475a8293109619946968da3038a098c10d807f1dca122c213800e8917001c653845708a61572007c059001d07160038ca7056e39541118e75045a3a6478082931a5a08bc75a884b1b46)))) (q (q (ReplayFast.packedGroup 6 0x13062f684c09e9f01047a74c2d80d630b2869c3c520a9417e22f905e95cf00fc573411d8b960472868c5c31ff91e9620d87a48d73129c3628657050219ec35c42fb878606c2075c2fb01d504ce02a81329b0b0f146c2420580aa08127ecc48708fa3f643a343e587ca094a84bc5bb212d19e62dd8679212d433e2bf8602a19b06cc84780c682372fac3268203023606d2865c5b501fa0ef40d2414f8bc6053a7c9c5c1098a17fa798cf93037d1b9e2ee812b037d1a9e1618f31080d0e463538f8e86570fc43a64317872a0f541ff831705110ca61958391065106f62ef8f65037903ae07586e689c33d2c7b684e08f0f010431f8786a19301bc07481790299431e0e681d5137d42b632590aca187127443c485d80d621727e7c0410c7e3eca60dc0771fd1305e0ee81d715192a3e0e88a8e90bb197c42e40018c7e0002433c63f10cd304e331909e8263127c7e740cb9e9604c40654bed890e208a5f5c04d218d2fa66098be917d608845f640d78c821b4406b90c29827305c11782291825305e60d8223182d431e32682690401196e332865aa18b011c86050c38da219043564faf9f5e261a860c26120a142fe7e986b284ab194412a50bd902e09dc85e410b8c7a0bac08550bd81c6083a106c22704fa058418d8c311fb608323d1c6470f452c9e110831b164d42ae32790aaa177141c38550b98c7e01047eacfd51f6542de111808e90c70a1c32c84a110c534b62be8444907b20f47dd44c18332066c696819903361302853c9db039a26fa3f7c07f0fdd34b669689a703ae26fa696c1dd039e276a5bfc47516fd15de13f857701b511b6236880a9077058c2928d2c8983422452744258c960124853400b893a11c4227803b0982182c41d800b0f1a02f207ccf4b0eda03e4212433f80ba0cfc06d50b585520ac450450b38ebe287a858c64101ae1ab27d5cfab017942be05b89f4a15b121c855c507085d42a632590a7890e10ca851c05f045e428a852c229214705cc04850a18d9e19d284fc6410cdb1b3c33650998ca24262045c05b02ae022a84ec0a5017921ee4398f711f7504d602d815702690ae613f865900ba0ae443d820e8b3f167c84dc3a50ea13e9609581bc8cd717241e58fa4817319ac03f80b8a1330c0c0ff5097816e069a84ac4b10b5a02dc0d38ed5205d424e32586490a2942462d88f88a11f3cf4025907aa05f16b4817508d8d361a5431846fd8dfa1c04318508b8c46185c385438d8bd204f40e342538bd204f40e4424f84a60e3412750858af64212844c9b303a2273a83acec3192a114c76b4fa1889e117463e455da0ea15747d050198cfa10723adc4d10ab613c22aec75b13a2157480c8a44a0f7174483d501d87620aa480e507d8ba20f443a250338ba240ca83bc5d120f90a862f3874e853b0a841d1829c8577045415d5073854e407611b82508abb1d6c2ae8a44983b1344405455d93a21d6c839855d14b717140f2455d93a2295c2ef84ad2102171483b8197144a0d9c2f1901d098a295430184630afa296c1fe875914c20f442ae87470da63072843c70f0e9d421608a85168abb0f4479e81b10e8e02c452c86830ab9420e1f88750a1031714791507d822641ea83bc75b13a241f483b507f8b86079283ec5c320e641ec0c38ffca0f70f44784507987a23cf42468f8ea0ef401c83ac75b148941ce4da81cf1489412e1f390589feb1fec3f9475ba0961d6c4e88f991fe941c61f1829a9feb27f48388ff514ba0a944f490730eae2982839c3c30ba23cf478480b11ada416c07a8113146a1a0c8228a24a0e300341e18ff4a0df19a410b506d878a0032835c6f905e110161f38404a0d31a0c82d506787c60b22832c4b914ad41761e18d6ca0b70f143a350178b8a0f0c78483e70bc6405c2045059877e0df42044efb8afe3bea82bc7f505dd41561f38408a0a7179c7ca50518c9a0802772c3df0d62177c23180d31dc93cee15a8f3aa09f1ba420f504d877e1022825c9d11f3229740ea89968f831f04145504980f60852822c3b505a20d440fa82ed0fc6094a7eec64d03fd201e10483dd032e0e5c40387ff0fd23f723f5c7710ffa0c8a3e0c7c10fd5410e1048288a07b13142e081e49ddf16fc777503985a20d54177503787c60b0c20550358fc60bca819c3d10e8d40c61e881b08fc71fd43f1502f88c611ea443c77d110d3dce1f08f728eb71d6c4e8502d858a0032815c2c5081940a62f1902187da1d427e0c3cf1f81407e2ce8496a03b1d8452f501b8efa211280cc1d714b911de2318476a02f061c301501587ba1774097871303860c9c806c7ff0f79402e2be8606a013193c2194efb8bc63bea3adc75b148a073c0eb89b514ba0f342e2876114be3ea4803c75914c1400e1118e5aa00321143be82f29ffb178c30147b78f6e21127eec32303720a225f0c5df01a6070a5efc26b0c9a080a3adcf991fea0f9c7fb83c108160b143ad8bdf0eaa2f823adcfdd0eb629827fbc3e707823fbc2054ff594ba07444da4fef9e7a174413287469fcb0f0415f8f189fc7134c2a5432584120c927eec2c514bd3f462f0857d0c0512ae23184aa9f9313243034fc18b863ea634f87469f4f3d8c2554fa193a2074c4cb4f9f8cce11127cdc7470d0611ea772cee509553e2607d81a49f0f10141d1826c823b04747844f49908613b278cc3e30815) (q (ReplayFast.packedGroup 6 0x16c42d689b683c709fc0f1517f8766069a5e1cec708a63b6a136c1ef04d913662d685ab178503ce26c80f2a2fb16b42d58a64a2f7208c217885b0c9e0c3a0f1c65903c5385e70b84309c4b0f2c7124b1f8b6216b42d58b1ea18f431c4c481db134d431e86381d1130d388e1dd82b30cf1385e1e48119009e06b2632ce231cb2088c6384c5d9c2e319410f8c5c9c2f08b41138e1686870d0c4e34f4390460c3a1a1c9a7212e274a16bc2d507da0d0a087c2d7021d305e3268f4281e70b5c0794a8f941e435c50d41df83be2a3c0ef8a9903b62bca0efc1df182d2a3e0ea8a8e8c97192c21744378c9610da17ec57305f945e652586f314a53c86039877295d31ee40df42fd8abe15a457442f585fa0bd2715c2d51e41386687087f898bf317c70c8221045e319a70cce5f0446320262fce2b1c3208a462f51779c9632641118e6aa2eb15cc2b78aaca2e745cc4e74bd18abe15a45e8516f8c46107a844c6470e212d9684481dd03ae269a4f0c9e116c945967888f9c9b6f0a0413e8db694f315a453c4b65942245948b78b649cdb0a0413e8e6c9d270a1c74947058c46185c3825173938e0aa44e4517199aa0924711516d8ae645b28b7c2a713cd2b4656881d503be273a8b6c56915b12b464c481d71329278e18686e30ca22b424f0c9e113ea0acc4f1516b86b6264a8b4c5d50a55459e1b08a3293c30aa415689e08c5b18b43128720a2cb0a9c4fd4125803a0044092428387be065c14151638bba04bc0e14ff59fea0bc28adc0fb0256159c1ef915a99b333640d08d52a2c3172437d8744a2bf1a2405b824ea2871bdc8a1515d8ace04ac8add1010dcd0a0e78887fb010a06ec14183228fc71c3c3a541fd8e1a07f40d642ed8fc60bb28acc1f51c5943c60cc90f0801b0f0c00650f18ba243c2842c5cb21091f2604887c91f6536361e190548fbb3ab46c685291d45080e3ee82030c9a1d0a887c013221d455e009801101b945562f387508dd33cb437485a6a2a70f0482a51519d323f743a050ff87ce0f1487f86430c821d0a8a7c2d1201b0f7480641a9876e16dc0d445058a0a1f1a060c3cd0181171e74c8fdd0e1a08140fe85c6a0cf419c204514d9d323f743a1514b81623cf28a4c2d12285451e1d782f084f309e4191475b81fe1d6a8a2c237076a1dc287ac2d106a643d28a1c3b71e7e44ca8a0c6990d4a436289fc353064d44ee1f3913a8753159c1d442718d3e09c43a1513d85a20bba1c8c3cf07213cfe0818f3ea2770f0420551398d3a1d0282bc12b02e90e5e82b839697b7040c37b82f08eeb0f142044299840e033c14c410197b61eca07bc0f702021dd289ac64d226944de3238202a26b011c101506b820641aa899c3b70b6e040c0d250d787ba435a898c6170e0d02d602a80b4a25f1ecc3fa82eca01b04bc2ee8327201a06fa7f3c2c31fcd44b632187069e7f3cfc178427184e209b4895c04d0fb944a61e590030811449e8319096a24b0f8c1618f50a2470f2c87651218022048260dc29f18360a6a88fc01b0022031a88ec3cb0e0617243a44bbd877e40da2e3c5c70932168428e46ed8dda2ef288dc3e922330efc56ec37708111bb63768adc977b1bb45de5117877e392282cc3e320b144561ea83fea227191c321830e8c5318a43108720a22319a43904be7a01a0c8a355c6210d552f665f38bd89eeb171c7ba510f8022037a782c7131e0944063de8bdb8f5605d2328c3090ca20c325eccbd917b5224e449873c8ab717742ad9100a21b08dc125510b88de3d3a297c71309a21564097852e872b0e5412551098c92190c36b50fda1fa373a883c71322071344798c5dd1e6143de2db9102a00741ec182907c90ab215402190f69c4b174483d83050e9131ce712900318e544162db83b3220703f40d24f878d3e3e1a880c4d11e6137162f390829b5f36bc67b82871b8943fe33786610e9943f66da822918a52b761b08adca1f741bc3a647a98f2a1ea287cc071208d0cb6806832ca1ef006c0624f298ab63ca287ac129064d087643a886c842b41bc10e821500f6153a879c13d031d2f9e3ac8be6a1e33cb47c64be78ec22f9a877c3a304e543b634e8f8ea1d30b0411c83f1065643a43348f38900b165480f413b82762012060c0c121d91f9e21d84a8864b1fec3f3820906ae0c927fcc57b09a63fe224bc0af092d407680e83958fca1ed2192c325072a0a2278bcf17014e437a7aec07b04312b46382830c8ddb0dc41ad8ad0875304b40ba43a7874e0e741d48f5c85b30b6437647c190de0f7c3e050ed8b9e06d2875c0b10369436638e90d8a1d30a6c871829ea1cf08ec1514b759e122dd40d94f5d9e6a3d741d550e5809a05a2871c077208d438630d86170e41437e0e48f1700ea037a86ecf1307fd10de02784368dd31ba431850db891a132a5ecc75517b102b6056823e85eb0bd41d550d98e3218c208ec3c90239435e09785dd037d124e2d08492a1ab0f2478447d1845a1f4240cc03d1031182e227860a9fb317347ec411b8b96046a353c3e30d4d0cfe113833e90c7018c431420d80ba083284ac3bb2129429602e90a4a1471164851442780c6109a842c4d3210940be258902ea123076c8484fa58bba3e92045c03101153fbe1e78fee9f130edc7c4421b88ae086a442c0391109079e02081e6866303bc1984e3180c638c284bc3bb212d) (ReplayFast.packedGroup 6 0x18042d280b921fa262c4f489f10ae222246fa410f81e616740e2882308fa18042d285a1016a11241818f1d1bd602e487e8e0122ea2de42ba8ab081e700644118467038a02d402a81eb08fe120404e802b021e03cc6d18dea890301cc6f5447f9046169402a82ff07d636cc28f809b0b4a0bfc1f58db3090232dc23e8de700da33ec05288631bdd04ce0e285090a0e208c233847d08fe12042d2846b0266090405a8aab1bd602e4223810f1eee015c03c8db503d2382c7048e071a0234f465c8df71afa18d48cf80a5094200dc073886d11961d9a555c1c50a0e194c19b87111be21c8c6f9451f840e208c23e84810b4201540e286530a3e2dac19b8c4d0452372c30882550891147e04d805700de2aac039806d1bce32dc6bb8cfb0636029428f8dee96d743f412a91a0955701cc6e5840f23412a9e028810691bf42fc3b748d9809210c2270c0e902f2011427048cd80e22b2244ec66521f1128e4428fd30945220602e90b69067134c2bc8514834703f40d147c98b3e0eaa3e2c59f0f8918b64408002849f07d4127441b883635cc62481571a69106e6988c3d02aa310a20cc41915560d9c553441986da0dc45b540dd802a3ffa010c5291bd1006646c8419003215f40104027908620ca010c5e30c59006646f801911be008406691b51139008620c8021004e178c3e485fd119a106c06680dc8f93426c3e448fd8bc61d2a46cc8df003120de33585828033236400c88368c5b1d443a583ed0c5923ae06788ea8bd717ac7ca48f19b7238441438d0691d736dc6d748df9f32236400c8f9911bd239e1bb90d291cb0f148d4874691930eec87b485990b22324115821f1cbd232673d82211cb522fe833840c91730f9c3a6441b9172106c6fd84a719f922e620d849d093e341201dc6370075106e20d8de719f612846f748b584ca0b22458c22d043e319a2a2c5451e5122ae1fc8dd0914b4374692489d91ce23ac47e48378ec623c23dcc5b1043118ae1f8829e80331d8c00c421983b60862312c7b910dd10161ce84048c3b1a7481942018bd60fcc84190de803322fc3ab88e51c3a009c00c90c7018a232444e83c507ce167c1008f50843317e441b8c6484032294466862b0c4a187420d80210032009c16282c3040222ac06f88b1043208fc05b83ab195a082445c82d5116a07d465f8cab094e331a656cccd195a129c66847b98f7217e28e1c3ed0bd60724820833b0819237e46c875f11bd387670e8f3ca38316dc37b8f2aa19b17441e8903321da43328dfc3cf0d3e1d0a7d4c3cf1f51433634f90cca37b44cc3db84f08f8308dc06987c09a77139c69d51bb8b9246e634f905aa36f03d46d44e1d8032009c86380c718c71a7c819496187a206d2129c3f304a5246e16883550e264032483ce271c3a089c63148eb91ce246c0ec88ea86230c440c3830a91e31d7c4b048e791ce23c40e6890691cf074c0e788e6a36b06642e287c89e830afc7a04e1f9a8235ea461c5e10a95106620c88c299a73a2c70f824919a546ce1fc83fb1b7939de8d983fb07fa39da8d9cdc907f236ea8d7c5c50c05465e31c9196a35b09147e744198032008404d8418a05b0f048164ceb848633aa20cc419083646b45e1861d0c4a19ca5e1cbc308b2117c75c51ad8c4a18748d78673235946c62f385a6a35f189430e8673193146b620d84192357323c2288c88a35316547ca51a785821f4a796c7b3108613ba3e4c5e31e5910ae275842a866718e43e4432f86660cba8d2c6170c421ab209fc071027d3f5602f80331fa9468e1e19036a01317943014d799af617cc6bc4d419a8235dc2938df29a8314942918d8289cf139c69b84e31a81139e27384e51bc5146628b90090a3118062df8600955f113c557910a8a7b1b0c33d853c8dbf148436f51a1833a11228cfc6c30ed546760c4809ca337060c05050c9862a14848644f479e8e17e20cec0510339429e26b90a713413ef656889a1149e074c4ed443f887e084a569cfcb08791b163628576959b3ef4566835b15a50026004903e907b2d944ed8a4f039e26fa261c46f0c6e20f42615199878a1d128cbc2451f65330e1228cc28ee701c43b951958c9e3c528c9d19315161a3453551938d121a1c53641ad878606b20ffc64704c207fa349c6c30cf60924349428387b20ebc16883ff050620428c8c0fd020243da8c7c3c1058a102a0fdc03d0c7a07ea3e4c245045a1f22895c3032255146e03780450a351f5e718909d0f1e1f5a8c6c02f231942de01990b684bf097c099518d844e023a872c25f21c93f86290887b8cbe3f8201dc475007621ec35b518b8bc23f8a8c4c0451a8d448600e9120a30320dc2fc5163878a1d0a78ac5bf0af23c52863c3c521d93e9e2d88fa721471d7c4e050918cc611127d3c5b1218e460434e85a920b61d8c4d944658d2e1192749c0d31f4d06961db81a49cdb01dc7be452f8bba14ba72cc033214534960e991889a270f748b14d0f847a1192632c3b7212103e620880f88dbf01d436f4679877619e262ecc5d18c92e1e5c38d0f1a4a09fc6894b879cda3a4c72c410da12e2e1a079c10d01e546261ec86e6951f2a3c4e45187809e10ca21bc491086d461614685489e872f0c64c451d9e8614723a4c3cb0e910486076812084db07ac13651838ba21d22863c5af0b62270a26bc5ed218d043e26b810ea303))) (q (q (ReplayFast.packedGroup 6 0x315c11180330c8a004403a80791b0637cc41d8e05086a408c0688d431c2613740ab80e7021507de7b58df283e738340828c57044627a4322845703c31ad46f9410580923e12031c10518ad00f60318c57007a37cc082c0731ed63832031c0631bca00cc08240639c1a2b8c0f08e0508c2018c6ff41e1807a37cc3228663006603542348d431b06055c19f8e10820b087c0829197000e38340f08e111bfe11744c041e1807a304c6f9410580ba07ca031c03d1be63cdc683821f05fe00b462b8cbb0066090c70880630cb215dc3eb86bf0f2d00f610f806b1c1a041401e8c5708ae114c22c8dff1bca38140168cbb0486384406d86c50faa001c7b690ad03c2384a01ec1051c1a197c035821f007a3794020863f089e11446ff8e05204e37540fb87d51eda21fc8cb8fcf0d7632ec00382411c261b3c24691a51e3507de1078e31104e09dc6838d8300da0d041a4403d9c1a1914082804901a2137410f81f71bfe11547028349204e403c21a8d831baa384c6a1803d01ce056408541f79c1a01ac10f8425005a001c65d81f703e71f1c07180db1c21041670682a503e62b8c62b850f1bfe04146f28425005a001c13788b113f904165718c570872087c08284e104ea3752571c9811c21143e10f850f1c2113862708d4310ce01843e387cf1c0a3edc7b8887b0f0e148426e817f0b09138632f806b09c21f544128211219221ea082c21f020a409c702854f1a822dda082cd83040e04146ea498191023f6c3b3496180ea01e46a0450ba0f641f428590d0928f06642f384d3091e421249fc2c11e6524e61e89182926710cc0688485890a11f4498c4f90b4d002601a8008925f00d422f8aec925b1d545b8432587b60c92446c3dd1119068e2db81a29257040c8e0442b807e10aa494c05d23191f4616287d08ecf01743b346318af218c20e4c939039120ce0ec91048b4b16fc41944838c863fb20fdc2eb03f50e9e1d183a68717120c2d2431787160c5a07cc03f01f10c961568324924f0d8478243a986c20ea23e8c3cf1f0d00e601c87d0800308bc0004925823a385a3a9c3dd21e911962f3875308ca1e8248bc5e70f421d3a489c8ed117509b61e7826c921f07bc0f8890787ce0eaa481c0391f563eca480c8db12021d8445d490191b63e643af88d491ff1a0c81948f9869e0b448a3426d8d3e09b2477d0c7078a17448dc8b748d3b0c141c044958b86187c317869d098a32ac24a90bb0e8109ce2be90f284d709cc369826a91db1d64470489f839e227a458cae31966091465a489185520ffa446c12f16f1204e2e691388feb0aa433c473d8ada464208fc5d112c100a61f381ef03e200a41e287c88053187c3178029114e0eb41df83c30e0e005c0f58025023e1cec470411f8186047a1d6c1ef03e21f2208fc11f0492091c713411f9992091466b40298b3e3cd46668cc707860efc1d680291166187c3178707023e1cf4624893303da07bc37a87f5054e0a6c49f47f58c4e187c0f681eb0ce631ca39ec61f0c5e1c1c0f681eb0e7a24944838c6b1cba088c63b473d8c3e18bc383840d06f60d344818931125216f4168873d111a22443fd87f520d624ac066891303a230bc48b8eef1259047e480890f120623fa014c3c31132331c30f840d0c4e228c33981ed03d600a44588c7280530efc30f862f0e0e00a41e18017023e07ac4098927126223b407d86f51a95204e1df861f0c5e1c1c01483c3002e047c0f681eb11de241c47c80fb1025240e0f681eb1205245e0f681eb128e2604497890383ea241a477c1eb1a91204e1df83c3120623bc40981cd2386245a666c017003e026a663c8a30c4e187c0f681eb0ce63ed2487c6f5121d26064a386f5130132de47086f5116531ae116821f18d530e60b38c38995b005c0128fc121da031a655c5c31f26131434e901e927306641e88f34926724cc37a893891f323bc37a88f898cf178c8414c498dea24c2571c249048e3692340c2d1227d166634a85990ea216542ce8747073a1a022ccc39907461d1c2cc868093ff12047bf44bf8e36265a1f4c34f22910a7e1f48239053d12ae25984aa896b12d48328a5e896b12fc25a8a748d0b464c4ff8a090d0a282a3c1c5ed15c61e0c5724ae3897212f4571480f901e2002621c9d50962274a062c01b00220312617c12f06aa1c4c1ee8f1e96f31564883458f88f2163c2774465847a11925b5c1b91a312ba632187f88f431c6c38b813289e3155426885f90f4213c2558c7bb1062452c8174aab8ada0dc48c849978bce1d2a4c5c5c30c05222688081be90db0f2c3a2486b8bc61d42431ce9310dd20362e28ffc8ab716dc08191bc84cf04ac2ad425984b2099c1d54767844e036a37ec24701790066053804b003107262e185e507a23c2470a908f10d6072405380188df701e47b346318bc22032300c5d915d217e22d2c67d0b4302ac20e4019803230ba2b8c01922c1147e00c91408277006409d43a780320e9a240c01921b111fe00c908c88cf006437e444980321bea0b9c0191f1904ce00c863080570064015410f88ba442a079c2651fd502e67af8621083902d609985a11046071405a80f301723c7408b8303089102e632980b9066e37a40798c4d021e208c23e8de708c2265a087c16d02e634e40ce8dca817303cc0e280b50ca6043c0ce81171bd616740e2882308fa) (ReplayFast.packedGroup 6 0x360a005c00f1bca00cc6a1803f0cca303c1f58dad02b632ec0058d07014a00dc6ff847100a2371c7088057017a092405a405788e218fc3c888730d2602d2028cd07197637fc0078de508e2029431f8243213a240c3c7822b10363754442902708b6381201bd09f000e09240078de508ea00fc84e87910f9e40140fd8e128017056c65d800f1bca303c1f58dad0c7e01c433280331a860a4c6e38e11001637fc84f800708ea1adc4398f71200a10ac709400b8486003c6f286cb001607da019c0330a4200dc0288c56806f015c6ff800f1bca00d422e80371b06016c0318dad0c220c1c6ea8e1302c218ec04687811e963eec2378471000e2fac65d406380ae37fc031822d1b8e0a4c0498d06806f212c6ea86651eba00dc031c06900af023c62b80330a421994607873f1be6015c6d686110f462a9c6ea8dc700ee08c40318d06811f00cc2908051919a223c702851b1a8100ce02886111b5a00cc0478057801e379431f8665214219d400386bf0daa38446e3867b045a09148d687cb10e21a4439d8039a00a384a019c00f1bca01443088dad1bfe00e47368f7d0fde341c02b80711be6127c62b8453087a00cc412822d1e96371c08780b48073014401c808f827e315a01ccdff001e379402886111b5a18fc020884b1b061994607805b08ba036c683829321c60a5c6e3832f045a00e404790b919761e0412080a7009606ac06540db9bfe024c6e3822d13da12847084093801e379422e8e110942024c05ac65b000d024e237910b0d863c9a034cdff00cb003c6f2845d13d10146332800f1bca37548c48c5700a2341c0328dff08ba01a401b89e880d3003c6f2845d00b200d43f78f5d1be6360c24f816101bd01960288d072312315c6ea866500ca1fbc6f98063045e08c46d687a31b8d01966ea803700ca018e0078de508a600d4245877f1f6e024c7084051a312315c6ea8665001e37946078077052639b45538dc71c2200dc6d680511bfe3cdc84f8df3000e114c02f8657235a3ee422040519c22003c6f2803508ba0dfc0324037981e08bc1188dad1b8e01440b4913705220be479240339a0e315c02f800f1bca00d46ff849f15a6023a007ce0d084a00dc70684351c0a003c62b80331be6081c035865f0a36360c6a081051a0e384447880a1094e060c2218dd5105a0c6c21f403380c6003e01b8e0d086a003c6d686111c0a375425287311c25003e706800f1be62aa46dc803304ea3daa019cd071c1a003c6f98aa91b7200f46e3866300660adc6ff4033806e38340078df3155236e41118033086a38142308cc11c21003e01980371c1a10d4702845900d208b4111822f1b8e36e46ea82931096341c6c18163001d01a601b8e0d086a381422c805f006602d46c1816301221dfc7db80690cae384205ac0db1b7200dc70684351c0a212c6ea80b5094a384a06dc0371c1a10d4702845900a6036c6ff802d215232ec003863904923f5206dc03301b50426029843281b7197c03d81f31a0d02d631e80331cb20b9c11787cc812b22046d640818ca6067203fd02718ad01968098df2806f38346a180651b8e00dc6f982ff18ae00c45548db9007a089c6d680551ed6071403e84dd1b06055c073808b0f021e643c99136806f01946e380db1a0e350c03f8dff005a32ec01b8425005a32ec052803d1b5a2fb4411800708d61bf43c588750d72384203fc0db00ca341c24f88691a0e371c7088281053a285a032c0db1a0e01942868dff00fe315c17f8e2910d2403c6f9846b11e2384470980810d52001a040c6c70cf61cec31a853d043a1a3a03fc0db0a1a37fc68383371be6127c22b8a5680f7115c098406581b6341c6a18e0500f6315c17f80491be6384420980650cae129c03f802d1a8e32ec6dc809b006e02940f4806f1b0635040738f8280ff341c17f8df31c22129c6ff845514ad01ee70280db1a8600c40b6807b1a0e01fc36a802d012a32ec7088df308b2098a03fcd071bfe11840fb800f801e384203dcd431c0a05b401880db1a0e016403f8d8300fa01ec6f98db908b202046ff87a7183102060168cbb04c6384203fcd431c0a05b401880db0106049c0c680831c0a02d46d6807f1b7202041118663155a0adc2308dfe80ff341c02c866500fe0adc6f98d411bfe116424f80df95a6023205ac0111c0a02d42a78d41133d02d687290c10872198c71082b7038a02d473940db9a86037c03a806d00f201dc6c18c571be636e40ab80e7006209d46d680db1b8e0424702896108b21aec7e5887a8213004489b82df02d209048608007204607144118e1309ba11ac70886350d8204243b588710f35036e01880e702ae015c0088227038a137489b82df1c2204243ce80da81bf0d246d68055043638140e288230a06037c6e38c0f0b0236e47b58df300d605a489b82411c2209742348dff21521b14003425d844a089c12e44699b8e36e470884691e720fbc33a86a11fd21f4a234c27f093a2e945b48457044a097662b919d1ba9037e86090e502d2097433a86d5127e125c06f421b869236b47b58df31a8611a462b816d0aee371c8728cbb0a1a37fc10d8e108d7701740464577869236b42348c57181e16046dc82271a8605b4018805d08b2143e048877f01c613863b38e1088d301547c24349869210964348db8869300f46e381f3068314346ff4275820a)) (q (ReplayFast.packedGroup 6 0x2c6ea822110ce01843e38e051f6e00cc2868df31c22430c6ff400b801638140008db9006e36b401e8dc7001e379402080350cea143435f86d11bfe001c2f984c2806f00d40048c57001e379402382ff1be600dc70280391a8600ec0c4840f013a384c0368ae71a0e3d64708403b8012315c01b8e051052360c6538035000236e46ea834706362db41128dc70cea0b141b78bb68073002462b80371692381201bc00918ae0bfc6f98047006a00046dc800f1bca00dc308840f1a86384c57388171f6e21ec04b8d40806f1ccc6ea40358012315c0078de5006a381422882ff1be500d601a8dad0c8e07840008db9001637540048c57006a36b44148d830636019c6538241008e003c6f2865f1f0a38444788d07094e084c3ea860d006e08946e390e5218a32ec00384750c6e1b043b540378002002462b8db91baa20a46c1831b068e2dba01ac00b1baa00046dc800f1bca00f46e380331be6113c1a04033801e379402080011b7208840048c5700e6198c2a88ac9200a360c6a18e1302b2039c275810a801701fc004c0011b72003c6f2800908a611746f98dff0a1a371c01e88d11b590026019800b1baa00046dc805d001e379401b80070c6e00d46e3803b0012184430f86431b5a384c11184e320be24bc0f3881702c609240718d831976006401c40358066002c6ea80011b7201740078de5044e00f446f8dad0c22350a004ce11006e001c33d800f1bca18dc0008db90cb200cc0058dd500ba00d40f48411181a304401d86111b5a088c0048e1309c6417c49781e7102e20840b180e30ed21ddc10782110dc207e414291450ffa1a02004c0011b72002c6ea803b0c2236b41118e11006e001c33d800f1bca18dc32c805d03d2104400486230dba19bc3b486d5102e043c6ff4009860a44b438584dd0a2200240a9905b070d00ee0008db90066003c6f28037000e18dc6a1876f00ba00d40b680a2806f00cc0058dd5000236e402e800f1bca00d401b8223044e36b46e3861103fe350c181816d1c26028c57340379c2200cc0058dd5000236e402e800f1bca00dc6d686111a86237c359863b0efe384c07183030ece07fc6e34037800236e470886590066002c6ea805d001e379401a8c0f007a18fc6e388df0da2350c01b8dff007632ec2138d071e6e095c6f9883b1b0605ec02582411f661f1c7db803e809701d416482cf04ee0a54201820f07561f6c198882b1fc100ee368826500961fc424682c91fd60f8c87380c6806f00cc0008db900ba003c6f2863f11be350c01e8dc70da219642518cbb04ca00dc85e82c8806700046dc805d001e37940198dad007a088c6e3850d1bfe128c65d8e1100761ad46f9849d10ba2abc13b80070da222d201dc0011b721964111800f1bca18fc01a81e90822190432180071c26043c23786c30cf6205c40d88210ed221c43bb868f0de207e2019c0331b06002c6ea80011b7201740078de5006a191c30886b51a8637cc0ab804d1b8e089c28740339c0a00046dc85511be600cc01d8dad009a13846e3404d800236e402e800f1bca43942868cbb1bfe384424e86c70c1500ee0008db90aa237cc32f800b1baa060402e800f1bca00d401e863f0446371c43e850d062a37fc1c184a300f60b7c65d8d0703f2029c03a8504806700046dc87db1f6202543ed8fb10faa3d2c0008db91c0a15446f9865f024e002c6ea805d001e37946068c110c22350c57382e91c2618dc8959099000e32ec13089291b8d002e0008db900ba003c6f28035181a3044114800b1b5a00ec01987d50fb63d2c7d8882b214a0244702815302d605846a18d8301d215440a88df31c2621ec43c863b0bb63eec81f84630b66137c2a2403b801636b40078de5006a00046dc845308be11746f98e051bfe198c2a88f370f4600ec6c1403f8dbe21ea019c0331be600fc7c08d82807f00046dc8229104e1964708403b9b8e08346834033800236e4114805d001e379401a8fcd000236e4114887d062a30b413b88151b0621ec29088f120820392005c0011b7208a402e800f1bca00d46068c110c7e002c01987810efe3d2c7b680e31f6e3d3c3c38fcf03f216cc17082e300763cdc6f98c2d10fa21ec43c8237063213442ed846309d100ee0718001007336e470888f11c7d00de0078de51e9e11ac0008db9007a371c02e80350946043c65d8007009603cc7088cc11a0d00ce0008db900ba003c6f2800b0452072a005c0011b7200f46e3800f1bca114c22e8df31bfe198c36a8f1b0e5e384a000c0010a1a00dc0058c57001e37940198d43007e371c01c8d0700b200ec41087891862023411684531b5a23446f9403b9b8e000401d90a1000d00ee0058c570072341c02c80370066350c332800f1bca303c31b90051c2610ac573881908ea114c6d68cbb1be601345154039806e002c62b800f1bca00cc6a1803f181e01dc79b8e111be6114c02f808d0f023d2c5738e130072001c199803b1b5a32ec02681068073190c00086650cd900066ff800b0072375462b80011b8e08c403240018066350c0078de50016315c6ff845d007237540008dad006e00fc14990e51a0e32ec02c80a508e202343c08f4b0f1a3eec05d860f01f100e60058c571096360c02d800f1bca117401b80331a8600fc332808d0f023d2c5738038806f002c62b80331a8605ac0ab8dd51096) (ReplayFast.packedGroup 6 0x79e3b1815083c317240288740829f05443b1839902a2058c3ab896307e60fc448c893b02a243b44aa814f004e05440e8809512ad072e01381510b62105c2098f4722d105ee0a885d5082e104c0bd41bf804e105c05a41ab8b921d040cec6a30d2e01a204bc1cf201902360e7886e804f025c46b808d004e157c3b1890b20a624120bdc12f21ae3e4429a408d804e1d5c046817b02da05a41298173033a15a44b6419d8bae414c013808d032e06740eb88bc833b3cf481984370d0641f437780b120f603d42088417082a301c2f885f310160fdc6ec883f20f2259c20884170b5613d20bdc56912f5041e8758478811b009c3ab8107011a40c408ac55f12fd0236083856f210a3fe4327811512ca047c0469186820f15cc47d855f020e23d20b4c57302d105ce2b4891c82db157c2b4897482d315a4479414f8962255a09dc7a902e9009e0138150820f414c0488162804f009c3b1905311790246819907d0d2a12fc028408d928e045408f402791a6226c04b88d70122023405188c7020e41ec07a8115119e452c01341278eae238a083c4b11195028e4718093812e1d5c46b408d8122049c046809305f6238c3ae88bc8127041c04688e3032e17542e787370b5e028c0978f790e6e1d7404983c31ada36a44a780f5018d024e4ac80931285023604b8983012e02342ee813a811b025c2e7808d029d024e39b8411082e10542da86f90125023604b8411082e104c1e182fb1e4635b478489771292254407a83b90df20b44046883f108a211c3be852d0a560c7c17841278122025c46b861d0baa049c0b1c7630ebe257a093c61d2066104417d907b1e7a41e407a8491024e058c063875f12f1058e60385f71849049e60285f71845031e2088417082a16ac0634091912e0244093812b204a2282048c1510122041a0adc317064d024620984170baa14b442787ad0f86065c04881d5037e0e4c05185a90b5a16bc0ad890512122444863875f1219056e0ea88bd1b5203d40ba834d21a6238a0a8c09711ad053e3ac895c827f0824194413b819a247a013c411082e1054013407f882e104c03f4133839a1b9a098c3e12231029e1f08adc812f029c04b40278b6611e401384ee821f01d4855874081b7409429f9040812b0f7c04a40a3882e104c05140a781b6029c463410ba0f241fa06dd03d01b503a67c8852c817711147b38617002210ca053c0e9014e203405d41058866169205dc5e3210602ea07ccf9f11f902ee46080f91142232c45780bb095e0252079c54b0cce0c4a074c5e5014e180c2e180e88177073c44d40a7817603a47e085e32106154c05380f30afe233c45788a9020a073c083c0cd1141041615483d70b76104420b90970f6619e4421872f09d903ce05380bb01d23f042f1908301e503e61eb83d9122903ce44b88af11520dc40ec83d70fe9029e053889a81871c3c0a7407f80fe1af2053c0a708d6030c2e281990bc623f43a8839907da3c240d986290b4213f2061c0a70ec2161484088dd00ca03a205dc76108d6030c05d40658b8a06642f1907d20663cf484586490d2a0e2c03288fc814f15e42be8553014e036c07180e98eb2238a072c6190839038e83e90330c921a5406fc06711f9036e3b088dc819710bc325864f0e81029e053889a818f200c27740918bba02447c88d248187132483f409581a6025205ec3a510d502ee3ac8984816b1bdc2ad40a78822105c46788970b6e03f47968832814701fc424852c813b20fc27640979f3222f204ac413082a177c7b281c081273d242c94091882e104c095852c811f0efc7ef408d89e6162427b407f882a105c404407b86b60d841aa8ac680f301e422540778b8601d43a3874107320f2c3278f9716cd01d6243864a8097192433e804a801f003c48b406d801e119200cc00f003101a600789fe80cf003c3d04065801e1ba2031c00f0ae1018600790f080bf003c28f405b801e04ea02cc00f0901015e007847e80ab003c2334051801e1122026c00f02e5012e00781328057003c015404180ce197201fc33d0e8900a602a8254803f291c4db81cf13a5003e4808ccd001e228c0f681eb003e31cc313861f0ce5007e00f800f04da003c01488a311760acc453401f801e244c01483c1003d00f60dc8988807716fc2c240399c9e39bc1118c9e806f07d4179403587961c2a019c1d31f3900963a285cd0d59005e05b901d212d003e00b88db001e1d544704017801e005c16288a3114e009401988b303ea22cc30f862f03d61c1c65b836b1c5900ce00b83bf20aa009600b840108060eb200fc59f121d005e45d88ed001f00cc451801703d6009448080351176003c1e783cb07a2229c06188b311320d8c0fa8da7197a077405b88d5092a2312007c01f001e3cd200fc033114607b400b801f03d6026c5f4400f806e00d4007403787a600d445d890111460a947e08cad21da0b1c4538e1506de23141f78899113e19e201ac9010066228c0f6801703d6009416187d1078a431c47788ad114e030c20488c511320f8405b88b704120d7c665403383de07c401983c508021f22019c901001e3f0463382c6801f23543b188ba8017207c8c24009a0de1d2a000ce0d0012315c0058d43233600dc6d680011b723754110800b1a8600d40048c570a36383c6c1400b800236e401b8dad007a371c01a800f1bca))))) (q (q (q (ReplayFast.packedGroup 6 0x2b42179c75f178d0ba613f832885cf425c4fa41eb83d6291a171c0d305c31d5c53b42cf8eae290a160c75714410ade3ab89f285671d5c4ef40bfa0a602fa14fd08b00990a5e3af875715dd0a561f08f7a85271d5c3af8ba885230afc14f42858dee2d8204cc4d3050209e404c42818092011428b427980de01cc7f142759b9e36ac1108db484db3e042a4416182c230ea132c2bf04720f045ef8f4084c734ec70184eb1bb502fe05f82491082098434f8c6300be086c3b189b31466292c0bd8a2284c31d8c0f3425d8eae2f2212bc75716ad09562cc8067132d093e3ab8ba284931d8c3af8a5084631d8c3af875717b908be0698a48843b165c249421ba37e166425f805480fb134c2a4807d202103ce09e85e901e63fea10bc217097212c4535421794ea12f453142118bb2175c4ea420f942221bc5244147a2d626520a2c37122cd01ee0a2807b041d051603d82108057051c0a2802a84230dc41b38ac4841f2b2c1b68baa841b29942588a6e8407165c2a641ff8eb2277a0fdc56913ad07c616a834a8273050409c40bf8bda033405f883d205a07b60f981d1214505463af8afa817f371405f4139827200aa05fc0cd03da02fc816875f03e102fe2fa85f703da3c2c1e680cd0bda0bec05f8d6d205a07dc2e8907b20ee1d147f790330406422c20686830d4a085c0c381830cde45dc2ae84cf13d627bc211815083ef1d5c3af8a8a83e71d7c4ee41f193ba07544d141ef939207544c741ed8ec61d5c3af8a5318c629420f5c4b11491079e3ab8a5283971d5c57041c980b20caa091c01d0022048a0dfc75f16c506b62e186d310ee1d1a0b8c1710545064e35884aa82f70b441aa914282e305c4375911082e7186c62d415b8092064a051c5d9014504461f882c10472306c8d340bf822202fc0d640f787b20d6409481bb0f7e1ef478887e90ffe20440ad400f801e03da0b6c00f0c2905a6007876c82c721bc5e641519dd2192c760414f8ce2216c43240a38bae2d6a04ac2fd0b0636fa049c1290c01018e81a824e801b03340498a4d00c6028c006814f13b2024c52681cf137a40c483b81d700ca2a02049c0a313b2024c00680951f322a040e88fef1379025604a80a3078a053c4ec800d03a21d7c4de8a83033241dc8188f3d0ba241f481983e7224a1a6c34a8f55007e1c2a051ca850eb229340a78151137a405c0514151801a27640e88094829f2764006899f03a6075452680959f322a02049c095149a024c0a78062812701fc049414f829e024c04a8a4d001a058c0a889d9039e26f4818806482c7267c04a8a4d001a074c4ec814f012607644de83f30391054604a8a4d012600340a89081137a073c03f89d882a3053c0498095149a00344cf81d303b227644de85e5023a16144c5414f950a02543ac8a4c812b3e64049c00d1502024c52681d703ba27644de90251c861d74542907b00323cf2049d06d01462a12006c093012a2a0c6338a1b001a053c5268759150a05444de90330da641fa0a8c14f149a058c502809318ce054450d409581261d847cc8a4c801b00345028163012a29320b1c0930eb21d845428fc115050256006913b140900360498163137a003452683d707620aa406689d9205228f41ad83ff012a20420b1c093029e29340a8c87701261d6454285c30ec22a0c876874714ce1a0c00b414f9f32024a093c7bb0f7a1dc43ff8278822b177c08a40c78d1a005a049ca81018e028c542809315020f9c3af8a83237216543a841158d62034c4378f630955024e5408a05018e2a040498fa7137a028c542875f1506431c5338a71212e425425885d70f621a0c430905b0bf2172453c40939502024c063c7631499024e54080a3150a03344ec90330d0629c43af8a83218e299c558809281471d5c54040959e2221bc538409390de449450d407f87e621aa031c7611505017e2f385c91fe21d1a013c64f085d003e031814f02a2009c02f807f07ce17ac45c800f00d21c3c3af892112fa254c0e8817a80ff053c2f5807f02a2009c0e888a080ff053c45c805f01460f147ca8595009a199c82d868323721c3c2e9806307ce003c863802702a216c40ca84130126157c604807e81270544013893512d242544b7405f804e054402f81db03a2028c0a78f950bd622e486985e711d20dec314405f8146053c0a880931f2a22e42ca85e70c52416c02f86830d2e1d7c0a8802712d625c484a8936812716640514063829e054430b8619018e17d42f98757024e018c08a80930bce03348418923012a2502031c3c500c5049e0a880c70ad217cc2fa814f02da05a41f285e7210605cc4b680951279031e09380c702a2024c2eb80270b62105c2098757019a248c0e880950bf2250442f832b2106211c38785e722d225fa063c0c7029e1a6c47240c782c6053c06391a92331031e30c81630c2e053c1e2806302a21d7c4bc8027032a104402a864f129606fc08181db0bde031c5fd90d311ee061c613416382a21d5c3af8984824f049c4654093812625ca093c1510bee12e425881cb024e186430b814f004e105c1e290c702c6018c377805512ce156c4a241cb829e05444b58757130a0f142e686a30e8d058e34d9162829f05440138163029e079c3ab896312ae175c3a880cd0e9a16642f389190e1e256c0e8855f039605ec25684b1129a255402c91091025) (q (ReplayFast.packedGroup 6 0x1d8c0b841a39e2606561d883d7112105c606680938ebe0b84049843d14a205c40ea81f282e307cc048800d0ac216b47ca85d3042e17e442f8f11025618041ef83dd1f4a1d7c06783e7206641f432483d10332290450f82910d5a19fc8308171117105461ae87bd0ffe04fa049c2e1087a05440ef830305c202443af8b1d17aa024c09585610bb2065c2d685f90f72180442f8baf072619ac2404151832a076c0ea8150832b02440ca875f012206fc1998389096217641b181a30cd6239c1d287bb0f62290484b888d0759068e0d183ee871304ac2b085d90b5a18041c489c10b5a17e443087b1081e43dc84b866b07590cce04881bf0ebe17642d68b2517162bac84b87b110c211bc2fc41bf866606560df875f08022bec2b085d50b5a17e43dc885f10c22d043d887950cd60652199c75f0b5a17b486982f9066612b4095834d06c60fbc33583770b06052c6bc43ef89620fbc3d987ab08ca03ec5d94333825615842ec85f90c0221841ef83dd0f6229041bb8fe5066510f617081f6881f16b42fc88610f621ee484b8b8487df12f425885ad06c63e245d943a59f3a2efa080c0fb02010b8606682e086871d5c518433d81220032170c5ad012217b4170800d15a217542b0833d03d60d0c2fc83a5210616547d488610f6207241e88466874b052c2468d7b106e01ea1a1c09105c200342b085d515a216b40f585f910be3c4410789ce867b0984170c5ed07ce0b8485383c308120fbc89482e786620e0a170c5ed05ce0f0c17085990ba20cf419582c3009a198421e433d85ce17442cc85ed012200342b080e1067a0d0c41b84770432052c4e6812d1172366c67a86670cd2364c6c484a716690d0e19e82e7012200342d68331139a15842ea89cb1392310c16883db0bf2203c493433d85ce024400685ad02560d0c3358477067a12c4106888d14710d0e09585ad06620cf42588a290683246c51c4331a0661a6c2cc806885c30b9c8d182b306620244170800c867b15842ea85f90c02217c1ef8f11151d0b862b085ad05c218041ef82c086630244006812b05650b9e2f68091001a1584816833121a644941a682e7106e0ddc0a5847f1af50b9e2b085d5067a0b9c2588473142d0b9e09585610baa16b42fc860110c20f7c3d882e6867b15842ea85ad067a310c2fc433d90c21ec41a14331a05a0324048800d07ce0cc41df9037081203841bb814b21f60cf46588cf11ade0c7c1438d80867b04b4095834086630244006902d0ac217542d682b302560b842fc83310c020b0c1ee83a5081e0cf2170c4b105c1124609682091b1101ee03d83811ae51236096812b1689122e258862488e704ac1ef86e711121eec3d887e109162c1c5818b1103ea0a9c11b83b5049a11cc125448b81f6425c5c14405854e44321e9c3c5210616540e443a587a615842ea83310bf2217c4308f110f620e947d280cf0c56215c202429ba06e10341ce833905350cc62b085d50bf2217c4308f110f620cc41d2886f0eae2c3c3dc8b92874b1d5c5a18f8915f90cc62b085d5074a0cc43dc813307be2e3a208c4110bf107262cc81c90d361d1a243c6290655065657d819516bd11be258846e890317542d68bd309a2202c2318bce88ff04b409589cc88ef41f4380903303320efc238ce2b0cfe01a2237c4bd17c90e3e8d491b883470d348694195832a134487b81a301fa0e3a236c6f70eb511a62318a4888cf27ec84b89b2871f13bc1c7846c88cb15840ea9056882312c45e6440f90c21044207444b9f122eb2179c76305e511263af8b588887076c4db44418b92424c02f443fa0d2425221ec4c70db51096212841c806f0db41da8036886f1d8c54c442b8ebe1d8c56f4427956a425c54940919b8a0242200c4b10801109611e829a882f174481991a504311056211847688271d8c5aa441190be218478887b11f3a3e2484b8b80881f1ec47c490971659100625e8b5c87ef1d5c53643ef83aa0aca1f5c75713490f963af8aa287a707540ed875715f90f063af8ac08123414c04843ad8ebe2e221d2c75716450e2e3ab89c286ff1d5c505436f82520d844444363896212f459043598eae1d7c5f1434b8eae2a921a4c4b123010d063ab8b4c867b1d5c58b4333972231945864331967a2bdc6328a9c865f270484b8a0885cf0b9c4d643299372425c500431fa15e26b216cc5d505b1023e1f0808e863708c45ec42f9817e0032141c34f05050b662d584f080c30f4403042578b320f2c10c80550b2e1d0c34d805700ce0b62048c763012108661e580550e8902460f580908127024c5e384b1179d024e25c84bd178102463b18091019a0be45cd8abb166616b44208b9507ba024a048c7630122033412b825d05f20c6a048c84104320f7c17c80cd06520c7c1798bb90ae604a40488600863f086417c80cd06370c6c19440938ae6024a18dc5730b5a21041ef85d90c0217e4094885f1e220c7a10cc0cd169e0be4194875f16aa086410dd07d2066192412a42198ae616b4579831b0bf208644308b390f62086c84b8b2e8653072c56a83291531045608a8ad68653179c2ec85ad0ebe2b7c2cc8ad710de3c443a5885f0e361c5c2fc805703c245b2048c5b109b2024458c431f968a21bc5dd431b8bae17645a8431985522ad2086c10d16250c5e3af8ba0860f0f2c380874286071d7c5aa42f9819a) (ReplayFast.packedGroup 6 0x25421b83e709ae44a41a5409595a20efc2b081d50a4217b41f3840906ee135c4e689c5029643ec08e812d0412160c6c4402381260334011809507ce0efc29080e108120ddc0a58cef1f5a33c204ac023077e029c04981dd019a008c0a481f7012a40b41f390fb0a42052c09580e11ade33c41438162829303340498521029607740118095025615842f68332812b04c429085ed029602541f390fb0b0e15843ab8b4d09222caa04ac1490cd602520a4c25d02e2112204ac5210bda160c0a58561218e35ec096875f1695008e3b180950046024c0668a99015b1d5c570866b04322b644468aca812b008c3b181e704b9008e118842b00460e4417940238462033418b809303ba025416580ad00460aac0df85cd07da0f2c3a380590e9902b63358521029617b417e85831af604ac097876315950256066824e80470fb416a83cb0a4217b404a8bff223a38ac33f80ad047e33dc00d8023029207c402c88eb067209620f8cd71000207c429487ef1b790c5e1e58093019a0664127907d20661c0423885210bda19ac2c182fd029635ec095831685e705c41794317825e29043b28aca849f1d7c2094093812600320b1c2b70eae29dc50582a70f81024e8298763069216b418b824f03ba03345a985d901261d5c5eb90770cd62c6c5e881d102c63c4442f84108127024c56d4349862e093c1b143178492095c130424f849e09220f3d12303cd0a4e11b82a72085093e891826083df034c53b41dd941a1d5c0f7904b03de033412781dd03ae07445d19077161507765998b3703ba0a4a127c317019a0f041a4824f0cd61d8c5cf8b9d111a08645ca43c1862e095c12743498ec62cca0edc12f03b50a4e83b8af083df0a4c0f78ab7019a2cc40ea87570ebe2e4c5c8830ba18e0c1a149c1ef0ec62e320f7c0cd093207bc149830b152e1d5c561866b0432095c55e8ab9111a2afa185c29303de0c1c86382c085270f041fa829301260c2a149c29307220f9c1a4449989320c5e3b1831689331264891824f8ec6093a24cc763157605c45cd44978c4644c224ac75f145d109e5da843b17610d261df82c98592102a13ec42715c909ee2af800c83770d2484b4127832e04a409381bb04fa09ec3f5444387b2110a249c2d107b6451424d448d87be2f82240c4831fda192436c44779fba38dc36c447391260932102c70d040911be1b58d0888970b4410490d7025e2f9a221c1d31149106620c8e508883103c64c443d990637440b28d54883339c41118ca084533ac47378229193d103e1d2845b08c23222200c3710cf101462cc82e100a10ffe2b18f0e8207040c37b900112550cb6097832d21ad06ae09483610e7904060958567020106760ce81aa840b08147ee849887df24ac80d83ee8357343c0d586ff00d10e361c686a300d90e362e687490e0201b202cc6970d460162158c52f1f22344a079c0f307190a467808103225d09562cc832b21061654026425191f208dc15487f70fca23fc12841e187120952028c59903c2014434d82b100ad068e0d1886e84af12fc12b42198b3208647f9871d05210fde389835f025e14bc7a2813e87df0edc5ed41a9876e06a437b8f3e876306a43db892a87270e4c1fe88aa8727370c1fd8e7c8327034c0c9408d839e449c04643898af60b6e26984408563016416d40b589a2156405a411593423e644ca82b11342045406683931f5e142c1c443939f5e20342c280e307110d5e2ed8c1c86331d5457042b193461d844ca42ab85560c6456f42ab85620aac559429b87c20a6c19543258876362a08ac1151f32268201dc607007618120d6c32510220f5c1568356822b26544d08115035a3f041c4c75913490d5e1ab83fe835b268463381ac84770e7411d8b74835b268408a8999132a1d644ca898f019a2634154839301920e2465a89a5035a41fa1c9c98914b612b41c9800d01c626921c9c3ef0f7e3c443bd8811032a0ec42ee8393159a118c06987e687df435c4c983b186622692132c6091836455c1324395816e0e5484b411593423e6408a43ad9236003208ac9a3022a1d8456a43a59d863b9c22f8c9486e710641b5837287272b3c1ad8ad6822b319c1c980cd0ec2045454c43938ec22aea1c4c987016e26321acc9a30eaa2692185c75f174d0c0e12e817106b109760df8171012217b4183825d019a0cc40a583630ac20c0c1858333906e35ea185c171037e097419880cd01220c1c1b18303029601ea12ec25d060f06fc0b8809107ce17ac006830b066244a44e98a371236289a0dfc171088605c419982f3066605c41d281bf019a0974048800d0ac205c42f6814b060635ec41b8306837f0334199809102e20e942f6825d0b3200342b085b1071204ac1d681bf079619ac41b821905aa0e4c6bd43ad8ac217543d787b11e22218469281eb0bf10e963b18b18860f16c41b18561074a04b4183876317590e963b18bb887273fcc06e833b00b23e8c32841bf8ec606fa1c4c763169d0d8e3b18bc484bb05c43b1825c86bb04ac08043338bd60c2c0b880910bda00348698561069a26dc199883706ee052c1818d7a866715842d889d302560404513430b82e20fda183c353020304047c44303825a04ac5a342198b320864170c61700d10a4638c805900ae0c1a12cd11d0e0619fc18582591ec1076e1ee87131e6106fe2258b1882e3))) (q (q (ReplayFast.packedGroup 6 0x2cc829800d20ba3914007875f134605c4095836d14d6067453e85ab08da03fc09d417b878a0f9c00782c88123003c0f9809100ad030653e817b1481024604880a3a0a60032048c3c5001e024410b8f8f0d461a5c03480b2812302442ec800f014602ce3af891b1481028e2d880b3033e003c899875f065e29f40ce8a6a8123003c85985b10bb2003c0488f1110be12d4829827b0bf10246437875f14e9015e0fb800f819a015c007902d0bee0f9c16f809101460f147a8914d0182000c4e381f51389030636988e481470acc048c057001e40b41f382df01220f147a890d3224a0a948a680a302da0b9a051c0e103a2135c7e382cb137226b46b681f5076a034c11b89b117ea08c2048c00f03a2075402b902d07ce0dfc1f5838b1b1a468c1bd82c101c2079c87d82b7059e08245fb827c801f028c02b800f05fa431c0608993131202441d640c180ae0844051800f218e0b7c0b680c113aa27344e989a702f6275c8dd85c9087e271a060c2df00ae05b406081c1001a44940d241c19b8a078450789ad02f628620d2c91b141d05b62cc83c50ba241f417d908b009a22e2060c057218e05b4060800c82db414c02b40c1868221bc3de87ff0abe30bc18d8a3681671ec4430855f0bf1028e02b88410146003c1e982fd218e02cc72281d7131102ce02b8841001a028c00783c507a60144863837b1b1a3dcc81582a5018202cc4ea89c703f6274c0dd89a68183286405a89ac816702cc4dc8333136d02ce05980c1016a280a060c237212e0c1c3d781f51e2221bc4f640b3816a2992007c057038e0a6c159819700ae071c420800d04220b0407081e707be07043dd87bd0f621f843d5800f07d60b84632838b0786173c15b836908ca03d40da80c101620dfc1da81de801f1efc3f487bb00ae0dec6c6805720560dfc1c583b70f623e9c0d380b3046e425c0d287e1056e0a9c0fa828b0512093432c81e9041619ec7ca800f0b2a16740f587370d164514169816c83d70b7c536820508dd075e4cc898f0636266a0e3c057059e0acc0e3832b1b8a1c3c006914f03ae0d3410386a6838f0acc167821105820f6c0f381c10f7e1fa40e3837f05260ada0e3c2b305f2071c15b41e785c60b020ebc2d107ba0cb202bc0cd00ad02ae4208a3280af09842cc82df01560fb416c859f03ce2d940eb8f3d07a240cc63182771eaa3dec02b41e7815621043b1826100a22f4400682d9139e292c2d580b513660f4430e825503d60f92055c76304c20b7c4e78a33053e2b442608b6503ae3cf486690310ba241f48198c630156422c02b82590dca079c11f429f8ec6273c51983dd05a2246c00682f91b8a27ec50889cf032e292410780e101a61eec5f9914483af166456881d716ca40c419585d107a20a7c83e433d939a28ec19e8a3687cb17542fc885f1e22083a1e0c3af2229075e4e481d714210e56009843086c71a8c34b806686970b4411b81f504120d4460a839685230ed40fa829084fb0ed413e43498abe06ee2d881ba867b155418d419383263d8c24641c786a2071a148c2d106a20a420e3c3df0895016e02d81c686732c7c2ea85f90c02217c430812f1e221ec44378b9703ba2c245cc8f0116f90cce2af831a821b217c4308f110f62435c0864251875e3cf483d80b101ea0942193c7370df2207218dc5ad09150c5e2318357105e1052081c3b702050c2e2ed83fe860f0eec1ca43038bbe218a17ec15306150a4e1ed829285e7154c207429b85860a6a170c153060d0b6631082e0812b0b7c04a409385be024a0b8c46b02e106fe0a981be84e30f3c13840f783a603da032c50b00c90b2e4e381d113550aae1559171048e330a155ce4d19d63a4214bc9cb03a226ba13ec237054e08c2127c3b503ea093a12ec8310f2a163a12cc9fb03ae271a127c351227908fe8d8800c84630b441a8880683cf065c09781e683e30b441aa9014821b04345dc41e787b60b442ea83550abe1c4c24983270b22214a0d4c0b705a20d540d441df83ea10120e5c2d106aa0fba0b1c3e721a60df489484d682c304bc51c411f87960df47f341118da640ca056c17f2049029e2338a468047029c16f80230f8a0b7c01180a7015a3f94874842a815b044405382df00460334056825d05e502b62f68391015a0c6a088c0a705be3f9401140ad8d420442053c2df0046029c195816104ba024405681cb02c618a487086af0e223e2a056c2df0046029c84185950656058412e80cd079619ac12a87470e8a19a434186ef023e0cf489287630159047e12e809115362a5454f8aa1153a1d8c84a84b115322a3416c82c301ea0a7408f91571fd5072e3b181ca82c70b0c72a4161814e448c13080a705be2ef401140a7814e0584181829682c3029c16f80230796058416a911b07e2167c830842b082e06fa0b0c0a7012219ac17e80cd05be008c0b08487082d05860df816107ca17643c185f910c21ec43af827c814f07dc16f802302c619ac2f6838d0b06029a0b1c66b071a0bf2051c5d50145029e2f684cd014d05862d885ad152105667a18bc3235505260ac8160814f12d46fa4095812607740668023012a029c1df83e708120ddc26b91290a42052c2f684d71c8a3eb44c989a5023a1c4c2c1899d1b3e1bcc87087f91b39029e05381d7012a077c08e8ad908561d5c570821915962b5c06982b0814f) (ReplayFast.packedGroup 6 0x47a047c3e302e605bc1d382a3011e411a0b7c6170d5505ae20d816b187231020b5c16b1a6234ba05fc6851b0a082c0fd86890419028e04a81d303d90216042811f026e41ec79e80f5016202fc0869125041a07cc0b781fb01460e0c428416f84220ad447f9044817f07cc042811f1e7a02c483d80f5042204dc1688351017e3fdc0fd40bf876a08dc15381f505da092a042c0b3010a07b41e181b101460334102821107ba065c09b83e7206e43ec0fe80be810b04dc10880cd040a0f0c04282070b960f9c8db86f506a60ee416882f1034a1fcc00687fb0bce421c3a9408586a60ee439b82d101fe1be417887f301660f740cb8085206e043411b902d03f5059e059811e828710f40a18c5502ce30fa0a1c16b02de34fa09dc143031604ec10c81c08317058404a4143812a0d6c108411385aa024c08983c9023a41dc00684d513c6050c1a387730315001604580050269089674f8e63044a3a0a118ce010a4a37aa08ac93907a23da479e40df89a6170c2f080bd00be0e242d3867d01bd003e0078114842f003c3764211801e28fa106c00f150d082e0078a68840f003c53d4205801e276a0fdc00f140d07de00789be83e7003c4f841ef801e29ca0f6c00f134107ae0078a5c83cf1d644e1403b8bc600ea0efc0c5110507762e28f2302d9064e2ef819283b715b41b741d7855e0ab452841d580e63d5a0e8c5c521a905ee0978f110ff605ea010cd41004200020e4c1c9167e1bcc5a141c98dea0a120e3c5c501263f44006416d812600340b681c101260034818907d0ba2422c1e88513009a265a0dfc44105e60e9422e8ec68277003c5168367149d028e09d8093014504ee049800d027605b62be85e1235d04ee0e0800f0ba23ea409d8094812705b40499059037e05b484081c182e2047a0dfd07702d906ee0dd8759125905b60498c6702d906ee5bd876116e5069616883551fea30ba0b6c00f145a024c0b691a3001e06ec0d2816d07860bec45f834d147e29ec4f88a0705a207d41da87130dee156417788870e6906ee0498fe502d9069682e816c82f7344c14c832282db02543ac80cd001e276c5448a4f02da28fc6178801109a40c42978a7a82db003c1e885d10126072409d409382da3e640b6908100c2024c5188759144505c63ac809482db024c09b816d0eb2412c04a416d801e024c09b90771511058e00789db111a28fa09bc00f1459024e2908163026e05b43ac809282db003c0b185eb149d04de812813707e6390c2e285e503323c5c86f82bb015e169c827904082c7024c3ac816d1f32273c0b68163012605c44fd817b149615fc406417b832e171439b85b5207a079452384ad14921a3418b8a4482e305b42e28093079a3c2c7ad8f0901ea17740cb8a4b148e13442da855908d20c9a0b6c16d012902fe0078a1d14f61be405f416d801e276c17d83c3001e287453d8a731ada034c1588a3e82c7058c7cc80930eaa29420b1c0930167003c3aa8a868127003c04980b305be28740328a208127058c04980b305be148481e880d14da15fc53b80f914c229fc0a78fd70e1210ec2118ebc82c7024c05982df00c9024e0078a890166024c6318599001e41f481986490dde281c1e885d105be06648188f3d04a21c2c7aa8a3f07da00fa059c09301661d8454540b38166024c0b0c00f02771d84543411f801e2a22086c00f143902fe0078a07147e27c41da834a812702fc04980bf078635b40cc907d20663cf483d80eb1072241a05fca53012a02ce16f8061a06241f42f1908b0a26018447e4095801e293a049c00f1f322a2202ac0b306fa40aa011c239057e0992007c763019a003c01189ce801f003c0118248801f003c08f80931f52165484181dd07be16a40db802318c62d9405f800d0d3e46fc2cc813b04f6086402a8161025e1d2c3008661095a1b5a049c0931b8a0034195870f023e04ec891866b043209ec0b083dd025e02542fb9103041902560b0812f07ba04ec335917d036e008c0868ad10c01024e08f80230276448c33582570432024c04a827b02c204342fb8763111a292a086c13b0cd645f483b810c82c3008c3b18a32821b17640db802316ca17e43b1810c8277008c00787631445047e1308023823e04ec06681632096008a08fc11f03ed04ee08f800f0929047e08f81610276431c0b6800f132205c45134161823e412c8d18094823f0334007817b218e06fc0b0811f0046264208fc17b019a047c0b0c00f02c60a5a08fc17b019a003c829800d023e05840d28219071e27e44e3888d14050696007902d13ed05868dd866b13ed047e0bd90c7034a09040668211001e070410c811f03ba157c0b089a713aa06ec4e9416187be08440b0820d09a2071c0ed8a38838f223419e41619f4e180419c81608383003c4d78a290abe06ec51341a5819a0844007866b03c226bc5148a27069200320bdc0cd02f6135c011813a82f7412c09dc00f068502ce8c782c5074609c2048c34f0781015e0f78a20801f003c12480cd001e015c04880b31fee07b2059c0911fca003c0f9809100ae1d7c17c85d50722003c50f8a6b0abe0c6c53a409180ae003c16f809121a602cc0f6907d2066192445c83830dc60bec38540b38bee17d41e285ed108235b485390ff0ba241f48198f091e7a1e7c86d8ee68123015c00781f30122428c829800d02f6)) (q (ReplayFast.packedGroup 6 0x7cc03d821121ae1c4c09787bd0ffe04fc0bd407b8262014202ac00d00a20094066820503ee015408f85bd0eaa0064816807b020207b203dc1fb040a003448d821105b2047c37a82df06f601ec0868037065611dc0f9848122b101ee0f7800d040a09dc06980e103d6111421d8d1480ab00940fb80cd040a01441e2891b042235b40bd915b03d9014601281f7012a015400687610eb2070400c807b0432014409b80b5040d015604a884103821ce43b08054804b033441e81030166047c03d86bf004905ee08680371e3100960f781f3042208141f3906d21fe00dc012820901a643ec0708d1081670334102810304220f74853883d03ee1cdc1de81f306be06341be81370dea0f9c059810d006e3f940fd81f502f6371400640b38e6e09f40fd902d0165063610881f3031a412c09b418d881a00dc39b827d22a607ea081c0cd214e20f41bd8195019a20f41f090a706f608140fb810d031a07ec1dd82370eea047c2de81a5077e04dc37a840d054a07cc1b581f508e61a34420820b001a07bc070810301a6081c2e38d08834b033441e8d6d214d0636066883d07c2429c1bd8f5282cf1d6408f41638ec201ea075c57d0319025e2ef81ee80f7047c02ac07b003207b404b805503da03ac1be90d281d707ec863820b078a084409b8085076a07dc0b381f303ea0a4410385c920b61d1434186ef20721fdc3f29073224a043204bc07b03da03ac00c80971f52172410391bf0dde07dc04a81630421025e09d821100320694103866b026e0b4404a81f703c200343898097014506960fb8095042200640d886ef02c706941f48137019a058a0d8c1fb012a07dc09d821107aa204c10581f31c460696066883c80f701ec051c0cd040901ee00c807b023e44940514127836e054c853907b20fa021418290d28147028c0db815307ce038487d821106c204340f981ef0412034c6868cf30706095c0a540a38252084203dc211023e006409483dd00f602540a9821707ba06dc051810d02c604dc1c082d1075e00fc601812682c719ac12b820702c6003203dc153036e028c6e2832b001a052c387807b04ce19ac103417b832e0b441cb824f046a05ec3f9402b80560d120cac277006e1032089c3790225062e391800682eb057461f4173873a102a0b6c1cd06b9059e10580b703ed041608285a500a63c5207fc759148d03ee214860281df3a74751845318fd03ae83b816c81bf1d8418c4009a042002206bcc5f037503066a781a1199d02761cc90ee812335fc62a81571a7d023e6be81571a79020e3aa801880db41d4036845d089e323a036cc8908ae3ae2033c7a511f9017e1ab809c8033006406689dc8033023c033800d14a2017c4d1801905be06dc106816d13823f0c3ac8a8b1082037c0604067841a178c528805f134600640db809313823f0c3ac80b5151629f42e190ce80bf0834036805f01ad018e093803e80bf00640478a5106ca074c1ec83af041a017c53e80ff0ada319c8148091143e2904444803f05a21634093405f80c600341068579011e294400c8c6720520b6c02f8a1f148200fc03390b480c7023c5288019041a34943de87ff185e020a00cca2f036e0834031801900db3e645284019841a0fd400c4063945e018c4d1904b14a2035c1068a2f00c6268c8258a5101d6170c1e58c670e8e1c0c3809029143e29f4520888d06b600340338a09034629d2033c20d0bc61a64033874a80c703ac517820d02a6018c4e085c51f320f24528837101221d64545886b18ce40cc38190290742287c53e8a410ada01b43de8f110f5620440ba819501ea28240da8269070a0c22048c20d0252020e8148a4080c70244031812910822902031c091041a178c041820d00c63bbc53e409181d628bc0068091148222340478a7d14a21c0c06b40eb81d6023c52840eb841a28bc05f80d78eb22a2a00cc0191f8642044d140bf8b8621b2048d0290419023e7cc820c81073e545284019841a07640e989c113ba0f2470a81d11c860064812406d810629441069081134601b40194083a096268c7ce806d8bbe29d2031c1d907662aaa01fc12903a6024414188110b1a459201bc10d004b0b0c1068025078a05ba012ce4905860afc201820d03f6009434180bf0d0e3e3c08f4025857e0b0c0fd820d080600941f182a50b3e035c377803706fa0bdc18281ed20c200fc0fb81670cd61c0410385b701fa018c309806d0f66023c464406d90863cac036800c80c707dc0fd8f8f0416032405b8cae807f44a40b740378dde07cc106834d026e07d41da8755023e00dc0fb8f3d20f602c407a8062806f07cc09b820d07c61d5408f83b503ea1bbc2cf803f04220dec0f680fb006e1fdc3f2915f049a082c11a8f8f0d460a540ce8714807f07cc09b820d0eaa047c1da81f50dde167c1a68315049e0e0c3fb87df0fca08cc8af824d0106082c11a8f8f0b9a1a8c01f83ab0e1603ac16e801d01de0634283857b03d619d42668f670c59035e15f82c30806035c09b81ef041a1d5408f87430e8a17242e68207041642c426586f709663bb206bc2c3041a05bc1be82bf03f6100c80187430e8a07dc2e6820b0192035c05b8cb9011f0334853402585860afc1f1818b08064264106859f02e63f74326905105ea0044147823d004a023a0c5c2bf222e3a647ee82c3041a05ce8b1816f8eaa) (ReplayFast.packedGroup 6 0x2820d4c1a9200a19840fe81950e4e3a3a0fec1a9200a19843938c78835306a4322871103fa065463b872518f107f674687251d1d072e3318337200a0af40d4c1a9007e1cb474341a98e5a31da0c9c14713a9042e262802281fb17847ba40e98022034206dc5df0332134409780ef01d2344a065d03d0045030635f8675024e02fe0778ed6817b03041108cd8816f178c0114061816e1a3423d405990ee008a01ac023006a00344358c6720520fcc5088a33139e08bc15840358046210451980351366018407180cd10d6265400c89cf07e204a4508804b148e064c524404b8216008a01ac023108228cc2e185e3006a0e444fd83bb0c063f4406d899502ce273a01ac023108201642e185e3148e00d482089cf0c06008c2e184dd0afa003c03680cb004a03f40e68dc90d3a34da01ac023108228cc02c85c309ba1b8c02580350e8e1c041e78a23035227ea025c6e30e36008c05e85c30bc6012c2d385390c05016601185c30bc61d0405f907d0e8a288c4d98399079e1d3c4fd8059001a21041b18a330352291a02cc0230b861d141e789fb0bc60e643a7907d136602fc51187410762072c05b8a3300b2291a0fac02103d73e6401141b589ce098a0c1cdeb1c0205bc6ee40218306008c0be818903d6225400680210bc606d40f9c711204243820f5c02302fa06240efcfd10b2e080c75a88c283b333fc67d816f19f107463ac8a6c830707640e881d702fa06240c181df03d623640fe89bb03ea007c0f989a683fb007c0a8802503fa06ac6ad41fd834206ac66e41fb803e00940a8c15113ad07de6ae81a119bd07d60fa81ab15f107d60d5815083e700946c78f2f16d507be0e789e683d7008c0c481830b7e3c1c01185bf03b206240c180490b3607aa0f6c1ed039e45e20f6c1510de6270a0f5c5bf0a310776303802283b7008c1018fd083b3008c2e081891ff9075e0ee802283a305f481241c18eb228820dfc9e703ae28420dac2311af900fe22f803e810f021c01f41b1895e00fa0d5c56b007d069622e803e833f118401f419d8aca00fa0cdc563007d06662ab803e832b116401f418d88ae00fa0bdc455007d05c6229803e82df114401f416b889e00fa01bc1d3006d059e0e681aa8013420c0044061a10201820b1c6451f8902fe05f802282c321ac01140af815e109202bc05713bd057e22d803e82b34044269826c806b1d1c01a874082a326ec0e78a4a829328cc0e789b0828f29240e789b88043008470f413b801e15fc26d41378342261a07dc5e101f5049e25b803e823f16cc12e411b8332066c042c085139e07344d94089811200fa08cc1bf007d045625d803e8227170c011410d864a00fa077c43b007d02a66ab8dd302ca3212051cf930045025e2f28022812b334c04a8cbf048a339a04ac243048e38f2044c0ef1f4231ec22b8e9a80db05140a34069811200fa028c06d007d00ae0ac803e804b108c01f402380a2008c04b81ed00d204ec04a802300a20b5401283c9033238ac1f6802b014603d418280cd040a3ef41ec915d0eb2003408f85d11e7a389408a825b071a08ea051c069012a028c012402b80d20254012802b014741ec0b3402b819a028c08f80250046046407a805107da06641e48e2b03da01a409d8095040a3ef41ec915d1e7a0034054871f0055028e0348170812f044c012406980a20f840118377004a0f2420440638a66162c298405180a20844031870f03821c4c1f382a10019018e0288211004607040668205209607bc0f681f30252018c6e2810d02a21232031c211019a081400681f3004a008c1e4811d02f60fdc1034051804a1744108802300a20334791866b20a608140f68207001a049c4464051804600942e880511e4607b2028c02504221744051809507aa008c01281d3023a435410380f5012e076a011c023012a014439c8163004602540b0805106620092028c023038100de16883d906ca0ebc031402380460064816813702920094011801900a20cc408f86f503da03341028841001a04ac1e181f307c207ec0fa88b900d200dc203833b08ee12046c3406980a205240f680cd040a2104006812b11721c3c0f7848d0f7a1de4185803e8047014401280230eaa047c2e891992066144c3248068804705bc0f7815f041612cc01282fb03da1afc02883e1019a08141e1813720662104006812b1dca00dc08681f321fe046c0118f3b03f5057e35f805107c200941e18755023e0e440ce82c88293009482e8050826315d401f40b589f2087203fc705026100fe01f8a451f3207aa01fc76114be00fc81e81ea807f0fd40f580b5136a077400783710292284c06689d102be01fc51283af007e110c51a8841001901fe0f580b5136a006406689d100fe1d64530811d01c60cc452c800d111a28d20afc149142607ac00c82a913fa3f0480340b5a00e052450983d703d6006452a819f00fe0fd42e18fc113fa02d415486790d060d9c3a383cb1449052663381ea827f1d8400c407f83d601fc2ae413182621cb43918ef882633c0c3938ef682073a045c382ab16fe3a42080c41b02d6057c0a440b5936a29144fe8a55002e284a059c463060502160e981d9134d01ee219919508610156146832b20910146042802580a2414c0128055026e0dac0f94055869a01441f3904c804b003402a813700a20efc01280cd040a)))) (q (q (ReplayFast.packedGroup 6 0x1ee03d8022820b0414011406780ce008a0e8cfd10045073e47e802281f303e401141c39316008a03bc077004507062858022837b09cc01141b7a012008a0d9c631004506b678a8022834f34b401141a3a102008a0ced07f004506660f28022832f3f04011416d9f92008a0b3d0d1004505864328022829f178401141498bf6008a0a3c579004504c62bf8022825f15f4011412b8c0a008a094c6030045047e2ff8022822b17f401141078b82008a07fc66320260c4c14e403b8076008a061c0c3014d038e10480e3040e39fa07bc20318a237a40b88dda81c70824103803f18dd031e63082271c35030e08a80188167009405340338066008a058d00b004502ae75381631d35029e05580a7003102ae0f58761148d029e06689d3002e008c053907f14d9029e0f580fe811b09bc01b40638196291c1b68567016e008c03189b30b8a03344e780170c09018e2dc816d019a273a030ceef004500de01b811f00461d8400c80cd138e005c83f405f87da058201bc1eb13f500ce2be81de802f005c00fcc670045005e01184c50bc6007c00b8f99038e003c019880d1492285c01b8331015500de531800f036e28e4094805f17fa00dc514811d124a29bc0128d7480bf052c29f874a8067007c02f83d900c200cc43786e70161018602f80170046178c3de877900c2018c00680e30381018e0ce812b01de1f8c03140618f7a1de402f8153002e007c01184c5011a029c030800c814f038c0e8408d81a61ef43ff87bf0ef6017c0a98023002e3e6400f85e3095a02cc3a580a70e1e003481080e300da1d64521812905d203da02fc1530bbe008c00b8f990b8a007c2f184c5095a083c5088a470f761efc3de83df01a6118c418877b0f56029c2548751204200341cc8a3301c604a40368a5302620dbc2dc817701ea05c40834017803e008c26284ad03d6005c007805f018e083c5088a47136602343dd87bf1f821ec43bd8a53014e432c0068eef149502c60068841141d01860db8521033a04ac07780f91aee018c061814a80bf07ac00b8023098a003c00f8a63149226e41ec83b300be1eec3d883291f8202aa02fc133001a21047778a3902ce29ba00bc1eb003e06dc01180e10bc6131425687510e9640841cc83a300be005c7e08061018e083c52489b314a61eec3df85df01a6118c2dd83bd0f621dec0d380a7095202c4006843904d615f441181d8818f018401185e30e9640843a88399098a007c0f5805f002e3f0438781b70eb2270c02b8a43076606b44f940a78bba034c231820a80c3008c2f1874b20421d441cc84c5003e07ac02f80171f82019200bc1eb003e008c26284ad011a005c4d68a17063e27d42dd846322fe01843da8a21106a170c7cd408d841e418c0534017803e005c4dc89ab13620d6c0d14017803e005c0468a01018e29da046c08d023f1d645054017803e008c25685c30b321d1c02686830e36005c0068a0113f204bc07780d30379017e3878a47142a26dc02f8a37076606b44f540ab8eb229da032c1c11421007e0118f99003d017e53180d31429009e268819900bd007e03281b70046131406d8efb02a2054c070801f028e02ac01380250356047c7eb87091a3e349c09d8d2a823f3bec2e180771fa203e400680ef1a2d036e042800e8157051c06989ad039e2842013c065036e054401381cf0156095c0f340ab839e01940a3800d01b6052410c81e6804f008c26281b700ca007c0a88025028e03844d981cd132a009c07c800d01b603bc5198d1706f245ea013c065136607344ca8023098a06dc00f8151004a03842be825703da06ac69380271a3101960db802301c213140cb84ad0b8a20347cc81c70aa6003c0e98a47149228442ef80d308c60f7c03283c9023a249486a81b3149603d405880250b6611e408f8bf9105e1eec1ab81c3001a04a4055406580463e642628a471492284406981b701c201945118a5303e2292c0a780250df21c2468f41f181a6178c777800d03e24084519425d8d9e3b4a0dec4630379096e1fc825b1cee0fec0b88c4684b746cc73c42598b7e142427c85070a39092e22381fc848b0914125425584923762101c203007e06546eb425184a20954646816f192509560ca803f1d7909467658edf02e23272127c5bf0045093636481e28497092c762420984123a22041c08302a906a62a08f9e82ab055400c41038352040c66a424b9db205c464b4249989e05c46f34247989606346eb4245848a05ac0c68c8a848b3aec0d28c9082ab1d8452940338bbe00ca084c1090a02185c0aa801b1ebd08fe0d28ddc847708ec64d423d9b2e31140b88d908477063476e4239833645da005c5e1103e002c4614237993e3bcc0ca8ee0846b31546ef81711bd908ce64f8ecd007e3bca118c2311922326c0b78c8a846308c476481951d7508c601f81711db908be0d2819f1d910876889830f0e0a19ca10bc895042105d67568c87031a3aa20aac619085a1072048c09102ea05940aa8c4482eb05d469942119bee37740b58dea80ff3dac03f8f5e841b1714011420b81de12a2030c5bb212e3b5403040958556065404a420998e205c47404207832a05bc63642059a4634840b78d1a840731340b78c4a8127024c00641fd83fa314a0e5c0ef03962f2a0adc18300a6056a0fecddd02e237aa0e5c025178106a60e581a903ea) (q (ReplayFast.packedGroup 6 0x3aec01281eb149500e60f58a48805b3a140b88e8a805319d40088003046208d4003810b001e057401680290b0a14fc0e7402d800608f2014c1eb028e0034085800f0daa052406680db20660474031902107020e4a008c1ab0022000c003802d104605b436a8095011900460088153035604ea008c435029219142cf8933002a00440d5813b09b602440a1818f028e0534286884b01ba0cd472080af221d001e0018029000e042c33a8236800f000c01482370462191464d8c9109b61c4400381b30a460032014cc9f0cea00a408a80031922042c007813b03a204c4645800d014e03bc0128a6e8053327c01c80290c22328c2868c750d9231541fe8149000632440048c69018e01ac0f140398292320c0f59021028900a662a8c9f0286143463a83fd0122212c6348c3f194609fc0148c3302c206844d989ad20e20f8c0b94029993e000c64881430a1a31d4048884b18d2328c01480c7225642240c58ca4805331541fe806b0499001602980ed0fda0482001c0290842000c0338232800742440a7866306263e040148d0b00c2000c0338129020e029c2648025013d000e8488061029e14847c08f6b2026198c01481dd02561e940d3820d020e001c8908039034a39a46cc8d670642001411186730c8e000a01ec0590e8d00e662a8029192e057c64d8551188a00e461b80790a76265a01cc0cf0372342c017c0b313ad00a605c80fd202600f405d8e6f03d201740178227010e00e41148e95038a00a4040825f035a35a467684451b461bec7cf86551b4234a402d80070642039c0528168805f404c737859f01a206f422387a51b42001c19080410faa1f647b6839b011614840a78537028e04d424781c51ad233b472780d5005e18cc30b81f91ebe0b7c091408b81a21e9400390131cde111c6d080410fb63ec40748509011635a2068d0131cde041c2cf8ef3033e3bac23e81a9000e03446d1800d0a4e3682068c59f0a42053c2d385431b420c8402087d9073604d43928d69094a3bfa05dc03d01a202e201ececd017206ac7668663062634747c08d9101fa3b1411781a71a16377c0d8803c817303f42cf901300f63b3473290911ed63e0405c80bb1d8a047c11740bb80ba132435f86d504ba3a1411382b9049a09041fc911f1d42338430882431c6902e66c88d5f02ae03ac007407b8176053c084807b002600447af80b90c2e10bc27f8104823f04bc0d8800e81fb322c19b8c9e81a3041c322859f21223dac0a7801101a2051c07e847d023d06a6083847d03510426084885a81d33d9c0748444837b04bc09881a71ece03a630b80e8803b3d9c222801d22dd05be0b78ecc836336446ef815d191502f605e90a88357042c33a418f849e0524498416f9dc205c464f416382de058c74a416f82c61b2477e41638d821b3474b40e381c60ff407b415b87f60fe46e04139885e10c430d8619002a107c0a48115002610742cf85a681e3168c27d80f0817b004c80c406394a6018c51140ab9dda3b3c0b58ee28137026c629407193523efc038409b9c0200fc6ee40998362029a042c14f049e0262039c0851f5d01c60f78b2880df3abc0b78e9e80b739bc69482871df901267358ef5050e348a022c0a702a200940224047820e1322022c70904123f5c7654043825e011402181dc808b04bc0a7806f00e607942cb81288087012402d81f5025e026c0218045037a063c02380711aa20bfc6a9407180e2151c74d8ea502723a9a04fc01713ad01c60388e9b05fe3a7a038c07105fe03ea038c1611d5e373c27281eb02a1011e09781f5013601140c7804302c22104023804900b601c440f854705fe027c055815b017a1cac1108b01160a0c742728ef8817b058c05e827482c719dc4f781a109ca33a20adc1611bba3b440fb8e63063a26c2055cd6b1a9e0c7411089e4813f05846628d490e56027c0d08daa813f392c71984e51ca60c7458a407183ea01140de80431082011c024805b029e04bc038889d013e02ac71c8d45027313944eb80170ce902ae097805b008a2104038889d015635341108d61035627ba055c14f025e07d4024805b0086011c022884100e2227404f80ab1b6637a4110815a81570b940a7812f03ea012402d8043008e01144208071113a027c09c80ab0342338c0adc4e513dd04e6110822b0a1a395a055c1f5008a010c0b08047029e04bc57f81c30439027e0b08dd71ab2336c7178e6103420b9411089b115fe0c740e1830f15d23afa038c1f5008a010c0b088410092016c097815b1d723b6c6b18ce509ca0684582835f1629016e0a7812f049e134c13c8281013501260a7812f009209e43c24049838a058c04f8e3b0092108404f81f5015501260b1814f013e01246f58841042a3e1404d813900b634840388d9503722c9c733416982d21f5410942158026006c04d420f9d661ccc77b420b9676275c5a78b4707d22bd2063c0c7045a087c6344127824e00620ecc4d303b1002e1298301022e0de41be81f5034604bc005801f0412077410a8f6f18b9002e0978301060a0de40fa81d10b2e002c8bb872d083108260d5815080473bec01142079e9a008a101cf0d004503ae07580228017002c01141f184b2008a0e3c1c70045077e0ef802283cf462c01141e59186008a0ecce47004503f607e802283a73ff4011413b8276008a07dc0fb0045) (ReplayFast.packedGroup 6 0x2e0f580110015004e08580010035002e08580010036004c070810b001632a40628f6b1a01002e5f8810b00f633e400580a6802700040f5807300260384000810b19f6005400680ef002e275200accfb002a30d4680819509b6051c67f401591b2051c0424013802603840858001002a006e0f580da802b32a467d8cf910aa05c461a401381c2042c00080a703d601cc67c800b88ea34043678d02800b01a44e2400180020014006819b000a002c00a86d50d9e024c085801b0226065c10380c922a2004a00dc0cd002e07fc00d401384de004a00dc0cd002e008a00ac00501f20054005810b0036002c066801f01c2081400b816700ae1d64011c1eb139d006e01188d8802b002c085802b002a08040118394802b0014005800d021600ac4118015016e002411c40158016005c4e2400b80020772002c14f025e028c002814f00c2007c0058f950c96136c16386d880270aac01b400b8c9619c4411809d22a90016097814f0386004c00587050e120014097801b04a607ac00280b10216004c09780148037026c15e8182802b068c10481fb1d8d002e00a8005025e00ac009809b00160504226807e801704bc0e8859701e6071c0ed80eb0322199c7af812506fa002c0384015800a04bc02181df02fa01bc397820e800b02c40858013025e053c0e3801505fe077c0e180fb027a05e40be8ae903d6005c3a889d7074206d40028044802b04bc05880150d9e000c0e386d50026053c0e181d101c603dc07d859715d203cc128873b03d607b45ab4015825e02c40e386d50d9e042c00990131e6e3dac7c080ff018a076c0758191211204941be826f13c2040a009c12f03b2045c12784d30a2a053c009815903c2120a009c12f029e00540e18012802b07640f3851b0055004e09781d9022e093c2698515092e053c15e8f5f007e046400d807d02163fb407285408003032c0988001002a07ac01280270862004c097800d012608040c98029013202fa013c12f001a024c09880cd032607ec0778eb8804b04bc07c401583d6009405b812f001a42440a9813b0002024c09881cf019a1d448108e1907420e6400a908906210096089819d0d9e00f200ec0531bed00060008131025e00940d38f672122007402d86210036302c0a48115021639d2012c025000204c406584db00a600a46fb4025800200b40a48f95000207f401686d5021605240a98027030e01440128c4b1b763784018833f001236c2012c001026200b408580cd004900b60168254804f0004098812f019a003401681fd004a37646eb8dc90daa005c077825b16a100960168249002e00ba000c12f012604c40c4818503d600340008149022a042c46c8895002e02b40e787512042275c1d08399004e01743a38e1913c6072410580251bc5009e053819308c616cc01280ef1d36308460f872f004d017608581eb0d9e1b4c6e78ddd1bd6056c0e54015814e05440c98fd7004a03bc75e401180ae1d644e74001802a06740c481eb025e024c09880cb015a236404c80670326084400887290e5e00045748df102d6378a00ac19d025e0624006818502fe024c09880cb015a2364035801500ce032c0f5806301de064c7eb8dfc802b0c3c3b98f2105ae00541ba805c80d7032c0f5800d0e0a075403180ef03263734108872915d2000202ec05d0fb9018e6f381fb1d6d017639787291de1005600a872f0155016e09781bd21220102029cc53031a37aa020c04118a5014669b8d3902e230ea01fcbef185600fc614404f99023a9c0c68eaa8073161406681eb007204c4050806700ba014402d8147001a014c03981c1023a0e1c1b9804f002e07fc031404f8142013c640405380b604c40f5805300e5016e02e80390262028402d405d816e051c0f981ce80b7019c0fe40538262003c065801903d6070406f4041847e37da01cc1eb0262010401c805f070901060208053029204c4050810b090a19d40278bee807301040298149028e003428484f90a0e04c4050824f001e208c0f8810106e602a402d85a7088e132405e80030e7600e462c8c3d18fa0bac213405b82363002029c14909f2141c1278fd904061d14854839f002640642d3404f837601a41ac40418262051c01d403980d2018c3ac89f2802b0054755402d848e05ac0d28c4c802b3a7c0b58ea6802337240b58dca800f191419b871102e90016186830f078e329a001c00700060014122801109b6041c81d804f002900460168005002206340ca8ee9028e00340778003048a001c21a8d67026237e40b2899a805b00440038003000a091476c819f047610d40988d651bda059409d899b0196049a008c011000632440028c9702f608ec00382450b3e00b4027903b016a02dc247402d8022041c0028015900a04aa008c003000a091400384db049e0662003c0050006327c775818d1dc10016001859f000e004411b816f005a001400a800e800b167c0028d69005a381c24481af007204dc6764039825e003477080ef19da06844dc4005822a052406c80530a12122423e89330b4e186c00280ed025e107a016ce07022a05242cf815302ca35a406c8509091211f400285a6802b04540a4812f026210bc218861b0c32004c00a841d083e169a014c10b025e04c409c4011800e000c0088231046a00a40978131001a19d408586d5005a0ff4053803901de))) (q (q (ReplayFast.packedGroup 4 0x6c0958097088e005c00e401b802a00840018009026204bc011801b0292044c03a8fd908fa03c41014023802a000c0108113001204c4087801b8036092a010c02100060a347bf8054804304c401081c5002a07ac00181810012000406b4021802a009400481fd0037033400d4003802a019c0118021001204c40f5800103fa01d40018077004e382c39d8154804f193c3fc81ce8047409400d4021801204c40978021003a03a40204021a04a005a004c17f0011005e0978016803707ac0eb813102a2000400c87610eaa00d4529401783d600340eb81930002006403380c08013007c8128009049e041c00b8021022a236400d40218002002402381dc802f00cc004801703ba00040234017820e093c000811511b2005a004d025000219d400481eb00020b340108dcf1b820fe40df4009816e04a40c28131000204ac33a81eb059a00840e3801900e202dc004874b0ea2058c42c83a1073201d460b9135044a278c1c881fa8037000406181c703d607ec33a8ec2802f005c33a8216802f19d40204015800219d2009c1eb1116002c0ce401183ba002e066801f002e008c00b83f503fe275400580010216003c0cb81110662086c8b9800d01f2052c23f810c8017005c009810b014e000400789c9134e07ac4e783d70016065c01b91730801) (ReplayFast.packedGroup 3 0xe05b81070005002e52580350105001e000813e800b01840064003800604a2000c01f002e002c00281eb00024104050870f0022002429d8841070a00540038088800b07ac0058001000a01cc1068198800b0384009800b0002032c0ce80a1001e026467e8c4f000a034c03240198006059a00bc0170006059c0f580190105005e0f58017108201b200cc017108200040f5806c802f07ac02f806d00be02dc00b87330e5e420c05b80830e96000c08981b70c52006c77b86e30e4219a400180e1009200643b08a108037044c33080590099005e000800b007500560368385009d002601c8003802a008408980030012)) (q (ReplayFast.packedGroup 2 0x70406680070006273c004801901b500260038035149619ac511891b00be28ca001c001027e000c42081070012074a001c1eb0002000c4d9804b0105000e000800b001a03344e78a3307ba000c0a58995025a073409987bd0f5601b41d4856701ea05dc33a808e8017003c00081470015003e00081670105) (ReplayFast.packedGroup 0 0x5b8f950002020c00380351496001400380351496))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24383 : (runProg 6 (evenMask 217) (s24383,get4 s24383 0) p24383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h72 h80 h84 h100 h103 h119 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z932 u84 84),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1637,(R Z6306 u80 80),Z1637,Z1637⟩,⟨(R Z2483 u80 80),(R (R Z7468 u52 52) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1158,(R (R Z4889 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1957,(R Z6833 u52 52),Z1957,Z1957⟩,⟨(R (R Z2731 u119 119) u125 125),Z7645,(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨Z476,Z4130,Z476,Z476⟩,⟨Z1347,(R Z5076 u84 84),Z1347,Z1347⟩,⟨Z2171,(R (R Z7076 u52 52) u80 80),Z2171,Z2171⟩,⟨Z2990,(R Z7835 u52 52),Z2990,Z2990⟩⟩,⟨⟨Z601,Z4702,Z601,Z601⟩,⟨(R Z1462 u124 124),Z5431,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7303 u80 80) u119 119),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R (R Z4824 u8 8) u72 72),Z991,Z991⟩,⟨Z1712,Z6535,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7504,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z3983 u8 8) u72 72),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R Z1199 u119 119),Z4931,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1987,(R Z6871 u52 52),Z1987,Z1987⟩,⟨Z2776,Z7692,Z2776,Z2776⟩⟩,⟨⟨Z507,Z4239,Z507,Z507⟩,⟨Z1380,(R Z5168 u103 103),Z1380,Z1380⟩,⟨Z2189,(R Z7139 u52 52),Z2189,Z2189⟩,(R Z3049 u124 124)⟩,⟨⟨Z682,(R (R Z4746 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1489 93),Z5538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z7383 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4845 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1789,(R Z6764 u80 80),Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z7540 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,(R (R (R Z4011 u8 8) u72 72) u100 100),Z293,Z293⟩,⟨Z1231,Z4975,Z1231,Z1231⟩,⟨(R Z2053 u8 8),Z6951,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2842 64),Z7741,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z547,Z4415,Z547,Z547⟩,⟨Z1406,Z5243,Z1406,Z1406⟩,⟨Z2229,(R Z7199 u80 80),Z2229,Z2229⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z748,(R (R Z4764 u8 8) u72 72),Z748,Z748⟩,⟨(R u93 Z1528 93),(R Z5717 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z7428 u52 52) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,(R (R (R Z4866 u8 8) u72 72) u100 100),Z1134,Z1134⟩,⟨Z1836,Z6801,Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z7588,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4042 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1309,Z5010,Z1309,Z1309⟩,⟨Z2145,Z6996,Z2145,Z2145⟩,⟨(R u49 Z2902 49),(R Z7782 u52 52),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,Z4540,Z573,Z573⟩,⟨(R u60 Z1423 60),Z5296,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2249,Z7258,Z2249,Z2249⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1580 93),(R Z5781 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R (R Z7449 u80 80) u119 119),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R (R Z4809 u8 8) u72 72),Z941,Z941⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6315 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R (R Z7475 u52 52) u80 80) u119 119),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z1169,(R (R Z4896 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1963,(R Z6842 u52 52),Z1963,Z1963⟩,⟨Z2750,Z7653,Z2750,Z2750⟩⟩,⟨⟨Z483,Z4155,Z483,Z483⟩,⟨Z1354,Z5103,Z1354,Z1354⟩,⟨Z2177,Z7084,Z2177,Z2177⟩,(R Z2995 u124 124)⟩,⟨⟨Z611,(R (R Z4734 u8 8) u72 72),Z611,Z611⟩,⟨(R u29 Z1468 29),Z5490,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z7325,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R (R (R Z4830 u8 8) u72 72) u103 103),Z997,Z997⟩,⟨Z1736,(R Z6546 u52 52),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z7514,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3991 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1203,(R Z4940 u84 84),Z1203,Z1203⟩,⟨Z1999,(R Z6886 u80 80),Z1999,Z1999⟩,⟨Z2781,Z7703,Z2781,Z2781⟩⟩,⟨⟨Z518,(R Z4266 u84 84),Z518,Z518⟩,⟨Z1384,(R Z5197 u84 84),Z1384,Z1384⟩,⟨Z2209,(R Z7158 u52 52),Z2209,Z2209⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z696,(R (R (R Z4752 u8 8) u72 72) u84 84),Z696,Z696⟩,⟨(R u93 Z1496 93),Z5582,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z7403 u80 80),Z2329,Z2329⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1114,Z1114⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6782 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z7544,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4016 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4981 u100 100),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6956,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2849 64),Z7749,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z560,Z4451,Z560,Z560⟩,⟨Z1411,Z5252,Z1411,Z1411⟩,⟨Z2236,(R Z7209 u52 52),Z2236,Z2236⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z773 u80 80),(R (R Z4770 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5723,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),(R Z7434 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z4871 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6813,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z7607,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5036,Z1323,Z1323⟩,⟨Z2154,(R Z7016 u52 52),Z2154,Z2154⟩,⟨(R u113 Z2933 113),Z7798,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z578,Z4599,Z578,Z578⟩,⟨Z1427,(R (R Z5332 u84 84) u103 103),Z1427,Z1427⟩,⟨(R u60 Z2254 60),(R Z7278 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R Z7454 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z4815 u8 8) u72 72),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6343 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z7484 u80 80) u119 119),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z165,Z3876,Z165,Z165⟩,⟨Z1179,Z4912,Z1179,Z1179⟩,⟨Z1969,Z6851,Z1969,Z1969⟩,⟨Z2756,Z7668,Z2756,Z2756⟩⟩,⟨⟨Z496,Z4183,Z496,Z496⟩,⟨Z1358,(R Z5119 u103 103),Z1358,Z1358⟩,⟨Z2181,(R Z7101 u52 52),Z2181,Z2181⟩,(R u60 Z3002 60)⟩,⟨⟨(R Z616 u80 80),(R (R Z4738 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),Z5517,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2307 45),Z7357,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z4836 u8 8) u72 72),Z1006,Z1006⟩,⟨(R Z1760 u100 100),Z6683,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2521 113),Z7523,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,(R (R Z3996 u8 8) u72 72),Z247,Z247⟩,⟨Z1210,(R Z4947 u84 84),Z1210,Z1210⟩,⟨Z2032,(R Z6917 u80 80),Z2032,Z2032⟩,⟨Z2797,(R Z7718 u52 52),Z2797,Z2797⟩⟩,⟨⟨Z533,(R Z4306 u84 84),Z533,Z533⟩,⟨Z1389,Z5222,Z1389,Z1389⟩,⟨Z2213,Z7177,Z2213,Z2213⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z720 u80 80),(R (R Z4756 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5615 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z7413 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z4855 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1820,(R Z6786 u80 80),Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z7554 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,(R (R Z4025 u8 8) u72 72),Z315,Z315⟩,⟨(R u29 Z1255 29),Z4997,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z6967 u119 119),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2879,(R Z7757 u52 52),Z2879,Z2879⟩⟩,⟨⟨Z564,Z4495,Z564,Z564⟩,⟨Z1415,(R Z5260 u103 103),Z1415,Z1415⟩,⟨Z2240,Z7239,Z2240,Z2240⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z781,(R (R (R Z4774 u8 8) u72 72) u100 100),Z781,Z781⟩,⟨(R u93 Z1536 93),Z5732,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R Z7439 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1145,Z1145⟩,⟨Z1937,Z6822,Z1937,Z1937⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7620 u52 52),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z5059,Z1330,Z1330⟩,⟨Z2159,(R Z7053 u80 80),Z2159,Z2159⟩,⟨Z2953,Z7815,Z2953,Z2953⟩⟩,⟨⟨Z583,(R Z4635 u103 103),Z583,Z583⟩,⟨(R u60 Z1432 60),(R Z5369 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2260,(R Z7295 u80 80),Z2260,Z2260⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6110 u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u64 Z2447 64),(R Z7458 u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R (R Z4819 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6370,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7495 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z3978 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1195,Z4926,Z1195,Z1195⟩,⟨Z1975,(R Z6863 u52 52),Z1975,Z1975⟩,⟨Z2769,Z7680,Z2769,Z2769⟩⟩,⟨⟨Z502,Z4211,Z502,Z502⟩,⟨Z1365,Z5139,Z1365,Z1365⟩,⟨Z2185,Z7130,Z2185,Z2185⟩,(R u127 Z3038 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4742 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z5525,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z7372,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6748,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z7532,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4004 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1224 u8 8),Z4967,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2038,(R (R Z6940 u52 52) u80 80),Z2038,Z2038⟩,⟨Z2810,(R Z7735 u52 52),Z2810,Z2810⟩⟩,⟨⟨Z542,Z4362,Z542,Z542⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2218,(R Z7193 u80 80),Z2218,Z2218⟩,Z3158⟩,⟨⟨Z729,(R (R (R Z4760 u8 8) u72 72) u103 103),Z729,Z729⟩,⟨(R u29 Z1507 29),Z5654,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z7421 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R (R Z4861 u8 8) u72 72) u100 100),Z1128,Z1128⟩,⟨Z1827,Z6795,Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z7571,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4032 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R Z6986 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2888 u119 119) u128 128),Z7771,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨Z568,Z4527,Z568,Z568⟩,⟨Z1419,Z5281,Z1419,Z1419⟩,⟨(R u60 Z2245 60),Z7248,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z789,(R (R Z4778 u8 8) u72 72),Z789,Z789⟩,⟨(R u29 Z1556 29),Z5743,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R Z7445 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,(R (R Z4883 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1946,Z6827,Z1946,Z1946⟩,⟨Z2681,Z7634,Z2681,Z2681⟩⟩,⟨⟨Z466,Z4114,Z466,Z466⟩,⟨Z1341,Z5066,Z1341,Z1341⟩,⟨Z2164,(R Z7072 u80 80),Z2164,Z2164⟩,⟨Z2965,(R Z7821 u52 52),Z2965,Z2965⟩⟩,⟨⟨Z593,Z4659,Z593,Z593⟩,⟨Z1442,(R (R Z5377 u84 84) u100 100),Z1442,Z1442⟩,⟨Z2269,(R Z7299 u80 80),Z2269,Z2269⟩,Z3333⟩,⟨⟨Z907,(R (R Z4801 u8 8) u72 72),Z907,Z907⟩,⟨(R u64 Z1624 64),Z6131,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2457,(R Z7463 u80 80),Z2457,Z2457⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z933 u84 84),(R (R Z4806 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1643,(R Z6307 u80 80),Z1643,Z1643⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7471 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z141,Z3856,Z141,Z141⟩,⟨Z1160,(R (R Z4890 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1960,Z6834,Z1960,Z1960⟩,⟨Z2734,(R Z7646 u52 52),Z2734,Z2734⟩⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,⟨Z1348,(R (R Z5080 u84 84) u103 103),Z1348,Z1348⟩,⟨Z2173,(R Z7077 u80 80),Z2173,Z2173⟩,⟨Z2991,(R Z7840 u52 52),Z2991,Z2991⟩⟩,⟨⟨Z605,Z4703,Z605,Z605⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5435 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),(R Z7305 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z4827 u8 8) u72 72),Z992,Z992⟩,⟨Z1723,Z6537,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z7505,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,(R (R (R Z3986 u8 8) u72 72) u84 84),Z194,Z194⟩,⟨(R Z1200 u119 119),Z4933,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1989,(R Z6874 u119 119),Z1989,Z1989⟩,⟨Z2777,Z7697,Z2777,Z2777⟩⟩,⟨⟨Z509,Z4247,Z509,Z509⟩,⟨Z1381,(R Z5170 u103 103),Z1381,Z1381⟩,⟨Z2197,(R Z7152 u52 52),Z2197,Z2197⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z693,(R (R Z4747 u8 8) u72 72),Z693,Z693⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z7390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z4847 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1791,Z6768,Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z7541,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4012 u8 8) u72 72) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,Z4977,Z1236,Z1236⟩,⟨(R Z2056 u8 8),Z6952,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2843,(R Z7742 u52 52),Z2843,Z2843⟩⟩,⟨⟨Z548,Z4427,Z548,Z548⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨Z2230,(R Z7200 u80 80),Z2230,Z2230⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z750,(R (R Z4766 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1529 93),Z5718,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),(R Z7429 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1135,Z1135⟩,⟨(R u45 Z1873 45),Z6803,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),(R Z7591 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4043 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1318,(R Z5021 u103 103),Z1318,Z1318⟩,⟨Z2150,Z7002,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z7784 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,Z4547,Z574,Z574⟩,⟨Z1424,Z5299,Z1424,Z1424⟩,⟨(R u60 Z2250 60),(R Z7259 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u93 Z1581 93),Z5812,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7450 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z942,(R (R Z4811 u8 8) u72 72),Z942,Z942⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6326 u52 52) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z7476 u52 52) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3868,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1172,(R (R Z4899 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1965,Z6843,Z1965,Z1965⟩,⟨Z2752,Z7655,Z2752,Z2752⟩⟩,⟨⟨Z485,Z4167,Z485,Z485⟩,⟨Z1355,Z5104,Z1355,Z1355⟩,⟨Z2178,Z7087,Z2178,Z2178⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4735 u8 8) u72 72) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),Z5495,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z7334,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,(R (R Z4831 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1737,(R Z6630 u52 52),Z1737,Z1737⟩,⟨(R u113 Z2516 113),(R Z7516 u52 52),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3992 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,(R Z4941 u84 84),Z1205,Z1205⟩,⟨Z2001,Z6887,Z2001,Z2001⟩,⟨Z2782,(R Z7706 u52 52),Z2782,Z2782⟩⟩,⟨⟨Z519,(R Z4286 u84 84),Z519,Z519⟩,⟨Z1385,(R Z5206 u84 84),Z1385,Z1385⟩,⟨Z2210,(R Z7160 u52 52),Z2210,Z2210⟩,(R u60 Z3062 60)⟩,⟨⟨Z714,(R (R Z4753 u8 8) u72 72),Z714,Z714⟩,⟨(R (R u93 Z1499 93) u125 125),Z5587,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),(R (R Z7405 u52 52) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,(R (R Z4852 u8 8) u72 72),Z1116,Z1116⟩,⟨(R Z1815 u100 100),(R Z6783 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),(R Z7546 u52 52),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,(R (R (R Z4019 u8 8) u72 72) u103 103),Z298,Z298⟩,⟨(R Z1251 u72 72),Z4991,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6960,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2850,Z7751,Z2850,Z2850⟩⟩,⟨⟨Z561,Z4455,Z561,Z561⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨Z2237,Z7212,Z2237,Z2237⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R Z774 u80 80),(R (R Z4771 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5725 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R Z7435 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z4872 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1924,Z6815,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R Z7612 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5043,Z1327,Z1327⟩,⟨Z2156,Z7017,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z7803 u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,Z4607,Z579,Z579⟩,⟨(R u60 Z1428 60),(R Z5341 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2256 60),(R Z7281 u52 52),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7455 u52 52) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R (R Z4816 u8 8) u72 72) u100 100),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6350,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),(R Z7486 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3877,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,Z4917,Z1180,Z1180⟩,⟨Z1971,Z6853,Z1971,Z1971⟩,⟨Z2757,(R Z7669 u119 119),Z2757,Z2757⟩⟩,⟨⟨Z497,(R Z4190 u84 84),Z497,Z497⟩,⟨Z1359,Z5127,Z1359,Z1359⟩,⟨Z2182,Z7111,Z2182,Z2182⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z617 u80 80),(R (R Z4739 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1476 29),Z5519,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z7363,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1015 u52 52),(R (R Z4838 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1761 u100 100),Z6726,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2522,(R Z7525 u52 52),Z2522,Z2522⟩⟩,⟨⟨Z255,(R (R Z3998 u8 8) u72 72),Z255,Z255⟩,⟨Z1212,Z4955,Z1212,Z1212⟩,⟨Z2033,(R Z6932 u80 80),Z2033,Z2033⟩,⟨Z2803,(R Z7720 u52 52),Z2803,Z2803⟩⟩,⟨⟨Z534,Z4318,Z534,Z534⟩,⟨Z1391,Z5224,Z1391,Z1391⟩,⟨Z2214,Z7183,Z2214,Z2214⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z721 u80 80),(R (R Z4757 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5628 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R Z7414 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R (R Z4857 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1822,(R (R Z6787 u52 52) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z7555 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,(R (R Z4027 u8 8) u72 72),Z320,Z320⟩,⟨(R u29 Z1261 29),(R Z5002 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z6973,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,(R Z7759 u119 119),Z2882,Z2882⟩⟩,⟨⟨Z565,Z4499,Z565,Z565⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨Z2242,(R Z7242 u52 52),Z2242,Z2242⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨Z783,(R (R Z4775 u8 8) u72 72),Z783,Z783⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨Z2382,(R Z7441 u80 80),Z2382,Z2382⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1146,Z1146⟩,⟨Z1940,(R Z6823 u52 52),Z1940,Z1940⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z7621 u52 52),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,⟨Z1333,Z5062,Z1333,Z1333⟩,⟨Z2160,Z7055,Z2160,Z2160⟩,⟨(R u60 Z2958 60),(R Z7818 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z585,(R Z4643 u103 103),Z585,Z585⟩,⟨(R u60 Z1433 60),(R Z5371 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2261 60),(R Z7296 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3326⟩,⟨⟨Z883,(R (R (R Z4797 u8 8) u72 72) u84 84),Z883,Z883⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6111 u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u64 Z2452 64),(R Z7459 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R (R Z4820 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6406,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z7496,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z3979 u8 8) u72 72),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1196 u119 119),Z4928,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1976,Z6864,Z1976,Z1976⟩,⟨Z2771,Z7688,Z2771,Z2771⟩⟩,⟨⟨Z503,Z4212,Z503,Z503⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨Z2186,(R Z7131 u52 52),Z2186,Z2186⟩,(R u127 Z3042 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z7379 u119 119),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,(R Z6749 u80 80),Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z7533 u52 52),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4006 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1225 u8 8),Z4968,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2042,(R Z6944 u80 80),Z2042,Z2042⟩,⟨(R Z2811 u63 63),Z7736,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z543,Z4379,Z543,Z543⟩,⟨Z1396,Z5238,Z1396,Z1396⟩,⟨Z2223,(R Z7195 u80 80),Z2223,Z2223⟩,(R u64 Z3169 64)⟩,⟨⟨Z745,(R (R Z4761 u8 8) u72 72),Z745,Z745⟩,⟨(R u29 Z1508 29),(R Z5655 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z7424 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1131,(R (R (R Z4862 u8 8) u72 72) u100 100),Z1131,Z1131⟩,⟨Z1829,Z6798,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R Z7572 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4034 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1293 93),Z5006,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6992,Z2133,Z2133⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7776 u52 52),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩⟩,⟨⟨Z569,Z4531,Z569,Z569⟩,⟨(R u60 Z1420 60),(R Z5286 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2246,Z7250,Z2246,Z2246⟩,(R u64 Z3278 64)⟩,⟨⟨Z790,(R (R Z4779 u8 8) u72 72),Z790,Z790⟩,⟨(R u29 Z1564 29),Z5745,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),(R Z7446 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1151,(R (R Z4884 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1948,Z6829,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z7637 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,⟨Z1343,Z5069,Z1343,Z1343⟩,⟨Z2165,(R Z7073 u80 80),Z2165,Z2165⟩,⟨Z2978,Z7825,Z2978,Z2978⟩⟩,⟨⟨Z594,Z4667,Z594,Z594⟩,⟨Z1445,(R Z5413 u84 84),Z1445,Z1445⟩,⟨Z2272,(R Z7300 u80 80),Z2272,Z2272⟩,Z3335⟩,⟨⟨Z908,(R (R Z4802 u8 8) u72 72),Z908,Z908⟩,⟨(R u64 Z1625 64),Z6195,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2466,(R (R Z7464 u80 80) u119 119),Z2466,Z2466⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R (R Z4807 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1653 u80 80),(R Z6309 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7472 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z155,Z3861,Z155,Z155⟩,⟨Z1166,(R (R Z4892 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1961,Z6836,Z1961,Z1961⟩,⟨Z2748,Z7647,Z2748,Z2748⟩⟩,⟨⟨Z480,Z4147,Z480,Z480⟩,⟨Z1349,(R Z5081 u84 84),Z1349,Z1349⟩,⟨Z2175,(R (R Z7078 u80 80) u119 119),Z2175,Z2175⟩,⟨(R Z2993 u124 124),(R Z7844 u119 119),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z606,Z4715,Z606,Z606⟩,⟨(R (R Z1464 u84 84) u124 124),Z5439,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7312,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z994,(R (R (R Z4828 u8 8) u72 72) u100 100),Z994,Z994⟩,⟨Z1734,Z6539,Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R Z7506 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z4935,Z1201,Z1201⟩,⟨Z1994,Z6875,Z1994,Z1994⟩,⟨Z2778,Z7698,Z2778,Z2778⟩⟩,⟨⟨Z510,(R Z4254 u84 84),Z510,Z510⟩,⟨Z1382,Z5179,Z1382,Z1382⟩,⟨Z2198,(R Z7154 u119 119),Z2198,Z2198⟩,(R u60 Z3055 60)⟩,⟨⟨Z694,(R (R Z4749 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1491 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z7399 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1108,Z1108⟩,⟨(R (R Z1812 u100 100) u103 103),Z6774,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),(R Z7542 u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4014 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1242,Z4979,Z1242,Z1242⟩,⟨Z2070,(R Z6953 u52 52),Z2070,Z2070⟩,⟨Z2844,Z7743,Z2844,Z2844⟩⟩,⟨⟨Z554,Z4435,Z554,Z554⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨Z2232,Z7206,Z2232,Z2232⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),(R (R Z7430 u80 80) u119 119),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,(R (R Z4869 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z6811,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z7592,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4044 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,Z5025,Z1321,Z1321⟩,⟨Z2151,(R Z7003 u52 52),Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7789,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z576,(R Z4583 u100 100),Z576,Z576⟩,⟨Z1425,(R Z5316 u84 84),Z1425,Z1425⟩,⟨Z2251,Z7260,Z2251,Z2251⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1582 93),(R Z5824 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R Z7451 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z957,(R (R Z4813 u8 8) u72 72),Z957,Z957⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6341 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2493 49),(R (R Z7477 u52 52) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3873,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1175,Z4904,Z1175,Z1175⟩,⟨Z1966,Z6845,Z1966,Z1966⟩,⟨Z2754,Z7657,Z2754,Z2754⟩⟩,⟨⟨Z488,Z4175,Z488,Z488⟩,⟨Z1356,Z5111,Z1356,Z1356⟩,⟨Z2179,Z7096,Z2179,Z2179⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z613 u80 80),(R (R Z4736 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),Z5510,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z7345,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z1001,(R (R Z4833 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1755,Z6681,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z7519,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3994 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1206,(R (R Z4942 u84 84) u100 100),Z1206,Z1206⟩,⟨Z2030,Z6888,Z2030,Z2030⟩,⟨Z2783,Z7710,Z2783,Z2783⟩⟩,⟨⟨Z522,(R Z4290 u84 84),Z522,Z522⟩,⟨Z1386,Z5209,Z1386,Z1386⟩,⟨Z2211,Z7165,Z2211,Z2211⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R Z718 u80 80),(R (R Z4754 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z5599,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z7409 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1117,(R (R Z4853 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R Z6784 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z7547,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4992 u100 100),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6962,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2855 64),(R Z7754 u52 52),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z562,Z4471,Z562,Z562⟩,⟨Z1413,Z5256,Z1413,Z1413⟩,⟨Z2238,Z7218,Z2238,Z2238⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z778,(R (R Z4772 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1534 93),(R Z5726 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),(R Z7436 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,(R (R Z4874 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1931,Z6819,Z1931,Z1931⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7614 u119 119),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4058 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,Z5047,Z1328,Z1328⟩,⟨Z2157,(R Z7022 u52 52),Z2157,Z2157⟩,⟨(R Z2942 u125 125),(R Z7805 u52 52),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z580,(R Z4623 u103 103),Z580,Z580⟩,⟨(R u60 Z1429 60),(R (R Z5353 u84 84) u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z7285,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5986,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2435,(R Z7456 u80 80),Z2435,Z2435⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R (R Z4817 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6351,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z7493,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1182,Z4922,Z1182,Z1182⟩,⟨Z1973,(R Z6857 u52 52),Z1973,Z1973⟩,⟨Z2762,(R Z7673 u52 52),Z2762,Z2762⟩⟩,⟨⟨Z498,Z4199,Z498,Z498⟩,⟨Z1360,Z5131,Z1360,Z1360⟩,⟨Z2183,Z7119,Z2183,Z2183⟩,(R Z3025 u63 63)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4740 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5521,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z7364 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1042,Z1042⟩,⟨(R Z1762 u100 100),(R Z6733 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2527 49),Z7526,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z257,(R (R Z4000 u8 8) u72 72),Z257,Z257⟩,⟨Z1214,Z4962,Z1214,Z1214⟩,⟨Z2035,(R Z6934 u80 80),Z2035,Z2035⟩,⟨(R Z2808 u63 63),Z7725,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z536,Z4347,Z536,Z536⟩,⟨Z1392,(R Z5227 u103 103),Z1392,Z1392⟩,⟨Z2215,(R Z7191 u80 80),Z2215,Z2215⟩,(R u60 (R Z3076 u52 52) 60)⟩,⟨⟨Z722,(R (R (R Z4758 u8 8) u72 72) u100 100),Z722,Z722⟩,⟨(R u29 Z1505 29),(R Z5630 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R (R Z7417 u52 52) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1122,Z1122⟩,⟨Z1823,(R Z6788 u80 80),Z1823,Z1823⟩,⟨Z2575,Z7559,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4030 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),Z5003,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6975,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,Z7761,Z2885,Z2885⟩⟩,⟨⟨Z566,Z4519,Z566,Z566⟩,⟨(R u60 Z1417 60),Z5264,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,Z7243,Z2243,Z2243⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z784,(R (R (R Z4776 u8 8) u72 72) u103 103),Z784,Z784⟩,⟨(R u29 Z1554 29),Z5739,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R Z7442 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1147,Z1147⟩,⟨Z1943,Z6824,Z1943,Z1943⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z7625,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,⟨Z1335,Z5064,Z1335,Z1335⟩,⟨Z2161,Z7061,Z2161,Z2161⟩,⟨(R u60 Z2959 60),(R (R Z7819 u52 52) u119 119),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z588,Z4651,Z588,Z588⟩,⟨Z1434,(R (R Z5373 u84 84) u100 100),Z1434,Z1434⟩,⟨(R u60 Z2262 60),(R Z7297 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3327⟩,⟨⟨Z894,(R (R Z4799 u8 8) u72 72),Z894,Z894⟩,⟨Z1606,Z6115,Z1606,Z1606⟩,⟨(R u64 Z2454 64),(R Z7461 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R Z4821 u8 8) u72 72),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6451,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z7498,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z3980 u8 8) u72 72),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1197 u119 119),(R Z4929 u103 103),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1983,Z6866,Z1983,Z1983⟩,⟨Z2774,Z7689,Z2774,Z2774⟩⟩,⟨⟨Z504,Z4227,Z504,Z504⟩,⟨Z1369,Z5144,Z1369,Z1369⟩,⟨Z2187,Z7132,Z2187,Z2187⟩,(R u127 Z3043 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4744 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z7380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1787,Z6753,Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z7534,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4007 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1226 u8 8),Z4972,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2044,Z6948,Z2044,Z2044⟩,⟨(R Z2812 u63 63),Z7738,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z545,Z4395,Z545,Z545⟩,⟨Z1401,(R Z5239 u103 103),Z1401,Z1401⟩,⟨Z2224,(R (R Z7196 u52 52) u80 80),Z2224,Z2224⟩,Z3183⟩,⟨⟨Z746,(R (R Z4762 u8 8) u72 72),Z746,Z746⟩,⟨(R u29 Z1510 29),Z5658,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R Z7425 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,(R (R (R Z4863 u8 8) u72 72) u100 100),Z1132,Z1132⟩,⟨Z1831,Z6799,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z7575,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4035 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1304,Z5007,Z1304,Z1304⟩,⟨Z2136,Z6994,Z2136,Z2136⟩,⟨Z2893,Z7777,Z2893,Z2893⟩⟩,⟨⟨Z570,Z4535,Z570,Z570⟩,⟨Z1421,(R Z5288 u103 103),Z1421,Z1421⟩,⟨Z2247,(R Z7251 u52 52),Z2247,Z2247⟩,(R u64 Z3280 64)⟩,⟨⟨Z793,(R (R Z4780 u8 8) u72 72),Z793,Z793⟩,⟨(R u29 Z1565 29),Z5748,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z7447 u52 52) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R (R Z4885 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1951,Z6830,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z7638,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨Z1344,Z5071,Z1344,Z1344⟩,⟨Z2166,(R Z7074 u80 80),Z2166,Z2166⟩,⟨Z2979,(R (R Z7833 u52 52) u119 119),Z2979,Z2979⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨Z1451,Z5419,Z1451,Z1451⟩,⟨Z2275,(R (R Z7301 u52 52) u80 80),Z2275,Z2275⟩,Z3339⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4803 u8 8) u72 72) u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u64 Z1626 64),(R Z6235 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2472,(R Z7465 u80 80),Z2472,Z2472⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,(R (R Z4808 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1654 u128 128),(R Z6311 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7474 u52 52) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z157,Z3864,Z157,Z157⟩,⟨Z1167,(R (R Z4894 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1962,Z6837,Z1962,Z1962⟩,⟨Z2749,Z7649,Z2749,Z2749⟩⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,⟨Z1353,(R Z5094 u103 103),Z1353,Z1353⟩,⟨Z2176,(R Z7080 u80 80),Z2176,Z2176⟩,⟨(R Z2994 u124 124),Z7846,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z607,(R (R Z4733 u8 8) u72 72),Z607,Z607⟩,⟨(R (R Z1465 u84 84) u124 124),Z5443,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7317,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,(R (R Z4829 u8 8) u72 72),Z995,Z995⟩,⟨Z1735,Z6543,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z7509,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3990 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,(R Z4939 u84 84),Z1202,Z1202⟩,⟨Z1996,Z6876,Z1996,Z1996⟩,⟨Z2780,(R Z7699 u52 52),Z2780,Z2780⟩⟩,⟨⟨Z512,(R Z4262 u84 84),Z512,Z512⟩,⟨Z1383,(R Z5196 u84 84),Z1383,Z1383⟩,⟨Z2199,Z7155,Z2199,Z2199⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z695,(R (R Z4751 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1493 93),Z5555,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7400 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R (R Z4850 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6781 u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),Z7543,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4015 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4980,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6955 u119 119),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2848 64),(R Z7748 u52 52),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z558,Z4450,Z558,Z558⟩,⟨Z1410,Z5249,Z1410,Z1410⟩,⟨Z2235,Z7207,Z2235,Z2235⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z772 u80 80),(R (R Z4769 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),Z5721,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R Z7432 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z4870 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R Z6812 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R Z7599 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5032 u103 103),Z1322,Z1322⟩,⟨Z2152,Z7004,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z7797 u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z577,Z4595,Z577,Z577⟩,⟨(R u60 Z1426 60),(R (R Z5317 u84 84) u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2252 60),Z7267,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5864,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7453 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (R Z4814 u8 8) u72 72),Z959,Z959⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6342 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),(R Z7481 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1177,Z4910,Z1177,Z1177⟩,⟨Z1968,(R Z6850 u52 52),Z1968,Z1968⟩,⟨Z2755,Z7658,Z2755,Z2755⟩⟩,⟨⟨Z495,Z4182,Z495,Z495⟩,⟨Z1357,Z5113,Z1357,Z1357⟩,⟨Z2180,Z7100,Z2180,Z2180⟩,Z2999⟩,⟨⟨(R Z614 u80 80),(R (R Z4737 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5513 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),Z7355,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R (R Z4834 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1759 u100 100),Z6682,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2519 113),Z7522,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3995 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1208,(R Z4943 u84 84),Z1208,Z1208⟩,⟨Z2031,Z6912,Z2031,Z2031⟩,⟨Z2785,(R Z7712 u52 52),Z2785,Z2785⟩⟩,⟨⟨Z531,(R Z4294 u84 84),Z531,Z531⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨Z2212,(R Z7173 u80 80),Z2212,Z2212⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R Z719 u80 80),(R (R Z4755 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z5604,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z7411 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z4854 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1819,(R Z6785 u80 80),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z7552 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,(R (R Z4023 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4994 u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6965 u52 52),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2878,(R Z7756 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z563,Z4487,Z563,Z563⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨Z2239,(R Z7221 u52 52),Z2239,Z2239⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z780,(R (R Z4773 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1535 93),(R Z5728 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R (R Z7438 u52 52) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1144,Z1144⟩,⟨Z1936,Z6820,Z1936,Z1936⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7618 u52 52),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,Z5052,Z1329,Z1329⟩,⟨Z2158,Z7029,Z2158,Z2158⟩,⟨Z2946,Z7810,Z2946,Z2946⟩⟩,⟨⟨Z582,(R Z4627 u103 103),Z582,Z582⟩,⟨(R u60 Z1431 60),(R (R Z5355 u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),(R Z7294 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R Z6006 u52 52),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2445 64),(R (R Z7457 u80 80) u119 119),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6358,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7494,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3975 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1186,Z4923,Z1186,Z1186⟩,⟨Z1974,Z6858,Z1974,Z1974⟩,⟨Z2768,(R (R Z7674 u52 52) u119 119),Z2768,Z2768⟩⟩,⟨⟨Z501,Z4202,Z501,Z501⟩,⟨Z1362,Z5136,Z1362,Z1362⟩,⟨Z2184,Z7128,Z2184,Z2184⟩,(R u127 Z3037 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4741 u8 8) u72 72) u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5523,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z7365,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z7531,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,(R (R Z4002 u8 8) u72 72),Z267,Z267⟩,⟨Z1223,Z4966,Z1223,Z1223⟩,⟨Z2036,(R Z6937 u80 80),Z2036,Z2036⟩,⟨(R Z2809 u63 63),Z7733,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z539,Z4355,Z539,Z539⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨Z2217,(R Z7192 u80 80),Z2217,Z2217⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z724,(R (R Z4759 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z5653 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R (R Z7419 u80 80) u119 119),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z1125,(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),Z1125,Z1125⟩,⟨Z1825,(R Z6791 u80 80),Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z7569,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4031 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5004 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6979,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2887 u119 119) u128 128),(R Z7770 u52 52),(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩⟩,⟨⟨Z567,(R Z4523 u103 103),Z567,Z567⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨Z2244,Z7245,Z2244,Z2244⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z787,(R (R Z4777 u8 8) u72 72),Z787,Z787⟩,⟨(R u29 Z1555 29),Z5741,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),(R Z7444 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1148,Z1148⟩,⟨Z1945,Z6826,Z1945,Z1945⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z7633,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z465,Z4107,Z465,Z465⟩,⟨Z1337,(R Z5065 u103 103),Z1337,Z1337⟩,⟨Z2162,(R Z7070 u80 80),Z2162,Z2162⟩,⟨(R u60 Z2962 60),(R Z7820 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z590,Z4655,Z590,Z590⟩,⟨Z1440,(R (R Z5376 u84 84) u100 100),Z1440,Z1440⟩,⟨Z2264,(R Z7298 u80 80),Z2264,Z2264⟩,Z3328⟩,⟨⟨Z906,(R (R Z4800 u8 8) u72 72),Z906,Z906⟩,⟨Z1623,Z6119,Z1623,Z1623⟩,⟨(R u64 Z2455 64),(R (R Z7462 u52 52) u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R (R Z4822 u8 8) u72 72),Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z7503,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z3982 u8 8) u72 72),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R Z1198 u119 119),Z4930,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1984,(R Z6869 u52 52),Z1984,Z1984⟩,⟨Z2775,(R Z7691 u52 52),Z2775,Z2775⟩⟩,⟨⟨Z506,Z4235,Z506,Z506⟩,⟨Z1370,Z5158,Z1370,Z1370⟩,⟨Z2188,Z7134,Z2188,Z2188⟩,(R u127 Z3044 127)⟩,⟨⟨Z671,(R (R Z4745 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z7381,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z4844 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1788,Z6759,Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z7539,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,(R (R Z4008 u8 8) u72 72),Z290,Z290⟩,⟨Z1229,Z4973,Z1229,Z1229⟩,⟨Z2047,Z6950,Z2047,Z2047⟩,⟨Z2840,Z7739,Z2840,Z2840⟩⟩,⟨⟨Z546,Z4414,Z546,Z546⟩,⟨Z1404,Z5240,Z1404,Z1404⟩,⟨Z2225,(R Z7197 u80 80),Z2225,Z2225⟩,Z3202⟩,⟨⟨Z747,(R (R Z4763 u8 8) u72 72),Z747,Z747⟩,⟨(R u93 Z1527 93),(R Z5683 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z7427 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R (R (R Z4864 u8 8) u72 72) u100 100),Z1133,Z1133⟩,⟨Z1833,(R Z6800 u52 52),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z7582 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4036 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,Z5008,Z1307,Z1307⟩,⟨Z2144,(R Z6995 u52 52),Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z7779,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z571,Z4539,Z571,Z571⟩,⟨(R u60 Z1422 60),Z5294,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2248 60),Z7252,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z796,(R (R Z4782 u8 8) u72 72),Z796,Z796⟩,⟨(R u29 Z1567 29),(R Z5779 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R Z7448 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R Z4887 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1956,Z6831,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7643,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,(R Z4126 u84 84),Z475,Z475⟩,⟨Z1346,(R Z5075 u84 84),Z1346,Z1346⟩,⟨Z2170,(R Z7075 u80 80),Z2170,Z2170⟩,⟨Z2989,(R Z7834 u52 52),Z2989,Z2989⟩⟩,⟨⟨Z600,Z4687,Z600,Z600⟩,⟨(R (R Z1461 u84 84) u124 124),Z5422,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2281,(R Z7302 u80 80),Z2281,Z2281⟩,Z3351⟩,⟨⟨(R Z931 u84 84),(R (R Z4804 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1627,(R Z6302 u80 80),Z1627,Z1627⟩,⟨(R Z2482 u128 128),(R Z7466 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24383 ok24383)
