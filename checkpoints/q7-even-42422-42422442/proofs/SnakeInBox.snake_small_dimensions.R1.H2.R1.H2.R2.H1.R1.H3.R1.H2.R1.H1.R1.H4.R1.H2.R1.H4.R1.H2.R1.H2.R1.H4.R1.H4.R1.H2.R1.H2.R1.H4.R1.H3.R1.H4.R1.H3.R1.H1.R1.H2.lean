import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s35317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8707691942095406694412) (lf 57349)) (node (lf 127005875314855) (lf 1135012670153392192) (lf 1098997064119550000) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 7527082324569524437036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1130531059751780372) (lf 7852564549) (lf 7852564549))) (node (node (lf 4899020807) (lf 3482023) (lf 6789140490831622602772) (lf 4899020807)) (node (lf 61026049777679) (lf 711654508668895260) (lf 1099005860212703312) (lf 61026049777679)) (node (lf 42336231399437) (lf 9371765743541136310324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 107762541953072) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 864780749256523806) (lf 1071939182068629526) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 8265105201110486532124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1008911876090396736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 138004279394384) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 878301994572759086) (lf 8707755005684329529380) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 9298167906335885885470) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 698136016963354636) (lf 6241820749) (lf 6241820749)) (node (lf 794689) (lf 74772159791112) (lf 794689) (lf 794689)))) (node (node (node (lf 1597579) (lf 3440961) (lf 6051198666989325418510) (lf 1597579)) (node (lf 128105521160357) (lf 1135017065582231619) (lf 8560181064089500958776) (lf 128105521160357)) (node (lf 15503777927) (lf 9371846803936382615596) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 1130511268676403222) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3441021) (lf 972858889278455828) (lf 1155085)) (node (lf 4362477615) (lf 7379472334386467536924) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472097464516) (lf 9371864822732938641460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909421) (lf 138005084799024) (lf 909421) (lf 909421))) (node (node (lf 810733704834072708) (lf 1134996726899245086) (lf 8781532967083465801750) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 7527046288075924013086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 9371954905720602493000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896665) (lf 1071984265065775208) (lf 16577896665) (lf 16577896665))) (node (node (lf 14966579351) (lf 864790095440904244) (lf 91264834207782) (lf 14966579351)) (node (lf 16980091037) (lf 918833291304992820) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 8781532959386884407304) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 6789149494732342476814) (lf 10000343173)) (node (lf 11745452171) (lf 117653516222531) (lf 8707755023276515573828) (lf 11745452171)) (node (lf 57730333745221) (lf 8264952088618760306734) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 828752501791981604) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 783712101566103580) (lf 9076680871163843870740) (lf 95118293049477)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783528078) (lf 9298023804341949300790) (lf 130856783528078) (lf 130856783528078)) (node (lf 860209) (lf 1098979474550980664) (lf 860209) (lf 860209))) (node (node (lf 819742003734659206) (lf 112161460944931) (lf 747687701318516772) (lf 819742003734659206)) (node (lf 12416622761) (lf 8264952079822667284510) (lf 12416622761) (lf 12416622761)) (node (lf 15101272279) (lf 9371954913417183887446) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 8707493781512778776584) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 1144013269854871604) (lf 1044926379995037734) (lf 417827)) (node (lf 17114341567) (lf 963875884648546368) (lf 17114341567) (lf 17114341567)) (node (lf 6510288977) (lf 137998239137806) (lf 6510288977) (lf 6510288977)) (node (lf 3473693) (lf 9002983960264349253640) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 1062927584633421838) (lf 2617368583)) (node (lf 130303739076749) (lf 1135030262339436640) (lf 1044943972181082182) (lf 130303739076749)) (node (lf 128107668906121) (lf 9371810776238875213870) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 882796796832153638) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171591) (lf 1008895937198424092) (lf 738672807629848598) (lf 1171591)) (node (lf 134702859460757) (lf 9371810766343270563868) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 9371909859828724056118) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549875) (lf 1130538759554515012) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056275651919880) (lf 900814494413422636) (lf 7231952429390097743908) (lf 1261056275651919880)) (node (lf 2056381) (lf 9371810767442782191646) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 7305586267904576503816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 1135014320695902262) (lf 1044942872669356080) (lf 99517413499013)) (node (lf 680003) (lf 138549740404820) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130494775867523092) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 6789140486433576091660) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 8560172032700990390284) (lf 90119)) (node (lf 6715398561535624495238) (lf 1144019866924638272) (lf 1071986461069115440) (lf 6715398561535624495238)) (node (lf 47833655336967) (lf 9371756731943835041836) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443580645) (lf 1130534358286712852) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3309941) (lf 7969732111551181389844) (lf 13490004103)) (node (lf 131403384971431) (lf 9371657643955939688476) (lf 8707908156658962727000) (lf 131403384971431)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 10402529328) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1946329107) (lf 900806791725080606) (lf 7305739397988488773654) (lf 1946329107)) (node (lf 93696104730989123407757334) (lf 9371954881531346681884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 9298122889031309770816) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 138004682096720) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684861581) (lf 918829992434565166) (lf 1044925280483409956) (lf 12684861581)) (node (lf 4094009373) (lf 900814494748966956) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1130484879725854732) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1098953083654111240) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3195205) (lf 6051207674188580175886) (lf 1089541)) (node (lf 1044936279962468516) (lf 112161125466188) (lf 1062950674377605176) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 9371864818334892130348) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 137998776270870) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3383707) (lf 7231952420594004721684) (lf 42334217805837)) (node (lf 3691421747) (lf 9297933718055750565916) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1144013269855010868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 1130511270958104632) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691175955) (lf 1144001175226966046) (lf 1044917583902015510) (lf 3691175955)) (node (lf 3825655861) (lf 9297933719155262193694) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1144026463994544204) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577667257) (lf 1130538761970434152) (lf 16577667257) (lf 16577667257))) (node (node (lf 12953313437) (lf 918833290969448500) (lf 1107976775717486630) (lf 12953313437)) (node (lf 4362592303) (lf 1135006073419169844) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1044920335097200652) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 7969885227341442498568) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 7231952417295469838350) (lf 11074117765)) (node (lf 26941055131685) (lf 123158389325908) (lf 1044942872669454404) (lf 26941055131685)) (node (lf 48933703852041) (lf 7379517380278345973806) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 972867689868099620) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980775231620) (lf 819744752848519196) (lf 1044916484390387732) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7379517370382741323804) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 8265042165009354391606) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 107762542051396) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851398) (lf 117660831776854) (lf 747687703466000420) (lf 963870386419851398)) (node (lf 499763) (lf 7379517371482252951582) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1130480481410842632) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 666607514862911496) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 918834390481076278) (lf 9076861025044543668262) (lf 1466531)) (node (lf 12819226783) (lf 918844286421270600) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095064) (lf 85221681266702) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 9003074032256896827400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 6124994653782087483412) (lf 4765048839)) (node (lf 1062952877763674252) (lf 1144037459110920259) (lf 8560262136579375169606) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 9371864819434403758126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501005) (lf 91269867634726) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 1134992876326379548) (lf 747680004737122326) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 8265042150715703230492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 7527172407557188288576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 1130522267014070342) (lf 16980549813) (lf 16980549813))) (node (node (lf 237595) (lf 94568939421740) (lf 8560118002699601379364) (lf 237595)) (node (lf 2056383) (lf 9298059819944828796958) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 85221278613512) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 8707538817509052563464) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 972886377069330480) (lf 8412490009117514285188)) (node (lf 1728707) (lf 1135030262674980960) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 828743703551475732) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 7969732107153134878732) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8707754992490189996044) (lf 1335429)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 882806687403638840) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7379562415175108132908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 738675561106538518) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3277175) (lf 9076536755975767752724) (lf 900812293645844612)) (node (lf 131403384938639) (lf 92369446404124) (lf 9076861061328427384936) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 127553751547952) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687637) (lf 86867056287774) (lf 8707691947592964833302) (lf 5704687637)) (node (lf 135802102669463) (lf 900812295054622750) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 9372081002112122585152) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 1044953871208480856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302559) (lf 963865983540813870) (lf 8560262117887677497380) (lf 1302559)) (node (lf 12953559213) (lf 819750800967778350) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1130493675819008012) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 7969822176946659196936) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 7231862345302922264590) (lf 4630585349)) (node (lf 1044936279962452104) (lf 1008918473160097859) (lf 9076770962947600744504) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 8265105209906579554348) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1044920335768289302) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 734173611149213724) (lf 8707691946493453205524) (lf 11610988683)) (node (lf 16308936883) (lf 783712102706954268) (lf 16308936883) (lf 16308936883)) (node (lf 16040681615) (lf 9298167918430513791028) (lf 16040681615) (lf 16040681615)) (node (lf 7449747505) (lf 138001057972280) (lf 7449747505) (lf 7449747505))) (node (node (lf 5838921751) (lf 95668787241006) (lf 8560262110191096102934) (lf 5838921751)) (node (lf 106115288719541) (lf 7379481342685233922078) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 9372081008709192351820) (lf 6510288983) (lf 6510288983)) (node (lf 15638143161) (lf 1130537662727225452) (lf 15638143161) (lf 15638143161))) (node (node (lf 15101075615) (lf 963869287243235380) (lf 7305793449980110340134) (lf 15101075615)) (node (lf 4228309023) (lf 918834390816620598) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 3260687) (lf 972852292208951304) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 882783597659455502) (lf 13221798021)) (node (lf 59926672416781) (lf 139646433132611) (lf 1107993268392165444) (lf 59926672416781)) (node (lf 128106595147973) (lf 9297978763947629002798) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 1062939682415673380) (lf 15638012073) (lf 15638012073))) (node (node (lf 9961448981879698046982) (lf 878307490923020316) (lf 8707908119275567382548) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 9297978754052024352796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877333) (lf 138551552704636) (lf 882795691481890852) (lf 5972877333)) (node (lf 516139) (lf 9297978755151535980574) (lf 516139) (lf 516139)) (node (lf 778315) (lf 698140414741495816) (lf 778315) (lf 778315)) (node (lf 139104664527037) (lf 666607517010395144) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348927598900822020) (lf 107214598209590) (lf 1044936275599491120) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 1135017068535447624) (lf 4362543153) (lf 4362543153)) (node (lf 843811) (lf 1062934733740933134) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 5534689831825006821388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 7305586274501646270484) (lf 13355786375)) (node (lf 26941189349415) (lf 1144052856904466556) (lf 9076861042636729712710) (lf 26941189349415)) (node (lf 1679563) (lf 9298167915131978907694) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 1130531060959739942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171593) (lf 92369916772382) (lf 8560036930209727168534) (lf 1171593)) (node (lf 1499191) (lf 7896125283639350624284) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 9298059838636526469184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 1008913530458210348) (lf 7969876235535350530084) (lf 1269907)) (node (lf 1400987) (lf 9298077834343338311710) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1044920334828765192) (lf 2056395) (lf 2056395)) (node (lf 8523849825) (lf 8707601867903835865096) (lf 8523849825) (lf 8523849825))) (node (node (lf 10846928735012479320070) (lf 105564055699520) (lf 118753162035248) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 6715398563727063498796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 891797948303196180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 7969741114352389636108) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 8560262104693537964044) (lf 1335431)) (node (lf 101716168335497) (lf 1008916278633300040) (lf 9002893914660080746552) (lf 101716168335497)) (node (lf 13490512007) (lf 8265006130714777223212) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 828747553654112278) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3187075) (lf 7969741118750436147220) (lf 9597722763)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 9371846808334429126708) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 138004547862576) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 963877533244899358) (lf 882787995705966614) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 1134999475678314526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1144024264971288648) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 1071975468972752984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399822) (lf 1135002774548742190) (lf 8781695104366632828964) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 1135002774884286510) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 828747552983023628) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 882780299124572168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8560027918612425900046) (lf 2483200005)) (node (lf 7181033515) (lf 1144026466477916236) (lf 9076861034940148318264) (lf 7181033515)) (node (lf 57729259986953) (lf 9371954890327439704108) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1071941933532561430) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 107213659275292) (lf 882786896194338836) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 7084360458003596869660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845455) (lf 7527136373262611120182) (lf 16040845455) (lf 16040845455)) (node (lf 893009) (lf 1062950677531951160) (lf 893009) (lf 893009))) (node (node (lf 118208171532435) (lf 105564391891008) (lf 8781695096670051434518) (lf 118208171532435)) (node (lf 12953526455) (lf 9371729702649489375262) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 1135030259721961556) (lf 5973385289) (lf 5973385289)) (node (lf 1108019664322756792) (lf 1108016360619688046) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1843393) (lf 1008905279020490804) (lf 8707745999584586399782) (lf 1843393)) (node (lf 8523341855) (lf 1144014372185554998) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 738675560569667598) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 1098953083654373384) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 891790796914212878) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 1135024764781297750) (lf 8707908145663846449220) (lf 90673421184014633310388236)) (node (lf 128106595147913) (lf 864786791604420654) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 91269867372582) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215997190170861574) (lf 85767544659996) (lf 738672805482364950) (lf 1215997190170861574)) (node (lf 134702591025317) (lf 864776895999770652) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 1008906378532257846) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798484) (lf 1071964473856475204) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825377289) (lf 810742501865848876) (lf 1044925280483147812) (lf 3825377289)) (node (lf 1564861) (lf 864777995511398430) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 85221278351368) (lf 1827037) (lf 1827037)) (node (lf 1139548160517701820) (lf 6124994647185017716744) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125905692598437) (lf 1008906378532118582) (lf 1107986671322202160) (lf 125905692598437)) (node (lf 106115624304824) (lf 1135019267558703180) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 675621316220600340) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 666609716033650700) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 8707538824106122330132) (lf 11208417415)) (node (lf 34637904994319) (lf 6715326497336932417564) (lf 1098997064119550032) (lf 34637904994319)) (node (lf 1663115) (lf 7527091336166825705524) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 1130534359494672422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 810734798842003486) (lf 82468741185558) (lf 1543675923)) (node (lf 65424767508519) (lf 963856087936303132) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 8265060184905422045248) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 1130538759688732742) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478020865789331144716) (lf 1144021519279570988) (lf 9076680879959936892964) (lf 10478020865789331144716)) (node (lf 1548349) (lf 1144001175227105310) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1071941932593037320) (lf 6510321749) (lf 6510321749)) (node (lf 8523620417) (lf 8707610875103090622472) (lf 8523620417) (lf 8523620417))) (node (node (lf 88859811120685952352403462) (lf 1008911876090232867) (lf 134148203872304) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 9297942734051098345516) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 972862741596012564) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 972854491231944716) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 7305793435686459179020) (lf 90117)) (node (lf 127004935774343) (lf 1135012667535679552) (lf 1062977062656868400) (lf 127004935774343)) (node (lf 1026930679425286276) (lf 810742496564248620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 1062934734143586324) (lf 7852564517) (lf 7852564517))) (node (node (lf 4899020805) (lf 3178869) (lf 7231862348601457147924) (lf 4899020805)) (node (lf 91276186993368266130636814) (lf 7895918118056491204636) (lf 1108013059601662032) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 7379562419573154644020) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 138001863180336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 1098960780235505686) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 9298122869240100470812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 1135012667535818816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 129752774836304) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312397) (lf 864786796906020910) (lf 9002902910864219226148) (lf 10537312397)) (node (lf 4094074925) (lf 9371954882630858309662) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1130481581190922252) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 972852292208689160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3522881) (lf 6789068429939049660430) (lf 1335443)) (node (lf 128104447385737) (lf 1135017070347386952) (lf 8707755016679445807160) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 918828887621337132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 891797948437413910) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888523) (lf 3506557) (lf 1044916484390125588) (lf 24740957888523)) (node (lf 4362477613) (lf 7527046286976412385308) (lf 4362477613) (lf 4362477613)) (node (lf 990904631520952460) (lf 963869282075836468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449976913) (lf 135250333057072) (lf 7449976913) (lf 7449976913))) (node (node (lf 98966516703364) (lf 1134993975838007326) (lf 891795194960723990) (lf 98966516703364)) (node (lf 9076653868811560468630) (lf 774706002963824670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 9372081006510169096264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896633) (lf 1130534363923857512) (lf 16577896633) (lf 16577896633))) (node (node (lf 12819095695) (lf 864790088998453300) (lf 972868784883105830) (lf 12819095695)) (node (lf 9298023808193998979228) (lf 98967321477172) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 85221547048972) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 9002893888271801679880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 747675608838094862) (lf 11074084997)) (node (lf 15772016811) (lf 117660831105108) (lf 8781541999571487998020) (lf 15772016811)) (node (lf 48933166948361) (lf 9297969756748374245422) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 882795697320525860) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 878297595318222876) (lf 891794095449096212) (lf 112710479093893)) (node (lf 64325255864357) (lf 9297969746852769595420) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783495310) (lf 9371810780636921724982) (lf 130856783495310) (lf 130856783495310)) (node (lf 7047094321) (lf 1107986673805738040) (lf 7047094321) (lf 7047094321))) (node (node (lf 963857191810515078) (lf 112161461657676) (lf 6789149506826970382372) (lf 963857191810515078)) (node (lf 12953526441) (lf 9297969747952281223198) (lf 12953526441) (lf 12953526441)) (node (lf 14564384969) (lf 9372081014206750490710) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 7231763262812585050120) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 864791194952532022) (lf 1062940778772955174) (lf 1351843)) (node (lf 12819292335) (lf 1008911880922333248) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 882790748645785614) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 8707908112678497615880) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 1071934784022380558) (lf 4764852231)) (node (lf 846771849111306380) (lf 1135030259721961539) (lf 1062958370958999622) (lf 846771849111306380)) (node (lf 1044953874296258756) (lf 9298059828740921819182) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 1130511269750145062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745353871) (lf 1008892084880957468) (lf 7969732112650693017622) (lf 11745353871)) (node (lf 134702322458773) (lf 7527172387765978988572) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 9298167919530025418806) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 108862053679174) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261056277933637652) (lf 900827139401121836) (lf 7305739405685070168100) (lf 1261056277933637652)) (node (lf 1564851) (lf 900806792530427934) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130511267736879112) (lf 1827027) (lf 1827027)) (node (lf 140204310388927) (lf 675614716265152520) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 1062957271447273520) (lf 125906229502117)) (node (lf 1614019) (lf 1008923975550238806) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 85222083657748) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 7231862344203410636812) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 8707745985290935238668) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1144021520621748288) (lf 1099008059235991600) (lf 8486322024707362447522)) (node (lf 12027736550504451858498) (lf 7084369473998944649260) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 1098963531162615828) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342520453) (lf 3162487) (lf 8560027921910960783380) (lf 11342520453)) (node (lf 131403384971407) (lf 810740302372831260) (lf 9003074076237361938520) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 16844980272) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 918823944785068062) (lf 828744800177422358) (lf 46731190509587)) (node (lf 101717107957927) (lf 9372080982320913285148) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 9371909865326282195008) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 134150821412944) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 918829986596020270) (lf 1071946878650286116) (lf 14832345229)) (node (lf 8389107757) (lf 918828893258481708) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 698140415009931276) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 7231952413996934955016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3227973) (lf 6125057700878335901710) (lf 872488965)) (node (lf 1044928033423917192) (lf 112155823800387) (lf 1071957873766563896) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 1008900880974118956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 972862741730230294) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797112474035109892) (lf 3408255) (lf 7305739396888977145876) (lf 9887797112474035109892)) (node (lf 3557187603) (lf 9371720694350722990108) (lf 3557187603) (lf 3557187603)) (node (lf 1062970472097415308) (lf 8265105214304626065460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449944113) (lf 891813891691561016) (lf 7449944113) (lf 7449944113))) (node (node (lf 3691241495) (lf 1144021518340046878) (lf 1062931982679932950) (lf 3691241495)) (node (lf 4362543159) (lf 9371720695450234617886) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 9298122895628379537484) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580633) (lf 1071986464089030764) (lf 16443580633) (lf 16443580633))) (node (node (lf 15100797085) (lf 918833285130903604) (lf 7231952430489609371686) (lf 15100797085)) (node (lf 4362592287) (lf 1144013272673927220) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 8560181037701221892104) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 828740402130911246) (lf 13221601413)) (node (lf 24741897609229) (lf 138549404860500) (lf 1062957271447371844) (lf 24741897609229)) (node (lf 57729796874249) (lf 7527091332868290822190) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 1044925280483049499) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 819740898585133084) (lf 1062930883168305172) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7527091322972686172188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 9298059833138968330294) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 138001863278660) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 123156577935456) (lf 7969741127546529169444) (lf 7896026205551422750854)) (node (lf 499755) (lf 7527091324072197799966) (lf 499755) (lf 499755)) (node (lf 761931) (lf 698136016694919176) (lf 761931) (lf 761931)) (node (lf 8389566573) (lf 6789068426640514777096) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351717) (lf 918834384642531382) (lf 882806686598234160) (lf 1351717)) (node (lf 17114325167) (lf 109962437754952) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 137998239399950) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 9076861008551869251592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 675621311187435540) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 1144037463741677664) (lf 8707836089169320017990) (lf 8707709974640019669132)) (node (lf 1044953874296258696) (lf 1008901980485746734) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389500973) (lf 137999850012710) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222791) (lf 1144003926019784732) (lf 6789149499130388987926) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 9298059818845317169180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 900825484228100160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 1044943975603830854) (lf 16443547829) (lf 16443547829))) (node (node (lf 253979) (lf 963864884029186092) (lf 8707691955289546227748) (lf 253979)) (node (lf 1466539) (lf 9371846796239801221150) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 137997836746760) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 9002686722688942260232) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8412526037914533249156) (lf 900825483422752832) (lf 1044943972181000240) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1144037461929738336) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1130504671472320532) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 8560027917512914272268) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 972854491232206860) (lf 1597573)) (node (lf 101716168335525) (lf 109956800512067) (lf 7969876246530466807864) (lf 101716168335525)) (node (lf 12027736550504384708614) (lf 7527136367765052981292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3309943) (lf 6789149498030877360148) (lf 1138699)) (node (lf 855780147877691534) (lf 1008898685977493532) (lf 9076870070726705397868) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 900818887158333492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 127551604064304) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 107212987596830) (lf 8781478923887937257494) (lf 46732801187861)) (node (lf 100617327796375) (lf 918826693564137502) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9371864833728054919240) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 1130531064315183192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551816850382935736334) (lf 1008901984982138926) (lf 8707836070477622345764) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 864786797241565230) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 747682759690207244) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 7305649321597894688782) (lf 1409392645)) (node (lf 1400875) (lf 1008918479804039244) (lf 8707908139066776682552) (lf 1400875)) (node (lf 44535120453641) (lf 9298122878036193493036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1130531059885998102) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472331) (lf 711654507528044572) (lf 9002839851673342902292) (lf 13758472331)) (node (lf 12282388627) (lf 8264925057125391384604) (lf 12282388627) (lf 12282388627)) (node (lf 16040845511) (lf 9371954894725486215220) (lf 16040845511) (lf 16040845511)) (node (lf 893033) (lf 972878684984377400) (lf 893033) (lf 893033))) (node (node (lf 30238650327059) (lf 107214062026798) (lf 8707836062781040951318) (lf 30238650327059)) (node (lf 101717107974313) (lf 7895990176750040891422) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 1008923970718318676) (lf 5973401673) (lf 5973401673)) (node (lf 135256306680024) (lf 1108015261108060268) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1581213) (lf 963869282075697204) (lf 882796791798988838) (lf 1581213)) (node (lf 8523341879) (lf 963870387090407478) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1130534357749841932) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 1044909887320621064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7969876223440722624526) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 139651063988308) (lf 8560262135479863541828) (lf 59926403915789)) (node (lf 110514274869385) (lf 9371765740242601426990) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 1130533259848810532) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1215988393071165446) (lf 900805692213190684) (lf 9003074038853966594068) (lf 1215988393071165446)) (node (lf 134702322573461) (lf 9371765730346996776988) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 9298077847537477845046) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 3825393673) (lf 139649252352126) (lf 891802890870849572) (lf 3825393673)) (node (lf 1007679) (lf 9371765731446508404766) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 738675560167014408) (lf 1007711) (lf 1007711)) (node (lf 1139548161054703836) (lf 7969660047360073564168) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 1062950674377408560) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 1144024267790205000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 1071941932995690510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 6051198665889813790732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 675621313334919188) (lf 10134610055)) (node (lf 26941189349391) (lf 6346391615862070296604) (lf 1044953867785797712) (lf 26941189349391)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1062940781927301158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155209) (lf 774708756708950046) (lf 828744798566744086) (lf 1155209)) (node (lf 31339772796967) (lf 8265060165114212745244) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 9371846814931498893376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975260727) (lf 1071965573368102982) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269899) (lf 1135001675037114412) (lf 8560172045895129923620) (lf 1269899)) (node (lf 2056363) (lf 9371864810638310735902) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130531058946473992) (lf 1663131) (lf 1663131)) (node (lf 8523849793) (lf 7231871349203642138632) (lf 8523849793) (lf 8523849793))) (node (node (lf 10847144912193109418018) (lf 105558753960000) (lf 127550328799280) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 7527055302971760164908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 828739301008605196) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8707836057283482812428) (lf 1597575)) (node (lf 128105521160359) (lf 1008916274136809539) (lf 9076680890955053170744) (lf 128105521160359)) (node (lf 127008023060679) (lf 9298023798844391161900) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 828744803063103510) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3219847) (lf 828743699055116308) (lf 11476770955)) (node (lf 1071961176664227982) (lf 6641602571436743295004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 918833285667848244) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 130852286480432) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 1008895937332641822) (lf 7969876227838769135638) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 1144006674933071902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 8265105225299742343240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 1130534362850115672) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777367054) (lf 1144009973803499566) (lf 9076843009546522525732) (lf 10551960982613777367054)) (node (lf 16980091061) (lf 819754099502661684) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130504670935449612) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 7969876220142187741192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 8781388847497343172622) (lf 4630683653)) (node (lf 11745468587) (lf 1144026463994478659) (lf 891820483728162884) (lf 11745468587)) (node (lf 48933703852101) (lf 9372080991117006307372) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 774708756574732316) (lf 7969876226739257507860) (lf 11611119757)) (node (lf 1482805) (lf 7379508363183486566428) (lf 1482805) (lf 1482805)) (node (lf 130856783528134) (lf 864791189650931766) (lf 130856783528134) (lf 130856783528134)) (node (lf 892977) (lf 1130533261190987832) (lf 892977) (lf 892977))) (node (node (lf 100615985488007) (lf 105564391104576) (lf 9076843001849941131286) (lf 100615985488007)) (node (lf 12416639145) (lf 7084360459103108497438) (lf 12416639145) (lf 12416639145)) (node (lf 6510288969) (lf 1144037459110920276) (lf 6510288969) (lf 6510288969)) (node (lf 135255501242552) (lf 630578719991365640) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 123158188507292) (lf 1008913530995081268) (lf 891803991053746214) (lf 123158188507292)) (node (lf 12953575607) (lf 900825489865244736) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1130493675953225742) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 1107960283043332104) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 7969885230639977381902) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 1135024762163740739) (lf 9076843027138708570180) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 7896071250339426730030) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 137999849750566) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 107212853379100) (lf 6789140491931134230550) (lf 11745222795)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 1144014369366638646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781667380) (lf 1130534361507938372) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5972860937) (lf 819749701120606252) (lf 1062939679261065252) (lf 5972860937)) (node (lf 1548467) (lf 7896071241543333707806) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 137997836484616) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 675614714117668872) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517145063557) (lf 1008913531129298998) (lf 891820483057057840) (lf 99517145063557)) (node (lf 565315) (lf 1144026466813460556) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130485979774369812) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 6051207673089068548108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 9002686729286012026900) (lf 13355901063)) (node (lf 61026184060943) (lf 7084261378811794538524) (lf 1108004263508508752) (lf 61026184060943)) (node (lf 1679437) (lf 7896026217641687826484) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1107976778201088038) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 972859988790083606) (lf 10134659219)) (node (lf 65424767508503) (lf 1008892084881096732) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 9298077853035035983936) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 118757658394704) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10478164980977407000588) (lf 810743601377476654) (lf 891802891542118436) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130534357481406472) (lf 6510321741) (lf 6510321741)) (node (lf 1024097) (lf 828737101985349640) (lf 1024097) (lf 1024097))) (node (node (lf 100617059377319) (lf 1008911880586788928) (lf 135247849717808) (lf 100617059377319)) (node (lf 112713432342661) (lf 6715425585324827770924) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 972858891627593748) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 1044912086343614476) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 882782498147827724) (lf 286725)) (node (lf 100617059360903) (lf 1135014321366990912) (lf 1071984262045827120) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 8264952087519248678956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 1130533258775068692) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989884648439812) (lf 3195253) (lf 7305649324896429572116) (lf 1188989884648439812)) (node (lf 91277957943850287122169894) (lf 8264852999531353325596) (lf 1071986461069115472) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 7527136372163099492404) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 108862053597232) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 1107967979624464406) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9371909845535072895004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1144019866924777536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 138004547862608) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684861589) (lf 864786790463569966) (lf 9076689887159191650340) (lf 12684861589)) (node (lf 4094074909) (lf 9372080983420424912926) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 698139315498287116) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 1044909887320358920) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7231790287708884205582) (lf 1597587)) (node (lf 128105521160329) (lf 1144024264971190339) (lf 972878680488017976) (lf 128105521160329)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1130512368188047382) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932939) (lf 3539325) (lf 1062930883168043028) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 7895981168451274506268) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062962225558880396) (lf 1008905279020630068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976881) (lf 138005219033136) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 8560181045397803286550) (lf 1237015)) (node (lf 1515577) (lf 7895981169550786134046) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 963882476215369804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798361) (lf 1099005862830047336) (lf 16577798361) (lf 16577798361))) (node (node (lf 8191210140077751713934) (lf 878307492533633076) (lf 1044926379994775590) (lf 8191210140077751713934)) (node (lf 1564735) (lf 963869287578779700) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 137998105182220) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 9076680864566774104072) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 828740400520232974) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 123156241842260) (lf 9002902928456405270596) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9371756733043346669614) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 810737553593761820) (lf 8560181044298291658772) (lf 112711552835717)) (node (lf 64325255864341) (lf 9371756723147742019612) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978770662473870) (lf 900819986669961270) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 663601) (lf 891820488761327684) (lf 663601) (lf 663601))) (node (node (lf 963870386419851410) (lf 112163273637964) (lf 7231871364596804927524) (lf 963870386419851410)) (node (lf 864792845495992488) (lf 9371756724247253647390) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101272265) (lf 9372081019704308629600) (lf 15101272265) (lf 15101272265)) (node (lf 2089211) (lf 7969633025762309292040) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 878307492667850806) (lf 1071947978161913894) (lf 1368227)) (node (lf 12819292319) (lf 1135012670488936512) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 1130511268139532302) (lf 15101321433) (lf 15101321433)) (node (lf 3522845) (lf 9003056017858387312648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 8707836058382994440206) (lf 2617434119)) (node (lf 1062952877763674276) (lf 1135030264486920288) (lf 1071965570347958342) (lf 1062952877763674276)) (node (lf 972888033719779464) (lf 9371846805035894243374) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 891803996086911014) (lf 1941613) (lf 1941613))) (node (node (lf 1302671) (lf 1008913529384468508) (lf 8560027923010472411158) (lf 1302671)) (node (lf 6936804533563976614036) (lf 900805693018800156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 9371954895824997842998) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 138001997496390) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056277933621256) (lf 918828892922937388) (lf 828752496758816804) (lf 1261056277933621256)) (node (lf 1564843) (lf 7896107270340352737310) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 891797947497889800) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 7969669054559328321544) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6641602578041397330052) (lf 1144014369366499382) (lf 1098986069003108400) (lf 6641602578041397330052)) (node (lf 1630403) (lf 1135024765116842070) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 137998641790996) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 7305649320498383061004) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 891789697402585100) (lf 1106053)) (node (lf 8486285992611741450374) (lf 918844280247222307) (lf 1108015258624950320) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 8264961094718503436332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 1130537656821645332) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3211639) (lf 8707601874500905631764) (lf 13490004101)) (node (lf 105015105872015) (lf 864783497901375516) (lf 9076861052532334362712) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 9298023803242437673012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 118757658394672) (lf 8523735087) (lf 8523735087))) (node (node (lf 3557007381) (lf 918821190502998046) (lf 7969822184643240591382) (lf 3557007381)) (node (lf 101717107859607) (lf 819747501761806366) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 9298167925027583557696) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 138005084799056) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 918841538044854318) (lf 1098968476817162276) (lf 121506572181645)) (node (lf 8389107741) (lf 94569274966060) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 7305739390291907379208) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 738668407435853838) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 963882476215304259) (lf 1107986671322398776) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 1135001672419541036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 972859991139221526) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 828743700665794580) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 6715398554930970476572) (lf 12282405043) (lf 12282405043)) (node (lf 16040681671) (lf 9298122882434240004148) (lf 16040681671) (lf 16040681671)) (node (lf 909393) (lf 1130512370469748792) (lf 909393) (lf 909393))) (node (node (lf 5838725143) (lf 94569275613228) (lf 1071939182068891670) (lf 5838725143)) (node (lf 4362543157) (lf 6715398556030482104350) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 9371909871923351961676) (lf 5973401685) (lf 5973401685)) (node (lf 16443580601) (lf 1130534364192292972) (lf 16443580601) (lf 16443580601))) (node (node (lf 1581215) (lf 98966985932852) (lf 828753596270444582) (lf 1581215)) (node (lf 8523358271) (lf 864791195288076342) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1062934733606715404) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 8707754990291166740488) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8781478919489890746382) (lf 11074183301)) (node (lf 26941055082509) (lf 138546787287107) (lf 1071964470836330564) (lf 26941055082509)) (node (lf 57730333745161) (lf 7896026214343152943150) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 1044925283906158628) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603750411) (lf 864780749122306076) (lf 1071938082557263892) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 7896026204447548293148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 9371846809433940754486) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 972885282054144068) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675913) (lf 123158389915744) (lf 8560036937906308562980) (lf 1543675913)) (node (lf 1007677) (lf 819741999237611550) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 698139315229851656) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 7231790284410349322248) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773132750418740527108) (lf 100066497560630) (lf 101160438923312) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 963880282695057480) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 1044920335231418382) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 6051171644292049518604) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 6789077440436839301140) (lf 10134560903)) (node (lf 1062952877763625100) (lf 1144052854756982908) (lf 8707908146763358076998) (lf 1062952877763625100)) (node (lf 1044953874296242312) (lf 1144009971320127534) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315497005) (lf 972868789379727398) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745353871) (lf 1144000075715338268) (lf 7231871356900223533078) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 9371846795140289593372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 7896107289032050409536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 1130531063107223622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 1008900885470511148) (lf 7305793448880598712356) (lf 1286299)) (node (lf 1466523) (lf 7896125284738862252062) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 972862740790706184) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 9076473698983914684424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 1062958370958917680) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1144052855092527228) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 882790749048438804) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 9002749775282748817420) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1044912086343876620) (lf 1138823)) (node (lf 92919941079177) (lf 963880277192015907) (lf 8560172056890246201400) (lf 92919941079177)) (node (lf 14430052551) (lf 864785692092792876) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 85222217875478) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3342711) (lf 7231871355800711905300) (lf 1006739467)) (node (lf 1071961176664260774) (lf 1134999475544096796) (lf 9076897092324469669996) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 8265042163909842763828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 138004279394352) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 963859941058854942) (lf 9076626829067826954262) (lf 99516339626131)) (node (lf 105015642742935) (lf 963862689837924382) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 963880277192114248) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 1062968269717995608) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960965571011592206) (lf 1008901980485607470) (lf 9002983975657512042532) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 900815594260594734) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 85221546786828) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 8707691939896383438856) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 738668409583337486) (lf 2483134469)) (node (lf 3154485291) (lf 1135019267223158860) (lf 8781695115361749106744) (lf 3154485291)) (node (lf 57730333745223) (lf 9371909854331165917228) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1062934734277804054) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 878288799225069596) (lf 9076626827968315326484) (lf 95118293049483)) (node (lf 16308953267) (lf 9297942725255005323292) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 9372080995515052818484) (lf 14966907023) (lf 14966907023)) (node (lf 7315726417) (lf 1044936279022436408) (lf 7315726417) (lf 7315726417))) (node (node (lf 47832447049751) (lf 98967322124340) (lf 8781623039076013375510) (lf 47832447049751)) (node (lf 12416639157) (lf 8264925058224903012382) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 1135024762163740756) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306679992) (lf 1130538762238869612) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1843357) (lf 963877534721294388) (lf 7969876236634862157862) (lf 1843357)) (node (lf 4228243487) (lf 1008906383364194358) (lf 4228243487) (lf 4228243487)) (node (lf 2089183) (lf 1098963530625744908) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 1062924286098538504) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3424599) (lf 8560172033800502018062) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 1008923970718318659) (lf 8707836088069808390212) (lf 90671650296583557193433100)) (node (lf 128107668906183) (lf 7379562416274619760686) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 1071946881670430756) (lf 1925227) (lf 1925227))) (node (node (lf 1215997189164187654) (lf 918820090991370268) (lf 9076861015148939018260) (lf 1215997189164187654)) (node (lf 103916265447573) (lf 7379562406379015110684) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 9371864823832450269238) (lf 16309215443) (lf 16309215443)) (node (lf 64329148440629) (lf 1062957274601717828) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5972877321) (lf 783720904101576748) (lf 90165322580004) (lf 5972877321)) (node (lf 417835) (lf 7379562407478526738462) (lf 417835) (lf 417835)) (node (lf 680011) (lf 747682759421771784) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 8559955857719852957704) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413531813) (lf 1008906378532012067) (lf 1071957873766367280) (lf 99517413531813)) (node (lf 12953575609) (lf 112161461010508) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1130534357884059662) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 666609713886167052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 7969669061156398088212) (lf 11208351879)) (node (lf 26941189316623) (lf 6420178592157042720796) (lf 1062968266563715152) (lf 26941189316623)) (node (lf 13758980235) (lf 9372080992216517935150) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1130533259983028262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9530605704) (lf 783715955963707422) (lf 882787994900496406) (lf 9530605704)) (node (lf 65424767508531) (lf 9298077833243826683932) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761367) (lf 918839882737614912) (lf 1761367) (lf 1761367)) (node (lf 69826975162455) (lf 1130534361642156102) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1286173) (lf 1144008874291871788) (lf 8707745998485074772004) (lf 1286173)) (node (lf 2056347) (lf 1008893184392724510) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1062934733338279944) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040481) (lf 747672310303211528) (lf 1040481) (lf 1040481))) (node (node (lf 10847144907794593103878) (lf 963875884313002048) (lf 129749620490288) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 783720898799976492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 85222083919892) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 891789696731316236) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 9076842996352382992396) (lf 1204363)) (node (lf 128104447402121) (lf 1008916280780783688) (lf 891813886658396216) (lf 128104447402121)) (node (lf 15503909063) (lf 9371810775139363586092) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 1130504671606538262) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3391869) (lf 882786895388868628) (lf 11476787339)) (node (lf 35737416622125) (lf 6715389547731715719196) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983726) (lf 138004682096688) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 98966516703378) (lf 1008893184392585246) (lf 8560172038198548529174) (lf 98966516703378)) (node (lf 9076653869361651925142) (lf 6641602572536254922782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 9371909869724328706120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372058511608756486326) (lf 1062977065811017832) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671546511) (lf 819754099167117364) (lf 9076861023945032040484) (lf 10671546511)) (node (lf 12684992669) (lf 864790095776448564) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 882790748511567884) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 8560172030501967134728) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 9002749776382260445198) (lf 4630814725)) (node (lf 11611234443) (lf 1144026468625399884) (lf 7969885260326791331908) (lf 11611234443)) (node (lf 57729796874309) (lf 7084360467899201519662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 90170355744804) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758603405) (lf 774704902311346204) (lf 8560172037099036901396) (lf 13758603405)) (node (lf 31339638579237) (lf 7527082315773431414812) (lf 31339638579237) (lf 31339638579237)) (node (lf 122059348295822) (lf 7896071254737473241142) (lf 122059348295822) (lf 122059348295822)) (node (lf 7315529777) (lf 1071957876786708536) (lf 7315529777) (lf 7315529777))) (node (node (lf 118208171532423) (lf 109962438402120) (lf 9076861016248450646038) (lf 118208171532423)) (node (lf 106115288703145) (lf 7527082316872943042590) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792317210438565960) (lf 1144052852273938516) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134155989614776) (lf 7969624018563054534664) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 303139) (lf 1135006073083625524) (lf 7969885243834116915238) (lf 303139)) (node (lf 12953575599) (lf 918839888374759488) (lf 12953575599) (lf 12953575599)) (node (lf 6510338137) (lf 747682759824424974) (lf 6510338137) (lf 6510338137)) (node (lf 3391773) (lf 8560262102494514708488) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 972855590743834638) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 1144031961552699459) (lf 9076861041537218084932) (lf 90673421238059478307602444)) (node (lf 119310502109321) (lf 8265006131814288850990) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 828753601303609382) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171595) (lf 963859940924637212) (lf 7231862349700968775702) (lf 1171595)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 8265105215404137693238) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724904574675183108148) (lf 1098986071620747332) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5973155861) (lf 864785697394393132) (lf 1071946878650023972) (lf 5973155861)) (node (lf 1548459) (lf 8265006123018195828766) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 828747552714588168) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 6789077433839769534472) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 1135007172595253302) (lf 107757508788272) (lf 125906229469349)) (node (lf 581699) (lf 117659019165780) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 738675560972320788) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 6125057699778824273932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 6125057704176870785044) (lf 13356032135)) (node (lf 25841409253391) (lf 7379409283991684235292) (lf 1062977062656868432) (lf 25841409253391)) (node (lf 44535388921925) (lf 8264961099116549947444) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 101165472088112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 1044917583901753366) (lf 12013707411)) (node (lf 30239992635415) (lf 1134992876326518812) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 9371864829330008408128) (lf 65427317907527) (lf 65427317907527)) (node (lf 13798700558169410289718) (lf 138003205521488) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478164998020038606868) (lf 819750800632234030) (lf 7969885242734605287460) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 9298122870339612098590) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1107970729612066824) (lf 8389402717) (lf 8389402717)) (node (lf 1024065) (lf 882780298319101960) (lf 1024065) (lf 1024065))) (node (node (lf 96218610196615) (lf 1008911876090257472) (lf 1044953867785797680) (lf 96218610196615)) (node (lf 1026932878649893058) (lf 7084360466799689891884) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693637) (lf 1130522263658627092) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 7231952416195958210572) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 7969876222341210996748) (lf 548869)) (node (lf 127005875364007) (lf 1144019869408149568) (lf 1108013059601662000) (lf 127005875364007)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1071941933398343700) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 3277173) (lf 738671708118220820) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 9297870667660967264284) (lf 1108015258624950352) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 864790090139303988) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 138001997414448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 900809546275553310) (lf 7231952421693516349462) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 9298167905236374257692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 130852286480464) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832345237) (lf 900815593925050414) (lf 972867685371740196) (lf 14832345237)) (node (lf 8389107765) (lf 783720904437121068) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 666609718919331852) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 1062924286098276360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 666610815545278478) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 1144024269602144328) (lf 1044936275599687736) (lf 828755251310133384)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 85222218137622) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888517) (lf 3359103) (lf 1071938082557001748) (lf 24740957888517)) (node (lf 1466419) (lf 8264916049926136627228) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464460) (lf 1135006070466052148) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909417) (lf 882806692436803640) (lf 909417) (lf 909417))) (node (node (lf 2080563219) (lf 1144003926154002462) (lf 972859988790345750) (lf 2080563219)) (node (lf 35737953558581) (lf 8264916051025648255006) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1008918473160163404) (lf 1777753) (lf 1777753)) (node (lf 16577798329) (lf 1130537662458789992) (lf 16577798329) (lf 16577798329))) (node (node (lf 1302685) (lf 900818892459933748) (lf 1062940778772693030) (lf 1302685)) (node (lf 4362592311) (lf 1008905283852566580) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 972862741059141644) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 891787498379329544) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 78070694674446) (lf 10000375941)) (node (lf 1417261) (lf 123151745450051) (lf 972885277557784644) (lf 1417261)) (node (lf 57730333810761) (lf 7084369475098456277038) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 1130512369127571492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552966797) (lf 810733699330375708) (lf 972858889278717972) (lf 112711552966797)) (node (lf 33538661720085) (lf 7084369465202851627036) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 1130512371275055172) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 13087604820) (lf 7305658340891777351716) (lf 963870385950048390)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 698134917183275016) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056435) (lf 5534689829625983565832) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 900819991971561526) (lf 8560262118987189125158) (lf 1400995)) (node (lf 17114325175) (lf 1144019869743693888) (lf 17114325175) (lf 17114325175)) (node (lf 15101305049) (lf 891797947900542990) (lf 15101305049) (lf 15101305049)) (node (lf 3359007) (lf 9076842994153359736840) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 9076861011850404134926) (lf 4764917767)) (node (lf 1062944631225090188) (lf 1144037461594194016) (lf 1098987168514834502) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 8265060175009817395246) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501035) (lf 1130512369261789222) (lf 8389501035) (lf 8389501035))) (node (node (lf 1433743) (lf 1134996726765027356) (lf 8781388851895389683734) (lf 1433743)) (node (lf 9002857885867424759972) (lf 7896107269240841109532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 9372080996614564446262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 972886381565771846) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 918841537910636588) (lf 7969822192339821985828) (lf 1269787)) (node (lf 1564827) (lf 8265042151815214858270) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1130512367248523272) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678910) (lf 8559964864919107715080) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526040113757855906) (lf 1144021519950659638) (lf 108857020432432) (lf 8412526040113757855906)) (node (lf 1663171) (lf 1144031964371599446) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 828747553519894548) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 738667310071709708) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 7969885229540465754124) (lf 1204357)) (node (lf 8486322021408760414342) (lf 918844280247222339) (lf 7305793459875714990136) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 9371765739143089799212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 1130538756333289492) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490266249) (lf 3252619) (lf 9002749779680795328532) (lf 13490266249)) (node (lf 131404458746023) (lf 918826693429919772) (lf 8781713156148537688168) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 9371810779537410097204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 138003205521456) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704491029) (lf 89620801552414) (lf 8560117995003019984918) (lf 5704491029)) (node (lf 135802102669479) (lf 864783498035593246) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9371954901322555981888) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 138005219033168) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 95668451049518) (lf 1107975676206120996) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1008900885806055468) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 738675560435449868) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 828737103596027912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 6789140487533087719438) (lf 2483101701)) (node (lf 1044936279962468488) (lf 1008918477656555596) (lf 8707836081472738623544) (lf 1044936279962468488)) (node (lf 48933703852103) (lf 1144008871808499756) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 1130522263792844822) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3506559) (lf 7969822183543728963604) (lf 10537246859)) (node (lf 12148170899) (lf 7379481341585722294300) (lf 12148170899) (lf 12148170899)) (node (lf 13624729743) (lf 9371909858729212428340) (lf 13624729743) (lf 13624729743)) (node (lf 909361) (lf 101165472284728) (lf 909361) (lf 909361))) (node (node (lf 3691175943) (lf 107213927809068) (lf 1107967979624726550) (lf 3691175943)) (node (lf 1405158271937331252) (lf 7084333437505344225310) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348809) (lf 9371954907919625748556) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 1099008061853302892) (lf 16443449529) (lf 16443449529))) (node (node (lf 1843359) (lf 107214463991860) (lf 7969822193439333613606) (lf 1843359)) (node (lf 4228309039) (lf 900819992307105846) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (node (lf 3244303) (lf 9002902895471056437256) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 7305793436785970806798) (lf 13221666949)) (node (lf 59926672416805) (lf 139648916504660) (lf 1098986069003206724) (lf 59926672416805)) (node (lf 119310502125765) (lf 8264961095818015064110) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241449) (lf 1044925281758674980) (lf 15638241449) (lf 15638241449))) (node (node (lf 25840603750407) (lf 864776894858919964) (lf 1107966880113098772) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 8264961085922410414108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791060552) (lf 7896125297933001785398) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880275) (lf 1130522266879852612) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393685) (lf 138549740724348) (lf 828752495148138532) (lf 3825393685)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1130484879457419272) (lf 778323) (lf 778323)) (node (lf 139104664527069) (lf 7305577260705321746440) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10773348923200854310916) (lf 100061195821110) (lf 972878680487821360) (lf 10773348923200854310916)) (node (lf 1581121) (lf 1008916278968844360) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1130531059349127182) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 7969633027961332547596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 7231799298206673846292) (lf 11208302727)) (node (lf 1433647) (lf 1144052852273938499) (lf 9003074066341757288518) (lf 1433647)) (node (lf 1663051) (lf 8265105211006091182126) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1044926383417786406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171597) (lf 1144021518205829148) (lf 747680006884605974) (lf 1171597)) (node (lf 9002857885867424645268) (lf 918820091528314908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 8265042170506912530496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041812513980596) (lf 1062958374113345606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302683) (lf 1008900880973979692) (lf 882795692287361060) (lf 1302683)) (node (lf 2056371) (lf 8265060166213724373022) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1130522262853320712) (lf 1728667) (lf 1728667)) (node (lf 1040509) (lf 738665111048454152) (lf 1040509) (lf 1040509))) (node (node (lf 1368103) (lf 918839882200670272) (lf 1098987168514752560) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 6641611587432091074604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 1130511268542185492) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 9076536751577721241612) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1062926485121794060) (lf 1204359)) (node (lf 128104447402149) (lf 963880282359513160) (lf 8707746009480191049784) (lf 128104447402149)) (node (lf 15503794375) (lf 7896071249239915102252) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 137998776008726) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3449251) (lf 747678907372978196) (lf 2885804043)) (node (lf 1071952929991475342) (lf 1144006674798854172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 9298059832039456702516) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 129752774836272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 7305793441184017317910) (lf 99516339626117)) (node (lf 135801968320663) (lf 1008898686111711262) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 1135017065582329928) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310323415) (lf 1130533263338471512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 9076770951952484466724) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 1008901985317683246) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 137998104920076) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 7969732108252646506510) (lf 4630618117)) (node (lf 3154468875) (lf 1135019264605519939) (lf 8781713129760258621496) (lf 3154468875)) (node (lf 48933166964745) (lf 9298167914032467279916) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1130533258909286422) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 92369916755996) (lf 7305793440084505690132) (lf 11610988677)) (node (lf 16308920467) (lf 9371729701549977747484) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 7379562420672666271798) (lf 16040648847) (lf 16040648847)) (node (lf 7315726385) (lf 1130531062167699512) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615985488019) (lf 100066833752118) (lf 8707908120375079010326) (lf 100615985488019)) (node (lf 106115288719529) (lf 9297942726354516951070) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288981) (lf 1144031961552699476) (lf 6510288981) (lf 6510288981)) (node (lf 135256306548920) (lf 1099009161364930670) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 15101075613) (lf 1008905283517022260) (lf 8560172046994641551398) (lf 15101075613)) (node (lf 8523341871) (lf 1135007172930797622) (lf 8523341871) (lf 8523341871)) (node (lf 1826975) (lf 1130537656284774412) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 1071931485487497224) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 8707745986390446866446) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 1008923977362178134) (lf 9002983993249698086980) (lf 90673421238059478307651620)) (node (lf 119310502125705) (lf 7527136368864564609070) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 1098968479434702884) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997190170861578) (lf 89620667334684) (lf 6125057705276382412822) (lf 1215997190170861578)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 963870381587464246) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1130533261996294212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5973155863) (lf 878297596391964716) (lf 972867685371478052) (lf 5973155863)) (node (lf 94905178124558540946620442) (lf 7527136360068471586846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1130494775062216712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054572732) (lf 8707529810309797806088) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 95119098552453) (lf 1008906383028650038) (lf 1098979471933243440) (lf 95119098552453)) (node (lf 12953559225) (lf 1008918477992099916) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 698140415546802196) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 7231790286609372577804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 8559964871516177481748) (lf 13355835527)) (node (lf 61026184060967) (lf 6641539521041959993372) (lf 1071975465952673872) (lf 61026184060967)) (node (lf 1925323) (lf 7379517383576880857140) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 1071947981182058534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 810737553727979550) (lf 891795194289455126) (lf 1204243)) (node (lf 31339772698647) (lf 9371864809538799108124) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 7896125303430559924288) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 1107994370387132486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537050976269) (lf 1144008871808360492) (lf 9002893903664964468772) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 1134993975838146590) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130533257969762312) (lf 1810525) (lf 1810525)) (node (lf 1040449) (lf 7969741112153366380552) (lf 1040449) (lf 1040449))) (node (node (lf 10847144912192639614982) (lf 963875879145463872) (lf 130849266335792) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 8264925065921484406828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 137998642053140) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 76971183046668) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 9076861010750892507148) (lf 1335435)) (node (lf 101716168319113) (lf 1135017068199903304) (lf 7969885253729721565240) (lf 101716168319113)) (node (lf 14430036103) (lf 7527172396562072010796) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 882790749182656534) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 81369229557780) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 7084324429206577840156) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 9298077846437966217268) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 134150821412912) (lf 7449976937) (lf 7449976937))) (node (node (lf 98966046916740) (lf 1008913529518686238) (lf 8707745990788493377558) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 7379472335485979164702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 9298167929425630068808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896681) (lf 1130533264412213352) (lf 16577896681) (lf 16577896681))) (node (node (lf 12819095703) (lf 864790088797028387) (lf 828753594659766310) (lf 12819095703)) (node (lf 16980091053) (lf 900818892795478068) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1130511268005314572) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 8707745983091911983112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9076536752677232869390) (lf 9463472261)) (node (lf 15772000427) (lf 117658683621460) (lf 8560181070686570725444) (lf 15772000427)) (node (lf 44535120437257) (lf 7527082325669036064814) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 137999715532836) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758734477) (lf 783715955829489692) (lf 8781532965983954173972) (lf 13758734477)) (node (lf 64324987412517) (lf 7896017197248293535772) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 8265006136212335362102) (lf 130855441318030) (lf 130855441318030)) (node (lf 860241) (lf 1130534360702631992) (lf 860241) (lf 860241))) (node (node (lf 118209782210711) (lf 109964250382408) (lf 9003083047152732979222) (lf 118209782210711)) (node (lf 12953526453) (lf 810734799982854174) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509769) (lf 9298167937122211463254) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 8559919828922833928200) (lf 1024123) (lf 1024123))) (node (node (lf 319523) (lf 1144013272338382900) (lf 972868784883367974) (lf 319523)) (node (lf 12953575583) (lf 105564391243840) (lf 12953575583) (lf 12953575583)) (node (lf 6510321753) (lf 85221681004558) (lf 6510321753) (lf 6510321753)) (node (lf 3440925) (lf 8707836055084459556872) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1044913185855504398) (lf 1543626759)) (node (lf 103915460010125) (lf 1144031966183538774) (lf 972886377069412422) (lf 103915460010125)) (node (lf 128106595131529) (lf 9298023799943902789678) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1130504672680280102) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 963856087936163868) (lf 7305649325995941199894) (lf 11745222791)) (node (lf 134702859460773) (lf 9298023790048298139676) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 9298122883533751631926) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101521842143284) (lf 1130537660042870852) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5973155849) (lf 864785690951942188) (lf 1098968476816900132) (lf 5973155849)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1130504670667014152) (lf 2056413) (lf 2056413)) (node (lf 8523800687) (lf 7231799291609604079624) (lf 8523800687) (lf 8523800687))) (node (node (lf 125905424130181) (lf 1135007169977540662) (lf 972885277557686320) (lf 125905424130181)) (node (lf 614467) (lf 123156577386580) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 747682760227078164) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 738667307924226060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3285391) (lf 738671705970737172) (lf 1122313)) (node (lf 61026049810471) (lf 7526983236581629083676) (lf 1071984262045827152) (lf 61026049810471)) (node (lf 44535388921869) (lf 9297978767246163886132) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930598604) (lf 138001057775664) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 878301993499017246) (lf 1062931982679670806) (lf 14161191059)) (node (lf 65424633159703) (lf 1144000075715477532) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 963875879145603136) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783987) (lf 127553751547984) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606860) (lf 819750794189783086) (lf 8560181053094384680996) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 9371909846634584522782) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1130538755527983112) (lf 6510321693) (lf 6510321693)) (node (lf 8389402689) (lf 891787497708060680) (lf 8389402689) (lf 8389402689))) (node (node (lf 127005338443943) (lf 1008913531800387648) (lf 1062968266563715120) (lf 127005338443943)) (node (lf 918844288368394372) (lf 7379508371979579588652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693605) (lf 1044920335634071572) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 828739302619283468) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c17890e1210e4b9c0ce903504ea45529edc63527b54db6316936ca7db1964341430f861e083a9ebc3db00620fd29d6d18922f64fb48a493df230e4eb439393d6a80b13d41788146a7db462431b93ed22ca4f66398931327b2461a9f6d3fb22f64f9c39293eca7cb0f8c9f254038c5e4d4aa00c3e5010a00a4018916f08a2182c20153ff8a3243829fed3f527f7057c8c353f98f7a1f229fbc1bf0c5a0bfc0fb53f5a7ea1cc48b253f58c6a0f9422a84230a1e4fce0a990e0a7cb013c9f253f1837e18bc0fb53ef8c6e4c4a9f6d18f27d718ac9a953e9913e21ac2e153df80ba4f9c9ef8084a7cf00a4018916f07c6182c9f2c45b08054f8e0169352a7c309d40fa53ada2f618bc0df918700ba463c9e9883b1066219c44c87e70f3607dc04282ff02b600a49d690e1210e060c99c53df8f464f7640d883d26d54f6e98993d982aa43829ebc15f22c94f560c1804726714f4e1ee862b09ee1042950c00d00364a829e8c183279f003400b811aa79b4b4441a53cb90ce1f9a9e4d37b104d4f1e2f3869c800f001c32353c58c8e4f0e9b48007a68a21e2002c079229201ec8bd862f00e640d40018001000a001c13a939f03ea06443f4881b107a104427a84f7028a0c448c753c184ee07d29dfc3db0c0213841fa53bd8f464eee40d883d26d14ee60c28688881b0f74206452387ca114c9a545218a42158c29153b78d9218542f853b589c60fd29d9c61526994ec61f192a0a75f1e8404253ad805e00ac7f353ab8c5613fc20853a983424e029d3c8670f414e960368090864318fc0388422863f0c7c1b18320a747010c0388090a74303940a2539f837e09d40fa939d81a24e6e3f187af911e1eba9ccc5ed0bc24e5e2878422a72b003c0068140a72700340a142ef8e0e1c240a242eb85de0d6c17552cf8b5e105428d488d80fa4b3a439c5d30df221cc44d888ca5bb0f2c96e5391a72232341c58bfca7230e041bd837d180d4e3e9c7877f0ef22fb29c7cbe90ee62faa0a4c55f0ab20f1c3b441458292005c0a2530f8e124c3a9c6c47109791a2607d81188d0b1a242eb86848fdf22043f7538b8c42191a9c4c235050d4e1e30c81eca70b196434e4211878a0f24108538387860c629c0c0fb02854dfe2ea85d70d391a7e913922b0d3e48a29bec61125754dee44c883326d1073e0de803504a6073a9bcc0fb023d4dde8fa91f70d3e47ca9bac64104214dce1f1858d080922b618288ad1013225c4045371906a226c442536f838e08f4013535380ba4d4a9b6c2f903ed4dae317936987ba103a9b3c3dd00d210429b2c7d910fe221a9b1c2ad06ed4d86027811aa6bf071431e85f0a6bb208c3cd45098206142426d535b86be15d29acc5a909794d5e10c863d00de08323eac0850faa226c3ce5355904621e23fcc8990ff14d4e1ee840f26a3021441988990f354d3e22584311acd213644b884ca69b0f8c22e934b808a100a9a4c5f10e8e1b3c2ba5347809e100a1f9c3db07e54d1644c8832a68715842b984a2a68306f40e746cb8e8e1b2a99fc3db0bee10f41f9533d8f4e1f5a365c6cb0ae94cee2fb84410c8d4ce607d811a8ed716e41e6876aa66f1d142d8871b0ed14cd60b583b10256065a999c3c126631d1437f87688eb31d141e085ab0ed218e41ca858f0eb2196499044958b564cba247c48f0a961252997c74507821daa996c50526571e543e553298ede2e0a993d3271a1e1dbc68653278eee1df46a253258b261d62991c4770e9216d4347876b06ca198a990c7430eae1d64364860f0be1047608e800f02454c7e0e180430c2e0b6410f81eaa63b013c1ff478980161e243c3531b8e8a1bfc3b485630da11ede44b87b6a6330f2c3b653178c160ff298ac60d042e194a989c1c5061a086c10753118bf2073a987c3c70ecd4c362868422a61718dc10742b5856a0dda984c2ad06354c1e027811e901f4bec4075305913221e297bc16d25ed4c0e07d81468edb1d143b6481190fe2042980c3e3038601440134dd58c22126c1fe478f8f1e22226e9cdd51ba615d297fc61900a2100297ec867105d4bee44d87d4a5f303f41bb47dd81f60134171811e8f271e4c3ee409f82e6027a97bc57506c2063a97ac58d25c311c425147c7a5c21f1a979c6130d054bc63a2876aa5df1d14108863d0c821db2976c641041d4bae0e28210a5d304040a052e781f60502972c77b18bd4b8e0768298a5c322a443452df83ae098a96ec7450b6a1a6c3b552db838a190c10852d98cca095a96bc82b0f4f223c3d352d587364b4e3a18758a5a3226c41452cf8c86083a966c86910a322a442848558f7a21aa3f6c89f0fd91e563ca8854a59720bc43387daa593164c25452c78ca211b2962c8291136216a961c801112e1efa960c3430ca21cea3b3c7450ecd4afe32392bd9052226c43d52bb8cb21a02450c801112e228295cc79711454ade1dc8b48a56b071c0e48376a56708ec13452a3874e4a8a958c81f0f7b227c3de52af83aa0e5c13147ff913e1ffa956c3e707d215d2955c4d30a094aa615692a784760e5c1bb52a582d2162c0be52a385520c12950c615080521c63e9882391321f7a3ccc79910451e163c288710ba51fd644087f48fe322a43f8529f81f6009a44ec89f11394a7640e929b91521f1a3e7c86f0f9d229e45488a6a5330e5c13247978f2e1f0a94bc4770975) (ReplayFast.packedGroup 6 0x20e243bc7e90ba6206c43b488380f64e5a41cd34702b6421a414c4b50ae9204e1f2807b0a32108a406d1490f6246242048635000a109410d807d262643844068f6f0e6250fc8c3480d8f624624204863500fa4f623d8c80d22921ec48c7862d22ca20348a48409231218d4002842507ca204c038842327fe3f9c8aa47b1902646240028425081218d4414918722ca0f9403884230a321ec2414d165101a452420491890c6a001421283e5102601c421193ff09ea4c349cb918f21c218b4032872b26164632409d16508123dbc4098f6f22ca46249fe8408902701ec9f9480da2ca46242048005084a204c8c3880d043a50f403e93e4902710248c48005084a01f48b2939721c2204c8c48829081120364068f6e905301f49fe480da312102403e93fd22c910268c4917b07ba102402a88291ede01b403790e1229218bc40691650e621c9c3969187231e463427c82ff107120364148f6f110620348c34883881220a47b7806f229201b487082f722f618bc02a83dd23121c94395918f231a13fc41cc6c70dfa20e44484829a2f600148c48437085a461c8b78731275a224a406c40900da1ec60ab90e0881345ec0028425231210243989406881345ec2048005230e10a48b783e32312182c212843726963dba2b2c4710ae9130e10e8090881345948bd88291ede10248aa44bf897e15942614409a3121cac8c68725231e1ec48a4863708111ec61e886c70c5601a417c936d0fd21f7c40d8899112a203437e832f09ea13fc15d82c521c2421c0209381034e1a22204d1890e4a463c395918d0d8e001421281c5043a083410793e505e2421c16284090df650048b746fb8c02139c36e4409a3121cac8c68005084a08741378725231e1b1c3158887110621fc44c87b111161bec37e918b09ea13fc204829121c2024481a800f01b2504e0c88142a80f461c21b84291ede45bc1129401808a024241cc87f1072104a9fdc0d50f5722643d553e785e23f9a9f2c041012120a68b28005231210b48b78829275b182c9f248939052459242cc19d028520a60ac908690273dbc10e88588db322a44098356800b462436c800500f601c48708f6f10521cc49d6482980e23dbc03d9412800b1b6402a918922f620a4002806d00de43848a4862f0e621c9c3969187231e463427c93d30d8e0bfca00482f8e96309a002d1890db220a48bd8f6f105e452431787310e4e1cb48c3918f231a503427b86c71076219c44986fd05fe43848aa8073206a01549f087df11321e6c04293e7000a461a9f0c1bf27c14f7e0988410911316a42e4485b818e046a417cf6f00f243849d68731105345ec02a9165105201b403790e12872452487087252836463a414d16522f63dbc9fd941300f24f7c8a447a18c0e4fb23c3c5cb26d11be617b93f08db31e847b791890f0e0f9431a8459084613d4a0382250e621c9c3969187231e4634363944327de02448a48045008250d4316916f210e20bc41484e30c02219c44d88891126216c36c943b0df1510e8c390e1287f02440208151210d501e22c9165280e510c9cb943f230d51160e2888ca887501c8b2845910b24382a03d1650c6a0f9422c8423043a45248aa93ff280e14648c7862d1fcf06fc07980f11fce40d404a827500c207e4a20d39b01a9501e10e914922ca13d4870806502ae461c392872b231e4634316930ba6da1b1c37e94070fd12216387831e90b30244020814f210d1e1e3d08f6f231245ec3c382250e621c9c3969187231e463431584f70d8e4c2c87093ef229201a49e98835107620cc44d8867113220a4442889310b21be4a1a809108be45bc30084e10db250ee3b8853ca86b00a402293bf22dd4c2e31583dd00ce4eac41d886711261bf417882ff229207149854787a2f650d4a1d86510c9211848c38787038a083c106831704de463c0798fe701e240d40319431812a50c2a1dd17b286a4594a1d94410f0f45243c39154a84301a4a105441a30e0874a1fc091008250f60ae9086a8770f74392872b231e4634363943b012208748a493dd80d24f749b6543b80520114020916f210e180416284e707ea1e3c36e5435a2ca4384a1a84612873055c8c354378722098aa1ad17b21c2019c8b28157029e461c84387250082463c048821d28364522a19c70f0a41100e1f18402a86350b49e9478781e61e1c7f3542fa6d250b606a942b8f5e20da9cfc56b0aca146a3c3c78701e240d23c3c62f00d206fc1ee8275012a07d49cf87e10fd2064444d881b0f0e20f420884f52702050c84380f70066002a9edc829113601a49ed47f98ff21f7aa14c2f703ed509e0ce84bd284b15ac28d541787c6012ca0b54019076500437e542386220512a10d3d327964db2a0fc47109811bee392872b231e46343af86c70df54db60df936ca7ff0be417b93ff231d4e5e31a83e508aa4e5aa0ec5e30bca009aa0dc3dd05fe4eac9f893cba79620eaa0cc3e50c0e012c2289417893e100224cc49d093215d2a0ac5af0ae94f769ee87e8a61b0f9431984552619504e9f99164a823189c9b453bba7761fa2a07c6ff0be1503602e93d2a817172c9a9540988a2194aa03c81b112950064338892a7eb0714107478f8f1e20ba9edc83526d54eb60aa91868f4346249d693f5230e4ff48b28727231e4f6c8a481bf00b618b4a0087a110ce1f9c0fb81f502aa)) (q (ReplayFast.packedGroup 6 0x393e8198fe5012a451c8a9827500c2505c06a80fb0f5e051c3f182f103e128561758a152079392e242933e942b0b141e88c828d931cf4364873a91a70cac63e44fd8862109c8b9417780da0244036940502ee087407984fd112212fc3189429287113f627e9381034e4ce227ec891282e4ff40ae93bd206e455c9db914a84f3018c9db41c1a7564daa0bbc32500da503411481c5282250ec0368005280a503407983250452223c8c58177062e05140d7854682ef1afc1ee812522b240e47258e4f23363fac84580630c5602540199369106e20f43d780d501a609cc13c8191028603dc3c881c1142a13f40cb87c90f160de40bb818f11a550f60198788a8770c94036940d04520714a08800528761b0c8c8815d211550ee8ab815d20fd5036192806d112e08a2a02c06d281a2244a1484bf0c625014a1cc5470b8a06bc25e814502860f9c23b82b3004650d632787250e561b442f854298ac615ac25e541b87860c6aa0bd1532066451c8428fe5037e09d40308033012a03543d687af0fc607c40fa82f10b9e051c07b8788a82303ec9d484bd07ce11e4013540d800a503421891590d8a0012a06d40500da00141928229112e45fc21e916d280f151c2e2938d07fd5016192806d000a4ffc44892ef2803182c20153ff8452225c44c53fda77a41fc81093b720f94afe24280370bee4afc99f53f3812a0a049f8c0d5273607d244cc89922fa10c48c853b7a6d618bc13a93ab907a1fa40fa53118c7a0832977d2ef22fa109c8b852ef887610bc8b6488f8ab2223a951d44103f1462e8a986c322fd22a62d4938c913f064444dc2f102892266223842f22fd225e3218422912318d4211488f8aba12f2365d2ad0d95220622d940090ff0714977487580ae3f9a437c05b27c1219e1f193b690cb01a4a0d486387ba4eaa37cc0690df11d660de9310892b1d6424a417d82d205f20c9c16b032506660b581988e9b1cfc3a641d3837a074a0e6c1bd039907460de81d082ff05a40bf418182d206020bcc16902f105ee0b4817a87df0f6c1f743f187b60fc21fbc3db07ed209619392a2832f05ac0cb419582d606520fcc1bf03f107c60df81f088230f7420841f5837e07d20f9c1bf03e51d863a0876088270f74209481b8882462a3e8c8250fa11f1641287c48f7321bc3dc479190361e423d1c81b0f451e36433878c9077219c41d47b390ce1eca3d4c8670f51211644088449003225c4004817913e205a3c5c89f0f15210644f8840903322a440c480591522012430c87f1121211e44788468f4b226c3d2478391321e0a2e9c8750ba5155e432855690bf21842ab485d90c6155a40cc85d0aad205e42f855686af20641ab4815902e0d5a3c5c81506ad002e3c5800a8f071e0c005478d8f1a002a3c8c79100154fbe2f38680a7d3018ca08539980f64e629f3c06927e10c861f28320a7bf10dca064211838a08429c3c1c3270d4d5e0e29356839f17fc0e7450987d214229b5c06926d54c963a19324a63b0f8c98e4dd587c6375298bc3e3262d4c5631b9314820b05c408246d18e8e1b42122c1c704891d963a287648ed31d143b4420d838a0832105c1c50415063e0b6818e83db070c0f641eb838607aa0f3c1c303cd07a60e181e88413071410443ff87c60ffa202c3e30809198e3a486628eaf1d0c3ab47558e861d523a9c7430ea5108e1f284228573072415c44db87d2136a0f2c1c303c906960b781a48eb71d0c3ad440187c610021fec3e307f9463e03c918ea7b316d43d848138c7e204a9e0c07927dd4cde1e393368ed71d143b552db80fa4b6a97fc3e325fd4ef603180692055102e1b583650635001e31083dd000e102a9dcc2e12771061e0c39338a7771eac41352ed88824bb2958c219111907de31181bf256207da136c2bb02ea0472133c26706ba09b29dac09501a9462e01d918aa75f115c1f2850d06414d2e32c867ea60b18849a59305271520ce30894168fbf06fc31083dd271621e444c87df10664f7c0fb52a987864aa23e1c7c306ae21bc40c420f843201bc0e293570c7a0a24147820ea72f06d408e53758576047a9aac06f04320c3a3f4c81b0fd14d2e0df83dd0fbe20cc0fb94050821083e107830b06ed4d1e23884a6a633011422e93a4a52f196494b53138c424eea985c6390cb217c2976c03b26764af48c552b1a6aa191a8c7c1c5062e4bb28c6c56b0a4906260c480c885ab11c425d412385aa0614091430f838a0c3a425c89f1095462e1ed85f72769462695883d2a10f0f7484346cb8d9615d408184daa30f139c1fac3db07e945ee0c282d5023945be0df81f6a2cb06fc3119428881f0f74178840f27e1455631093bc881f1fa440d840e800b00148aa440f907a103a8a4c079038a0c5c9ba50e18c424da2446c1c51119421e27c8410a06b06fc9e0488d861a22327f3c62327c13dbe9f4884a912b17d49c548938c424f0a187c641061d00163608004911700c4443c87d1073219c9d7480da57a4e2a3d8c69b263110262c68564800b001421287b10812221c870807b231220e47b7822527ca1cc43968091230e463484384e5101a1c9c8c7862d0a762f7c0d7939527ce455241cd1890f621cc48c38005084a10241f28443107245ba443c7b123121cb48c68727231e1b1c406862d0e62461c0df806509f60bfc37e889110fe1f940fb48398c16) (ReplayFast.packedGroup 6 0x3347ef8789006e45443058652a30b18041fa5163a6d620dc3d7806321b209d406a809501e63f6a8b0c79128aa439a8a1c5c1099d438e11290e328d2450c3629140a287018c9db9467229d438ea2a90df228e454c13a805f044a458c17b81f10fc61ebc06a8095210b03cc7f24b65a10a2d940958cc6a10b04c40968b488f2300143c8903ba88640e2588d16f279610424cfd467205d1e463c8803302ee0014a35805f01e6267c5888bafa29a1b0c8a04b11a80a04aca25499fa2fe451c8a98fe50c46391a44fc89f09fa2f340968b10913f2f340988bae8f2301c4211861d289a0014079941089fb16dc209c3c5034903e60a78157211100ce0198791000a03e43988033000a1e440bb902901f25154a2893ad2042053c81740f9a89240e4038944d0d5240ea019c79102ee0014019806f112e03e410e809127ca0114a2e873122c2104c213814f2105104e0a7908481f300cc03788970f22001427e8045280d00ce3c8899f0e6200143c8889f133e05dc07992a321ce109c01990e3228500ce0028791113e267c0bb80f32546439c213803308264582019c3dd275a00cc8c2914e806706fc02f827508263f84840809501f200cc005c00b01a9439e8738004a547437c86b90d91fb6018c9d550e3a28a4eb40a7907c882700140bb90e300be439c31786f90fce20ec20992a3025a4e6a951d151275a46160a7907ea1cf1b148a950e38d8a43624cfc89f000a439c8c2800502ee267c02f80f321c6391ca2351858c4618bc8bf50e7a28e10c48a650e39fd610c47f2489f800a05dc3c8807111225134211861d21c6017c2ea80f3269a227a871d0e50d52439a44fd43f113e50ec723c095113309d49f84791800a1e447239439206e515421790328f231e44022806f112e024410e88989c8f00140bb90e327fe2264723805f01e65194a2980950e4e4614217914b232e18bc13a84ff01aa50ac20951858e4e017c8a38275281a461417f92a2a81b18b43939184a7ff01c444884230c3a03cca0650e3800a05dc9ff90e2a88351040f850e3a8ca391c02f90e328de10bc8a5862f0df24e6c3f3883b025a104aa37c15722f94ffe3c8804500e222449ff8090a8d3018ca3490d6a8db439436190d8a8d7435c03090df28d34edc86c546785ee50128b0d163084e4582a32d157085e454aa31c1c5004d51860e2863d27ea009c1598104a8bf172c1f9545da1be109c86e400b8f5e002aa2dc0371c9618849e44791a5de01c4448879122e210f48c854599fb613e47f441f78bea07daa2bc611268d51560388890a8a73f942178fe8a7e716e40d251698b561722871d163085e459a723d0e3085e437a50ace451c8e15d24cfd0e50862437a2d6c78d0fcd05de002806d02ee003c0148045007e01049f985ad0286051c0c882f122d2267c0d69183205a514c81093c1205e057481b872b1429514ea02902aa307018ca258e4f231e18dc106826f01b21eb43d792d1106e4da42e5862b22f23fbc8bbc48507e5393e0318fdd228a4ff404a80d30f0f1eb43d792d1106e1e1c1f9499fa2d205dc007806d028606440a385ad27e62244020803f008a00a400290331fca45b48428095090a06bc4cf8637041a09bc72783f1104e1eac06b508b8c0e194a727c4e30a8e45f24cfc2f120663f948a9908b228d16b603693f3112205dc020803f008a00a4007800525de050c0c894530b5a06b40d387310e560bac00294511c9e18dc106826f23060f74213806322c23f8c841915122ee036404a83d1058a1eb44cf8ab902121e228c1c2eb000a3f948b6908522c6454c8c1848507a20b149c68c849c9f393ca2845ad8b5a151aa29d45100da0874727508b812a018413a908aa8a340cc21390309c9f393c2139151228a18bc9cd54438d8640b29f9d16900da05dc007814327e60014022803f288616dc0d7938d179e132c5e4544b80c64dac41b87af01a6036404a82751fbd4fce0028177001e011401f9169288601b42118897289a18740a181910b6e130423893f31f9a40c42428bc8a7e74fcc5e4939b27f9510e0369443113e13f404a8423112e1874a1f80610286051c0c882f101a650ec3d782750fc607e29fecfdd090a45128b4c08b02ed13f627e917f087a45b244fcfeb087a3f8a3c8c447087645ca0bbc06d012201b43c8889102ee08741129143205e453c8b1862f04ea01840fa87e30f5e035404a80f31fc11e460bb806d000a0244079944b28a21e4410c91690d86453a3c8ce4f113e45043c8940527fa0bc4981489f913e4ef636190388f234ef41ee902d22823f7c0df936b280a0254019883d05e21e4407b8146a8a300142118897289a1874a08d41127e740b48a0915d1fbe01849f9544b80da02440798177000a5144a259449288e393c21893bd229a4eac7f55451800a01b40798091112e108c30e940d0452151c0d7941786760512a06d40d2872505c030827503ea1f8c3d780d5012a3fac2238fe89fcf01847f3544f8c4607d244fd18b0d864534317939b113e5012a26c63b0845512e10c91690862458aa24d039086240caa23d15308624562a21d039087a40c2a1fd14d087a4512a1dd159087a4542a1cd037088e40e2a0bd14b088e45329cdc06104ea07d49cd80d8a8231b0c3589198a81b455c2239158a80b4dac9e593e6a75709d404a862f27e1422e068939b03e1))) (q (q (ReplayFast.packedGroup 6 0x3fbe36192909fdb497401e8605251a483407880f320ce4a1c80f843b049a121404a916c8f2700f43028feb058220c43c981d09fbf09347ef4feb89c60fd27f1c095203d3f7e302934125960fd27eec6c3250d3f6e31b860d1f9b4fd410681eb255207a26ddc61903d534561b28268906f4eb492e4835a50e20b6361920c8957201c18244a5894a1574255480d8c5e01a413b81c08f0f00ec8b145d18c86039c106456b8bee20344cf4123a5c211c42ac84ba81f30a4431e92ea81b30a4498840d785760472069c067210d00ce37085f08007000c06980d701b240a4019903701f212fc6dd8db9041e05448108041024511760c881ba81f3000c06c9029006640dc0ab902e8067000c01984612072510c00240d98006035c8198dbb1b72034c0378033084a001407c918f01e640fc7e6862b08ba40dc27b85d10c6e117c9e0820d27ea40c481782f107860c4c01b808d0f0e40f40ae902101b24ee42b547878d8e4efc37e88611059174600180d301f2035c002803308ba01bc2318045097e40dc8c78dbb1b7218f410693f5051e0a24189830d06ee40bc0ae87392772408222ec4612075035e00180330ba20012001c0d308ba087403780f30c6e0834137803308be11642308425000a3fac03180d71a2a000c7f48095090a00dc3c3400380de087431b820d04de03cc68a80631fba51647ed840d106a20dc96887af01aa000c9df8fed02ae1cb47f04fdd80c6025401b80d521be1ebc27c8837081934560318fdf1fba50ac20640d79fd6018c00280d308ba087403780f30c6e0834137803308be118421293c1231e035c7f49197012a18aca1740d780c63f8c68a93810322035c8c187af006e20dc9e98fee9a2b34547f0815d1fa534560318095006e035468a87af09c620dc9e990909fc7018c7f1943122f1036603781c5008203ec9d4938102de069c14c868906ba0dcc12082e7004e0f9c06c4feb88ba00cc22c90e69fbf45c427c90dc9a2b02542428d148fd30eec1ec445d800a00cc21287e91fbe117481680630d8603cc8714fdf8fd2018c069806f006610947ef919122b2023c0798feb012a41f48cc863d041a4fd413780d50f5e20dc20693d309f2466c18b90e4a0fb018c9f4827b28593f7e3f4803300c60014069806f084a18849b488370f5e41f431e808f01e6083413780d5012a1b0c7ef507d880e12fa415c64104191fa601980050fd2115c8c547e9800a462c019800510561fa43619156905700cc229800501e620ac816c6c522b120ae0198425000a1b0c4154fdda1ba3f8c02f93b4905745447ef899f090a20ac42391428ad70a241bb42118ac615ac2604187842220f206cc1870d95035e06c800901ad393e2b4857309792ebe31085f72789226e2ef867e907b16dc0d2409b8cc2026c12247e98fd245fc230917c8fd3115c22c919081a7034c00286c52059174681684592779034e01980050fd24504069914b08c24532069c0050fd2450484280630066109406990d709f2103441a88370f4a1ebc2e8845f01e645147ee93fd012a00dc056829f01a9174600287e9175d034e212806d01e6034c22f914c81a73f74031914527fa00dc7278191270241f427180d307e217449e447e9a10a018c019842526d620f43f4862f20fe09d40fc88370f5e0364095908500c600cc212936b107a1fa4317907f04ea20dc3d7889b28d141fe8428033084a41fc86c914708be4544079936b106a06fc03183dd28963f7c04a8037024e1e228a3c033084a42149b5883d0fd220dc3d7862f00c6101c8a3827501b207e444d812b28d5451e00286bf22b141fe9b58835037e018c1ee806d01e6512c7ef8191012a4e040a1907f01ee50f244dc89b01b142160198005210a45048a38459229b1b0c8a6516d815a4b5c1f95085800a00cc8b9918b08be45b48a98425210a09d403092a2a2e7109422c845301e645ca8cac623113145ce8ca86c304ea01848b98feb2547025401b848501aa1eb496883f30b9622628cad15922a23f7c31192bf22b1459e2dd81ba9137064444d81f8a2cb120c99f516389c60fc28b0c58d0b91457e23884a0a11f163c3a95089911e1722840c88f1111227e032916481a70f6c04a848501a6227a815c8190f75227e41383f081a71eac3c180d301ee504a431c12b03e11e460c1811c82ef4d149b540f9811e00ce002817700661e440378897113e40a48198067205602440148045007e01048188fcd20421214840903901f2053c395902f207a4d5430084e7207e0fdc9e68862a103019ca2d502b843a40ea44fc00502ee00cc3c8806f112e40ac10e80910052011401f8637041a09bc44f90de9a2b03549dd83f081f3457c07c93550e5a42048449197232a13fc2738d14a10313e40a88d1509c2423a07cc0f9210205448b350dfa1be43747ed8063012a12143c3c78701a940ae0198177000a51b4815889ea2bf420c0a89170a1c745648a8945b1fbd40ae002817700661e44a36805f00de225c10c918b0d8a453c0ab915922ae188407993691fbe20d49a292d110f2267c8a893b322be392e2fa8646933f00dc7254791a1c61e44a2a9033205605dc8148033113e08944cf50e38f2200cc0bb800521c6458444f90d6a2c34584031800507ba05dc019879121c651540df862f26d620d441e87e922c603cca25812b024e12fc0fc863104ea) (ReplayFast.packedGroup 6 0x9b492e8031010a1e74968882d2392188c94887a58fb23f2c01887310e5a4a349df929481af188c99d40aba472035c41a87d91f96419c02b826d24ba00c4042879d0f4a391c0ba8183203e02540558485250d035e41a87d91f96419c02b826d24ba00c4042879d25f6391c41b804d233a181406b81d0906f1f647e58e4702a64ce489e483584da40fc92e426d9c8e09b494693ad205909b6723883525224a1c41b826c906b1f647e5844d04db20d4136901f1c8e013c3ec8fcb20ce015c042815502be00bc89e923922f2467241ac82d23921f647e590670f36208c41a929110ea483241ac79b268a391c027882d2392182c943883726d645b4938426da28a4a44723804f10de4ec494a85f50fb23f2c83380950056015c20183ff0c3211ec8ce826d0f3a20d2136c7d91f9600ac3d292fb015609b40e8486f884a20b48e487d91f96419c8a292910c464a4c3cd882310de48328a2c7d91f9600ac723882d23924eb4946914524e218bc21b9352a28b391c305804f22d9391e3ec8fcb21aa391c8a2503d805a110c7f54fef85820732723d0d51fde4a44723920ca07318648c54e47905a47243ec8fcb005a419c02b8fe70fce4e9c41ad187010920b63ec8fcb106a4a447239239278244f441688352522391c91c93c121be467481c903d24b9437e0269158a07b44f43ec8fcb275a4c4281cc8352522391c91c91630fb23f2c833805720721f6c9d3903d010940e641a92911c8e48e439692950c06458c906903103a2407c15d87909c8f1f647e592bf0fb23f2c9069039233a00bc41a929120ce015c723879d25f6057c0ac928d21aa4eb492e93d50c0a40c480f50398fb23f2c41a92911e6a3ccc10b93c92072013486f53c98fb24afc7e546cd8d9a0ae29e2c5b50ed13f3630c80511f9940ee2f986190c2e40ec92e53bd80f20c349fa53bb809a185c17181eaa773012c1ff53ab889e100a9d4d3e321a94e6e2fc9030a633186402884048cc31984122531182aa4a3296bc5b525454afe0a9913ca5470f1c3b452938056015c042519b842622328ccc50f089e225a8cbc02b0109462e02884028a17142c2838574a30f112c943518388f60fca86bc7d91f96053486b517f8502513a8bcc18301f645de16b8118a2e746740179352a2df013c9d8516d88a2100a41bc7d91f96112421f883725193f6e10b8fda905312bc41450358c5240d28b1c7d91f9600a4017802d233a43548acc2210c1a454616b81eaa2870b0c8a150dda41a1abc9494e478fb23f2c04290dd24e24a1c21f844924ba4a349d688831c8d43763ec8fcb086e10b486e514d88f6451e30283f2a10f18a40159086a28b056491c51438c0607428a0c8310f460212873c60522ed189e31390e580564d4a331c4730cc5438e156831ca07f1f6481f8fcaa1bf056486a50dd82b2497494693ad21a9435e0ce913ca12318a402d908785024216042935d03e941fe3139352a07f10fc943503d8e62110c9464fef8fb23fbc7e5503ba30e4a5281cc0791fb53fbe0ad8feea06f1f647e58153029a48e416b90d4a05f190c1064fef8e624a327f1c7d91f963f762199286905b053486a47d981e61f64943901f105a48347f18fdd012211847f74fdda03e4834022804324ba4674133824d1fb93f8e906805500e201bc035927123924eac8334fdd890a12945c547d98fb248e490682251fb9391e89e814f21a920460308e468fb320b490687d9239220d494888110c5e18a49389293110612dc89e906700ca0bdc13a81f10fc61ebc06a80f31fc520468178810a06300d41269340a05f20b42f9902f233a180c3029030a05f20d4948920d0fb247244168043044640fc0f5913d05760bdc81c90370fc9204641a9291241a1f648e4903d227a0bdc81c87e10fca4bec408903b233a010c111860d03d60aec817503b906a4a44416907f24ba4ecc9d6929521aa0b1481d507fa41a00f483e81d12682435415d824d0f22407a81ec835252248343ec91c9105a220c938806901e2419c9f087e125f640f492e903f233a41f401e90d503a2010407d9374a0fb00ec16081d0a07f11840218223274940f641a9291105a4ecc9d69319252a435411182c5233a40ee01c81d0a073019417b916ea06349749d992949103213442f47d9a05a01bc416920d1e6a3ccc230821d206218dc9f28881233a1cac9fa90d524ba181401e929505e20b240e887d9206f2044817c3d1065d20b6416902d906a4a427f6c5590a3d2e560218090905b3fb45ca8071105a467402184590121408605f84a49fdb4834416919d04463f725cac82d233a4a34938902f252210d40798b95042a4724810827924192e56816882d233a010c80f8fed03d60e5c5ca4feda51a49c48179291086a18847f6882d233a010c30c861724ba4a5401b93bf104e4d1406993a522792e5681692b3251a49c48179291086a3fb4416919d0086483481991c9172a4082819c06f01212e5613a8b94a05f49c4946902f085e4a1a817d021105a4674111860d1fda49c4079902ea063088c021806f1fb540be906901f012a41f494986310ca540b6416919d0086483494386c32522088c814c60d03d13fb69388fed011e0224212882d233a010c9068f351e66118c7ed91c904f2408607890669fdb483422f8fdd9fba4a42416d2871fda40844169291008a5002810d20d08be)) (q (ReplayFast.packedGroup 6 0x3562200c35f06e209a42b9817106ce15840b9944328a21004149937b03864c044b3802709520f946e18d931b0236746d08061276e10ac2168da90446351a6e1c2511b86255a9bdc36706be0dc4134944308020a4ca28857302e215840b9946904a24dec4ab802707c612a46e1c9650912398413a8dc2a8d3364c6c08d8f04ea093c4ab537ba8a209441af837104d251442009443125a17742b985690ac2129c25e896528d251724b3c17102e6259a200d45106be0dc413494430ae6158425384b702e205cca37825112ca517424383e3260239a47718027000a18bc03485dd039e10043e9842526f551be35e8da2a8db4d74042496783d2070c2ed802692cb05c40b9896512ce009aa2ed45d090e120c6ce545d9b461224764545186be0dc4134944302e205cc6d68e7328a2009c0e185dd1ca20934496945d1daa51a4777862f1b5a070c728824d125a00d42ee946b080210949a9808f1ae951ae2b98561094d51a62b9856128ca129c200546588a61144115545d86be0dc413481c31ca236b412685730ac20fac254944b12c9514e047822aa8a30d7c1b88269288636b42b9856107c612a476a945328a23942a29ce7307ca3bbc31783e31daa00dc2ed81e928a63c741118d7528b710b49a954538d863c0aa21c57302e215840b981c5004e0f8c1f285db0952510c6d68ed51dde00dca298e5103d2085410b8d751e3a516622294558c424d4aa29c3e31daa5146126896728971214781544787c63b54302824d006e0f94777892f043a35d4216944692c70f9477783e31daa10ac3ac8963125e1f6c04793a71aea512602e8084a88715842b983e3095250fc2b0857307c612a41278967288636742418da2a8870f8ca21544780ba20d2a1fc5db07c650fc1288967288712242438ec8a87f05c40b68d8f03d2084c10a8d991a8e056408d8d84a87b36c43558d9492af05c40b9895712aa009aa1dc24f1b1d3f36321807d1f9950e6054817ea8632024410465f8e92197c2ba542f838e0714149542d8afe40b2376c139027a009a372c6e50dda17c2a15c59b0b3a342a8c6c18f22de129212ec0c3031d096612e834b04b113162d7918d0989504e9248fb3085a4982a08c427087e3e32a06c3a10ead4ff6269852d09d949c62cb9270a1bb0df414e93fc83fb0d741ac81fd21b9502630b81ec88fb155423e84eaa80f1a6c14b429b8e0e16c43b4429785360d9414b53ff8e0e4f629fec23504b54fa60fd831ea7c716ac9edc3cb25e14f3636b82cea797107c9c653c9872a4b4a9e3c2a906014ea623c809ea623184c0f453058bc24f1a95fc30d00f24b9a94fc6e905cd4a562da932ea5231c243b4528d8f16201c18047f78f9e1fda943c235053e096a938c3a125a50b361aa82490599497608384eaa4731ba43ab520d8c1e4fb28e4c54f09d9467623c80dd013d462e0f786f1063d174e3c685d2a30f1964307867ea2e702dc8b951858476039c34d83cb053145e60ea82e4a2e702c4013516d855a0ba28b1c611080545661cf91458b1e1d5a89ec8090f95437606f8292a1af1f1442750d583aa0b9a833c41d0be1391e2ec8e46a07f087c5ca503b80f64b9a81bc2750601205640a87f505092cc61db83b9166140b6086817c91432284167501f86d609927f1c36504c915462a884909fbb0afc36c4fcb87061604054811303013cd63de87b49e67098c11f867e9c8f179c33f41e5809a0792588c1fb052520de30290308fb3010c0f444b188b25152207c60b281107de01e914325964efa0c6c073253d02ae41b902d0fb23f2c0558029005e00c48ce925d0c1a100a055c18d21ba02ac25b92710fb23f2c9438433081e02120c6d0dd015620dc25b92710fb23f2c9438433096212e4207902d03ee3cd4799879d0f364b4497d934526d64da48e485cb038a01d410b821b241a467491c9031005e450c9a081d1203e4a5412382c10132435402393b124ba0fcc23d80c9031a4ab42ba80ff004d21be31781f4906f40b432881f6906b1f54818482d8b9607d2207d0dd01561f647e5805d081d03e603a80f88f4b0e7409041f78156437425b927121ba02ac06c91c90c5e1e943ec8fcb03ee45ca3efc5ab0ed11e9605590dd096e3f8c93841f7815643743ec8fcb03ee12dc7ee927083ef437405581f7081f12dc93841f78fb23f2c0fb90d5005a437405580d928064722136c4e7230907de0fb929121ba09b405580d9239201348ac87a501f618bc3ec8fcb00b602ac0ce885925ce13d41788b1083ef09b43ec8fcb21ba02ac06c91c900b6103c91c87a502b243549dd819d25ce4a5417881f6881f437405580d9239218bc3ec8fcb081e0b5c9d4440f81561f7c89e882d21aa435c89e90dd015603648e4862f0fb23f2c02d883503d6103c9ca48358fb23f2c01693db207520b613687d91f96437405580d92392016c02680fb03d617cc98247df8fb23f2c86e80ab01b2472402d814d21aa01343ef426d8fb23f2c86e80ab01b2472402d800d00ee01cc938913d04da4a4421c90370fbf07ac2f987de8f4b437405580d9239244f4a33923884db02ac039913d001a183481b81ea81b301d406c40ab906a1f647e5906700ae09b492e8031010a4e9c43e882d01564a442fb864681571f647e5906700ae20d4136925d00620214055879d25a21e92416c0ab106a1f647e5906700ae) (q (ReplayFast.packedGroup 6 0x3654027835f06e209a471e8e9704a6378c1af856106da1cac3ad8e9f05da0b243a58c0683b7013c6f1804503ce35620e9c0a51b2a3a5c200835f06e209a42b9856107d617f424484a903a6094c71e8043009a35646f181db03cf056c74641db809a378c0218d59005205b40ed896507e6209c4118aa303ce185c74f84e7193604345774aa3809a378c0218d5902e205bc0a681591c2a39f49ca814304260bc42878e5927ce3a120edc0431ab201341af836d03b61114748873118460ba20edc1db179201346f180431ab205c40b6816f029a056470a8e7d272a050c198853f0375074e2b0857307d612a40528d951d2e1224200835f06e209a40e98043009a35646f18aa31b43056473e4c2388861cac7464aa39546378c16c8e5718012a8e6f1943f1d3d074e2b0857307d612a40528d951d2e12242fe840100520d7c1b8826903a6356471e84890bfa073c3ed92fd07e6259621f8e8883a738f40b68aa3005201046f1810d02da074c3ed92fd12ca0fda4cfc56909790296052835f06e209a42008da11daa267c6ba80430082380c9bd85610ae612a46d68f03090a308a4cfc0a50802368476a8dad0052382c728804d1ba63c744cf94591dde12dc3558f2a933f02942008da11daa00a46d68e0b1ca201346e98f1d088a3744949879d25a2267c7814dd39daa374c76a8e031c6a1e74968826d1e5e1cac7018ed51e2a512c3c34e3582b605340428f151c6a01744418eee9c1720dc3ed92fd1ba6439c7814dd3887e3c0a6d0c02900a20114027937b1ca235d47018da102b63c540a68e351ba63c743ac87d3104605c40b78159272a050c75c82f10a1e0c3477793e71ce5374e014814d1c6a220c777805d010a10cc7814da19b5a1e7497d934127363fbc3018f1d1d721cb47974965821e2a8a066c095015902961af837104d2100405280cd0d7a35a2066c0cd0ae6158402284a9008a0944a2e8964984705b42ffcaa3021e308a066c0290ae615846a38045008601042548d9d26f6363c0668da90bfe51743958d851b3a369c2718c228bff36146c78d9d06be0db46da82ed1ba503363ac87db25fa45946d140a5814a17fc6d0807f105e03322ffc0a5080217fc2198da28bff00a435b8da900ba02143ce92d125f63c2c6c785ff1c153c2e014817102e64c040268d9d1b0a17f481e826d1b4e1cac6da4e0ba6f64d046c7482f896e03d2084c44b096e3baa052c0a50d7a1adc77f40a584a20334200802906be0dc4134857302da15841b6882f039606f42ff90310fa6382c25393b707ba017441a842d08663b24785804f05da37d41648a9b180202940848782a76f01fc07a84b70d7a3b8a705c5ff20621f5c3d382510052382c0568009106a01fc07a84b70e563b9e9db8ee308923b9a9dbc433086e3bea705c5ff0052121ca2e8e0b084a114441a805d1dc5382e23d9316984f056c77d482f84a210041af837104d215cc0b8856102e64edca1d882f260201340ed82210952309c70584891d4e05646f64e5782da04345514e0b82da2a8c600810d1bda19443958c1f088637e2613c5610ae612a41af816d0eb651746008aa3184e308c36b81131c1520be128807f06be0dc41348561044e1cb43ad8e57105e11ec2448e430ca24c5a417c5730ac220bc254804f1bba1cc40ad8e48a88745041f9543b84a20d7c1b882690ae61584a1d84a7000a121c5c5543b84a20d7c1b882690ae605c42b08173260212a4a1d543f89ce308aa1dd45d17154ede03f80cd276e036407a53b7842e1af400240cd86e20d9c06680e70531374e27382c918051fee97d87fa9b870c349ca4d8b9be205647554d819b3a10fc6d14b219bba258e0b8816f02b205347208e11061a0502066c40106be0dc413489630d4a03324c6c15f1b4d259e6c2814d1b1525960458b8a819b4dec72a85ff1b6200a42b98561039e1f5c3ed87a725fa2594022804f1af2381c2538f07090e15cc0b885690ac215bc0b78bf3164202b40668dd302b6053478c8e390976143c42c49659b6200a42b9816d0ac212a476c848915460fcc1fb89651af201040878e0692cb10fc783496388020d7c1b882690ae605c40b6856102e64c0402684a90d4a3b646d88e07091209445518b8b03b6043460048c38c6e0832200c35f06e209a40b881730802258c0e1930112ce36040138965118609443528db0918715842b984a906e205b41b38dad1e56370c14a8e7304ee263405488c29b87085c3558f1c92cb0d7c1b8826912c605cc0b885610ae64c04254896528860d7c1b882690ac215cc0b9817112c64c0425489650386009c6c081cb08020d9ca1f829528764eda4b1c40106be0dc4134817106ce05cc6e1946b26f625944b18295038a009c1f1945d07c6510e6d6944b1da9258e9bd896502e205cc4ab93b728763cac7288277006a39cc0e2802712c6511c78e543b92ae25942b981710ad205cc2438f07097609dc1f294631cd14ede4ab817102e636b46d882771b26071401383e328b94dee9bd943b1b594dee12682511ca1370e1af837104d215cc2b08e971b863652200c35f06e209a42b9856108023a5c6ca8d811b87129c71e825312ca121c7444d819b2a3a5c1af837104d215cc0b8856102e6070c9808967004e12a474083e5091217f401b8e851b0228441f9808f106235643d194489b0310ac2168e910446) (ReplayFast.packedGroup 6 0x1144251805306be0d9c0cd8d471ad235846ae848507b20f44674419b8ad215cc26081cd0336085c2e8419b80a615a42b984c1019605bc0e688970ac21144251817106e2059c1af816d06ce098c2e8888d024a220c409876d131a05040fd8b21049a2a8458f8c1f184216243a08b310b4a066c5ff84810f923ae4242881709ba3bea5ffcea702be3b32590ce4102be39224c6c98d1b3122362b4857309820d9c1b680e725b61c3c18e445182e605c41f281cd038a009c029857306e20d7c2b4836d260211440278263112e13046ce8c271ba222341728e1317fe09345904bff82da2a845ff810d1bf2057c6f34e139b0a05646cc488d8ad215bc10d888d0e4e147a6e8c7311b6b190c6d3cda701ce4baa613c053039a36742b48573098205cc0b883e5038a009c0278db51bea309c441814d1c4d36d60b9817107ca0714013804f0892039c96d902f0436369c6fc8db182b23aca6d3c36706da4c34441831c9b3b36746b4482f8ebe35f20e6c82f039a35a40298d9d8d6235e23c3c60706da15bc32c85f10e5a1c9c36841cd80a63bbc31a80090c0e0f942b9837106be15840e68d9300b61e1c6e884a31ca23674042879d0f364b4441190351b62196473d86830cfe11541318da703864efc2f886e11b6937463c381cd1b26016c029817102e64c044178d8f1b62259e042935d20691e1e0e68da31dde10fc2248d9d1b4e4eb44418966839b3bbc31a83e50f0e3cac0e68e69089239b49d688831bbe053470941cd8f0e0f9477786351e5620bc0e68f0708923c649d688831ba1073602d835f06e205cc0b8930104c600ac02983670d1609dc81a82950fc24bec358817302e24c040b68005049a073454c8957021a013c6fa4f2b884a014c00485730ac2128c73d8f2b1e5e016c81a87e125f63cdc7ef843f106e00127efc6b11d913cde0b8817303863cdc01340d381a6172279bc4250c0e194c0eb86851c161ac477d84431d913cbe734843f1cc13cae783843f1db139ee004860706e205c41af81730cb21a0c329826303ae070c013478780a63bbc31a80090c0e0f942b9837106be158473d84a30f0e1964341867f04c6070c2f88f0b8dc21d5a3c3c02b07ca05c40b98f0b0386009c0268f2b00b602143ce879b25a2208c81a8f071db2381c242826d0f0e3cdc3958f189e573c2c0b9817107ca070c013804d1e3b377c0a6815b1c26220c7364f0b80563c2c7348e611c763c5641b92cb21cd3c2e015805b010a1e743cd92fb104640d472a88371db139ee0298eef06e205c41af856906ce05cc980845104c620bc785805b00b239dc71d8e13049a204c3b68e7b0ebe3082785cf0b1cd21ac473b4f0b805602143cd882302e605c498090351caa093441a8b890c06089c3968f369ddf250c0298eff0d6220bc7904ed582b23ad275cc02b1fbd39ce0ad8f109caf370c7184e51805600c46ce40ada67a02b271ac72d0ead382e1af856101a5363e017802b1b1d380e02e935127bd374e6e9844508963b226e9cd69087a35826e8ce07029a38e26d6c14d0952387a611d4551d892a8e2b985690975290e3618da292871b04029493d82e205b4026811a906319649af47a382e205b408d44a982e205bc2878142880317dc2fc8e8100a238f20edc61f0c8d02960f0826280a73a2402986bf1d21014e6ca80090ae605c42b0817300a6029401383e31d023a24251848503b63a342f4860706be1584069867e83b7149c74485690ac217242e08a3282973a341f28e8507c63a042b4856f0e5a1c9c74f8ea30a36138427b8a4281a71cac3ab40a5814a3a341af83710386098c2f580530012181c2b985610802116c20140a59b2a070c71e803506be0dc413185eb038a014c0048607014a052c21286832686519422f8e851ab20174069879b0109052e0e1835f06e2098c2f586070d06100c9a140a58a4e014c0ed80090c0e02946ac814b1d0a104622c86528297052c2178e888297149c0528d591b2a070c1af837104c615cc0b68561125a22dc49e80a908be128c4a140d3838a3964034862f02e205bc411934501a6104470a84f502960bc49f340a59b2a070c71e8035038a39641af837104c605b402d892d116e02940548425128602143cd9343268a11449b58e8483b705c40b9941c80a7014c74681db1d0236542548d591d121f5c221802902de013471e90e710621e8c042815f02aa016c73e8e15257e39623ebc15b1bc512a60ed8e8100a63a340208de309c636547449343090a022c5ea405383b63a040148d9500a6187431a8e8528b635642308e8926861214213808b1791014e0ed8e81005200246ca837106be014c020804d1ab2098c71e84a91d363a2421f862721ce3a1441888830f46385402c80848953181c2b985610cb21006251868280a7076c74080290012181c6ca816d1bc6100432c81e7084a11542308e851d124d0c6ac805300ba1214341808503c2075c3ce8ba1151e4b4408983f08803076c74d8de31d020d7c2b4836706da1cac39287311d3e4bc47518e7d05d2139c3af82c51951076e022804f1ab2378c0ed87311b41079e00880130c0e0db42b781d38cb250d432940a59d1a15a42b085c91d1217042248bce801310040528e971b2a074c74081db00a238f412980451ab200a40e787d70fb61e9c9d381e71d223a24243844b015a002404241e780a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4cfc7404db9984e091c13087591c79290e0b68173148536a612380c89b272cb40b681731a8f03241308004965b127c7644a43805200c40178e811c7a127c13080c892cf00a49a941098012351c6dc8075021237444b38d931cca189c73b4967801236e403a81091a8e37444b38a43005650f2521c62300120154042879b1046513c521827726a63a12521c00900e63bcc71c8b2d10ca054c79c87291d79259e00480551d2236a47378f210056259a084c0091b7201d46a3810914863bac6d48e6f1ca300aca014a439a8e36e40848e510c424d4c0158a431b2939466a38e850d863b8a084c1091dfe10e47714e31a642384e2b483670ed137466e8843908663bfa6e8ceeb08963b8a6dccd471c9d368e314903503ea0a046df4d4780fe002444cc07701e91e3e6e48e271b4639a43c7802b012a09d46a3478f810a4a4c44c4787866a0512312c0491ba1052e1b3856902964bc474d93c11c2a06f431b81c50c0e0db42b78ea30f1e1cb4312875f1d0a149474f86d107ba13fc36386031b71052e31b81c50f0e1cc40a54db990e6297c32a85f08f1f15a475193c11c2a15842b783e500fa1cc464880091d1a147c02580471d1236e427d85c10b9234ca38dc71b06451bee3c786fa9ba3184c13081e89b73378c2718e809b4f05447594d9986be158434286830c1e1d5a6c7c17102e617a42f580269b0b03cc0044d818082046a6bac3350281351e099879a984f309c7814c9182e205cc0e2807d004d309e3628e96983f181401e87d58faa4d025ffc03128051eae02d80848b9f0a0431493f0826706fc3d5882303ea07c406885cf02661e0a5c4c5a5033104262198108970f18fc2114b319d123c1c81a8e68965b38e40aa8f18964301f48174a11903e0f4a4cfc5730ad213024bfc33f07b1250e21986269173002445c80e11a95074e303801900360db42b7863103a522e66a38d590012015404a89431aca01f46aa899f1ab200244a18d6500fa01ec1b380cb06e20a4c6aa827512fe2cb46a88d47001a0d7c50888b9170e2c841314b2d9aa235541b3836d1aba0c6417b8b9096431cc486f8d6d02a23532508c97f1ab200244a18d6500fa355413a836701960dc41498d4706be09a46ba8251170d25fe4bf8a11128635946ac800900fa355413a807b1aa20d9c06583710526351c04a805506be2c846ae82210e4e0cec1318d7d05fe2fc2590c2751aa20bdca20497f9422250c6b28d59001201f46aa8275037e01ec6a8836701960dc41498d47012a01540b6836d02de09346a982211aba0c6417b897f165a2ab40f880a70fce049c3c64a118012250c6b28d5900fa35546a3809500aa267e8ca8d709287032c4ab493d8902206245cc247049a4c446a9489982e205b40168d8f22ee36121f8c34307b1066e1e889ec81b3188c408405380c22262004c0d9128607141f8817102e600240298043004e05b445c8947021e24f46fa405387e2014c4a1800901b207144cf8ec90ae61584251837106be098c508819b1716023458fcb8907da2e32004c0d9128607144cf8009163e19642b9856109460dc40b8835f02e60854131808b004e176c3414b1f81b2250c58f85730ad212ec0e2817102e60f940458026963f250c1b8836708a22a8a571c3e5097528466d1824d0009250e1f88942941b38ec13a8db8933f05c40b983e3008a009a4abc573080e267a4a1c0d902e205cc4a18ee307ca255c0e18043004d255e7348da301b2014c1b8835f06ce098c002824d01e20a4c6e48275170e022c4ab4943880e0364497c5730ad2073607884bc833705c40b9892d125e009a085c407154503661f88d6903363b8c02e8a0d00a6368c4a1810b0ae615a425d84bd1422500c73480d9039a0012508c19b07e23b8c6b480531286042c004837102e20d7c0b98ee7085a20bc764930104c528360b881731b1e4c0472840d9842e03624c6c0e701e920d61af85610ca638d4113482f8c0e196470586808ba302143ce92d128160fca1f8c6c500a5042e2b9817102da15840b98da91ae23bfc775802b08660f7402e85d1105e093472681c32602128c2338ed115c6283450880a3004e01346ff810b0f3a0212085d2d10f12042c1f8482f9b5235c477f8eeb0ba210cc2b9817102da15840b9882f1c9a070c98084a308ce2b8c60f8a11004e01340f08dff021a3242417c05d086600ac0e645d180ba10cc015817102e6121476893011c9a0736a0588348337250c0e6819b1ae217440b9817107ca0714013804f1bfe053471891991ce51746029894303363bfc6b88da902e605c41f281cd038a009c0148ed10ba239340268dff105e0534718482f82e605c41f281c5004e00a46d48eff0ba239340268dff23363b522e8c43f1e29066e0b9817107ca07340e2802700120dc41af836d0ade181c0cd865926be174410b82630d061a049a183fb112e1c0437086d08ba3181c1f2865926be190c2b9856106da15bca22840f0e06128c36886e10cfd13760e28786833707341b883670336086c228d02f0ba20a620cdc1cd08a2066c2b4857309ba1584251805306be0d9c97883d9131a35a46bc8d611aba10ec24283d11ada33f4986882e931b15a42b984c10c86369c446c88d1d9a10fc77d488d8886112476444dd9b02351a0cdc19b08aa0d7c1b383d90ac215a42e4816d02de06ea0cdc5730ac2) (ReplayFast.packedGroup 6 0x15cc2b480ef09791e7e61384cf041a3a14148907e8b8318cc00c801b1d12181c1af856906ce158432c81d30be23a3499085c90e4e1bfc2e083d9264d133e0158a431b29116e08484cf0e4a08347428291099e042422d8e810062189e9f58ea2899f3a24613820d1d0a0a4402e81090c0e01fc1af85611d1a11941f188390012365400c802b0c4e02147018e9b0f3e3a8c32c8631108e4c842e0867f08f6133a075c0eb097920e6613814b041a3a14148805d02da05cc521849f0192091c1308e3d010a1e7497d940b26810a462198e88841b0a441068e8d08923a22106c291084a083403b8dbf07ca052c6488e5900b6042461381d31d36368c14087e30f5e20e49da8d94907350644b28e808faf1cc413082268523083403b8dbf07ca052c6488e5900b6042461382911d1a11540e98e9b210e368c6ca87e7148620e2148c20d00f61f5a106c3e5029632440848c2702e205cc004802728323a044b2820d05211f5e0aa8e14880311ec6d442919d1a1e8c3eb420d9cb20d9c1b6930d1106115475183231c2a0bfc4e3414b801a0024025820d1d0225940068009008e08346f180491c7a0424613829102963682148c20d05223a140068009005204246138e59061e3a6c84880ef1b7d0c3e31a800d00120dc41b38875096e0a4a148c00d0012011c1068de3009238f4613810900ba056473e814b1cb2042c318887504de07020a5c21b061e052a106c00d0012011c014810906e20d9c2008a150c6e0a444b38d990532083410d8d8b1b5a05640068009008e00a483f8e069b5b41fc75e4d99801a351e07780088523309c0848a150c6e15a42b9800d001221d414884010979285650a8401001a0024613810906e20d9c6a3863110ea364e07382929a8f0034004804b1cc23994216802920fe39da596c36725e1285602d8401001a00240148c270212259c50a863110ea09bc59681c11dee18b484241c18c5e0702596cc27080204244b38a150c62004430380130cb20034004875906be15849904a158052016c042879b10464d1481a936b1de5079e31881e692cf0034004804b09bb1374216843f1dc5137676284331d91100600680090212309c2b985690c6a1374200845503ce03bc260440180b618d40248047009600a40068c27111a10044b38ddd010a307c3ce879b048e4b444119147206a11ec3d08e0692cf012c446805b009200a461380850f3a1e6c9688823206a259c81e83f31c923c6423d8c1f048e1e824b3c049184e172c30281f51caa09bc43ac0110026181c1af85610cb21a7471887598cfe031434044dd984e04243ac887509ba11440ad8db092c7181483e4451801a18d40098c2706e20d9c22844dd821200340048759184e011c43a863500260dc41b38df902be379c228c21b09ba114243ac635001a15cc2b4845503ce1cc46da84c08eb304240068009008e3c722e8c1410a3d10066f6815b1b5a3b32084c07f184e042420084251066374c2008109184e10944198ed1087e3bfa200c4010ba239bc3ac8eeb10ea18bc4b3487588021744737805b021221d4768803100fe309c4b180851c9a1e74309862504c207b4968822f05ae0b646ff826d1e491d6620085d11cde016c0848e9110ea3b440188c2702da05cc3ac800d00ee258c6e680851c9a1e743cd826125a2208c06493e108f6517a3acc3e5080204240b881730eb239340e18049004d1d6608485d1080239bc02d88751da200c4042879d25f64b44302896307ea074402381111bfd1746200810902de17441f28c91008e37fc0ac87591d6a016472b47598802042443a8ed10ba20f9464880491c9a18140238dff00fa00c4042879d25a24bec3ac83f48ba321d47688031184e05b40b98eeb00ba285472682610092032423d85d0942b017443a8ed112c6011c6ff860500ba00c404281590f3a3ad4968826d1fd63c943978f1092c721d47688605006205b40b98085183e1e7412392d12306032243acc270adf18440258df088030424613816d02e610042b78029006200bc5968d468adf10042b7810912c6285443a83e51922012c764496392c610042b78a1510eb39a402d8e89096e3724a368874942b100450a4963821215bc1f28c91008e10046fa856f021217dc20089630f3a4b4497d83f500fa0f9464880490bee1d624b1c08512c612dc50acf070d563a224b1c0571b91100636184008eb336e44b14401821228543ac804b0092011c71e8e810802378c0778dbf00ae02143ce92d125f636e41fa4759821228543ac856f07ca32446cc8c270f3a4b443618dd08eb315bc1f28c91142a04240b681730192091c6c987590fb64e9c6ccc08500b6015c0778dbc9b27309c0b9816d019209843618e3c942b042461386c3148515be0848c27154619646cc856f005200c401786c31429308e9e18e4a942b364c613456f8ade5154771456f9b8615bc3ce808500ba015c0778dc68adf309c2b9816d0ad215842b7817325a24bec7118c23267e11ec064824704c21d64a2a8a149c47309c3088df1893e10126e1cc270cb202dc05c8049008e012c0b78e390f3a021402e805b00b237c47328e2302b2370c7554e39984e4bec71c8ded1c8617e40e886830592183c76e4e39a5f64b442fb83f528aa37c47228db9822207426cccc271d0a017452180850f3a4b4497d8db91b32374623d849f1d12)) (q (ReplayFast.packedGroup 6 0x16e41e680f89c4f04940cb4e2386fe0df45534e1f8b5e225a0a4c70902921d5a70ac6e912cd381e37581dd05d5380e20a84649bff4ab4990487f83960b9a3b6c6f127b103e643f80f90ed937d620a84be891f0fb42474df1839236b26f6c4892421378e1cb81e30dd60b9a6eec5af283d1c6638493c4860719ac11a8256818f031c38c427f86aa09fc1814dd382e20abc9534dd18d361daa6e6c64d0dd61ce212ec11704b9372686e8dc78fde1f026e1c115022e009a43fd14910fe01d41874d4d8a86353207cc0f910fe01e40d2485b808e216a6dfc36b06ba0b9a6deccdd025a2d3a6dcc2b10da11bee37d826c9b6b0b9c174804d03d136c615886e3263536b615780269b531bac39a47198b2a063a389c7190e25368e2398475048936861d583a7169d36561d48d949b3b04c42824d99a27a0a426cac3a7189d363e09a81929aa7354c1764d8b86ee4ad411f85f095c70f9c5714d7da53a0f4a6bcc01d028d35c62da87649acb4b7462e476d8b720f343b646978d2e17c2389c7130be1198e11f86629abb0f141bb4d59826a186e2d1819687f30fe430d4d558be21c0c103831a9aa70dac13547038e061c342f84d518b5e13026a6c4150a41352e2ca918c8faf109c44945cf8b521f5a2a5c0610b9d11f62a5847c859b0e0c166456b886215aa5d7c42b175d20d623888348f1f166c3c741db8bea076a648c3852059307e1cb90d490b301cc42c4b3180b645fa588c06127c12a8e1c48932948716a4a0f4a158b5245822e0c39b0b8113761c684dc899f16d42674a0d8b1a4d1a437c06910dd103e31a840e84db00ec13649c780da4e0241cc04f27550c262db883885a7184c184420d85a608324cfc61503cd261e1f28c9092cf165ca06489780fa225a4b2c051270d255e1e0932f26161da2499c589287124c62c49189287124be97f883304c522e62c18899821e0e340be488d83f64e0a43ac5ab2545211e3a2938d08e21a5403d85750a26108a41cc3c901da069241ad457094513f609f84fc905f4cb40cb482d86ca0d6413247d7898215742e447a38b4604b40cb479f87664ada3c7c52925551b361e18b108c4f16e41e687688b831ba43aa4573872e407c17344dd8b1605fa267c6950e0a1d92254c5ab08b71c1c3b24451809e458a20cc67d2649100634785f0869f1c14a07430f879a4fca179c355074e0f4c141c2f305050c26024826103d90c1e24b849b0ae90a46184834f060d083607e86cc83cf013c20241d380da4c0a0a5c5430e75042e03d84a880ab309c2b9837102e215a41b3817300aa074c10688b91ab235b40a58d4b1ad2079c1488d6507ca50646b0843b080235541498275061e10644c3810b004d106602a81d3041a0a446b281e71172309ca0c836702960dc420082931ab2352c6aa8275061e1e8c6b083e51ada05c40b98d4d09c6263c20c8026861f15cc2b4830f098110060e98055041a35b46b481e71172309c1488d652832358421d83e51922116c0238d531a9a1e4c2288d5c8523052c4ab41e7841a01540f3414b80aa08340a541d383a6083610680711b09074e02a820d03a611540f3c2911ae1074e02a8d591172309c0f38d7103a6354c130882f1b39074e02a88b901de0154613820d03ce35c46ac88b90ae615a46a581d3105e13020e9c8831aa2017c61388331ac200f430283e5048e02dc9a08c910fa6355441193e1206a18b46bc8d7d03a64c320f3c0551172309c4198dd300aa22e41068c27080235c407785730ad2133c0f384c0899f352c6ac83e50ae60dc40b8856906ce05cc6488d55052609d44c3802703a61302200c055052335a43618d58841b24bc02a88391171070603481c0829703bc45c410981e6089a075c03d0c0a4d0202bc17102e624c4499802680ab309c02a805701d601fc0a5807501ea1094084414b884a0024084c83309b903ae613810900aa015c77384250c0e01fc0a5863101d620bc32987d70011052e551805782960424613857306e215a41b383e51922015c00480770526042e14884c080af03bc02a8425184e20cc1f2814b1922042431a83710ad20d9c149899f0cb20a4434e888d261a1da202ac0551072042a02ac10b01de0f940a58c9100aa016c02b8dbc80ab0f940a5820d02e605c402a80271b1e042c0848c27283210043628ec88803070c0848c2728320f940a58c91041a00c4042879d0f364b444118401099e11ec8a383f3141a20b2267c14b07ca32440848c2703860d9c1b882930c6a0834303807f02da05cc064867f048e20d460f8a0d0ca224c2200c16d02e638ec2678401183d01560858109184e50641f2814b192208341b8836700aa01ec03b82930522170431282210c4e00c4042879b10461b1459846279c3e054c7534291803218d41f28607052117062e086b11d922cc4018946c8b8305b40b98e551db200bc60f8085048e1e7406492d12299133e71d8e61005e45048a3410b829608340858009099e015400d8ee3192201ec03b8e270f1e054c75744cf801201fc44c84ce8523196434e82910be1133e004810b041a042461380eb0d623bca22dc2170c49042e08584071071042e00484070212309c08580eb8032006c30386590c6217c407582918ad20d9c99840eb8ae615a4075869c841b0424613820d1d0a0a4422d84cf0f3e3a6c42380090b82189a423c20d1073) (q (ReplayFast.packedGroup 6 0x1ef49d447f39e2a1dbc6718c71186e0d5634685a502d60aa41d98741053e510411a88ab0f921fca15fd30d07760de41ae839507260e440d682bf03f6364a15fc2bf060732cc3b78cb0857f0afc1818eeb053e39ba181cc71053e30da15fd4651de63c541aa8d45161230e4639866b0b163b8c11a8c910f761f043e286d90fde229418182bf0e990d563b785a5160e31c461b868d046a0d549d447f38fe61d84a1f828486ab0edc3a087bb0f7a0d5436c547d85525102a3dc6070c1e1cd2637cc41166a313ca348c6ea1ab0aa489e8c309b7b43546de544987625122a3cc607257551de1e093c4866f0cdc19e82b888170cec0fd840b0d9951d630b86eea8e7184c0f652fda5fa3032a38c3291681381e1a08e069fd70f340b6874507423faaa37c3cd1cae0a6c0a3546d8d663ed2948c3a7252151ae33c86e70ea93f8e0b78745256a3f8aa34c2a9227b0ec489e546582d205ac54240c7873a031aa31cb1702562ed2a2fc6d31d2d4e0e0869382a8bb1c3c0a1545b872a4afe1dd92bea8b30aa474b52b787924adaa2bc04d04c550fe17f819690ef06fc43b81f291432284a1f5451a8a23402a2ac70109aa146aa28c111059d513e1388300a69318fc9a4544b82224ff21aac8ab0fe61d843788354a8931f2c4048e44a88f0ec41dc8ce4a88308d41c1878a9c8b0aa41948e44a87f0e1c3a6543d8baa184c781488d867622323dcc7b9059d50ee19482cea873150c96054318182063aa0ec7ed0f160afc12b535da57619649ae5419846a0e2c39f87ed0f160af41814f0b873e3c2aa07c3271af950361cf8376a8171df45e153f386760c6a948c32725214fc613e86d8a7d7184c33f4e97870a3a5c8cd4dff879a1d140b792b51bfe4b4a9f0d3f919214f7e19483049bff19cc6ff53cd87224b0a401c38502d21ff440186d90f2e153464853c385521f0a9dbc385231b04348c68c90a5870f041f85293870a466c96192928d134e5434453ad89b21b42456c3b320ce1bdc09888aca7570f24076942ea753466c1c2810d254a34e2833c5a120cd09fe13f8760a70f1054235538382222bea20cc39f08314dee0e181c504514afe19c83d886ab0d5415392be9d2f044c74b535d8baa1a729a8c3a7075a33929a1c12d02c54cfe988834ea6631ddc584532d8eee34ba988c593262108ce40286d9060208cc0f78292a6530e543ab53118cee1b9c3a940338b264c943ab86710cee00ca986c3bb066e0f62943c6350be1371e3bb8cb284ab0e0c12a4933a50e371c499530b85521f0c4994eef9dde313c1d98c72a607194411753018762201494d8301032607bc06582928e330f1c38c4f379e6e1efa97ec235189d19861938ce485170a2c330424984921b6212ac7bb0f821b643f78254a57f0c6c0f7828484ab0d5415e8254a56f201436c8233061203b4092829303de0c023dcc7b910054a9e1318613254d4aae189829285670acc1bb52a7808607aa951c60d04cd4a763698736a5234a44412529382264f32948d43107a5466e1c28585022605f26acc3b11ab146665d38329176940b61e4902ca32b1ef40be4dbb80a236ea8c6c7bf10020b2a89ec1350b460c1489e8196a30720043e54e97a5860b3a451c8a30f2e324236fc58b071a3a5c26e46db954e3b3461545cd8dbe173436d46978d221a5a8bfcf810d7e3e12372c39b00261b948bbc2e9009a0b9a788cf110ea9453e2d283b9032d2e261dc8b88a29b1f1442b4e399c722f0a8a3c5b901da1a6e238869b0981439e1d383d2a1bf14cc68350dd8c1a182417550d5826204ac5bd50918c1e1a02843c241275142168e9914f04a63fca83ed13d0601419e37b87609aab0ab437586e31aa91a4e34986990be140f62ef8680a05f04ec09b8026a05b03b4184902d00f20a4a816c2990526407e31e93f49fdf0e6c91c4661813a19827f5d2b50b2e05b49388dff0cb21daa7f1c593264a19c46ff425d8b2a0e6412e4fdf89ae15d279cc7cb1e6f1edc0b14f35898212fc23b90669c930f147244a2f945e28cc013487f8da621fa797cb3518e6390c6274f2b878e4a42792c2e50c2e0ba2790c4770d0d3c7603d81469abb0ab46ae4ea38b4614b47514f198b0e19a43a64f15a6522e02788c2e70c2636d2783c53907da13a42aa848a9e0708a4118806f25d53bfe6e3825a9df7184c95d4ef78b660692779c7410e7e3512777c3af076e3392775c76f18710a0e3e487cd0f161fd41414e978f8a3a5a773c3c107b13b8e1da83b717053b760b487c284b31f043f78258905f134c2d1882e9d5f1a3c7574ed99e6a0592766c5851d993b562c28ed186fe3b36087817c9bff1d0c313876b0b7218e46ff4ec99fc60f62762c10f27f93af620293190096098a75cc3bd07b139961cb81e11cc93ad6009802502353ace31e869c8e2716d497887690d1e1c4a757c6950dc93aae1c692a49d4f135438086e31b713a8e269882e9d3f10ac7d34e9ba536390a74bc8a50e993a467c4874b1f0d3a1603681409d03105473ec5af097539ee1b582629cef046c17244018b6a133c20092f09ce71dbc5354e6f8ede31ca168c2d106ed39b640287ba9cd3067404f4e65807e098a730c1e30ae5396603793f49caf1c243134e5587d613aa726c52d25553926387813f0639391609583049c87169499a4e3d8b2a4d1a71cc32b176938c69b286dc81f3) (ReplayFast.packedGroup 6 0x49d493c9247244a19b416183ed01d652569b285cc8a6b193c326871f0c0e524ca4a853517c152660bd949790aa170a29ad49317d215e45e88535099a1bc43ba8bed07821c2414d8bb717ca166c6cec4d30b8621a44288d9ca92b1c9450a45358a6a2f82a49c3950ea93dbe2bc859b1ede4ff2a48ceab27f2065aa47cc9127f21e8aa46c3cb0ecd51ae3248462a85b0e140be407580ea230a99fd33f097d4bf697e84450872476a9d6c39f28d5363e1d88d8ea10f0e14a1640e981d2421a15bc2b727590dc61b880550cca0d7c134548b805e0012423c5b5108d04ce02f8132a86b192ca1a4931871224c2a44c53b0a6e33aa730c6091cc1521e28794189dc716bc7715481a9020322a42cf9b087a3ef2a41c2e722de0b92a40c01d023551fe1c4817ea8e30d6418e54659546302aa31c59d0b3e166c5bf543f8c2a1012a1ec3ab0f4550e62b38571098150962d7851ca83301ec21153a98c8617c299fcd5108454c067c5842b1f194bf68f0842d23d54a9690a842d244148c62ea8422a41b0e240be51af86c60d64173519981fe046a8c1c1c3230546562cb875aa317159c2b884ba9abb11149234d5382de3572062c0c51aa612928c1c1c704c9370e2bd857919e931ae1cc8dc31be231aa8abc66500a94526127824d202d435697f83fd263a185417550bf8c121834173509b8afa15e4681507d8a6e2bfa833c5370a6233fa826c5371a094106886923105fe46ba81bc57f0af615e45774d5380a2354a7fcc3b518a53cee79d8fb509123e6263ec55918f93f8e1cc8df105d20b9c0e18dc29ef7452428d4eef83863bba05cc0b9004d3cbe2ee85eb0d0d3c562be857f0af62bd26c5c3971b153bce2be857f0af22bf26f6cded24513bbe0e282269dd7497c93984391f613b8ea1284ba9d7b18441fe4e6f86c60d641764dad86fe0df41c08aa89b271f1c0cb4d53872e012c0278d529af3108c2f084da99bb15f42bd8cfa99574ad46d6837698fb157425d4c6f9ff2094c8ab4c6b831e009c2ad8104988327547c1815921412d3e87d8f83029a42824ead1cf1ef6056c84d45018b36140200ac0151af124ce2ad86d091570ed40b58d928fe70f347f14259815219b412c8aa286ab133c2da83550ce24c8a3f8c5a52536229c3f881970ec20a14092918a8db70eb41d58b8286ab00cc99f83590ed1029e054866d1265028e0518ba70146029c2da81ad07820d543b4829b0de2466436d47c387ae43ca36dcb17176a51a45f14699876a1e8a1aac719014d0afe4b3920d24e108ce3078682814f06cc05380a3174d029e0518beb014e028c54940a78d3206b4051823307222ed41548b17070a46640868e430f924a6c3de80a7254a2fa2119c0a30d322ed415481ad162e511c1c2874128ca46641aa9463057e0ef40738233072a029a1aacb17171e2e5c1aa8bb48d33516c05182bf857e2faa344c2070d320a5a15fc76f17d10aae1548385021a390c8c182ca8147028c96e85b507824cbc3b4868f035a06cc155832507b20e541c882bf137626dc5a08c4119623014795829f0cd631f409582ef069e43fc181c64f28790afe1e0832507b20e441ca94651e560a6c15f83030652313a181c3b50652338c6068cdd053e50643e487a2857f51c45a742ab835a028c2da83c10ed24b741558b4118823cac63e812b06860bbc96190f307220a7c60242ab835a028c2da83c10ed24b7438c86f107820d0c14d82ef258636f41c890f318de0a7c60690d5164d028e1a180a2814f1eec3fe82aa81470afc0d681b306060e541ec8365074a0ef40518cb315822d0463e8c410b4a390c095868d0f921f2c3e787bd0f6e22bc833876119561bc4a1c8ca5023a32540878ecd0b0a14e41c4817b02c6301405082f9083251ac1348c9d1d7a19cc1f690bf1d664252051c39507b20ef41d281ad0366028c5848b8318e633940868329055204ac053829f18721064697858919221eec94d8805206e064a053d09b0d1243ca051c1ad03660e541ec83bd074a0d943e180a308321fcc36d80a68fe73cbc5598c670f920e14086858923291b6e1ca83d9074a1a3415483951c8604ac19487c90f9622b43de87ff0f6e202472286f105562c04a1c938315f62ba429c816285570e140868c91059e15dc12ac6d30ead029e0d681b3072a0f641d283bd06ca1f0c05184190b4a2b3c6278cd1021a1a34a35858919b2047475e8c910f764a6c45387a30ec233743789439199213241f690b881471694a3280a3014e1eec067d29b2669029e05383551566466c63540a7954e0e1436d40a38b4a1d0456789d513b24bf46278c0d070a0434346829f19b204748cd909b0f76095494d88a70fe21b6405180a717121d8414282ab019e16b49b647c38e8251945428b4f166a0e1408682a906521a343e1829f164e10645b7858919224edc3dd81cb0db2098c132827304e203bc33990411d6641323e1c11d21350c0e18181b3035a22ac1ac837906ba0e443e180e7052607bc3f98d4516122e0c672810d055204ac19492a526021eea3f9c76f19c62e041d982a902560ca483e8e428f873bcca328eef0fe635145848c7319ca30e408682a9046a1f0c95248ab9de651941ec83a5077a22ac6a28b09170631cc6728387021a0aa40958329254a1eec6c9d29b100a1b640c9827d060122ae78a876f0b4a2c1c67193350f92)))) (q (q (ReplayFast.packedGroup 6 0x3b942158eca8c53109481c41f383e63ba42238ee483e710d42188efc83a7074c0f8c5710ace07320e9c2231d2a0854738821f03a607c40788e711d6e38cc17b836f06d20c641b9829328720f943a487470abe070c31d85fb0be23c04769861322be3c7c2418c4a83a7088c10a8e7103a61f8c3d781f301e2373c03080f3276a36aa0f9c2231d2a085473881f184ee1bf20e9c223042a39c410f8eb7000210944098f2905f218b474a8b1103e6373c13b84b71e450006111800103a607c477641d38002088c0e9821502ee39c20f8c0010446074c411821f1d6e08547388e950df238cc3a387450c52373c13a8061162207c49b6861d05e2218479446298446085410f80011d2a0f940e988231d6e39c43a4857106ea159c2af81c3096e3c8c314827703e6312417c93491e5131267918e950c261a9478f46f980ca1be417b90351dda07c437ec6fd1e45218628c871c87df39ac0348ee48003085410f81d30d82208c1b4836f1cb639fc311889f1c2e218443d92d107de0c6c75282f926da4f9c0308e871b820004433c50f2741000674780011d060b8e30c85228003000402192ed277e379475082e326f10fbe73f886110f64b449a287490ae20dd42b3855f0386219c747936b1d0e0f9431f93490bf6184c30b8e831d163a641f78ea090cf4d149d7936b1d0d218631181c310c1074e10f82150446070c43c81d31d2a396c73f862310c3392c75088611d4a219c3908e8e90cf188c7258ea10e92035c74188670c7221de74e86a91d1521863118e4b1d42191c2fb8e830bf64ecc7478e8b2842195e3548e870c763a720e9c827043e085411186c11d6e39c40e98eed27ba195a3f2c7490e8e070c2fd85f11da6185c1368f268caf088c10a86c11ce2209c0e98eed0382088c79481d31dda0854738821f1d6e1d243a3836106d21d140e182771e4618e4a3394051e0238cc178871d07e2144478985fb1da6118c0cd85f10c26185c78f83ef1e4d17ee3a4874703860f8c30c85f087df17ec270848307dd074e1118215043e1d242b883750ace157c0e183e527163b4c0e98f2926924ebc2f986130c2e3c4c78f8f2709c20fbc20dc4831e01074e1118215043e4e2c76983db07ca39c475b87490e8e0da41b781c30de218b417c831b083617c42f986130c2e3c7c793826d0d8e380432b8f2303a61bf613a84b71b9d074e73882f90c5a01c40f987e510c21bf427a944d03a6115c71981571e25195e13b865710ed106e73882f906e60da431d82951e4609dc624841b08ae313478984fb02ba38cc0e98e00a7170f947388eb70e920dcc2b8874706ea159c1b4855f06de070c30c8453269217c4794831b0c760be414a8f2304ee31229b3c6ab1db54d9635b8e4b1e614aae3618e6aa4df1b0c78452399dda3b4c2168d72a45f17dc2fa8ede90e318bc588887101d53fa61278fe8a4470cfc75c52198bee10ac9c551ef8c6218f411546fb8c46191a162c2c50df522ae1d5837b05520f4c455881ca2070dac95550d9821e3cdc7664fc98736163c91c4f7187821da23edc12b266a0ca479c47a980da4f921b6c36d06ce0c623d3c035049a03343d387a90b961f6c81847a7962203343d387e297cb18bc9b34bcfa43a10a490843f797ca2f3c1fb864f0c16181c30687270e3e3dc486c8fc9248210bc9254fc98852488c8c0926f23da0f447e4876f0a662f1c3838bc0a1b33dc45f28bcf0c16181c30687270e3e1ae435d949323ba10a48a9922f23dd3dc62e683f70c9e182c303864d0e4e18cc258870f0e0e39647b888132432436490b911f05ee46e286cc6b90d7647727b8cbcf17ca10ec319864f0b9a12c43878e590e0e193440983f70c0e1834393871f1ee21aeca49921923420bdc88190d9245f1d2c7e45219975a1ddc5dc4f71979e2f9421d864d10262f9430387272452055c8954be58c0e1c945f286b90d8a47fa2e6c60b0c0e1c942e68f7124aa1ae49234f718e4a1c9c3268607179e17349178f710d723ec4216925f10263de60a991269ee33efc216926b1026054c89945cd979e0fdc327860b0c0e183432687270e3e1c947bc8f710b9a10ec7dc80051f1e3f2601e84e1058652548a145cd8e3e1c9c2f9864d0c1a182c32783f7179e1c943038f790b9a3dc435c8f989ee31124221815f242117362e6844302be485a2e6cf951f923dc47cf84e1058600f42e6936503a13de6a4d92191f2a3e7c3b7877d08522f1c7d6870910262eb4a228f6905ee3de290cc44302be4862a4dc6690ef61df45de8a151785524e8e986b923994a2e0209032a45f48bc35c9224979f0fdc327864d17764a2c32786070c9a1c7c5e887530b1e1e045e7528b87ee193c326877d1775486690c874b242d3b261ac835b1026225c18c4be5a3e21aec93a4ba78ac61722297c38f235e0f621fbc64f0c0e1934392852f17ca28541fb453587223b221fbc7250e3e1c9c326860d0c0e182c327852f17ca17cca49847b0a6a4a2c5d383f6a5174a2c35d9200974f1b5c3b7877b17d62e9c965c3c1071e0f621fbc74b232648bc01e914325960fda5f2c1b917ca19a4a49877b179e132493a54938ede1dec5e78beb0e0e14cc5f14be58ef62f5a29ad2570e964952297c71f0c0e193c305860d0c9a1c9c39285350372524c5e88be9293614bc5f28707293b1dd45f6549ba9262f645e884c9000a) (ReplayFast.packedGroup 6 0x164016802b042e00046b38eed08963b9202cc059005a3b9402c8e8b038600ac206861300b2085c78086b71e09026695e826c80b30264015802d0386016430b840d04263ab40a98e2502b21f746f94059813200ac10982170386080c0e08643081a17ec2f981df03ba066c35a8ed31c6600c424180592885066e9bc851103360dd435e8e831d4a3a846f286c7058914469bc87af06eb1ad475b41c1840619940e08099005a00ac10982171d5a3bb4743936510f64b440a98e2502b237cc1ba8ec7006245921bac5710abe4c649ea84a684070264016802b04260dcc2b881c306ea0f8c02886190bf6103410082031d5a054c71281591be64ce407d92e727aa4c1c7348fe286eb0dd40e080990056084c288861303be077475d8ed71d323cc49b2887b25a209b40a98e0526f238da288c375005a00ac0e1840d08371b0c743440d8e921d1c1f293a886eb00b401582170e921d1c0e18eed1e3e0f9432186130be107060158217038200b43a4857106ea159c2af81c3081a1b0c30f8e871d4a3a641f2861326911036016802b042e1d1c74a8eed1e3e1ac41f2861310623c8a0e0c6bd0d6a3a5204cc02d0056085c00087490e8e070c6b98d5b1ace0f9432185f10c261adc6bb402d800200b404c8d6a833714440e040998056085c000802d1ae61b0c6ad402d8056085c016841b0056085c0168e950e921d1c0cd83e30c324d7c04c419b8056085c01682131d6e01742038ed30062066c3cd934500ba4da4206862b09ea3ca40e08628833700ac10b819a805b00ac3a48747005a0f8c30c935f03b60b8e0828e8a83b71b0c3548e9c805b00ac109802d0d8239fa016c05d175e00b476f815902a637bc3ee8e2083831d1c3a28641062e1c72016c4390c420174611402b8056396c955802c805700ac0008d5b00b600b2042cd6b088e35ba02dc6c31ad500ae016802b010a10e402d9312810b00ac3f393a7005a02142fd81c10d86195a0e0ce8b1dca18ec082c6ab1e110216042844b088a3b2a042c64705c500ae02d802d0056112c21c8e8b1fce40d47848ee5096e372a015c105010a00b401581db10fa4e9c323805b005a00ac0e08879206a3f9c76d8dc5096e05dc763464780621eaa0edd22f0df50706311805b1d0617dc4458646810b1d1c3a182d928e900ae01681050bf60704015863b10ed00ae0158e87112a3a8430c87470e860b64377402b8bf6016c43c934500563a7431d90e11d0d00ae5988dc110fa4e9c02d8085005603bc6cb41c180b600b481a926f005a17ec02d81050c7207048aa91970f3a1f9435b81db10ca219c16986c31b49219e3618f0490cb18643a4874305b207547988db7093e1a1a3f2c02d00b6224c0e0479d8d863c3a0e0c5fb0c761b0c772402d820a088473880011ae600b471981c104f23b4c39c8eed083710cc7804279913e35ca0e0c221000235cc02d8e950e921d1c0e181c11da600c4042879d0f364b4441190351e4609e477683e50c7617c42f9861307e6106c78f427990ca055479487291e25070674a85fb0e723bb443282791e5100b6082833b0682088473880011ae63a540168ed30062219c44f87ab07ca00046b9805b0e921d1c0e1879d0f364b4441190351e4618ec2f887e503be070244fc43f1e01219e6b98ed31ce23bb491c8bfe84f318e404cc6af1e4500b673887391dda016c74a802d1b563c04219919704f21e6c6e7934517ca13d49d0402d8e723bb402883e303863a54780843304f2373c0398099004e03ec700802d28051ce62fd863b1e463a543588f00820b0004082822e83834de4700419b8002021421290392471041632581c30c1a218439c81c100021d243a383690e861d141b785fb0be2066c7338867020a1c9418d8ef905f2227a433cc491d0d066e0cd842d0e861d143288a230ede289a0cdc8671dc23a0c1b083690e4a19441ec81050335219e4338e62913f27843b789e68e731ce40e08001038635cc306864b0bf621843a487470be2227c6bf8c4b0e4a0412625cd5b18930d841b4865107b2066a44fcd5710cf0da41b786f105f20c6c3a289e70e861dbc4f048618e921d1c1f292868fc7112c76547af82be05646fe41c183823aa42fd87390c963ada0e0c001045e00046af87af1d5a10b472f8e7f038218c43f141c19cfe397c0e087e3901a3afa0e0c7490e8a1a7413781c08f5f1d243a381c307ca1ce475b860d250d1ce60008645045d1bf624483f28df310f46b5462982a638ca0f9c50d0e39074e81c8d62820b04146b78ee9085a3b3a082c1051ac610dc76341058852110c6b340018002074c082862903e618fc2fd86fd1d9e10f477e41f383e618a621293af0df10b8e3608e82820b074c00084250df20b8c00084250ace15b403881050a3e51342d6c0f12871041617181d30002087c10a807107ca010c1b9857106de15b40e180f301e2027c01380f7020a18a42d68ee11cc63a0c6cf8dc50c3e20422d6c3db087a38a47358eb11b4a372c032889f037e00dc04a85ac8c53186441c42e38002109410f821506d20dbc036862910260c6c171850f10ce5134a1c42e385c60004212862910260f940e9821f04461d243a381c30e72185c2f8863b0f5e110474786ab1e351ebe9b38e828dfb11042238eca85c70b8c314c1d30c52000237cd0390df118a631486f98df210c421e8ec68df3)) (q (ReplayFast.packedGroup 6 0x40188dbb05b23c3473580590bea1bec43c9039089e05dc772406780923c02031c6c727a64dc436e4049809207c401884530381016e0ba81ba8093012401885fb00b6074c7768e870c621ac477a405b8092106c01885fb0c76076a024c4070e9200c41f187470c32019c01885fb0092356c02d86b11ae618c46bd40498092016400080af0d861ac406b8f2d1cf21894728806281af00c42fd8059000218c478f8e710c4a39446d540af809200c42fd861d0002016474c862521ca365a031cd97101a36ca016c031005a17ea024c0310bf61ad435e86a31d2a18c474e402d805a0122018c03101ae00b403180af0d7a3a52057c0af01af0794018802d03d23c7a018c0311d0e018c0ef86bd01ae3bc20f4c0630d863a620f2c1df01ad02be35a806280d74efc95e933a80c71d243a181df00c600c4772802d015e3c0201dc0e7097900c601881df0e921d0c01d93eb1dad0126318918a807700c476586bd1d0500c60ef805900021d243a381c3006200ec3068049090601ac5e4404980761834018804903be016400081c303ca1cac3968efd02ba3ac20f2c7490e8e1d0c786840d09ce01ac3348be0807700c402481df00021d0c01d861703ca1ad478684e717c219a45ea41e59e023c9c24184e717a900ee01885fd009200ec0ef83dd00b200043a487470e861d140e181e51e02120c5ec894512822f6c1f986670be2209c351861d10463c8c3c2935f0c7239c479486f327cd079601886b5006202be35b8e8a813315141ec826c8063077c3a487430062018e9f58f04806301240ef840700b200043a48747038600c403186170132138c5e5894706e902663a487430cfe3c5a031c0490062077c2038059000207a403184e71796119423180d703c900c602481df015e02640f480630c02139c06b8f1f03ca00c20f4c10700020d842af80a1090a063c5ea810f151d026602480af00b215ac90c809900c502be02c800106c20da43a187450e5e1cac0f4856b04f23aec0578e9884f30164000836106d21d0c3a286251b3602bc6cb41e980b200041b083690e861d1475b80af1d29019e9af918a80c7000479886251b6d00c602c800100ce18946bb805d006245049eb40498092077c02c806303d235ac02e803104f2369414a8f01110e486214ac00127763c3402c87490e8e070c30682951e0a1224035840c852b18343a487430cfd01ae4a2806a84f300049dd8f0d0e920dcc3a383690e86070c3128f051d1609e4306874b12a217c431b86311cd60a547848277173110363a1874b17a109e635b8f0083d3018c0248e8b03be035c00093bb009a01641b9836103d23c0481480f304d107a67828f0d0c0218849b2887b25a207a40798da483d300dc37e40d78e921d0c9f540af87b20f4413685451775018e00080492776077c3a4874301ae120c24280630c1a02bc33f81e58c1a016400087490e8e070c7988e9903ca17c431b86311cea203479641e5927e251c23084e11e2d02be02680012052183402c87490e8e070c03386251aee00c483f8f2d0c6217c401280bb0235019e30687490e8619fc6d74063890a120c0f2806300ce02bc6d58d4900ba1f5c90c40af8002189475d8d7702a64f5471b406780021ea40334063890612140f2804d080e119c13c80632672019e0798d8d00ce2ebc6d54063890a00049dd804d015e176c0f480bb01e236ac6c18063175d09e6026800103d6184c0798dae83cb000410182d70c2607946d780bb0239035e06b81df0e8a00045ed874317b201645e485450ee22f5a057c3730ae202247f180af01e2027a06bc00103be251402c8bc9080e1d243a381c308c61834035404983be101c02c80011bee035c5e4804917aa09e46fe846509c24c7c706427980021d0c5ec805917921d143978e0d0dae2e842a2833f04d9035e0008483090a38143128d888093077c6fb840d01ae37f4024872b0d7e3802024cdf7080e016400087490e8e0d843a1836f03863834174827903d6004c02180490be2353c2338d89128618c4704440d80020d843a1836f0c26185c7928e051c1a120c5ea8bd90dae2e8206bc40700b200041b0874306de070c29380d70c2e18347928e0d08c609e206bc527080e1d243a385670ada035c28d8e0f09ee25245e68375a8d617c206bc0d709f20dd46ed862f231e378206bc527080e1d243a385670ada103428e918f1bc214445f28e01107621f406b45118e921d1c31985f1128e1c7c2708e0c881b25245e685f10c66118a1bac7470e8a13d427c8ddb231e37840349369280a20ec178887d0e3a035c3198e0084db4e3c13642c5a59a170a13ccbd117961b5c5cf426d978e2f0c3b88bc4840701348a841f39a461df4679406b8c9217c202cc42500d607cc97f8059040610cc2168eca840735ac2138d6280b301ac21281f325fe01646b38ec7087e3b920f9c4252072077e00085710abe128c31284a083374d3c6b584391dc901ae0cd806b0ace01642b884bc833710940008b9480b3109402c819b038300049d1405980b200b40e08ed303a700b439c41c18896016421290391d95066e02c842503a5016602c843d088a109400093a31ad500ae18c802a80b30004016889f1ae610949d1402d83861834430402b8e8e1d1431f81f280030004015821700b200b432185fb033609e422286f88337358c3f18ed2805b) (q (ReplayFast.packedGroup 6 0x1e9c096878f135e39144e847a793a639144da479d871e25fa3cdd3350f46274a3c2c78114091ce63c089048dfb15fc2bc88da8df710e47cc46f38e4a189a343c3cf037518a6766810f1db118861e6829a8c2f0ed44c0446982221f6a19ec5c310aa421a174c7c70b850b8e1da948e831704340b141778d3a12fa057d19b21ae13b2010d43d025a3ce2009c17711ca00840d989ff1c2a004a010c17711ca29943be846880270e842cb80af0bd2176c012801b0026008408f86dd031e28bc05d89710d060a8c33690a482ef062c0bb89ff0eee29ac3be8a6502ea0ba417186e907360cf40a489da867b05dc4ff877d14ca0cac1d3877714d60dfc0578fef0aee05f43de881f07a60a8496e899685d305dc4ff877714d61df4532817502ee27fc057802500360ba40dd83cd1cae51bc14d89db20da04c452b42e986560cb44ed89bb055a19ba0c5c17702ea25341748729067a062c535433d82ee1ddc4ff42e987ca0f8c0f88a1d0ca2185a0bbc17701450b8e0128013023105de1c7894d067a3ae41718a6b129a0cf41c78175015e0094009899702ee4c341ec89db035a0d8c48f85a502565244532811b0cdd0b8e171894c839b0f0414d419b825641b20c5c627037502be1748469015e165c3be8a64815f05b40c58645020e0f941f383e307d2292408889bb0732063c0798467143a02bc0cd94150a8d062e0c589bb022229220c5c18b020e0f941f3862111ca0e64079818f0ab207320c5c18b05d31884472418b820e292408889bb07321b74174894d0de6165c0c585e90bb618a433f81ce8c5328cc2f485db07c618a43438f411f3e12147da46f3820e292408889bb07321b7451982e90bd2176c1f1818f036602ec4ff89710d060a8c37946dd8b2a02f40c74469836627fa174ca49129a11a40a68159022226ec36e86fb022226ec1cc81070a8e0d04174836312ce0a6c16c46fb822226ec0a6815907ca0f8c36e8a1d0e560d0495246dd804a006c2a1865106821b72234c3e507c607c450e865108d11be61d0818e8de73e047be84831f0d1b7e19887e88dbb443c0d381428cfb164c7f7466f8dd20e6c1744667a60210e4222920e8caf0f9c1f1867d017e4b22323c74302da165c956462b87760c62314ca650cde25c2312c34103aa0baa310c10f1491065606581948c3f043ca4c4617811e11a2300c58f111115b62d481f10bd2178c1f283e707c612f40ef80e70d3a172c0dc80f108ca15b22fec589291d17ee2b485c88b97163c8b4456d94461df44f6451d8b221722288c5a70a3913e68f6915304a63fd220dc24d0ada20da152c36504c507c60f883e5054a17ec214844108764982152c51103e202bc1528429087613e4111841b0c0a0f948f3821d237603c407990590bfa4032152c4f90b960f8c1f282a5015e476c10e91b101e203cc82788112005172e1f183e5054a02bc8ed821d2362088c20d85110b960f941f180f101e6413c80185fd84ea09342b69030854b07c405783e3085e13e410e91b30c5e07c41f1842f015e13e48ee821d2366088c20d83e30a2202bc07880f320a2401413a8b11049a1fe4152451183e202bc1f285110852110421d926109f208948f383d1243914460f880af09f217ec1f283e3044a14441e891db085e47722fdc3e507c617ec91f8447247517ee21a842f249114461f283e3179e10bc90744e58b1e102e2d385c883e307c41f1840b248e1b14272440b87c607c427c80af08160894288822308361394213821d237e00f43028025002617ec14f886f0fc24bec4b181d126ea431a2fdc8710beb03c482e4511a426109c91241f1815e0f9427c81f1237a087493483e30a2248f22b5c0f3201d07c61f283e3247a15ac8be80af24be07c48f4432f901e0cba0f8c0f303e21214807456d8ff60a922b5c3e507c648f427c80af044649a4288c43d24bd13e605784250036004c04844e5a3e2109c8ef441b87ca0f8c9778004881b093480d440b8816491c2159272881710c4213925284db1e0413643f3825604c448c43ef864a4a721bac5b10ae90b8e19e92ca85b30a547398a64852b1dd43bd8a7084f3039c205426d8eea282a101c5930ead02be05783e507c6080c7cd8fa9084e3ec2101c3e507c6080c219843f2479080e1f283e3248e10b492f41df8b522b8a057c0af07ca0f8c0ef41f181e603c480787a720b507a62228e9e83cb03cc80341df83be3e5c2178f9883bf10ec2148fa6815f110c05741db855a0e5c8bc41d3871e488a0e7c1d504cd0706422848a82ef0ed40d6891e820b1efc42684ea81af1d142d592ac819b1b4c33280a10dbd02be1f283e3089210dc91d406781e6404c002824d23e1018e2ea85df0d050176088810d152101665d1810f151500be02e802f0fa901261268035090e073c99e80cc8063163c994402d80a200044c38fcc80031d1c3a4805900620f8c30c85fb0092019c77e80011d623a2c0168f0100c64d7c082406380c6148c0af8d6a80c739ac77294210d563c3c31c8f088003019c0248efd000200c46dd82bb0bf6186402c82d904063c346fb84e51d1600b478085f5020a18ec31e86391dca0fbc0318f0e81331c2c28d406780ce00c4000836106d21d0c3a280992071019e024803100ce02bc3a483e30e8e18649af82e280cf00c42fd80af0c6e019a057c049015e1cc478040af8092) (ReplayFast.packedGroup 6 0x378417b8dda940b0ca44ff8a1d1189274e0088019004605bc0b689ff0232274c0a08a05141623dc462812b1bae287608789ac9417008c00c816f13a605040e281c3141639747208e191bce0bfc1648ec31d821c846d34a0b838a070c50582c11c220bdc71d4a0b9bbe0bdc6eb4a058046274c008816d13fe04641b388c9133a04346f3832d07b2270a4e9c36702de071400c80230392274a4ffc011004607240e18e7693db07240e1929f1339279e0b6874307424ad24f0c77312a5276e3bc877314c1274e18c89d1a8ba0c6a4e2c9bd065a28024ddc2a927bd26d61939468935f0c9ca2c49a583f64c224cbc07300f6223a0b9c17102e6009c6a3942e8fd31fa47b1910b02b241ca3f4c7e91ea2054c85647e9829e05347c7429985321fa414949818b5e10549c649798b3e15fc29d833c92e31cfc2c1881692af1624087817b07da1f043df8845109a12342aa84ea92a3160478347178f5e1da2388c7170e2217c24a6c5a91293147c4a3c55b0b9124ae196892a92274ff448987a2928b150c4a1c4152849191e38386e1120a24fa00dc23b00360a4c959864704c525061f6848a927f16c43b242338b2e49c44b3888b046524ae1d589259e72065a48fc5ab0b1e1da43d792f0815f161408980ae923304b47514913909a1f2a482c6950d1e17c247fc8ff0ede1ddc5e248ff97da1df45e348ef85f60bdc8d448e5a20a0be487448db8b6a4cca468c7570ab215843b492b5069d22d6a1492ce912b225444fc7810ef62f1244ad40b17d1224e3748f1091170e7c78593ad25a619cc2f847af8c724b4c32c87ae910f1c2443a487d8c62422a43dc6590c7617c2061c3fb0186128a43cc4d30b36140a43bc36f0e860d8400082e50ddd21be2cf8d930b85219e2da84770d1e1302432c04b0ade10140c6c6150eb5004e009818c90ab004c7f1483b8026362a419c0131be120c60098c6a9057004c655435580260d52407c013205d00ce0098032901b004c6aa469380261a4a34bc0130d2d1fee0098eae8ff3004c79a440180261002389c0130e250d3e009834e8fd3004c418470380261c0a3f2c01312ad1bb600986ec8fc7004c8b947dd802651823ebc01328691f56009936e892b004c24a47af80264c822f8c0130be1009e009802688b716c422d47a7a5f64e6a3c2c04507fd0826415831d04111ce639c866b0cd2300239ccc9f0cda301a37ec6070cfd0dce00083731c7e365c1298e988caf01bc10e93e48b9b18dc10e8e58810b0214225844d1df90dce00083730b9a394a1b9c24f049a36ba136c00106e60d84131883304d917361288d9082f7043c0bd44c5883a13121aec36b06ba0b9205cc6330b9a194a02ec013016602e202cc05d00b115b6833856c8c8f004c30988308bdb003c9c944898bda12248098483200d12262438489248d17b693a901b090a49522e9c0e3037515b6680852d1a0d0f9e29b8c2e837b06f4302803d0ba5077e426884281af4a6ca1e401b84760a62009c01b0026077c2b685c70b8a2cb406b41df8c8e004e00d81df00261e121f2c10f24190ba61e492e285b31c3c3d740698b561d92009c01b252a0b642f6801300d2195c3ba83e5035a1ce451e892b28b615ec52989e70a6e0ba499a43e580360f941f384bb0b6a17b400984cb05b217b400980690eea195c51e429587760a521f9c3c107e51b7e05d82628bd30e2476642958662438a034c06905290fc61dc87a287c70e541f842d985b2006c1f283e30246006c1f280ef097d176e129824d23e90b662f485db0d0617b400d83e50dbe004c03482d88dbf31f49e4426d86e609b230fc43108963e5a2f6c01b03bd11f6269810f08fa20622f1c33f0dd214ba2b4cfd1090a41ba25cc5970943047c0c743379afa50f2185d227242210ac90e41f1a3e6477421591e681db0e3c36f40258a6e187a00dc01b002601a4012401b804a07c42d583e707ca12f400d80ef0b8e002406b403b817e4bd2012c0250bc617a434e80ed0bb60f941f383e301ce223c25e84a3094216bc2d480a1017a02fc009868100761dd44958a5f12f223bc1c4817f0f764a6c6ac81bb28b6279a01dc6fd002500962f185e90d3a0f941f380250b5200ea136c00104c9009616c85e90bc61e9c2d48013097215a42ac869d04da1d0c2f485e30bb6009400d85ed077a0e549e4868304760ddc1ec829306160cdc9fa47a78bc617a434e83e707ca00ea3c2c26d0025029e1c480a68e7316742cf892a87e70e541ec40ed87ca0f9c2db80ed097907c62b680130eea0fcc0f8464780d2004a0f8c56d002607c40348a2687e715b4009806907c60f94231856d002617a42f1869d05b209b407383bd072a0f644478e3487d3056483a406980d20f3414d80691cae01a41e685b9004a006c0a380e5034901a6012801b00d21e9c38c814107d216d439c859f07e61f243de86470f022692323d0870f021e1432388d08f8f15fc19e47af86764fa23d5c37f21b10fa61f283e90b621c1c29247a780d21e9c3c2c77b0f091e9e034879b8b76185e70a81ba87e74cd43cd83ab138901a600d85e3004a0f0414d81430e324b7497585b51ee20f941f18617123223fc29883f30ef624943238913116a3ad4087906f20ea41c4834872500d22ebc83b4617a5ba1c643d383b10c2d1e9e2cf85b51ee21bc41e0829b0f361f2c40487950f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ac5278383055205ac11a8fcb0152044c3dd8d870db1059e01180110242092447b899d13522314054816728fd09263a083830492242c48788fb11ea22c47e582a9046a3b72124c3830e8205ac12488d7131e27345148235261509260b583830e82070c124897d1392232411a8fcb0152044c3dd8fdd1fa509260b583830e82070c15488a3117e26248cd811301521eec7e982491fa9228e154816b0e82510426ec7c91c8505ce02b83bb07820efc4ba895911e6256c4b488bb2336059e74d87ba80af015c0b9834302ce000c3a18745129e0f5e4a98771129505ce02b836107b1059e02b836112fd025e26e897280af00440e380190392007c02b839513ce0ddc02a80090cca4c940644057812e015c0e3801903920f5c0b3409780ae05cc04b8973071e000c26ec77b12d9025e02b809702e50e4e335866d146905ce0e380190392059e6c28376812f0e4c1c788a30006025c9bd86510cd626f449588e680af015c1eb8eef012d015e00881c7003207241bb83d9001205cc050816702da05bc008801906860ce419f88f1116e253c4968057126e24d41c4873f09ba08d41da93c29147015445192b491bb45ac8e9824d2001228e04b8393071e0de41eb89070da6000c4d388a311ba239a451d37b0ca224ac2c588a30e99241e48385eb0bba000c3408915134f26f43bd89b69257298450f81ad099a25e449049158022008c0e18119021a42c486982c32119241e47381b911bb1dec4704097929e0e4c45b858b071e24d41eb81ad037223c44a58c910b3e1eec94d9335012e24da412c1c703920e448c1915706ed18ae0e281c92835025e0e28019004607241dd89d1012d174637b913c812f07140e4862a800706d40018907000606d446b810d1359000e0da81b9035e025c46b81b5037206bc04b8003135a27c40d7890f14960eac0d787730b16523c51f80190046169c2a085c90ab6293c44387070ba1025e00180230022046404b88cd08df1df44734097838a00640118097134223dc1bf8ed507561eec3de929b103e11bc4ce814102562814721906903260f4c4df827525ba25ea237c003137a221c3b989be812f17742f780030dde0e148cd87bb0f7a1e5c94d8805103e11bc36b89c5140224841d5943d07a629642a080970e1e1cdc19d894e812f24841d5838502d2071400c80230282277409582a9104a3764834819306ae18b404b805288df17742f780030dde0064011846f028241ec46e812b135e240246ec00313861df44ee446f910e11bc3feca010ede281a237c32d21660cec163c9e1129d000e30085270a82151416387fd0032179421185dd0022100c011811f000601fc0da890705ed000e29387fd0032179421185dd0022100c2f7802309b6047c2c78743038606d42e281b9035e050c48382f701e603c400180090aea11bc46e81690b0a24544d889a111ee134c76a85a3025a1eec6ec8818922b16141c2919b0c521efc19682c3109a4ff44fa48dd918a237446682fd1161241e087811111891ff64d38a17022206e40d789e9120e0bf6196802085ef0bdc17e90c3087e42da17ec42d086642e217bcf4f1e9a109c7a842c78c02150416381af121d0b1e51f89ad0a4e168c09681b50372235c4f8810d125509fe29c83ed04fb134427542718a7218a20d1c325133a066c1ca8a048337274c4ff819b04e226840d192b50e8a1d0c13f89be834709f40cd89ff04e2268446282f70046004408c83cd137e1d041e4897b074e0dfc0b481c5033e068c4d6810f1daa424c83690230f760bf49f8427f8ee626f213ec9ff0336231417b80230022046400c827c84e327fc0cd88c505ee008c008811913a6071c00c81c904e20ddc1df827d828223dc0958a1d20d909c61388743137a1d1450589be84e30064011814111ee04ac70e419b85ee008c00889ff0232274c0cd827d119a09c495a87450e8623ac473877103722382138c2a9038a006401181c3074a0efc1de83c1028222c445f88eb02d604ac721874120da43ac86d87c9058e1e2c13890f284fb066c17b802313a6071c00c81c904fa0ddc3bb88eb079a0f2c0a088b1117e04ac70d82a1115509f63a2874311d61dcc473419b838e274c0e48023002227fc08c82f7021a37ac1bb81c521260e140b482a90032066c13f827d028241b4095813105fe249c511891484fb0e940e290931bd20f241e681a31336408c13e82750f16284213fc27f077e0f34503427f8032008c0a0906d0256249c1e0890083370434011801113fe046417b81c713a607246f58377074a37a41c2816905521ddc13f819b25263aac3dd929b0db2390c48781c5144e424a13fc2f7004600444ff8119021a37a40e29093038e274c0e48deb06ee1ddc1d2838502d20aa43fe86d30eae15dc2c78c910f764a6c45388050db2390c13f8a27877e0f240d1898304fa408a13fc3a5038a424c00c80230282240448d906d077a167417f827f11e91ff61c2810d05520b3c74b87fd13e24a6c1df8e43121d066e00c802314020efc0a0819b1241288e38390b485ef008c4ff89d300320bdc0a08a05077e4ad43a18745140a0ca44df89bd141706c43b889b6940b0ca419589a085ef008c00889ff0232274c0e281c70392281417b8377074a0ca419589a1077a0efc1e0897b11ee26fc09585a51c8641a43e782f9115e41ac13b876085ef) (ReplayFast.packedGroup 6 0x18ae1e1880c8bdf16bc3fc42ab86520aaa2f2c37b2521004600886e48a97181c73044dd873e37fa25cc3c70e2511be2d887110ed10f962d883d5872a0f041d6c717265d0e8e37894768393071c0e4874507820dda1c9c74328190dce1e5837686af0e7436f42e18e421d92056c341000500d601a80ad26810b364128056858f0eaca078d58853b1e043ba8a0683ef105445a41739f92000a09fc37f0b1205f206bc1c903860e5c172401f81ae15040b980d70b4e11bc00881c3003e000c4ff8359072e1df409f897322c228d40648f2f015207dc4ee832b200224c41278fe083ef07140e4870f063505ce0b981f6827f0eac1d683a7124229b409f89dc83ef035c2d380190046000c19a81af028225220b9c0d700060d0438382c681af1df406b41678e521c8417540d781ae000a057c4d3015d035e52c817308de07dc1cb816712420a7416680d70f750b3651a858906fe071c0e1817f0142098a14ec1f7072e071c0e180bf04c50a0619989a483ef05cc4b982a314b200640118887028e2774195813121e60d044a741738eee05ca0bbc1af0285025e2ee81c50bde070c04b817703ee0d04396822b01e61bbc1d083e484f7167c99a4249853a0f4a0fbc1770da6025c192805706820cec0fb88cd1342270ca2c89f083ef015c0bb809706821c8c00181bb0c4e07140e1872d0456023c03f832503ee09ec12486290f0214e450c427b812e0d0400187811489059e0b78166849323843bc88ea827f0f140e281c9027e1c6a0d0c28104f646820bbc09700ae0d0419d8003034225744d089c313f60e0c15482491202069c4668169210e1e5c9d58983046a0ebc1ab874102ee281a124c9fb032206ec4b3824883ef0dec1be89588343015c04b8341000606840dd89670f02068e3be8a608343025c1a0800302ee1e040cdc77714cd05de0e280190046070ca378627061e1c9c078822a82cf1d141e692b48243165c37c4097a6f619447778057038a071c0e180f1012e059c0908293079246bc1e580030376259c3fe89db02e71df45364167a6f63bbc3288097003203cc00480f100ae17ac2f285dd038a071c0b3919f1fe6473482280950a9647540bb86810d06164c3ab835905263fbc34e800302e505de35c91d282e717ac2ee86810d06259c2c98847061e06ea0b3d37b1dde194404b80f100ae17ac2ee81c50392059c340868312ce164c3ab8fef06b2000c0bb831903764fcc3878ec903424e320b3d37b1dde194404b80570022006401181c3003e059c0b9817710aa046c1754177940a0f520b9d37b0e4a3bbc07885eb0bca07140e493f30c560c7c1e3888302ed059e9bd8eef0ca2025c07880f300ae1cdc0b3895d03361c243bb897482cf4dec32885dd0022100c39b937b0ca217ac2f281c70392070c252816707261704300875512ce05cc0dd8e570d9a3924764817682e70b340d14167a416456c8f191f523fe10ec0fb409781e203cc02b85eb0bba071400881c70392070c395871f02e6025c4ff86e905c20d64340840305260c6c252812102ce066c1c990a522b6478c8fa91ff08761e4a0cdc95d0656256a0b3c1c3239e42148e591cd0876258204bc0190012015c2f585e5038a072400181bb0c4e4eac090869d012e1d0c0cd83590ea20c6c0b38373059a1a848e942cd940a0b321b9c1c312b2068c84241678046004408c81c323aa059c0d1419b8bd617949d5869d0046004408c81c70392070c1bb83c5033626744be89e30d1a059a04bc5eb2756015c09085dd0d020e8c04b80190012071c0e481c3210a0dcc5028377078a0f564ce82cd865a270a0b9c0f101e6015c2f585dd038a071c00c80230392070c0da81a702e60d641d0839905260c6c340812102820b344ce895b13860cb4842417382e60f941ea809687cb004401184b887ab015c2f585dd03861a046a5839311ba269c4e2832d0ef627ea0b9c0570bd617740e481c305ca1ba48b786811a96025c0b989fb04931dec500417387260a8c8f191f523fe1e043be843b1a3d048609089550546260a090c29f0542257202bc057077604841ac833f049205ca166c2cd07aa239487943d585fe23bc8cf42cda3b223bc882417380ae04841dd83c113c60aec1ac833f13da27743b889d7036e27fa090c057077e05cc1de88f511e6048447b83bb11e2008c00c8141053e0efc1dd88fb065207141ea919f26f643cc8eb82ff0e3e47620b9c17300ae0f041dd89e306b20f54124c1b3033505ce0908057077a05cc4aa83bb077a25f44bd874102d60efc00c8023028204ac12487c9229d09261dd83bd12fa0ca41548383074a1ffc3c582cd07aa43ca0b9c2490f7a015c1dd84dd00061ef40d98173136e23848cd8a4482e71ef43a0816b00ae0e940b983e528fa26b21f2c57911460f9446244dd933a27348cd81b31191092602b83bb000613743ba89d682cf457485382c123a9048602b83bd07760f041df83a50242059c4b98a6d137a24844ee88a31331059e0b38057077a0eec1e083a50e7e09240b5859f116226fc4ba89e313360e1c11a82a90f161f2499a48b18ee2059a124c16700ae0f041df8771124d059e0018057077a0eec1e083bf074a25b4533891b13ae264c45189b682431b4c4b38011003e015c1ac87570b2603242bb802302420ef41dd83c1077e0e940b98167137e278c493899b1472)) (q (ReplayFast.packedGroup 6 0x40aa43dc16902d61f9646781ad11651d8e1f083dd0ec506de0da81b7117a1f9446a887b14551f9645e81b50b1a228c3f288bb148221ec45b48a3917a06bc0da88a2917b06dc45e801f0b1a283c29c8a2a917b22f42d385270b9122f629381b7003e28545078533145922de45d88de9147228c45948b18b4a2062440c3ff07fa003491847b1910213aa0dbc777036d07063698716836f06d40db847b0f6222dc0e08527003e21ec50941c19162163c0db88b708f61ec429383ab099222ec0e085411fde26ca45dc5a3101e4caca1e48b1803e1df445848b791da22dc15082a31182461445e48b7836e11ec3d888b70efa23a245bc5ab0b1e3fbc7958541118e232c14e88de836f06bc0db81b5116506de0db81af0efa248c00f890909923f2444388f911fa0e9c0e047b18efa1ddc45b8a3711aa28ec2c785ab1f92221c4d589cb064e0aa43d88a2d05360d643ab945f14551ec614e89b505421bc43d8898a916f1ddc1d5801f116e29bc4768a2509923f240e089c0916f007c2e588b1916228820e0c58907b60f7c64888b50f821aec0e048b586fe0cb48c48c909163293429c88b6803f007c45a41b7835e1ddc494401f836e007c0d788b10b961df449148b791d221ec52648b5836e007c0d789290a8a22242c78773124522c600f81b5116606dc29388a390f624422f2c1310bc9222e2c785c890f70f6c1f088798b0a043c0828ed48faf0ab472447638fae214c28141b78372007c0d78902803f007c2c7885a827f16941dc87a30a5a21ea00fc763003e151409f81b710f206e43be89f690f31cfc0b583e107be168c096886114a223642c5881910621eec1d88887111521862d1816b07c20f7c296897110f106de39f8591036e17242cc85ab14a229745048583025a0eac418401f8ec6151409f873f02d60f841ef85a510c204b4520858310321eec45c801f11bd21862d283b90a8a04fc39f886110611d8e2a2813f0e7e169c2e4855b0aee1054a1281250ec60ee42d288308ec715143b185a70b92105444780cb0ab6509409292cf0b2204fc52888ed11721c3c3dd89e525360ec40c947638b4e1724237c415111e156c967855d1d021a3c3b180f108de380c305846a9117232c45c89ce906305ac1f083df0aae1f440cb413f8a8a20c452d85a70b92156c2ae858d0b22293451b88e9021e06e450183ab027e1eec4538e81259e21dc34586f114de16943b048318a8a22242d18577149a14b4407883110a521ee3e58795101d21e6429880e90ef1c1c96748618aee222242dc545111121561f083dd026a140c42b87d11ab1211e08784ea892b168c40788570fa20e8424a83a50f4520c62d1880f10ae1f440b587d706a61e8a407c3e107ba04b42814549871e4d8a277c4ef0a9213ca3fdc18328ae047a3fcc635097d1f962a0840a8fc7324473689ba8faf0f7c1f088168f5f163c39787290eae0d643ef475180ee2242388c58f0eb51c0e56f876f15c1176e8a485da8ae701c4112845927c9152e32581d52532152c2b9823f0dc6015a1d6c3c1072a164c1d644f789f613dc88446ed8dda34843bd8d228ddb1dd43b78d1e8d2f06bc5b542d58b520b52349c0f1097d0ace159810d02222b92159cabb021e324a0e8c2c91c62074210ac2150565191e307865b00ad000e00187508037000c00d43ad80060eb21eac00307a90f9600183e488df000c237420580060812315c00310f517c600189048bdf000c38845eb80061eba2eec003111508ce00182328973000c32344958006247a02ec00300b9004e00180128803000c43043d7800620c21aac00306a90d3e001880e8067000c01942cd800618aa163c0030d2507260018696838f000c3fd41c5800617ba0e1c0030801068e00184b88337000c1a7417380061c0a084c0030fc9035e00186ec815b000c3f1409780061f5a032c0030929015e00185f0804f000c013402380ca4fda00fc591111100660a8815b1eb5000e001801f012e071c0e180570032098c1cf81a28033015c011800301de00640cd4057803e07140e187f906860422011c01f012e071c0e18356800705cc00f80970bd617740e380230386000c056929901ae4abc42d867e803f007c3a1805712720b341e081b912a61dd44a5405783920b1c02b41c9836a015e3c0894a803f253c02b8939003e1dfc0da894a803f015c49c894f003e1dfc4a54057929e071c0e18057072209943328055039206e41eb47f9838e070ca1b8056858f05cc00f40198032008c3fc81ba853b0dec163419b853a066c4fd47f186fe462476a41a38fe2068c4fd482581523724551480d812a00d23fec0bd1c791fe6a37830e8fe31dec3c08a008f2f14242ba479387920e4a3a8c39500651c6e117804304510c4e18a831306ed002e02f80950015104630686350821195e03e8656826704cc3e944ed8b0a044c276471787424652389c6090c0e1d4a15ac00f001a051a159c04320650816407830880370f0c11d8293040a1d0c1cf801b0fc605c4159401b873e1d0c1e1823b06e20ad400d46f9882a50ca377d0af029a3e422edc5db1fed18ae19a862a8dcb1d1c43b46df8a5221e2061c595018505ee2c2817a8bf715842fd41e9887a07a2366c3632205195e0008fda88c3118432b46a184324a2a331c6750cc51a061db87f086930e0ca0e4283875e0a0a179c34905e5) (q (ReplayFast.packedGroup 6 0xf741e082c50efe29041d181131fde170419f86e91b6215642c981090c2628b49d682eb099625ac08380a9027d0e8e42f801e858b11bc00f877b0a6213a41d6801f058a132c1d1892310aa1c644ef43a38e320d54486885513950b161ee83ad07460b121eec4e9075a27dc481885d07ba27da274c3ad003e189c37881ad13ee280c2748763058913a600f84cb06aa27ba1eec531003d0b160d1801f0afe0f841ee82c50a010eb600f81a30b36167c3bf84e9122e27dc1e683ad11b64b740e18a2d13224eb4053896a89d3073445e446f8f02007a209c46f0ead044e52089b3003e068c8cd81130f7e21341f241c78e161c0402b401f803e071c534857d003e104c52342958e1e0a52249c1a302d20f841ef88a28827068c00f8585038e29a43a084130f7606b448e85a5077222e44188a630256516c4ec4413803e071c53487e50825071e00f8779003e071c52a8493123a168c523852d10a9124e00f849314c6189c37f83cd03460d540e192dd14624eb44ca80a712dd071e38385b1003e1da449f836306b20f041e589fd132a071c00f849314c61d5c2ad85930da228c43aa81a3003e124c5318665104a25bc33c85f0838f007c52381a30e0e16c43b483c113fa4cdc4ec893f0926298c36989af038e26e2249c01f09d2068c2c5873f02d2007c1f083df039a29540d6891d0b46205c3e4801f039a295438c8492882706b448e41df882a11c473e41a3803e16fc0d18a4703be14b452a40c38b2a030a0efc5bf003e104c531886114d21dcc0ef4861803e16fc2098a63039a13a63be89fc8827007c2df88e30e86165c20981a3148e14e450d852d14aa030e0b684710b5e2604061857501ba038426b8026892735644ec4413882616fc00f8a3109d2247452388e30346149c24987e5101e29a23f2c16b07c20f7c3a088b0892749c433289670da60f6c1f083df107e212424984f10142041c09044e9803e16fc274418f873a02ec0c747798e32276237cc5b301ae06922dfc5bf034614dc46c45bf83461f942df853b0a6e284c42f859d0e82149c3bc8847035224441dc8831024a04ac37c89ce90bf14dc2988a40908f14dc4f947e583461f9429b8a508fcb068c3bd88470fc9215e22d92710c76214e1d0845b0066196411948478a4e203e2da85970e8605b41aa896724e2133c38b86e10dce191c2f884b90aea1d9426d871f002e03fc09080ef01e611b499f47e594de293429487810efd1f4629b853114a20734520476393ee14a44f943e587b60f842bc84ea8347068c3ba81a30ec60f923b8c20100ad1d8e00f81b30afb1ddc4fe43d58b2e0f520d1c3e50346007c2be87630ee21dfc3bd8a55039a27f23bfca5b039a280a3b8c01f0efa1e0453147638346007c53483e50afa29bc0d9877f141115f62be8763036628223b1c01f0f0229a22bec01f0afa12543c08a54892b259c24a92708afb259c938860f097206cc4fb44958c1e12e21f2c1a311be007c47183e107be125447483e511aa15ec2be88cf039a23b443d87e50e8216742ab87d128b6390c465457d803e1e0447143e5803e238c2c9857d119e0f943ba88ec8afb007c471877906aa23b2209c01f0826291c2c08a30882715e42bd8a2a836f0f6c1f083df0af21ec20d1c1b7025a068c09881250825068e0d181b7025a15f21a9ca4d0ee229420dbc1a306a606da179c2f306090d4e1a988d90afb069c48843ad8b720eb21a9c3dd07c2166c28188570fa205ac45d819706a61d8c2bd857d229e27cc5288a2b149a1fce2da83ac87ab16d41ea41b7803e238c00f81b7034e24720dbc01f117606da38bc3a10b2e2194090804f133e10143088716891b1cbc3ab41a38346007c246891d09d3069c47144dd80e248c429141a38346168424683e107ba137442885010a061bdc09284e90826069c3bc8902882722cc46585b701ca104a274c3cf03661f9226ec57907b60f8442484e90da61de43b887e512ce248c0d68a02834712340d188ed003e238c2bc859b091a22cc1ed83e107ba189c378850110a61e54425886d09d6170c08888c7092a23a41cd87f30996235224ac01f0ef6238a0d1c1a3092a137400f877b123913763bd801f0efa06a44fe44959246007c53181a90f02280a0d1c4950346069c49441a38af2166c1ed83e107ba259c9388feb0da6183c274884910a2140c09881a311f9125600f8a691fd62472246c01f07c20f7c0b588bb0b4604b440788570f2a1f440cb835310be15e40efc8e3036f06cc4fe401f8372007a09fc3db07c20f7c0ef401f891a211c0db89f7003e27ac29583db07c204fc46781690b0a043c2758849109e4a6c3e28495141222e42f4817d1406257c1a3858f09ba1e8c481449587c20f7c3a085a1103104fe2468847036e27dc00f89eb0a5606ac481813f10c2282424a8a0290bb203c42b87d10f460ed496e8984891b06e40db89f283bf160424681df09d5211e2a081b9036e217450485cb140628544f781b5119e162445b801f13d60f6c1f083df0cd2122c42189f3109a211a45ec621120522de0dc81b70b4e22dc8b089ee916f06e40db801f099227aa42ec1b7003e06e44f58a1513de13240dc81b7142a27bc3a083db07c20f7c0da81af119e240c0b485890b4a217440c88450f76122c2468aa319221994050895f1346073c49d48478a72211a451ceab0b16) (ReplayFast.packedGroup 6 0xe9499b833d025621bc29b85618ef6340a19ec77b198105963bd8b5e822705940898775076a167c67e857b067a259c9388d050da6199429b886f0b860494095886b19862104425870f12a23534679433d8b5e2b84826859f10de0cf4092812b191e330c1cd86e91fde0ab419a870f0ab6158418e8735235e45dc44286570a49167682685c289db16bc20a8df5285217ac292449595463072089c165076a4cdc6e1811319720f6c67a4113876a125414d8359266e044c2ad875709731b9c25c4113924e167c43785c3025621ac3de8113126d0596097816504731dd45b04165825e2d5c2bd85b1266e2d1c383845b05360d645ac853722ce259c93888571c2a1c5c36988531676018c3188111065202ec3da847902ca150c397807f0cce2d52097c12f0c42236a097c781025e18840dec77518c100962bd8024825f04bc0d38621124624cc053892e825f069c07284fd0c42248c6e18933127205a41d7892d127e24ec194833d210e0aa40868385276e153c2a9859d0f761efc36c8d05109a08dc11c90d909da13ac09781290daa0fb40de8cf30c3a239a49fc5c11d4e3fbc1fc841d111d24ee3ba8c8e92731dd46614937a8ca2b1a49ac5371a791be61e680b7016203bc37c402581520092499c77515c124be3ba8c1c925b14dc495c7751a0924a60878c86924f149c43b948892471dd467e49218cd230ea48fd1af123b3a9c375805684d700fc135462ba6fe18aa470cdad11c24e4248ad2db122a509248dc68b1be90d76021804106ba399248bc6af213d245696d8f7a8f6b1ed43db884b10da47242e148e7882a393c4734265a5fe24bc13248e7882a16bc6fa89092852239a488c6590c621a72487c60f05d9128699a8c5288f3148428d939509410ae600781d705710dd63a2837481af20f409c86f908f2035a486c6072545242e0ea835d255d242620a888e920f08ac8f792ea920b1dec64f4903a3e247cc22091dc8ddb16ec37640998ab6156404c446388c611ac022943e92031deca4e48fd988227540af815d1e91226e2ea889a91f73e0c0ab8f5a8d6f4ddc352927d0d564a12352c6a50d6e49fa47cc17125f123de799826691eb196c6a848f383aa36fc95746678cce4a92478c77b19cd23be8b192e091db1dec3ba8d3c91d711ac23283f7080923a68638fb1029a449a473c65f0d3923963ba8b1a8ceb156c33a903b0a35238e134861304c51e663cc83d291c30e1c1c28ade91bf0aa4086943a91bb11342208f9887b714dc1ed411385360d8c22d87070225236e3c087750ef63442089d3ad0226068a46bccbb19720fb465b466f8dd2235c33748d988c6011423548d7a2ee4ce246ad3952671078e0f185f0919f0fe42e048cd8c7e18cc23548cb8de2189a464ccb51a7a466c58548c799d62b548cd8c828f2708ec3c948c5895a142a460c1711fbd22fe23884bb106a17c245ec46b08ca182c20243738e8a08ec1b948bb8b2e1c2c2ee42b9857217849fa47d7866a1f5a33ac55b1fd9129e33d867500ad11462518451094d22de176872305c920ee6f1883a85a3000416846fba82607a437d923a81af04f406b87d5013d12862ad84d7094122ce324864d00ad22c620e870b0a4109ae0208120847f08fc13540c189aa1b4205ac0b50181228e2bc857b1a5121ee3ba88738ef62e12432c017001a047a430c16d04761fec07e839290bf1dd469b485da5360dec40e832d07a521562c488b4908f196c2604843802e108a418d3ad0335198e33180568183030401341c98742259c98880330dc20722382d3ad0bba3c2c0e4c1c90e0a5232412d2dd18b520662cb81a28dff1bfc0e447e58222058a3e8c1031e391b3e367810309b50fe633c867300ad06de3c083f8821316d40db876907ee19ec37581088f1b17649f7478b8eea2c123c4c77517cd1e0e07f930685e70eac195812b03261f343e5929b0fea202440e82f283871dfc3e9401f8386100a005c01f001506f600f81bc8eff007c3c14779803e1e323b1c01f0f111c0600f88728b7f1dcc69645bd941a458c97a457d87224afa2abc10d021e328a280c53912ad09f6238915f0aea0fac13e44e9876204ac249c10f2921122e2c6854522d111be1968ba487f31dd468543e58eea30d21f0c77516fd0f7e3bd8d4287bb4fe484343db825621ba1d6c7c90f961e2c404944e87474eb41a9c5b5036d0b16a2493348387003c26d41b78ed21bfc0e14147820201e40a341a3899e177209fc0e509f904260f183f8803f042409f801f06a6068c00f857f02d20f841ef81b70e82167440c88490a6e0b120dbc13f0212068c53781b7109e1f1445c41b7821204fc537873f034606dc0878492836f007c0d185bd058904fe09f8109036e1efc3e2884d075a294400f87d107450eb60d1801f0afe05a41f083df0e8216742ab41b78212007c0db877514a106de09f81090346007c2bf83db07be466c0db89c10b820cfc7f786e90cca164c51d8aa312ee4eb433984cb0916210c42683a30a4e14a439b81c714b90e8e0d1801f058b043c1f241b7803e14dc0d1801f0b3a05a43a081b6827f0424237801f14121d042ce81a3003e05a44f9813f036f043c0db413f908e007a084c46f003e068c3bd810909ea073414d845b0e0e1dfc1b183cb130a133c1aa89ef014e257c9d685dd022712e449985f08213007c3bd846f0346)))) (q (q (ReplayFast.packedGroup 6 0x16ec3da81b310f602641ef812d0a62518c4af84a1099615ec2e1886f077217e2250c87b0b761ed4076812d0a62132c2bd85c310de21ac1dc87bd094225724afc87b01320f7c096853128c615ec26585bb0f6a0e444ad887a92bb1dec585495b90de0e9495f879d022721bc1dc811287bf1dd41ef4957826204b45a349538dee246223ec84d02d211f24a8c2d301e91af635e8b28929f1b5ca25493d821e32a2089c5c310de044c1d88ad2926f4cd47fc87a285170ccc8b642458516091400a830e924f039c0fd94068aaf155c55f811115f1153e2bd88690a9e4a6c541827b1599248e1cb87450dd217049d6867311a123c63bd8ab4869b05a42698ecd02f6043c1a648ab9606324465648618142120449b47e59aa60cd432e92f31b7d0d36275834d127918e608886388d9b14c49a1411390d61ef46488113168915463bd8cde8a9f21ac455854e81331e0404c4139865a1b3204cc09927fe04e42a889228d9b0cac63c4551835a02641de8139039a1dd45b989550f3a516c6508d29119e33521f3caef0a6e253a09cc4cb027104f631087b482731b341f380990af616ec0d392dd0f6a04e433387750f0219b424a8ae11a0a1f040548551004904e61e480e31dee04f409c84fd047602b406b839f25be40b2366c1ad07cd0e4e19487e485733bdc09c813d015a13f40b7839f0726098c15c80d68ccf1dd43c08c1c8b3b1dd4478419583f64fa418d8125032a1b321f3c09927fe0f9c33382390b3e1e042bd859c8ccf199c1f3886910d64a6c11c87810b3e4cd449c85bb0f6a49c433289670dc21b9c369884b1082026443080630d06191c32c89510996249a4a8cb8901963542493c927129324bc5e34945873a08ec05d88e2926f4974090492f867607ec047930290c30e843a183c302da02ec95488610241249e682895119e5199e1f3916684731e0411c459d89961dd42ce4495892a2b821f3c1b307cd11a60738df487cf02641de877b039a1e742348667072a516c1f3877515110f9e2bd877516f2132c1f346678eea2e12234c3bd0f3a07342cf86671212516c3ba907d15a62b142348afe92131dd458546678b3e0ef43ce81cd0af62424a2d87750cce0ec46408cdb09962522484c59f077a1e740e68775196a132c84389790f8e1eec376852725364cd4673870f2582240246cc46915a5233e2cf8952915721a4435929b0f7a4cd46488aa317f521ce434886b25361ef499a8c9118fd215e6488aa3180d0f9e29b83e68a9f1ef42a7470b82560ec44ab45f990d221ac94d87bd266a22aa2a7cc9115462c72250cc9115463022089c86910d64a6c3de93351922320204cc113039a02620cbc57b0b3e170c434886b25361ef499a8926813302640cb877518d1065e04c81130eea132c636892f0a6e15ec0d681971671118e3ba877b18e9065e2cf85c30f8e21a4622929b01da128204cc099022606cc81b4099822607340cb88730eea044c49f8d29076a026423189368133167c69485370826150c20a809928b632842348cd488c714dc2cf886f0f8e04ac65080ed19a9065e08981cd10e61dd408981970996118c0d685f888c705d423184c7035a215a263cfef0ab2156c19f8ea70dd20e54467879d0e160d8c39a866f0c6a1492231d45b08c614dc0d68b7888c70e540d683e796f22d145a9810f19220e143e3832905521efc2a790d91d2e213427581250da60fb43ab8b6b0ab625120cbc11310e61dd41da84c71c2a132c0cb907d10de0494095829508c5065e0cb8ea70a4e2424053870b119e0f9a0cbc3b5072a21bc092812b052a3fbc2ac855b1d4e0ed446c8196898f21cc3ba811312b6132c1da84c710de06cc83e44c78256131a4adc3b528b6199e2cf895b0a6e336c3338ca892b7132c2cf886f0f8e04ac64044c7a8b6118e0d98ad2832f05d42cf8c0f1156336c3dd80252536131c0cc819708c633324abc10f124921ce3ba811310e607344aac77b1a6121ce3ba8113039a25540d6887292ab044c0e6877512aa255a4accaa301523bfa4abc77b1876029c0d98b0a92ab0ed40e68391257e1dec67384cb025624d443749538a6e11a24a7cabd08d22b2a4a5c1d50bc5236646c88ce929314dc3e3493f835a2dca49bc1b315ed15464228550925f06cc55b46bd95462a1a2fcc1b3151100be2fc8439005d068635e81a1208e09dc821492d843e0012493caad15462fc2484c6e9067e1cda473c6e100ad237e07092ea91b31074385852491572b4c5518c0e90ef2cac5518a8890af029c59546bda3ee471413a90628573003415c454b8682152a315d3050c551a9635e86a485bb0e1446f42d185ba0b422a4c3bb0a91214e2a188768f6b236c99344dd88a6137232bc9870cad0a061e182808823088c20846d5864e22aa31cc5311edd01ae220806a82271e040894413899a344a097c0e51bea239c31c81f68227044c0978413099a33a2097c12f11b616bc20a854328aa1c1c43b8d4d273e07dc26b8e8100e61a3c45988d909db037401344638196049448484ec825f04bc49184138996044a0dec543082a259c38b84631c061c7c07881f6813317047f78099270a31f2097c11305360d6426684cb19d212e42a1841282271e04089812f18ae2cbc2bd81bd266e311c1d8812b10de14dc62c41138f02044a333d3e12669044e08988db0226337409781650536) (ReplayFast.packedGroup 6 0x44413f48178eee34ea13fc5810b5e3a042ba827f0ed11c161fc86db0b2e0a8c3bb8fef170632cc3828d4087f31c6440b88310c420f34313876b0de20a8c336837d0e86215c2e0839b0dd219644688613104225641a8874f06564b741fc48218de22c045678afb02620e9c195852d07a6207441088050f6e0c140b182a7020e22da42bc2a30cda0df442b858912b20d443a788b511a5215e5608b010bca2b3a423c32b0e9d20c61e78817037520be1fc8ace902f11ec11947698eee3482382c85d0f450dae3bb8d4085330dac158829889e3038401344818b1205a44258817090213ac27885272539123e8cd8d0085c313242474233899e0b8434782328d230f2c382855927b61da43488830904b0e3436b919b25723c62330c66119651d5656e8c19014e359211ec23d23391d3e151893087f330340538c4e87474eb41cf84cf0746068c1b183f92646239c3aa43f98ab619cc1fc874f10621b42407cc1901522b723d8c7510981174615485d089e74adc3dd42e192ce16d4170880e838316041f68665038213ca3ccc75725a6183c3418659108d1e3e924927308863eca385d1cb239a12147f946bd8c1a0bb22bdc8f706d6243a282c5410e0e253223fc3e7022606cc35e43e78826044c04c83e70a9e15ec38c86bd08fe0f3431386f10f0215fc2988cb902621414642892319ea304c3c7914d0bd11af63c0877b19f515ee3c08ad68a9f1e0467b450599221efc3db8639031632e223fc3e722cd0fce096854e87cf141420983c1022602640d690370d7a15ec2cd853109960f8c23f83f307cd11fe1e083e31fde15643b486f117622c4c5ea83b1105d0fce2658bb108fe18e459e83b107e624922bdcaf116da34942cf85370af60fce19283f28d7b15f442b457b96da333c3858d248a0b104c1e0879d0132044c28285311e2a15ec09886bd0ef62bd235ec9050c730ca42a7457b822615ec3bd8cd28af71c64209454f92ba3242282c77b1a550f9e1f38a7e83a3180c0e844cb826204b45a5449588fe2af40888aee88ff04340878c9a8827044c3ba84130f0233f2209c77502260264696847f19aa2554209893e89230e1419490d8882734a426988a3026214c42cd93350762233c3e5886f123232843ca84130de23fbc2e0833f0dd2140c2ad85590e6a101c6dc9297116511fe089877528b625521f0d27112ce183c37085b5101e17c417041138f02044a1eac32d06f60f4a1c9c32d06f61e621a6c047290109261be83a90491062e196818a8227044c0d380248227044c012809907aa1dd4265857b07c2189c378834d15b6395c2cd8531158e170c098886910a2393456c434d899615ec1c9859b0a62170c434886b0f7a212c551834d18290f862bd83e12856525c24a43d587aa044c012809909961dd42bd847f15c22b6c72b86270b3614c45638ad90de2367223fc47f0af60f84a1581b70b8621a443589371a0911fe1e683a288fb08340bd848508fe1ec21eec77b15bd0f5601281130b761ed431386f101321544298859b1cae15ec265877b0b863304434813110a23934681420d8f7611f43df4113835a0096012811307ba0f544b386d30af602641068b5b0996166c29885c31c2a21ac59d863916b10836012811307ba0f5493889670c1e19941d0816d0e8a15ec04c859f0a9e1a0c32e865909961af4298812d0b8621bc434886b074a2144420876706ee1bc4282855509220284090930f04191af670a930f191233fc4678cbc8a9f0094089881907bb044c012857b013206cc2a881650a6204b4265877b10de0ed40cbd2dd18bd044e01285bb0226065c0dd4393982e029c41241978af6026435e819709960f74541859b0a62215c2e18a8114f221a443684d3026221443db850507261bc453b8f710ab23fba1eec4cb0af60f742cd85310b8621a443587bd10962a8c1a68b2287bb2c9405392dd1665065e35e857b07ba14c409684cb10de0ed442b92dd032d0f7604c86bd0782132c42b879d0b3e15ec2a783dd0b8614dc57c4857872a3cac0a4930f0ab21b9c9f693c887bb215c29b8cd719460f7413d48578b3e170c3e3886918f64a6c13d46bd87820e8a089c0250226459a2a8c77b1a11044e2a88099022614c42cd857b10ae21dc3bd86bc90af044c265812d0a62166c1e0857b0b8621bc43583b50f7a1dec439879d10ad21ce96e88f08aa3026408985310b3615ec2be885f0aa221cc43bc7bd10d6132c2e148738ef62d0c8438a868aa314c42cd857b025a132c2a8485f87821e722a8c86f0b860ed41d8877b15a221cc0e98c5082270f0425081130aa215ec3bd8b03186602a4a3f45518f764a6c1f2c71907c9044e250857b0afa1e741f293f9022512863bd8b7c87cb167c99a855082271dec455402581321284012859712ce1b4c089877503663fbc26583e48c73212ca2543e59a0a18e46474113836606da012c09909420f84a318113004a132c2bd87750b8621ac3de849510ee0e54096895a804b518c1f2885f0f16132c0124789a61a1e22089c09907c2132c089495d821a3cda1f0c5310a6e217a089d4630af60f84089877515122de42e1886910d624de3de884b0699044e2bd812d0b8621bc434886b068e0ee41d8929b0f7a2574661811303a624da4aec57d1a0a3b3457043e1a8c606dc2be85c310d24a6c2fc827b07c117e63ba8ce08943)) (q (ReplayFast.packedGroup 6 0x33bc2a18469082a07dc44785ea8487168437b8e4d1a01081602d823301c604e406187430736354c1208243055a1a241028bc306660042119c13900b6030c0bc81a715ba31740538cf90b261f920bcd2dd0272016c0d38add018631740538cf902f20dd434341798b720e6c3a186611aa5030e02d81ad00b604e43a180c302f233e42c982330495096629c849084970f24071816f0b6e0c2423882cf04a508ce09c805b018605e467c859307f505e6645838302f232fc19482a925ba343c3a083b3034e2b740b484f3154505e633681a715ba203c55187c1108a2f0c4978cef05c23402061c13919160e0c02d8c5d046a030c67c81a715ba05a40bc8cbf05520ebc40182dd0da608cc68787410db21eec24742338b26189c98887530ce2066a0bcc13900b631740618cf90b26395c3ad40c3814e069c56e405b8272016c0618c19164e30e41ca8179067e38546158aa70466303472187c90f9e1ef4457817b1d7204e460c8233181a04ac2e08fef0b26018c6128e15154e30ac08786e9067e30e42d283b90e820e545fb93850d1a2e3c1f187610bc60d8c37893190cde120489084df227d08ce19f83bb055a092a0bcc13904b1030e0618233077a1e740bc423384662cd40bc8e151fde2a142c980a716dd08ce061817903a605e402d825b288e030c19f8e150b823fbc2c98063270a0af42d282ab1c861f243e687cf0f7a1fd4457823315660a7c11a868d0ec20a1417c91d4857b31cc58480a71a5d0aae4178cd084b7030c1dd8179055a0cc4125c39507c6224a119c5e91546349a0bcc0a30187185c09c805b1a1e2d741dc8c8b0706030c65f83291c861f243de823315ba043412582ab049a05e2119ce430f921ffc154832912ce1b4ca2840c38272016c6878b5d046606ec09c8c8b1a1e0e842cb816d0e8616bc93889670c1e030c07384d50f31030e09c89670dc234041c18c5d053e08d434680c30d020cec5e140c3846a0a7c938866512ce165c09c87430fd620fc424825b014204840618cf9057e018c2a986471d0233ba13cc0c30db908ce5ae81bb1916341c1f887c90fda04b41c187410b4a0ee40b58d010ada044448c89250de22f0c13c8c5d053e08d4a2082bd25b249c202dc13900b630641e083e3171d016e02d87f300b60f040d992dd07c62e5c54980a717ad016e02d8139046631741a4869b19f10d2609c8e150ea908ce02d8355027233e40538e1515b9016e11980a300b508ce05181390466164c3a18add02da0e8405e86dd0b6a11c425187830ae908ce09c823304b3028c60c4233827208cc1a4825901462d7467c8cbf0b12029c1d8812b0fc61db462e4259827209621a4c0a3191509660518cf9014e31744938bc2846704e411980a315b907261d3837d07a6092c40f413982720fe409c825909fa309209cc1c91c4609643a185ef02de0d2409c80e3083e4cb42c9854d25aa19dc38287430b260f2412947058b6613562388ddd0aea1354163454d8b264d4415193310e0a207c3de8ed519b20cac1258ca4883f17bc09c83490546072412c9147083d092e0b4824a883f388c5798cd1074e0cac2a64139869217bc0e48e2304b2107c996859302721f9696a82cb81ca16dc3f241399b2a0a8c165881f0f7a04e42c99331102e1fde05080e50fed205e0bc810d1b8d1fde2db93470fcb507c315938c82732bcc0b481388d0f164c1e6874304a5107e20f84fd8b260d242f7874309fa0dd6072837489fb0f34129441f8692072412c8af319a2319c195841f04910d262f782590692164c34383fb81c613f42db830908e2130409d8137271a0174a2680e925c20fec10246878bde09641a485930d0e1d6e1e280e50b6e20f423884c1027604dc9c6805d0c564d1a343ce570bdd19863a1859302de368c2ba80e5027e1304a14809b25c2137407a43499cae4cb2125c10d0552092a09ccaf3193a04e4668810d07aa0aa41a445ef83921a1a2a6c3d3083f207c3de8ed51a4d0d26125881e859f15d4289938c84a716dc12942cba6a20a8c1e987770cc1094e0b7847101ca20f42ba87d12851092e3ff87bd02fa05e416582cf0a9a094c125834886eb16c42c9874308e2507c9c688c110ce107c02e88350be217bc26a8e1306e91b6e6c787f727111a6e2da827f81ce1a6a0e4c27f07f209fc1d08259184a069c59386dd0b2e1d0c0e480c3186107261d587a3253620740e48e1517ee301415083d484ff0f8413f81a7102e165c1d086dd0e86030c0d386db0b2e1c1440e929b0f460daa382c2a307aa1ddc7f78cb284ff0f8412c932c818702f423880c308a1096612c827f07f22a9c71186871cae18846068c31065604c461585558a5a436213fc25904fe0fe63bb8c3884ff11ec70a81a712ce0afc6028b2718561b4c22d8111075616044898c3084b30fe412c827f0eee4d44584884719c9154e2c082e10a72154c2aa88608aa713244a040cf903a154c067425984b20f1413f83f908f61d0c38280e310420e6c15686e9066a1f943ad866f0ab20692410c2a30cda0df43bb8b09196616244ac835111691c163bb8b09014e31ca12cc27f07f20a8c382839b055a1ba419a82e70396096499847058db60a8c3bb8b0910aa32ca13fc1a70e0a0fe436d859702da0a8c23d874324e2259c15f8fef00c61b84323827e902f1ddc5c1427f9b8e0f5440f884b102e) (q (ReplayFast.packedGroup 6 0x16d445f403980720742155c5db00090a6614c8c6f04a23fa214cd193081a47fa14ac3a9166d0a4e3358d30850f4b745fc428587720ed46304281842218aca14424389f643e2120c2a10485074e4908c2881bf4e7c31e8e7c813f1d141e58dd3072e02fc04f837106e5027e1cb823b017e027c052826911c6037c01341c383860aec09181d325ba236a0e9c1b30576048c14281d322cd036e384828081670e2477f947e813f090406d84750166027a06fc0df05310a1615d8123050a374420942858576048c0d6914701ad09e6219926884e71cac175426ba17e36d212dc079045509669ce81f8814b08ec1cb80a4833317642ea871c8247066409f8025002a217c0e1833f10f60ed40d981df025a14c42bf87a30f961e543e4884b0f7a11fc27a85bb11da134c48c86df1d8a043c0bd86f1080e1b4c27580a10e6e1cd41f585470c92048c9c284a484a70fa47b2424b8e8a16d42b241ff811e19441184199827e009400a819922ce05941cc878108fe14c41da87a30f92212c2ca86dd017a041c84d877b1a0607fc97041658f0205920ccc0150f3504fe09f819903860e3c3bd87751a860cfc77341df8ef624220ccc13f04a6026401281cd04b2073404c867d11da1dec04c81b3076a073433e8ef31212077c345867d076a1dd40cc80cb13021bb4266886f0496049414a8ce683330ed42cf81990f921f3494d87bd0fea21a476685c306961b1414341df8b3e37740ef80cb0dda066494d8869099a170a12cc67d0ef61dd449a4253827e005404c867d039a21ea125c57907b509162ca87fd017a23ba09fc025002a1e0409f81b70aa2385433e8adb0a9e029c1d18c16827f02643bd878101ae19f499b829b08b6059466083a51a06426c09f8adf0b3e1c1c75385370256043c1ed8925099a0c9467885f10a86373209fc0d70e8a0e6409f4233817e099a102c5af2795009610280250ef6310a012c025040a1dd41aa8c44804b08cc1e78205002a009461f4233840a1e0461e4205840a070c42f8462840b1e04119820484870a8c54c42338cfa4b92102c11318ad00560d68205002a1e041198355046f1dec646423382263212102c1ad002a1e0449d41eb8ef62b0a084c77515890316114871b28e5005600a81ea81871bac2f84015834e0f9c2dc80e5283e1a541e680c308e212f44338015018a0424a0c40c59d4e247406240158e320f3406181a707ce16e4072941f0d2a11c425e8621283206b41aa807b10ce1d140b780f904a6005415a82450ab64ce4419882b113e0d0404786511c0e08b42f8819b05be1b4206bc8db0b26035a0ffc4d31ca907ae0f581ad11b5035e7f788da818b16cc072938d083a129c05f80e5018a035a0fbc34103ba3c0a0f5c67d0825070e3748fef12ce164c1f341c182d604ac1d6819304ea09cc94641bda8f64aea0d1ce570f6905e615483af288212aa0a4c5230949051e3c684da827f165413c413b87560cda071c0e3026f04dc46e878e826f10ec22384491f3904be7d98eeb086a3e9a071d4851f61020e29c85331a65016e03d8142809b0534865401b80b6106400d81ad00b6020c1d18bc30eee2faa00ccb4f003241ac0aa8f488053437c677401b80b600a40d9804d0036252c263885f0f3a0e945da8b1717d62f7c4a98be28107006c02d86e90682189460f88f3055e02ec05b811a809b006c07680298376385400dc0a3009a016c014801b047606ec0b782e901c60f243c982930c7a0ae40a381a50ab2177200dc05b0ba6006a026c02900b602ec090823b06ae01344a281eb00b625142cb8f0b0bba07fc040c0e7058e0a5a014c137005232fc67c813b18ba04fc6878c8b06520aa434688ad1a0e1d0456e8589021a0e140b483af00b64edc0be87bb0f7e4a6c36c88011c8608dc16e8b5d0c0602042a1812e810327e41238cef1a020e14194827104b2020c040812903864d0209fc3a300b504ee65f8c8b0652016c1cf81a70176165c0908b5d020e206468785d10b4a341c3ed88bb0b5e149c2ee841d08f104de02d83a30276117401489670da636543bb805b0b2e068c09d80bb0242041c6978d3b026e1604489836a82771ddc0e0413780b622ec2cb81a302f100a60a481bd03ee31746458cf916ba016c0d38add021a1624a1687bf109a1edc3dd8851114e0f1434683b7018604fc092813b026e341c05685a1047a1d841a786f5005234042b684d309d6058428183ed26a506f60a4819103ee06ec67c83b90eba016c05d85970242041c93889670bba340433986d30e1a16044898d07037a33bc29c83ed09de212494d8b89229e032c09284c511623acc397888483ef1ddc0a4c1f70292343c72b8b5c8293016c1cf81c11cae4cdc0a48b7516de2d0459a8b7b0da6160415083a928960e4c42741c19a5e32cc6398b8307520a840d381c083ef07dc38c8d0e83ef0eac38c8d2f196631cc1bd832d05420f4c40e929b0f460dac3878179038321545844179875632cc1bd832d18e60a841e9881f10962104697805b0176048408387171a7605e43b485431a9a4de41358e0282f3154c29c81c082730f1c1a780c381ca20f202dc13900b6030c0d68c188187016c0d6805b0e8608cc10280c30b26092a061c13902f2343c1028cbf00b608cc07180c3034e2b741cd8cf90cda2a8c05487bb0f8221444228309024a090c6838d0105c2) (ReplayFast.packedGroup 6 0x58e1dc87a30f961edc3e4884b025a16843b086f102c6340a13bc7cf07e1058e29682cf021e0fbc0b14255800606bc6864205800606d46864197832e3442054c0031a1a163498c83eb0b222b7c67d842507fe4ee498b8ebd008a099c60d80a920323cf42258204846f181c9a5420b835e2d7a102d2472772404a0f5c76f16bd077e3b78d0883471d1c3a4805680d307ac328864d0a8a22242ad806906a60f042c885770b96221c32481a3041616ac11b81df176e1df45d641df90a619341a983c1079a0e94328814503be2f0410287a283bf04ac429864d06a60d8c19581df21d61a3c43387652226032c378827705e508de326835307820f342a285cb0ca22c643be8b0e840b1f243de8205178a2a547688be0840b1f243de877d151a22645df41eb8ca219342a283530782172c0d18b990efa2e4a034c35306c61c9c39680690da217c20efc64d0c92015c0cd86d120821b8c08e81df216a424c17f906c83bf05440ad8557222a3d7422c84f68347068c0db41c38b1e17720dbc3cb0fbd068e37f93e2832b0d6468a418f80e2108a0b9c4af0a15059630682230ca504fe0018bc2826f48048f284431f11038e0718137027e1e3c21f9252827f112c6ae412399e214ac6814121983619b467d41138b5215d2084c66b0cd2304a06bc111021a2bfa062c3cb0e8a165406240998b2a031c0b680bf013103161ce818f047623e415e4099a5c21e0c125403387560a5200ac327002900960368142802b0dec8734003804a00cc00a80d7068602640e1810906920e5400184190b264c943258121002a009406b8099038600cc0848349000610640624109804a035c0e1801501320d0c0848395000610642c993250c96044c090c23112ca0b4c9704113802a009406b80990212000c20c81c3018b0e5499283430c960314321863d0d25042601280d7036606b41a18015006621ec0ef859f210e1eec94d827b0b3a1c3c1dd930d032a0d6c231831d076a389a06bc03301ae070c0b940d7804a035c1ca92bf035a06cc019810911ca15fc086942d0f764a6c13d8775177104263ba8a9681af00cc48040158066009400a83df072a070c06b84130366164c3c58757210e1b4c3df880105ba1e242fc40d78eea32ba019c0d706aa00940e680150386042400a8025039a06cc01990870f764a6c0d683e5094104263bd8cac81af00940d983e680671dec58140258f02009408480d6804b00cc012874305760424209859308e208142d788c100ba4b841f5892b260e15e40888537024224cc84387bf109a13bc27586d309a24d6c3ab4109806600941aa8098806700540db802502260d542a74025802a16ec3da802527fe00cc09f8781046d00ce3c085bb002a009409e81650f6a4cdc19188cf0ac100963c08550802b009400a803309ea048c1de879d035a1dd40d1810906922d141ca945b0a620f9c09683d9023a32a40a28593021e123483a41a3802a048c0d683bd004a00cc3ba879d0b3614c40d1857f03d60e54a2d83d9064a0cf41f98b5283d70e142bf87750a621dec2cd887b11da0cf446487c7291e0fcc19b8ce70f821ae43628351058615f43f782571875068e0ef8a8915fe516c46c4123804a1e0409180d781ae104a091c033004a1e043ba8ae1002a166c4958529067a1f1c49c84cd129233ca012d2dd002b07ac09181a300660b841ca834b004a0054084877519522d141f3810f076a164c12a82a6869700cc0d182e1072a07ac3ba834b261a06b454b857f07ce164c3ab86d3066e2de41718c6c8697068c17081eb0eea14c41ca8033069e0f9c19e85930696336a1a7cad315fe233c54483bf07c62a5a1a5c255015d0b860f5812305c20d263bd877519690b8601981eb03be15fc23181a305c606b443d41eb8e32048c01982e103d61dec1f3835518fd07ae019834905c2005409181a3006607ac1a5827b0f921ef41a792c306f23b343bd8ca6869f1dec5d4434b8ef62d0a170c1a3078200cc1a582e1069e1dec62883e317210d3e19e8a75119e2ac2170c033069213d41a58145034600cc1a793cd25860b843bd833d150e2aa4096829f06521f0a1a7c2e10ef62a5419ec57f06790b863bd8ad105c22d421a5c1ad034700cc2cd81a302461e043ba834b0afe0d3c2098c61191e164c20c85310f8e0b8c33386b90d8a2d8411a87f701650d3e019834903450d2e570834986aa0f9a19ec531040d0cde29480ae86630d6ca3842e9876a1b6a0d1c03305d2048c3c0877b0a6215fc2dd8c5f046e081c1718cc103460592191c78106790ba63c083dc85c315fc17142df801a4baa142c929047304340888ad8840f04c431c4033836600ca0b9c775175500ce0b989670da60e8401982070826069c36e8239020e0a14153878112550a9e2bc8912840f0f840b9c1b30b761ed40198123034e05943bd87810ac208dc38c88cf198100ce96e81b30f0205cc01988da82e7104c0d980d781ae24ea019c2bb0f02104c05e8531034e06cc2cd84f5074210644b39271024208e433386d30dce19c40838033070621943ed938112720f0c0b98207063e0c8c19282a70f721b3211ec23d09e10b3e2c28ec4826f149c09b40838a76020a15fc583129d0a161d58284814b02dc052420581c20812091c2bb024504fe15d813e822711ec089423d816208f215ec7fb02390ae62ac867483a3))))) (q (q (q (ReplayFast.packedGroup 6 0x12840fb81ad092203e43be8e570c4e0af41a38379075a1bc439f8131065205e40d3816905e503e60d680b103ee1df419340b181621242062c39704ce15ec13140b18666031425081f7035a06040588e57003603e4309934b0ed503e63b5813f01f2006c0b0934b034e01fc047830305e60d2c192838d04e20e82058c181094202c405b813901f21dac13080c5003606b411b80f3045604fa0c0c1f7035a03141a7858709420af416580a1016202ec05b86f905e60de41c68139075a129c1d78347055204c4086832903021eec40288cb0609129e0d682cb094203e409f81d501e60d0411342cb835a129c0fb81ad068e0e1c13381cb018a0d3c2c38e57075a0ca415481a7231a0bca062c2cb0189129e0e7813e859716e41e684a70cf60d4a062c4a101ca16dc16580c486671df40fb41db8666076a253c0e50189128e96e87b483ef07dc250d2dd092306b400d87b486a31944a2941f7835a006c1a8831d092209541e68451027a189c267835307520dd437883f70bca0cf40fb83e4892306b400d877706a1031605f938d01ea408422980c4891f15042e544818efa2a1a23fc77717090ed66758c5515aa2d5408783b508fd11f634f847d246e1ad491a447d8d3e11f4354923288ff33b456a85a3025a524223ec6a30d3d0b9e8858f8f02aa4892158c39705621b8c173447b8a8a11aa23cc47508623ef223ac12f04f2111c2178faa84f3112c2248278878f0f1c1a882f307420de41c68554878f0f1c3be83bf0fe20e6a097c12f1dd6113421b926088d31ddc58543fb8bda4e920f4c3fb0df607a430f44638a1a113c5c341e7a6320bb430881e688bf04b456d445d9e9a3d4421e8f5488a31c643da441fa42e48a424290008827142c6bc440d899604ac5b6440b977a0cac5d8440998b20ed45ac43fb8df60fec21f84271f550fee7ce8433247d0f261e482bd076a0daa11fc39f0ce608fa1fcc54109c9047e26b811e87e7150475384a90e0e1cec39b86090be10f16056890c858b0b1419382a107890f5600d831d124e0c8a18ec35105420f0a162c29f05460af2120c1af00360a543be81ad069506de00d8336804314b401040cf863a033c0d78a72819f033c1f98a9e819f033c3bb8aaa819f0c742d58f2b036e2a7455293ff1532090400a8a9b1f921df455440158256005406786d480430cb40888020836f0c742d58f2b153a0ec42d1943d253620743be8aa91f922a6c16283d50de206dc12043f383720c721f7c5d520790fae2c6915e85270a4c83c911102b23da2149c293216205347ca429382a6053c7ab42538526094c0af815d1e8d0a4e7ae910d02b641b20e9c1d30cda0a4a1f4c36f00020b921f3c32905521b5c45043e5803622521f1c77d06e90f86941901d090a496a1efc6a50d6e1ac4361928e84670d6c73d40c5817e129481c8232813f027c06243dd88be011420143db8b4604b4249400380064e0a014c0030051006e001801a87b3000c6de40a38006028a1e9c003288d0f3e0018e388793000c6d043c7800636521e2c00317ed0f0e0018c70877f000c58343bb800614f21dbc00319910eb60018cbe8753000c67143a7800633921d1c00316e90e860018d008737000c69c43958006346a1c9c00316f50e0e0018b0086f3000c6834375800634fa1b9c00316cd0dae0018b5c86a3000c686434f800633e21a5c00319dd0d260018ca4868f000c645433d800632c219bc003186d0c9e0018c188647000c5f4431d80062a9a179c00315b90b860018b0885bb000c57442cf80062b02161c00317d50af60018c5c854f000c5c042958006347a13dc003170509de0018d2e84ab000c6a2420d800631ca105c003187108160018d20832f000c64a416182c2099a0b1d0b9219210ac8614161a696181c11541238006343409181610a8234220b0c0031a1a082c001812d0b46048c293816319e234340da8adf032e1f243e5884b0f6e1e541028d0309a6161408784eb085a0582102c5270a06134c681419787e21a640cb4123841a02a468481631a06048c102420d800602a46848d0d035e04b45af42058006081456f8d0d0b5202a468481af16be043c12a827b279e09dc6fd8471041a33ea13dc003015234340d78163040a2b7c087825516be16a4684827b1c5638b483a8e2f041a33ec2c6847108a215d407f805c84f7000c0878b5f1a1a16a46849381028637f46fc8dfb020608342048cfa84ef4f3c070907500f612f212ad12704aa431a054c16319e202a4681853904ee33ec1f684c9248d09de00182771a1a02a497a4277800634340da816319e209dc2c680030816343213bcd0315be028467d84c90a0102a668180031a1a169c0b18cf10a7202a42e44191a63a013c2de4163800634340b1853f0b4e45840018163082a343429f81af16be06444a192cf10a60494378870f1a22453c9ca85a507721f3c47588af01e2246c3b041918006058c686853f0b4e251a0b1c0031a1a15140018d0d0416340c0018d0d036a34240b185ab03221722106c10f0b0a14b426985a302d611f20c8c0031a1214b456f812d1a1a163467d8191224e1afc35c86ad226244cc89a868f0df9064608785850a5a168c0c881450bda21d499c86f1218e37ec48c820d068e05f212ad3cf2701058e0018d1104aa2d7c13b88af1a1a06d456f81630d161a3462f80e70b9d) (ReplayFast.packedGroup 6 0x13e40c58fe5049e40420c5c24d04a246020b0c16128223e2c219920e82df0cd4a41412f866a0b341754125a2f61f7207cc46b025e0082057c41f1ffa120c7ff406588ce07a4010403387da008601980f906960494679802119da0a6c1ac836327fe3154310888708b61c1c2a08ceb015e01940c58cf1071a3b343e288a5142a14148b48ce911aa265c41280a71e3205046418c110da60adc0f182ec804300cc07c812519e60d2c443816f09ea03e4019818b19e2049467980af00ca00841208b551ab21f243de8aa3182246141da416f81f200cc674803301f20d2c2c684f5015e01940c58cf10b160e340928cf30b561d14675810f0a5a3b343dd87bf253621340d682bf02de0f34641824b04fa36c41a991690fbe136c30980ff02cd06b607c803316aa0d2c0928cf30b561a6413f8c54831700cc07c834b015e062a092c03301f2049401083b3035a33b437b824116aa246467541ad806603e41a581ad035e2d520d6c0f9006633ac2d28125004202bc03281ad09d233c20d6c0f900660fe41a5412581f200cc1208b55069602bc0d68cf11f92231c3dd929b229e04941f88ced0e1e15044a641ad81f200cc1208b55077216941a580af00ca06b4676870f0a822534092849319d506b60578065006603e41ed8cea832f075429740f98372006c14a80f90ede081207cc24106e606b401083b1015e019400d82950b160f0414d8395291e1e740cb40af836a00cc0d9834a8067081c0da8033015e0904103888705b23f2401085410f5e0474159832b028a2d948364033840e02bc12082490efa318c0198887054206d407c42d98b96081a124d2dd015f1ddc10380af0efa0fe4691420780361df414a418b835e062c0dc8cea831701942c2818b040e06e45aa8c5505c60fe467642079f92081a0c5cfc90316081e0dc8c82831701948cd87bb253606e45aa8bbb25ba33cc1f8914f1c8633b409282d9004102be0578065036a0812057cd1d040a0c04691858f1f9232641c28d190a5a161476680af040e1efc3de86d300421edc40f803122b21d5c6798c2106b60cb40c58249024a31944468bd28603081418081b919e50c36098832b0aa90c0668e82050d2e0eac1ed8d1885fb156c5d340df87fa3af406f42dd88ba0b7485c844b21790b76222843f21910a467e4939683530a4402c81a9059e2c340988b14859f04b40958bb2852309c4205805920d906a62b4907282c706a40b141438c02006a09ccb21063e0c6c03d81010285000e0018139059d07ce0a285ed00da0cec04841a98352431421390bc835310c421e90b682eb423c00d40f980ca008419587f10efa345a032c17515da03e40d48aeb05ba019456a82a305422a843488aae82eb05d43bb8ad481f30b7407c81b915a903e607c8a7d03522bac16e8fc915760dec196813b07f22b9a0d8d039290506a63be8ad502eb06e416e40f9835e0b72010c175196e03e401083b7035e2d240da8175196e172c2938fc907f231dc15982fd198d00860ba8cb7076e06bc010417583720eda07cc77d199500860108ccc81bf1b9c8474021876e008463b8fc901bd00865a483b70ee6332c1fc8cc50042331a06fc7731995021619b830f27824e1c06f830d00f24bac19b830f278203e409780e31c3e144c0ba80b1272a261c04283ff09322632042c0851e023c4c2248d7282eb0cdc9e080f901c60c340d79395142a0ffa07cc0df061a01e49fa833303de04940ba81af024a07bc186830f066601e406f93f501f205d470f81a907f20d0c0f941a982ea1e7c1a0834303521ddc65b41a9864a06a4180880710161ef43e7914f03620e2a0d4c2a90eee320a0bac32501620dcc10283b707a6453c3e5834110124f1c0cb40f981be0c3403c93f5066605d41a180f882eb0c3c1a485b3284e0c3403c80df06920c3c2d981a927ea07bc09283250de20e0414888070f7a17242bb858f19220d040ba82b31d56325a1c0c30d00f2037c1a493f5066633341c0858f19961dcc1a18cb687030c3c2d985c8869306a4186807906660c3c0f78125064a0d24378851707020e5c5a48ccd229e1f243de85c90b1e331445c8cca872f0c94148880710161ef43e781b10762064c0659088836317242c78b6911722d8a0d4c30d00f20ccc18781ef024a0c940d483490de2145c1c0851d14fa2bb40d88ac8871706d453e438186e608141db81b18b4a366499a41a9861e16cc19981a901f206ac57681b115a903e607c8204836306ac2e4858f0ee62baa0d4c1a90361037e18786430c82037a0d8c1b105b90d2609283250282040c28d85990b4e0dcc10283b707a64cd43e5880906020aa40cb833f01f3006c07c834a866f0c3403c8219203e4ac418793551dc50cce187830d0c4216c403c814102064ffc48a430f861a0c160b4814485e70e041c583268597006c2514279a5b616d423884cf11be12f212bc89d0fda0e2c3a6887f04ad04be097847504f211e47d442858d5e44e2138c40d0996333a11cc1b90359082e90186a3240907de2c7801a835b03b4051418d866e1dbc10541138b1a11c40894181850a08e455c417987fa3af40c64169835e02c20b0d211243a10b47c7413d873a50c209cc10f069103e63b98294816303940d684a1016203e4162801b0f6a04f472b83cd034e0c3c1a98125056a0f1c99c8e07079d03e60d6801b027a)) (q (ReplayFast.packedGroup 6 0x4b4c0438261004603cc0518082814f18c43fc40a3802e006c1cf81f70eae16a42e481b51f921cac39785410a8a08c402c809e8107006c07780f3015a070c2108083097d027e01082dd11220bda04cc631097d021e148801a810718c403240238832008c33c8404805f1aa48ea40299f62055c7b14023873e006c20c943f0e210056006800f02ed001e04c801b0146001c3da8015291a1c9c987845b016205141ec802e802b008c00d80a30f6a001c987845b013202c4162814507b20054017877d0e6202ec87d86510051008e00d80a30f6a001c987845b016205141ec8023005f00bc3608284805f440435390fc802b028c00d831d002a0f92011c01b01461ed4003809901621c9c3b38365017608841ab81ba800f028c1f28099064a006c05187b501620d0419d8007014e008c362802f01064ffc1e4831d0e7e1df41b58347057a0aa41c381c0810705141ec9128805f008c04c801b01461ed4396864f044200bc1a9801b01461ed41e5882d058900be3188659257608dc02b80bf04664c6c1ac82a480470264051833b014e001c05880150efa0dac095802301061cb4112802f1d21020e1a08347067643f47c28e8501f6428c08883a08047026400d80a30676029c05880150efa0dac095800706821ed403f8023005e021c87e93ff272a02cca39861305a64d2c07a81bb00e64b9c063402f8cb20cec00d872d0e621c9c327863104421944a3c823700ae008405f82330182051404190fa804701fc00a80070036028c04c87b5016200bc04f821b0e5a1cc43288021026e1d2c01191a6802b026400d80a30676029c1a087b50162048c153833d053a00541ba93ff0785027e01780990036028c19d80a7000e0d043da80b11d26480c04393ff05361c1c903809f234a0bfc0668123054e0cf436a83c2819b028c3be866b0cd20c9c1a780bf0329029e051801b075a1df41d4409f80fe0cec10992db01664bf42908543004100be03f80070036028c04c834106761ed4058809f005e021c8d293ff0e0e16c4109863d25b64bac0598525001a43f408f814d2145027e003801b014602643da80b100461ae401791f2810f05141ec90fc805f01fc19d87310c9e1944201804f272a0062011c1bf06761d7490181150e5a1c9c3278631044213d414d920b0156456c1b186030d8e18b406087010caa015a003c01b014602643da80b10c8a1b0435f86b3014e001c8fa83410676006c01786852696091c0ec861123ce4b6c11591a106a200148ee8087004203aca2689030fa61c1c287882323f6008c87c402f805e01fc8f392db045612dc4a8402f9f02023c04582450375001e35f86c10c8a006c04c833b0162101c066809f005e13d4123811725764df42f981f1000d045e36086bf0d6647d2066c4070c8a01fc21c80cd004104560a283d921fd033607c8543013d00be01786bf0d8202644968f80805f101c35986bf0d82191400d80a301320cec3da80b1039600bc04f829b0e0e16c41ac8365019a14842a1802123ea07c47c080db8c224d32066c0a30132006c19d80b1014e1acc02a86bf0d8219143da87450166023c7428021020647d40f8937d060e0992059c25b120d027e0a283d921f1026600d80a30f6a4b7405180b1013e1df41b580b3075a02ec04c83270cd60bcc39f801b0f6a0b1415e80cd08b60de409a85b5099e1d9408a868501b5045611a816b08e212eca0f80cb01c20ba46c784230d4e1ab41418651244d0336051809f0efa026419382bd046a0b14058836b01660eb41d880bb0cd60bcc0b5873f00361ed434585b50d1e0334383819b06f2193c09a82e90196036c3428efb212209e439e938d045a115c19040db85de43fa066c68b003606f405591d305f20bd440a40bb81460f9204cc01b01461ed404f877d01324b7415e4099814602c404f877d06d6006c3da826f019a02ec06d8347027e1c641d6809902560ca408a811704ce06540ec8352822f0c0c9a5411588b6051487986af2225036e00d87b507ca02ec0b6874503aa242c95788f3039e0ac41198115022e0d9432e87d50dd620ec0cd808723de1d9a066c0a3016206ea059c01b01461142053c0a30595027e04f80b100360a9c05187b502460f9405383e3025a03348c280db036e0ea40a282a301650336051801b063a02c41538123014e0f8c096845107520514059c32b21e5029e051801b07ca1ed4091809f01620a9c9ff933705360c741d4836306b20d94195812b21e6029c0ea92af27aa0b92053c09f0036028c75387b50e0e0a6c22d83e5037a4c8c26785f103ba247a04fc0b100360a9c05187b502460cf404f93ff266e0f0c18e80150751027e05180b10376006c19e87b502460cb41bd82a707c604b409d86c10d5e1aec1ea831d054605140db910f2226444404f82368147029c42f80a2814f028c053801b067e1e741b281b30166095416182e103aa4abc0cb80cd0a6902ce0d9879d06ca029c1c892bf0036078c3b785a506460ea41df9335255e1f2405087bd02f60e6a053c01b03c60634051838f067e1e740768363074a0ef40d980a70ede16941d483bf266a0e243e487bd1d9a0e6a053c01b04aa0e9c10682e10cd604ac14f8235014e162c059825704ee02843e48471266a064c2cc80cb097a130407a935d26fe05220f1c0b100360a9c3b7827a835b04340878c028317) (q (ReplayFast.packedGroup 6 0x3b43eb81ba840f16440034205a44e484409f921c83f7015435d86b91d1107c6034847a83d304ac05d41e39eba1cc47b241e1975a0ca45ce41dd881e21f48af41d9a0be061c82841d7a00a40540c39012839f40e4a0082df044d07367d781351f7102d61178231112e02d20e1d3af0385072e0e58177017a3df20e5cf81004247720e4c2fd0a21070e44b831e83832d4c3b78b50837b06f43bb81de837b350c3be8d0a836f3ecc2438f3e836702b44cf8022835f14fc20a9080835302f47c841a78846019205dc3a3034e06dc1d18887169a06a45ac81b316460a8c0d78b3f074606d405d8a80835f006c0d741b78eee2de20d9c011035f2ddc0d4877d16b106a60dc83a2834f06e45ac41a1a4c604dc925419b8c7650620cbc42507e9063621283ba8043110c0104189888a00820c3c441004105ee21f802082f310f40104177889200820b9c533004105be21c802082d710dc0104163886a00820b0c433004105562188020829710bc0104149885a008209fc42b004104de2148020826b109c010411f889a008208cc44b004103362238020805f00bc0664117855a05ba08ac5150d9d03761b083e8818f182c1ee401b9f92006a05dc32b039102a6196832b173501460288383035e2a0a028c1a7036a0e4a016c0070b62150428e8007095204542d885410b92163405d91870e0e25344438621132e050400e80c700424e54a1f8577005a014414d836506b24ffc0e680a904d203cc06e40a98d0a03244709409022e0a8414f80a9030230545fe8c0b02120f9a08bc11705460aac2648c56822f033c5fa8bf3050e20945f74115891e001a072c62d00a5037636286bb24ea3ed4221924a80a3001c14d836506b218849ff84a90a82221c01685b1039a1c1c2828a15017612e42e4855b122a4b3c4cb92e700424e54a1f80510e7608dc47e80f301ba427c84e843b2141037624a870b02ba1222028c0210e5a0d1401180f3043e240c13186850d720142063c0070e0e1504034873302961884443802d039a25349ca8345287e030604792c6817b10ec01040bb800e0a6c1b184a90a82221c01681cd0e0e1cdc39980c10be2193c1a2402d805a001a05ad03900c9026e01482e6805b1c1c2a0802d0c42221c2d882b90b9100b6383854105360d8c1ac84a91d4e026c01680690c62194c37586bc81370d041f94051a14a02ac8ff91a72406478c31692ec805b030c39940138a720082000c0510c3210140008051130e40e400986190c86148c07a802d25b6113c03e8657017a02fc02e849f093a259404e809b0a9202d42b18103030e031a05ac4b3093100b630c8051002600b42028523093e03d2016c6190026148c07a80bb000218640288657130e40e40168213013a0a3c144844f0a4601f405682d103da097c47c80b5023102ee00080510cae261c01681fb013a12cc05d80dd0932144c3e840dd8c32004c29180f4817718640288657130e00b400981fb013a0a3c144852300fa00040b480f525d205041bb801d04be0622009c0e7002502761ef86b7022e082a009c0bb0ade000430c80510cae261c016903904264c64009809d25b6113c321807d096a20a406e80e5004e136408f805712ca19742a483d7018f17240dd40bb8c32014432b802d2072084c98c8013013a03bc9a3409d889e148c24d84b708fa0f7c05d4013a5b64c640008051130e40e4227802d042618642918657026a004c04e84b7022a126c1ef88fc813b014403e84ec8027014430c800101f6004c04e831305a21e940f640ad815a031a09ac28d062a4b6a08fc4d9096e198a08bc6b70d521ad490440ad815a094a08ac103105103ae34185e70cb61e5a071c72b12cd03861e8814f1eb5034e00780170121033691a92270d624742041c08315c1031e12986ef02a205547a540bb91f6057c0a990fa805300a40af8f78811723a4045815102b63d8a05bc6430c6e0192052c1610041022e863907302aa3d42011c0e308da0082008c1f700360e7c2d480230022075c04585c90386123432582308023029420c801b03ee0e7c008885b02f1029600d85a922b21cac4454011804602dc05280f5018e0c9420c801b001a00240da81f700ca03340f080bb046608fc20b8010819b047402c83f910b6027a052c0c7064a0e7c01180a50832006c05b81af001a16a40dc81b500860104022835d04c608cc1b2915907f2222c39085ed04120c7c0d440c7873e006c2d481f70b92123400d839f03ee1d5c2d485c90e5602c205dc39f0e8605e4010800d001e0194071882902e635e2052c0b7014a4acc11d92a7131902ce26480208047006c2d481f700461722017c0b3005e4732059c6c30d5648aa011c0230a8a006a058c0b10d821afc8e640b1a44e1b148e84023803616a40fb839f01a6006c2d481f700461722041c10f1a09008e0fb839f0036020c05892d30cf2008420c8371004616a40dc81b50e86070c7858fc9099e123408e80b30aea02ec2568643018e132424a86bf0d8a428a063c0c7122e4332063c1a1052e06043bb80d7188902ee0b18495030213240f883d1061502ce14082c7042102c604183710046006c2d48419036a07dc1cf874301c208f40788fc922b20fe44458545091a04743958021013e019424a88290992040c3f440ad829e055c0a98f528147121c6f6408781ae2b12041c1f7073e) (ReplayFast.packedGroup 6 0x87418786532116034c6c0803f121a129424482990bfe42ea024c16302d60b640fc80ab236a4c5431b821d061e45c4845803f0342012409340ab83f205ac0b18135237a4c5431b821d061e194c845803f121a12940c580aa83f305ac0b19247237e4c5431b821d061e0b4c329908b007e176c48684a5015504a6829905b026a4172093d013200e04d480740d181a2049c094825881a306fc3bc87630fce1eb40fc812b01a10c3e03784c280db0b2c0b580d3051e072428d806d0f520504188830f21850c4e147816b01a60b2c0e4851b00da1ea40a0831121720c3e0ae822685bf0b7c0bc91de8617034c6c043038eee30ba180c13102562a0a17ec033169501de03b8d4710510bde85e81191e990bd603194871d7a0192179d1dd23c205548ed42e785ce4322177c15522390bb67b18f5f02f23d9a109cfc504263e8a09fd1e7027e4772174c0b309290b9e861813f21710b96242880c81b3075c93991f120ba03648df42d58cfe4d2c47a416382c60b5216cc2e305b10b8607882b085bb05a41fd4263a7aa431a130c0f1059905ae0b5826102d6098c7cd81351f51098e0b5816102f648f2118c2e10ca5058e11880cd02c508c6118814b017a48fa118c2312491095e12b826284ab095490842578efa1dbc67e4255a44e061c9124231826e49820b1c2d502c6061c91d422f851e0b2c28d4001845e000411841a984ae09540bd81a884ab3e2c0bb921284a709541298fc102f6495a113c2dd05ca052c11342e5a42204dc90e42e385c6052c05e91da85c7479c09b91dc85c318241fb873685bf07848fe42dda43e489409a921285b347a48f8813523bd0b5616a9247247a055492942d585aa497c09f927285ab04d40bc926885a7001409a917c800f0fac003425b84b6001a0e4c1c9000d07c60f88006835f06bc00342d1a28a001a166d081000d005600a800685970bf400342c9929a001a089c113000d037e06f8006858b0fe4003403b8076001a034c069000d0b0e44580068323064400342bf8916001a15ec5bd000d0ae63d78006856f45a400342b385aa001a158c8a9000d0aa69f18006854f222400342a58bf6001a018c031000d0a865218006853f173c003429da2c2001a14dca15000d0a5e5068006852b45640034291a6e6001a147c5a7000d0a362a08006851314fc00342878b52001a142c5ab000d06ae0d580068507172400342818b8e001a13fc58d000d09f617c88d6844f02f4907420380c6004444d41fd8b8a001a0eec0070b1a11c40738a4326b218c422a81dd0e56150439884230962225c00681fd131a089ca008203017e3bec1f541b98372001a13dc27b04fa3eec0bc8fc684fb06240bd928284f7496c7d2811924a106d60da800684f315140034277a232448c09f9128843f42f488e815124a507ae10f81ea834f001c3928545034d09ce42d800684df4bd4003422b84564b6c07c4269826a3d820e0c1310381099e87c86bf21f90996269852d10f1098e67d87771a61094e129825484c305dc0a580bd1f2d094e0bb80bd1f4507860f080bd030e47ca0f0d1dd019a4782054c0a903c10946128825281572c7c5c54035834212dc20880f30156122492a901b0532464c83280950c0a00d2055c2670342098c05e91e3201645d482b8095049a09848f18225043a485c8dc815700a6447c31680aa84c7099c92591f5202e0aac0029061012a098410e883723861f4c030827527f509860098b8c834309840d080bd02964902130d27524aa04d4935421984324ef212fc25f04c249b409a927c84c305e409f926284bf496492081552495096e2a2873c8157204c0554257a42248940108f8e84ab095c927423b84763eda0dbc25523b900f6002803d015e450c908921d02923e3a026c04d036d05ae12d92471f3205ac91d425b84b600840a4925e84b73e9c09b8fb084a7094c925423b8476493212bcfb9004249e212acf810292479a129d26302923ed2128c251026a05847cf4251a48205ec7d6424f96b604ac65e424b9a6e1dcc69a42498232082498b9288848b3d540aa8f4e84830914120817b02f23e4a122d2111f1e062491342419f16046490a423fa25205ec88e423b829205ec93241d38eee074a11ac73104e508ce3be8a7a843f1df423f41eb83d62d8210dc149224502be05792671f720524927421382f206247dc420da4fa05ec7e1420b82f206247da41cd839a48a2104c17b02ee49520e6cf9502f6485a01ec005291600f47cc40af815e49140b08fa2815f05ec0e640a3883e028c05741098212048a103cafd021a072e653810f158506b60d680ce8007047424a8ebd0f0a0ff42ea8003016651b40e5814d02de1acc0dbd27524c6521c895400387fa18543c293b91d7a186498b8495023a06dc0e5814d02b2081c059927d000606e40c085c70ea6001494082c90e962b0c3d58ca6840f4064944848724e506de0db8fc28397056c010811f02ee42e498b90c881db0d64984408381da163410381f70372171c19a82090396048c3b7933719fa020c6828ae11d5600cc3df884d09de1b4c387873683971df41048335039603b499b85c70b1a07dc3bb8d3d1a6200cc90983d123bd082699b81f70026082410587771a79082e3be820981da004c99b81b903ee048c3b78d04839703b42c6833521a906ee0e591df23e205ec7c140ed840e)))) (q (q (ReplayFast.packedGroup 6 0x4c0b580f120b204dc8284029802602f40bb802902d606ec7a184b70d623e82014c14b017a007400980f1209e18d4024902502ba01bc824401d8026008c00e8029017a0334078905480530074011801301e2076200ec023002600a42fa4013802600e400e80298d8a0b7a00ec01d005212c4162803901960a7c14d82370d7200d2014c01d002600a416c8041247a18bc40881e480830b6400e804102ca00e4009813505a602dc2b540418196029a01cc0cb00a6029c029801323e2491c00e802902ca001401c804124bd00e6029801d002600a49238039218e032c02440538052004c00e81ef019603cc06c403980c2032c01c809900c200e492f91f102ca0014020c06710e100e62588411058a00b40dc8005007248940a78963224e1f4c409882326da49ea01cc22511fd007600980cb004605ac31a81b9003a014c9238fb1218e022c0ac8813283206a40a1927b005a1cb412988ff09ce1b1c110803900090076011816b036a03d402393d500da0104147811b233205c428f801d07ee1d240e34041804605ac31a81b50081024ea3c82a080db18d439382c927a2108a029c6c50375004e065801303761b14013c02302d618d40da80f5004e4f5404d8727059201069e78422804f06ec0a180270042056c85c402782d6008c31a808b2832144c6b48d6b02260a7c11b86bb1f69004e0658013004e014c04980ab015a04dc020806d000902b685c815d02a2484488c8169044a0c4c0f940ab8196004c0138053012618d42088005008242e40ae80ac81270b8c84f863502ba01bc8e6406d8446010c20893a52186054489140418026009c029802904ea024c09b806101e601b430e863503ea0104806406d8026009c02980ab02ba03cc0b481510172089c891822500da07ca05cc029019601bc91680831ffd02ae01490cf0c5a20440798fd8812718cc38f81650e4e0bac00281b501e6024c8568fd907a2106a049c17302ba05442ab82270a32442a029c0270026058c0f080ab00e205740a88255207e0014049818700a6204c8944093805249247f380f30fc21e9c0eb40538026058c03880270156057412a903f000a00a40f0827500c2061c941862d01e607d40eb80418fc24bec41b4027802600a406580410122058c0f080710172204c07d80270126014c0c380e52505014e020816300e203ec01380930052492431180528173032c009809102c601c40f080290172446492481571fce09543f080f3207e4bec0eb939b000902e606580130122058c038802903c209d40c3912902ae0954079903f03ae001404a8037026620da048c049012202e488c8137224502e6020807c8027032c05e814b017201040098049012201f488b409182ae089c0da8225061501260208071096202440dc81b50c9e050c016811b023a466420081711d4e044c0e282d50a960122009c0b90082033405e8013005201840f0827502d206d40799009012a035499c80bb0f6644743f388628173033405e80290172058c0f0821f1026496c079862d1022402205cc14b017a02e431a863105b21ac492140b9805202e40a580bd02ae0574837909d216e03cc4098fd70106430205cc0bd02e6004c0568227044a1c9c1178bdc815b00a406584b100de42a48e58151220e03cc28c8ffd2436020e316881080df12c401682c5037201c411286532116034c14f829b078a012601a803f83a60422014c0cb009200a401f8083017a03340a591b7236201c40da80ad212a05740a891ab00de43b2056c0410ae64ce48d5815721d9020e01f91b3030e04dc8e091bb00e206d40419097008215cc99c91ad02ae43ba041c15d02a246b4877806f82d208940698d7500b100fe01f91b300423dd201fc0bd02ee3dca014c029017a05dc01f802302d603d46b08d63112e0a1c0da818b035200740ae93d51e9900fe01480cd017a01bc10a8013015a02e431b821d0b9a0c3c329908b01a6230c11c8719007e175c1e284a5025e06d4174909d21063f5c12680828173058c85e821f0c86057410c9214815b0104350830f242a055c88e807d836a4ce2014c029002601f40da80ad01561a8412a8157008202e40c39339225102e60209339223102b60b1815d02a209549589119030e44a2055d0b9030e4322041c303182901f610a806f0c6e08742e6830f0ca6422c0698239007e18241e282ab02ea30543be8c2c8053008c0b580f5112e062c0d4802902ba057c9ea8f508093032c0248083237e225c03e802301ea3ec40c581a902b2098c014407d836a190c03e8897042a02ac10e830f0316194c84580d3007e01041e290dd053206b486340aba3e21b0493940838092032c055817902f6020c05691c705be08548c880b701e64062056c0cb009202ac0bd808300e218d420884b1005a06d405682250ae61c9c0c5865301a6426414f829b02d20b242eb937f028204bc17440ad8092032c055817b010618d420880ad2346452c05b80f31fe102de302824d05c902b610e82308107008c07a8f77016e35bc6b681b5112e0a1c0c5801d0a264f540898f5305d23a9c86e81c500ae0b1c32f808325b500760568047023603f408e9199003a044c28f80c901721c7c60f40ab8092032c8da88970156008c07a8f9b024e06a40c5d3c10e4e0b22093c15302b2446c9ea90ba8157190c8ef80ab0d86494a055c215036a) (ReplayFast.packedGroup 6 0xcc468582d103bd00fe0028003037209e41468527012200940a78039009a006c01f81b502d2048c022824f0e3206f2022c12d017629ec5ab84d30b0622e40198104807f09e4001803f012101061388b710e321dcc5b9403f87a200a2012c2770216035488b4021a15a42a409a90aa803f006c4b3811c800b001413c8003003e019439580af014a06e4012887d02ea00843a5808b07a2048a012c28d04f206e40018169028a007c032872b0e4a001401280a5036a022c1e88065097e039c03a885900e6040404f831b03020d648b6402580ca17b40a29339030a03ec9c093d526f2038c42c8079055a4c2413584bf046e0652002c28d02d217b403e8003003e0194325864f034609e439580af014a0a340b485ed028a0a040fe81b9004a00fc00280411c1603ac0ba40418d0a008439c874b065a0482002c00300ca09e439580a50e320bc40dc8295000a00f61e8808a800b029412b80b301b200f400282c1065d00fe00180650c9e1cac13c81ed052a022c35d811f046e0102012c7250e5608d4145821701d9007e1468169028a1c6414081fd000606e413c80f105ba00944e381710206040400f801b01ba381c0ed8575008a088c790803f04bd011606e85751c0e08d417582290dc6080401ac47700ad007e14081fd000606e413c801f036a024401c802907a2060200fc0970cbe12fa001c279003e01143c2931721aa4c740138035000606ac064406f81363d82036c0ab224a04648914045803e0b84022404b80961afc35c806e809b06d408e404b809a01b2022c0450102012c00f8279006a1e440c8404b803e012c0644081803e011413c828103fa07ec81c828d014e059c17580351b5202049d886e30bda067c00a82b508e61dc498440a7818e09e40fd804f26c2466415780a70361031e00f804504f20a341409039035609741cc80c90806045c01a85d91b5206640c181d080970674158404584f2007c02294010096031c39281fd05660a5c94b80e70c6221f434e92d7039d011600f82b0805704b40f5401f821200ac13c804500560a3413c888104fe2244211944d0bc21754150801f107220a4372873482130a3413c8881021251346a382a0821309e40158045801a4a84a00873480570a3413c8881112e137481c81b90e4a204c231822d001a100c8b182bd262200849e88167005601140b6836d015202fc0848de680570dbc1b4802a825f1fa4094cf4d02f23d52056c0ad2232086c7b140ad815a05840bd9116824f090405b831f04f60b3c17d8b0c823f1b14357823a821705e409a912481930a342f6827928020322043c0d7127a021a084c0e50cd606b2072c0e5039503f686486c1213d039615d8111040d036685c8f510292430a06ac2ef04ed010e398823521ba010c3ec823d097e18c40b240cd825a070201ac035004d032681c8015045a17b40a2831727621cd201ac0350fd205340ac81612211026e7b381551ec500d6013809b0fd2053c7b381551ec1009e01a8027218a058486440818e6a1b943654027806a009c08c90c280f7125c75e401580b201ec146801507fe0af407782b080f7143ca0c819b110217541508403001e216202cc0c900ca143c40994192732066c03d889702d2042c2ea8509010203349c0809f01aa1e1c0da805881ab05a409c836902260346101809c819b0324032850f060903260b4828d07f500e601c82e6817b067415040b9817235cc0bc8d62817304640bd8ed2816f0bb411f818902324462056c2691ebd02ae0b0816f2251029e1b0811281373e3c7c681551f25024604882048117022c0db402980520bcc09a817923d50266894905f202a492493091c10c5e025413a803701a10246048813502f24882048d21502aa483a045c08b026a05ec7bf408b9efa05848ed406f8d8a480a036d1f50d8249f2026c6bb0099019e03888c52899013635991f28093060415181ac80830944024804080430104010825100934c5ca00804b052d010601080411f5a3ed40aa8fc28083010408c816124d9010693e816f24c50086010804104160832010c041009200847da80bd05023efa010c041009200840bd828124e901260248891054e220c026829300a706d49e7404d8e620a9a024c28d054d01066138041009a012414d800708e209fc285804480930104024804d9e3e3b5c305840080930134024924b0412010492c8883223e054c39881cc809b01240208c27009a220498b927d02ee0924140850a809b22042ae8049008210741539487263a4c5c868814d226d010602080499f3e004c1468d77184e0114440404182320104009804d1102309c024404d8232047c2038c270a0e01347828112809b4c741fe85d5009901267828045852e044c02584030bb2175442184da808304649254039807205540bc90b68073431409a90bc806b09147a84029827e47ca013c16f02aa3d4200ec3011599004e00e8013008a1e1407982bc803b004c01380f5003a0a9a013c027096e0a6c00993171d7a0272013c01301f20a6c98b401d84fe4ee2009c027003a004c0dc802901e603c47e7812920a641742588485058a00b413782568053009c009802920a641740bd8f44805306ec01386c502d612dc3579276804f00a401a80390376009c25b86af1f6e00849264039803a00d431a8029002603c4048902702ba01bc82540358052)) (q (ReplayFast.packedGroup 6 0x114c0798623008e003436091dd23e23fdc01b872300d647e2006c0f30d8206d400991dd23e200a47fb85f7006e0034270811d05b647e2023c6c121f247c40a8909e8077004c130845301e203cc0da8169011a4ce4042803b008a06fc03086c123ba47c47fb909f0bee206c01b809509c6209c006877f09ea03dc02d40458d824682021c519284500ee36090468003000c009808f0ca2000201cc03b007e000c020829b064a06e447f80030026023c01c9319258d0106001816900260c940dc8285056e0afc03487190aba096c36481450366023c07884c1018602a201fc003028500ee162802d064a000c009803b018200b401ec1b911fd00ee0dc8003051e0a7498c88ff0073000c0ff80128003008c00080f88067117c53d403192ae093a014d1f1048647ea004c17100ba0022013c46502d500960dc801d04ae1c64016806902d209c4010c145003f099c36286c1225100760018012802f03fc8cc9361008e09ba00acd3d0efa3412007c1b902d207ac1d582730aee05f43dd929b287a064c0de80cb035d00360c692c5032d001e00182c2800b0a6c001c0030e5e1cc413c80070e8607dc246803100360ae40ba801f12ce0d7c00280df001a06043bb8086801b458c006800f0c224d3403d802703fa104c183400580061cbc0038967003e05d414a801b00621cc413c828d000a005400b8039009200a200bc18f0042018a00ac015025201248bf401580fe05ec08c82f700924782002c003000e1cbc00f8175052a1cc413c828d002e01fc0028065016e066c00a80bd05e9005e003800303ee12341af872f12ce007c14a82b9003600c43a1873104f2005c07e801d009247ca00ec6c10d4e04fc03391f6802f084c7cc8f510302139c3bb80d71951001e0b48279000e007414680250502005a012c18f0042226a00bc0070cca09e4146801d004a458c0dc805503fa005400187290e6202dc01587451ae2513425b84ad002e03d42ba84db0f1a02fc723401580061cc413c828d282e0052012c279051a003c0068d79084651342ea85df07de226c150875904fe4b841368076803b001c00e827900061cc40329163009e375403d856f051a07f4019816904f2000c3988065009e009c81c872f0e520a342f6803b004a0cfc19c9477019a155a012c025005639bc9e2403b80da01ba019c00f027a051c97b401d800e036c00e402581ca1df40c0401d81e606e4078816904f2000c39880290e520a340f98025005635c49ec93570d8a1b0482f805f0131001e0018731009500160a690c9031242e2001c005000609e4146801d000e00ec019835503ba2442019c01d000a000c019403b88e20a1c3d882b28067001c137803b01de024a00ec279051a000c00e80b500b202dc03288970482053c0a9812f036a05a49e78b8700790086038944d01e20a8200ec0f3000609bc002c281006600140da801c800b00cc0108279051a001444b8003007e05a401e403f84f20a34002803300e25134068818e803b008400e8005000609e414683210c7e069c12093cf02a6053c097403d816a049a019c021003a09e4146800503721cac39287510c6a0a1c0198d710f62084423b8169007a015c368835b05a200aa01ec713005500ce0028279051a224400b8287112e0084392831f09621cac019801d000612b401e8237007e0d9c2ba84db008209c402187e927a2028c0a98f3a80870a341388279016501063798309260900fe395803d04f20a3400280210e4a1d4400e81b9278a20f4015403d852a1e840ba402b805606f2019c021003a09e41468005112e06e41b787450e860da42b38319006612dc0d280cd037900ce13c800500420a342b88567003a000c3d885ad048202e40a98d6a804309e40028883051a066c0689486803b09e41468005112e0084392831f112212c4395801d0372149c0da93cf0fd205ec0f18f6d1e8e3dac7ac84e701c20be465d4021800609e405b8279000a0a34038944d03864ebc00e88970042442c0bc910e804335c413c802102f243c489d913905f21d7c66d803319a9008689486a72259007613c828d000a000c883801d223a02dc038944d22421aa488c401d84f20a3425888911ebe0564029906e800b000c002801d0042446436290f4804309e401f8005000600740568021007a06e402080450d8a09e406981b51b0241cc0218180808b09e4002801d007e000c0568041004200f439281b9043a0c7c362912f04fa43ba020d0f9026a43da01ec3d121f243dc09a90f48043442c8848135220d007601f87250e56001400181b904f20a342938045036a01040b48075007a01fc010831f003a013408e801f279e4f9411191af278a06f2026c37f009a01e40a783d1213901e68d5862905fe335a010c27900060a3401e8215043a118411a855708de008203ac7250e56000c096813100ea02ec00f8265150e29e438c8773151101060b4828d0082011401f87250e56001413c80790e320cc4168824b006616fc695407984e200cc0f48cd6808309e40968131008205a417e80ba807b00f40524041825a011401f87250e56001419882d102d209e414680bb0066010203ac04d09fe483c0a790b6809b486c0a790c0808b06d40b4803f0e4a1cac00281b904f2149c026812d12ae02ec53d8331021e0b440228b5e809b00fc392872b000a06e4146824f0e32) (q (ReplayFast.packedGroup 5 0x82002c001036a06e4001875d007e1c0a001c001036a000c01682c50031000e0068003025a05a400e80050e3201a40104005801a000c0da8001002e033c008801880071df40018001036a050c5814001800206e41438009000a002c00381bc801700240dc8169003e0072002c039000200340dc8169025a002c00285550772102496e8d04800b002c002800d025a00040dc861b0f921ef47668cf50b122a8ca47817d02fe305464381070142004406281d5177d002e143800103720e3400381228013002c00e8289082a00240e44001802a00341bf801d058a00b401e800100260cec3be8777196a339c086812b001d005601c802306fe06e40b48777003606f401585550029006e00683ab000a004400d80251a5a1d3c61a4025801a0eac0028017185217f460440238e3200140dc801d0016000c0348041004e00bc01182a9004a4c641158344804f002c00e806903e2008c25b80f50ade012a012c00b050a001400e92f10eca0d8c1ac800300d201040178023013a1c8c0f3400d801a06e40b4801d007e07ac016801f8e3201a40a28031003d0036001877d028600940b480bb001a0dfc0dc8b7d061a2d4438c81ea804b05a40dc802d058a07aa006c169017606e40da8a7b004a033c001800d00a20b14240402582d206d40088a87037208ca00cc77d08d1004e1a08000801b14b4151824702d206d400680132142043c00b8a7f0cda47fc0a18684802f0a8c1be80390275004e006852d00720a8c0da8247069a04748e780290532006c342400d836a05a429682a306fa13d400685ed26724284087811100163e0c47e815902761e1c53b400d854600340058018801b06d429682a31d1a3a3c00b81128013009c07c860b02d200242f6800c801308bc07c80270c1605a40048013004a0a443879394804b002416680130a2a0a3c03980f9004e182c00e88cd034605a46a38575117a4e5438a8034802700740b485ed1179002615880f9004e182c00e88cd034604540398008801b0a4415340098012044a005c0030072004c13084590162004c0478089011a03cc07882a504c200ec006845908a606d4153829b03ee0094022804300921b14924927320be47048948037037e09d40a8800b219203dc08d404381e6004c130845908a6003414d82a703ee0094022808f0112023407882a5007605a402183e1008e01263629014808f0114362804520be020c8e04045a3e63fec24291e080770b2c9588044801b1afc009826108b200e405882610026022415280f101e6023404782cb00760034022c28716420a0c14f80e90abe0494107400d801a0112014c2d70239003601d801304c2) (ReplayFast.packedGroup 0 0x6d40008003037200145708169003a00b438c80690066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35317 : (runProg 6 (evenMask 217) (s35317,get4 s35317 0) p35317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z6987,(R u1 Z3 1)⟩,⟨Z971,Z4546,(R Z7670 u88 88),Z971⟩,⟨Z1761,Z5434,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6212,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3830,Z7204,(R u12 Z150 12)⟩,⟨Z1167,(R Z5066 u106 106),(R Z7805 u104 104),Z1167⟩,⟨Z1931,Z5597,Z1931,Z1931⟩,⟨(R Z2782 u120 120),(R Z6454 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R Z7339 u88 88),(R u65 Z446 65)⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨Z2210,(R Z5733 u106 106),Z2210,Z2210⟩,⟨(R u124 Z3028 124),(R Z6608 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z696,Z4376,Z7534,Z696⟩,⟨(R u29 Z1504 29),Z5305,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6030,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z6821 u88 88) u104 104),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7039,(R u65 Z30 65)⟩,⟨Z1030,Z4583,Z7699,Z1030⟩,⟨(R u103 Z1810 103),Z5472,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2578 49),Z6256,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3876,(R Z7231 u88 88),Z247⟩,⟨(R u56 Z1210 56),Z5092,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1971 u104 104),Z5624,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6484 u88 88),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4246,Z7358,(R Z510 u106 106)⟩,⟨Z1411,Z5213,Z1411,Z1411⟩,⟨Z2239,Z5782,Z2239,Z2239⟩,⟨(R u124 Z3081 124),Z6658,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4426,(R (R Z7570 u88 88) u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),(R Z5343 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z6844,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7096,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z4651 u106 106),Z7736,(R u93 Z1082 93)⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z6358,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z4135,Z7255,Z290⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R (R u103 Z2027 103) u104 104),Z5661,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6522,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4277 u20 20),(R Z7489 u88 88),(R Z559 u76 76)⟩,⟨(R u124 Z1454 124),Z5242,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2274 124),Z5856,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6726,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4467,(R Z7606 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5367 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 Z2452 64),(R Z6124 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3455,Z6866,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R Z7147 u104 104),(R u1 Z100 1)⟩,⟨Z1140,Z4702,(R Z7770 u104 104),Z1140⟩,⟨Z1864,Z5541,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6410,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4170,(R Z7312 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1352,Z5147,Z1352,Z1352⟩,⟨Z2150,Z5697,Z2150,Z2150⟩,⟨(R u124 Z2973 124),Z6564,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4330,Z7512,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5267,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6770,Z3237,Z3237⟩⟩,⟨⟨Z926,Z4508,(R Z7646 u88 88),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5401 u20 20) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6184,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z6948,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6995,(R u1 Z8 1)⟩,⟨Z983,Z4551,(R Z7678 u88 88),Z983⟩,⟨Z1774,Z5442,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6220,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3848,Z7208,(R u72 Z174 72)⟩,⟨Z1187,Z5072,Z7818,Z1187⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨(R Z2786 u120 120),(R (R Z6462 u88 88) u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4215,Z7344,(R u12 Z460 12)⟩,⟨Z1385,Z5186,Z1385,Z1385⟩,⟨Z2219,Z5741,Z2219,Z2219⟩,⟨(R u124 Z3032 124),(R Z6616 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4386,(R Z7540 u104 104),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),(R Z5317 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6036,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z6826 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7054,Z35⟩,⟨(R Z1037 u88 88),(R Z4594 u106 106),(R Z7707 u104 104),(R Z1037 u88 88)⟩,⟨Z1820,Z5480,Z1820,Z1820⟩,⟨(R u49 Z2588 49),(R Z6264 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3881,Z7238,Z267⟩,⟨(R u29 Z1255 29),Z5100,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R Z5637 u106 106),Z1975,Z1975⟩,⟨(R u56 Z2846 56),Z6496,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z515 12),Z4251,(R Z7371 u104 104),(R u12 Z515 12)⟩,⟨(R u12 Z1416 12),Z5220,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2243,(R Z5801 u106 106),Z2243,Z2243⟩,⟨(R u124 Z3088 124),Z6668,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4434,(R Z7576 u88 88),(R u80 Z806 80)⟩,⟨(R u29 Z1555 29),(R Z5350 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6078,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3378,Z6849,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7118,(R u65 Z67 65)⟩,⟨Z1096,(R Z4656 u106 106),(R Z7742 u104 104),Z1096⟩,⟨Z1836,Z5522,Z1836,Z1836⟩,⟨(R u124 Z2662 124),Z6374,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z298,Z4142,(R Z7266 u104 104),Z298⟩,⟨Z1327,Z5128,Z1327,Z1327⟩,⟨(R u56 Z2042 56),Z5667,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),(R Z6538 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4292 u20 20),(R Z7493 u104 104),(R Z563 u76 76)⟩,⟨(R u29 Z1469 29),Z5248,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z5956,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6752 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4478,Z7625,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5373 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6138 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3462,Z6875,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7175,(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z4707,Z7776,(R Z1145 u88 88)⟩,⟨Z1868,Z5558,Z1868,Z1868⟩,⟨(R u56 Z2748 56),(R Z6418 u104 104),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4183,(R Z7320 u88 88),(R u103 Z342 103)⟩,⟨Z1356,Z5152,Z1356,Z1356⟩,⟨Z2157,Z5708,Z2157,Z2157⟩,⟨(R u124 Z2985 124),Z6576,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4342 u106 106),Z7516,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5275,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z5998 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),Z6774,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z932,Z4514,(R Z7653 u88 88),Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6191,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z6952,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7004,(R u65 Z22 65)⟩,⟨Z988,Z4556,(R Z7689 u104 104),Z988⟩,⟨Z1789,Z5454,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6238,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3855,Z7213,(R Z191 u76 76)⟩,⟨Z1193,(R (R Z5081 u20 20) u106 106),Z7835,Z1193⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨Z2828,(R Z6470 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z475 12),(R Z4227 u106 106),Z7348,(R u12 Z475 12)⟩,⟨Z1396,(R Z5198 u20 20),Z1396,Z1396⟩,⟨Z2225,Z5752,Z2225,Z2225⟩,⟨Z3037,Z6630,Z3037,Z3037⟩⟩,⟨⟨Z724,Z4399,Z7546,Z724⟩,⟨(R u93 Z1528 93),(R Z5328 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6048,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3327,Z6832,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7085,(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),Z4603,Z7716,(R Z1041 u88 88)⟩,⟨Z1824,Z5494,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6270,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4122,Z7243,(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),(R Z5108 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2019 103),Z5645,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2850 56),(R Z6504 u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4258 u20 20),Z7377,(R u12 Z522 12)⟩,⟨Z1440,Z5225,Z1440,Z1440⟩,⟨(R u12 Z2249 12),Z5816,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3098 124),Z6680,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4446,Z7588,(R u80 Z813 80)⟩,⟨(R u29 Z1565 29),(R Z5354 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3386,(R Z6856 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7129 u104 104),(R u65 Z71 65)⟩,⟨Z1111,(R Z4671 u106 106),(R Z7746 u104 104),Z1111⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u124 Z2674 124),Z6382,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4148,Z7278,(R Z321 u8 8)⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z569 12),(R Z4308 u20 20),(R Z7502 u88 88),(R u12 Z569 12)⟩,⟨(R u29 Z1474 29),Z5256,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z5966,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3202,(R Z6756 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z907 u20 20),(R Z4488 u106 106),(R Z7637 u88 88),(R Z907 u20 20)⟩,⟨(R u64 Z1624 64),(R Z5380 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2498 49),Z6150,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3467,Z6901,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7179,(R u65 Z118 65)⟩,⟨Z1149,Z4732,Z7789,Z1149⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5579,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,Z6428,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4190 u20 20),Z7326,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1360,Z5159,Z1360,Z1360⟩,⟨Z2161,Z5715,Z2161,Z2161⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4352,Z7524,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5283,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6006,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3267 64),Z6801,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4526 u106 106),(R (R Z7660 u88 88) u104 104),(R Z957 u20 20)⟩,⟨Z1734,Z5419,Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z6198,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,Z6964,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7016,(R u65 Z26 65)⟩,⟨Z1023,Z4570,Z7694,Z1023⟩,⟨(R u103 Z1798 103),Z5459,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),Z6250,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7220,(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5088,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z5616,Z1957,Z1957⟩,⟨(R u103 Z2832 103),(R Z6476 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4232,(R Z7354 u104 104),(R Z506 u76 76)⟩,⟨Z1407,(R Z5206 u20 20),Z1407,Z1407⟩,⟨Z2235,(R Z5773 u106 106),Z2235,Z2235⟩,⟨Z3043,Z6638,Z3043,Z3043⟩⟩,⟨⟨(R Z748 u16 16),Z4414,Z7553,(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5338 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6058,Z2382,Z2382⟩,⟨Z3339,(R Z6840 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7089,(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),Z4618,Z7725,(R u29 Z1057 29)⟩,⟨Z1828,Z5502,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6278,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4128 u20 20),(R Z7249 u104 104),(R u72 Z286 72)⟩,⟨Z1304,Z5116,Z1304,Z1304⟩,⟨(R u103 Z2023 103),Z5654,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6514,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z551,(R Z4270 u20 20),Z7384,Z551⟩,⟨(R u124 Z1446 124),Z5234,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u12 Z2257 12),(R Z5845 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z3102 124),Z6694,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4451,Z7592,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1569 29),(R Z5362 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z6114,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3437,(R Z6860 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R Z7137 u104 104),(R u1 Z90 1)⟩,⟨Z1118,Z4686,Z7754,Z1118⟩,⟨Z1854,(R Z5535 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z6402 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4163 u106 106),(R Z7308 u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1348,(R Z5141 u106 106),Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R Z5688 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2967 u60 60),Z6554,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4318,(R Z7506 u88 88),(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),(R Z5261 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R Z5982 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3208 u128 128),Z6766,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z922,Z4495,(R Z7641 u88 88),Z922⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5388 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2508 113),Z6171,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R Z6909 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7183,(R u65 Z128 65)⟩,⟨Z1156,Z5061,(R Z7800 u104 104),Z1156⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5589,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,Z6436,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z4203,(R (R Z7335 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1369,(R Z5172 u106 106),Z1369,Z1369⟩,⟨Z2198,Z5720,Z2198,Z2198⟩,⟨(R Z3020 u60 60),Z6596,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4368,Z7529,(R Z692 u16 16)⟩,⟨Z1500,(R Z5297 u106 106),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6014,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3274 64),Z6813,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z962,Z4533,(R (R Z7664 u88 88) u104 104),Z962⟩,⟨Z1750,Z5429,Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6206,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R Z6975 u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,Z6992,(R u1 Z4 1)⟩,⟨Z972,Z4547,(R Z7673 u88 88),Z972⟩,⟨(R Z1762 u106 106),(R Z5436 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2531 49),Z6214,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3842,Z7205,(R u12 Z156 12)⟩,⟨Z1169,Z5067,(R Z7806 u104 104),Z1169⟩,⟨Z1936,Z5598,Z1936,Z1936⟩,⟨(R Z2783 u120 120),(R Z6456 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4211,(R Z7340 u88 88),(R u65 Z447 65)⟩,⟨Z1382,Z5181,Z1382,Z1382⟩,⟨Z2211,(R Z5736 u106 106),Z2211,Z2211⟩,⟨(R u124 Z3029 124),(R Z6610 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4378,Z7536,(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z5306,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6032,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R Z6822 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7042,(R u65 Z31 65)⟩,⟨Z1031,Z4584,Z7700,Z1031⟩,⟨Z1815,(R Z5474 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6258,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z255,Z3878,(R Z7232 u88 88),Z255⟩,⟨(R u56 Z1216 56),Z5093,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1972 u104 104),(R Z5632 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2843 56),(R Z6486 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4247,(R Z7362 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1412,(R Z5215 u106 106),Z1412,Z1412⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨(R u124 Z3082 124),Z6660,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4427,(R Z7571 u88 88),(R u80 Z758 80)⟩,⟨Z1552,(R (R Z5345 u20 20) u106 106),Z1552,Z1552⟩,⟨(R u45 Z2395 45),(R Z6070 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R Z7099 u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4652 u106 106),Z7737,(R u93 Z1083 93)⟩,⟨Z1833,Z5519,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6362,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z4136,(R Z7257 u104 104),Z291⟩,⟨Z1322,Z5125,Z1322,Z1322⟩,⟨(R (R u103 Z2028 103) u104 104),Z5662,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u56 Z2859 56),Z6526,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4278 u20 20),Z7490,(R Z560 u76 76)⟩,⟨(R u124 Z1457 124),Z5245,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2276 124),Z5862,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6738,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R Z7607 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5368 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z6130,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R Z7148 u104 104),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z4703,(R Z7771 u104 104),(R Z1142 u88 88)⟩,⟨(R Z1865 u104 104),Z5549,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,Z6412,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z334 72),Z4171,Z7313,(R u72 Z334 72)⟩,⟨Z1353,Z5148,Z1353,Z1353⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨(R u124 Z2976 124),(R Z6570 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4332,Z7513,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5270 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z5992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3255,(R Z6771 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z927,Z4510,(R Z7647 u88 88),Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5403 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6186 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,Z6949,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z6996,(R u1 Z18 1)⟩,⟨Z984,Z4552,(R Z7679 u88 88),Z984⟩,⟨(R Z1786 u39 39),Z5443,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),Z6222,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3850,Z7209,(R u72 Z179 72)⟩,⟨Z1190,(R Z5075 u20 20),Z7824,Z1190⟩,⟨Z1945,Z5603,Z1945,Z1945⟩,⟨Z2787,(R (R Z6464 u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z466,Z4218,(R Z7345 u104 104),Z466⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨Z2220,Z5742,Z2220,Z2220⟩,⟨(R u124 Z3033 124),(R Z6618 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4387,(R Z7542 u104 104),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),(R Z5318 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6038,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3321,Z6829,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7082,(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R Z4595 u106 106),(R Z7708 u104 104),(R Z1038 u88 88)⟩,⟨Z1821,(R Z5489 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6266,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3882,Z7239,(R Z269 u8 8)⟩,⟨(R u29 Z1260 29),Z5101,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1976 u104 104),Z5638,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2847 56),Z6498,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u12 Z518 12),Z4252,(R Z7372 u104 104),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),Z5221,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2244,Z5805,Z2244,Z2244⟩,⟨(R u124 Z3092 124),Z6674,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4435,Z7578,(R u80 Z807 80)⟩,⟨(R u29 Z1556 29),(R Z5351 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3382,Z6850,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7120 u104 104),(R u65 Z68 65)⟩,⟨Z1101,(R Z4666 u106 106),(R Z7743 u104 104),Z1101⟩,⟨Z1837,Z5523,Z1837,Z1837⟩,⟨(R u124 Z2663 124),Z6377,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z300,Z4143,(R Z7267 u104 104),Z300⟩,⟨Z1328,Z5129,Z1328,Z1328⟩,⟨(R u56 Z2044 56),Z5670,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2927 113),(R Z6540 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,(R Z4294 u20 20),Z7494,Z564⟩,⟨(R u29 Z1470 29),Z5249,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5958,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3169 64),Z6753,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z883,Z4479,(R Z7633 u88 88),Z883⟩,⟨(R u93 Z1594 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z6140 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z6876,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7176 u88 88),(R u65 Z115 65)⟩,⟨Z1146,Z4708,Z7777,Z1146⟩,⟨(R Z1869 u104 104),(R Z5567 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2749 56),(R Z6420 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4186,Z7321,(R u103 Z345 103)⟩,⟨Z1357,Z5155,Z1357,Z1357⟩,⟨Z2158,(R Z5710 u106 106),Z2158,Z2158⟩,⟨(R u124 Z2987 124),Z6578,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4347,Z7517,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5276,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6000 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),Z6776,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z933,Z4515,(R Z7654 u88 88),Z933⟩,⟨Z1712,(R Z5411 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6192,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z6953,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7009 u104 104),(R u65 Z23 65)⟩,⟨Z1017,(R Z4563 u106 106),Z7690,Z1017⟩,⟨(R Z1791 u39 39),Z5455,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3856,Z7216,Z194⟩,⟨(R Z1195 u88 88),(R Z5083 u20 20),Z7844,(R Z1195 u88 88)⟩,⟨Z1949,(R Z5610 u106 106),Z1949,Z1949⟩,⟨(R u103 Z2829 103),(R Z6471 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z478,(R Z4228 u106 106),Z7349,Z478⟩,⟨Z1400,(R Z5199 u20 20),Z1400,Z1400⟩,⟨Z2230,Z5760,Z2230,Z2230⟩,⟨Z3038,Z6632,Z3038,Z3038⟩⟩,⟨⟨(R Z745 u16 16),Z4402,Z7547,(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5329 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6050,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,Z6833,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7086,(R u1 Z40 1)⟩,⟨Z1042,Z4604,Z7718,Z1042⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6272,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4123,Z7245,(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),Z5110,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2020 103),Z5646,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6506,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z524,(R Z4260 u20 20),Z7378,Z524⟩,⟨Z1441,Z5229,Z1441,Z1441⟩,⟨(R u12 Z2251 12),(R Z5838 u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6682,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4447,(R Z7589 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1566 29),(R Z5357 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6088,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3388,(R Z6857 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z87,Z3718,Z7130,Z87⟩,⟨Z1114,(R Z4672 u106 106),Z7748,Z1114⟩,⟨Z1848,Z5531,Z1848,Z1848⟩,⟨(R Z2677 u120 120),Z6384,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4149,Z7284,(R (R Z322 u8 8) u39 39)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5678,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z573 12),(R Z4310 u20 20),(R Z7503 u88 88),(R u12 Z573 12)⟩,⟨(R u29 Z1476 29),Z5257,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z5974,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3205 u128 128),Z6757,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z908,Z4492,(R Z7638 u88 88),Z908⟩,⟨(R Z1627 u16 16),(R Z5381 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6154,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z6903,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7180 u104 104),(R u65 Z125 65)⟩,⟨Z1151,Z5058,(R Z7797 u104 104),Z1151⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6430,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4194,(R Z7332 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1362,Z5160,Z1362,Z1362⟩,⟨Z2162,Z5716,Z2162,Z2162⟩,⟨Z3012,Z6586,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4362,Z7525,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5284,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3268 64),Z6808,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4527 u106 106),(R (R Z7661 u88 88) u104 104),(R Z958 u20 20)⟩,⟨Z1735,Z5422,Z1735,Z1735⟩,⟨Z2522,Z6200,Z2522,Z2522⟩,⟨Z3538,(R Z6971 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7017,(R u65 Z27 65)⟩,⟨Z1024,Z4571,Z7695,Z1024⟩,⟨Z1799,Z5462,Z1799,Z1799⟩,⟨Z2574,Z6251,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7227 u88 88),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z5089,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,(R Z5618 u106 106),Z1967,Z1967⟩,⟨(R u103 Z2833 103),(R Z6478 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4234,Z7355,(R (R Z507 u76 76) u106 106)⟩,⟨Z1408,(R Z5207 u20 20),Z1408,Z1408⟩,⟨Z2236,Z5774,Z2236,Z2236⟩,⟨Z3044,Z6640,Z3044,Z3044⟩⟩,⟨⟨(R Z749 u16 16),Z4418,Z7555,(R Z749 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5340 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6060,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z6841,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7091,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4619,(R Z7733 u104 104),(R u93 Z1070 93)⟩,⟨Z1829,Z5508,Z1829,Z1829⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4130,Z7250,(R u72 Z287 72)⟩,⟨Z1307,Z5117,Z1307,Z1307⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5656 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6516,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z555,(R Z4271 u20 20),Z7386,Z555⟩,⟨(R u124 Z1448 124),Z5236,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u12 Z2260 12),(R Z5846 u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6723 u104 104),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4452,(R Z7597 u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5363 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6116,Z2435,Z2435⟩,⟨Z3451,(R Z6861 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,Z7138,(R u1 Z91 1)⟩,⟨Z1119,Z4687,Z7757,Z1119⟩,⟨Z1858,Z5536,Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R Z6404 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4164 u106 106),Z7309,(R u72 Z329 72)⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨(R Z2133 u106 106),(R Z5692 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2969 u60 60),Z6556,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4322,(R Z7507 u88 88),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),Z5262,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z5984 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z6767 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z923,Z4496,(R Z7643 u88 88),Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5389 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6172,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,Z6918,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7185,(R u65 Z129 65)⟩,⟨Z1158,Z5062,(R Z7801 u104 104),Z1158⟩,⟨Z1924,Z5592,Z1924,Z1924⟩,⟨Z2779,Z6442,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R Z7336 u88 88),(R u65 Z434 65)⟩,⟨Z1370,(R Z5173 u106 106),Z1370,Z1370⟩,⟨Z2199,Z5723,Z2199,Z2199⟩,⟨(R Z3021 u60 60),(R Z6602 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4370,(R Z7531 u104 104),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6818 u88 88),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z967,Z4534,(R (R Z7665 u88 88) u104 104),Z967⟩,⟨Z1751,Z5431,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z6207,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,(R Z6976 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z6993 u104 104),(R u1 Z6 1)⟩,⟨Z979,Z4548,(R Z7674 u88 88),Z979⟩,⟨(R Z1763 u106 106),Z5438,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2532 49),Z6216,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3843,Z7206,(R (R Z164 u8 8) u20 20)⟩,⟨Z1170,Z5068,(R Z7808 u104 104),Z1170⟩,⟨Z1937,Z5599,Z1937,Z1937⟩,⟨(R Z2784 u120 120),(R Z6458 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,Z4212,(R Z7341 u88 88),Z455⟩,⟨Z1383,Z5182,Z1383,Z1383⟩,⟨Z2212,(R Z5737 u106 106),Z2212,Z2212⟩,⟨(R u124 Z3030 124),(R Z6612 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4379,Z7537,(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),Z5312,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6034,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,(R Z6823 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7043,(R u65 Z32 65)⟩,⟨Z1035,Z4587,(R Z7705 u104 104),Z1035⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6260,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z256,Z3879,(R Z7233 u88 88),Z256⟩,⟨(R (R Z1222 u8 8) u20 20),Z5096,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z1973 u104 104),(R Z5633 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2844 56),(R Z6488 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z512,Z4248,Z7364,Z512⟩,⟨Z1413,Z5216,Z1413,Z1413⟩,⟨Z2241,(R Z5796 u106 106),Z2241,Z2241⟩,⟨(R u124 Z3086 124),Z6662,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z776,Z4428,(R Z7572 u88 88),Z776⟩,⟨Z1553,(R Z5346 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R Z6072 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3373,Z6846,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z7107 u88 88),(R u65 Z65 65)⟩,⟨Z1091,(R Z4654 u106 106),Z7738,Z1091⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨Z292,Z4138,Z7259,Z292⟩,⟨Z1323,Z5126,Z1323,Z1323⟩,⟨(R u103 Z2029 103),(R Z5665 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6534,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4280 u20 20),Z7491,(R Z561 u76 76)⟩,⟨(R Z1460 u76 76),Z5246,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u124 Z2285 124),Z5868,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6741,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4472,(R Z7608 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5371 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),Z6132,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3458,Z6871,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,Z7153,(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z4704,(R Z7772 u104 104),(R Z1143 u88 88)⟩,⟨(R Z1866 u104 104),Z5550,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,Z6414,Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4172,Z7314,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1354,(R Z5150 u106 106),Z1354,Z1354⟩,⟨Z2152,Z5701,Z2152,Z2152⟩,⟨Z2979,(R Z6572 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4334,(R Z7514 u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5271,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z5994,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z6772,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z930,Z4511,(R Z7649 u88 88),Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5406 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6188 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,Z6950,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R Z7001 u104 104),(R u65 Z19 65)⟩,⟨Z985,Z4553,(R Z7680 u88 88),Z985⟩,⟨(R Z1787 u39 39),Z5449,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),Z6224,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3852,Z7210,(R u72 Z180 72)⟩,⟨Z1191,(R Z5077 u20 20),Z7825,Z1191⟩,⟨Z1946,Z5606,Z1946,Z1946⟩,⟨(R u56 Z2796 56),(R Z6466 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z471 12),Z4219,Z7346,(R u12 Z471 12)⟩,⟨Z1394,(R Z5196 u20 20),Z1394,Z1394⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R u124 Z3034 124),(R Z6620 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z715,Z4388,(R Z7543 u104 104),Z715⟩,⟨(R u29 Z1510 29),(R (R Z5320 u20 20) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6040,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7083 u88 88),(R u1 Z37 1)⟩,⟨Z1039,Z4599,(R Z7710 u104 104),Z1039⟩,⟨Z1822,(R Z5492 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6267,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3883,(R Z7240 u104 104),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),Z5103,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2015 103),Z5641,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6500,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4254 u20 20),(R Z7373 u104 104),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),Z5223,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2246 12),Z5806,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3093 124),Z6676,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4442 u106 106),(R Z7580 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1557 29),(R Z5352 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3384,Z6851,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7124,(R u65 Z69 65)⟩,⟨Z1107,(R Z4667 u106 106),(R Z7744 u104 104),Z1107⟩,⟨Z1838,Z5526,Z1838,Z1838⟩,⟨(R u124 Z2668 124),Z6378,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z314,Z4146,(R Z7268 u104 104),Z314⟩,⟨Z1329,Z5132,Z1329,Z1329⟩,⟨(R u56 Z2047 56),Z5671,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2928 113),Z6542,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4296 u20 20),Z7495,(R u12 Z567 12)⟩,⟨(R u29 Z1472 29),(R Z5251 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),Z5962,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,Z6754,Z3183,Z3183⟩⟩,⟨⟨(R Z904 u20 20),(R Z4486 u106 106),(R (R Z7635 u88 88) u104 104),(R Z904 u20 20)⟩,⟨(R u93 Z1595 93),(R Z5376 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z6146,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3464,Z6887,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7177,(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z4730,Z7782,(R Z1147 u88 88)⟩,⟨(R Z1870 u104 104),(R Z5571 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2750 56),Z6422,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4187,Z7322,(R u103 Z346 103)⟩,⟨Z1358,Z5156,Z1358,Z1358⟩,⟨Z2159,Z5711,Z2159,Z2159⟩,⟨Z2990,Z6580,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4350,Z7522,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5279,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6002,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z6777,Z3263,Z3263⟩⟩,⟨⟨Z934,Z4516,(R Z7655 u88 88),Z934⟩,⟨Z1723,(R Z5417 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6194,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z6956,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7010 u104 104),(R u65 Z24 65)⟩,⟨Z1018,Z4565,Z7691,Z1018⟩,⟨(R u103 Z1796 103),(R Z5457 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),(R Z6246 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3857,Z7217,(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R Z5086 u20 20),Z7846,(R Z1196 u88 88)⟩,⟨Z1950,Z5612,Z1950,Z1950⟩,⟨(R u103 Z2830 103),(R Z6472 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z491,Z4230,Z7351,Z491⟩,⟨Z1403,(R Z5202 u20 20),Z1403,Z1403⟩,⟨Z2231,(R Z5768 u106 106),Z2231,Z2231⟩,⟨Z3041,Z6634,Z3041,Z3041⟩⟩,⟨⟨(R Z746 u16 16),Z4403,Z7549,(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5330 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),(R Z6054 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,Z6834,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z7087 u104 104),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4614,Z7719,(R u29 Z1044 29)⟩,⟨Z1826,Z5498,Z1826,Z1826⟩,⟨(R u113 Z2604 113),Z6274,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z4124,Z7246,Z281⟩,⟨(R u93 Z1293 93),Z5113,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),Z5652,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2852 56),Z6510,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z531,(R Z4262 u20 20),Z7379,Z531⟩,⟨(R u124 Z1443 124),Z5230,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2253,(R Z5841 u106 106),Z2253,Z2253⟩,⟨(R (R u124 Z3100 124) u128 128),Z6684,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4448,Z7590,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1567 29),(R Z5358 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6090,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3433,(R Z6858 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7131,Z88⟩,⟨Z1116,Z4675,Z7749,Z1116⟩,⟨Z1852,Z5532,Z1852,Z1852⟩,⟨Z2681,Z6386,Z2681,Z2681⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4155,Z7285,(R (R Z323 u8 8) u39 39)⟩,⟨Z1345,Z5138,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5679,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2956,Z6550,Z2956,Z2956⟩⟩,⟨⟨(R u12 Z574 12),Z4314,(R (R Z7504 u88 88) u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),Z5258,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z5978,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3206 u128 128),Z6758,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z920,Z4493,(R Z7639 u88 88),Z920⟩,⟨(R u80 Z1638 80),(R (R Z5383 u20 20) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),Z6156,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R Z6905 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7181,(R u65 Z126 65)⟩,⟨Z1154,Z5059,(R Z7798 u104 104),Z1154⟩,⟨(R u109 Z1906 109),Z5586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6432,Z2770,Z2770⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4198,(R Z7333 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1364,Z5163,Z1364,Z1364⟩,⟨Z2189,(R Z5718 u106 106),Z2189,Z2189⟩,⟨Z3016,Z6588,Z3016,Z3016⟩⟩,⟨⟨Z671,Z4366,Z7526,Z671⟩,⟨(R u93 Z1498 93),(R Z5293 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6010,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6810 u104 104),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4530,(R (R Z7662 u88 88) u104 104),(R Z959 u20 20)⟩,⟨Z1736,(R Z5424 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z6202 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R Z6973 u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7025,(R u65 Z28 65)⟩,⟨Z1025,Z4572,(R Z7697 u104 104),Z1025⟩,⟨(R u103 Z1808 103),Z5463,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,Z6252,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7228 u88 88),(R u65 Z232 65)⟩,⟨Z1203,Z5090,Z1203,Z1203⟩,⟨Z1968,Z5620,Z1968,Z1968⟩,⟨(R Z2835 u120 120),(R Z6480 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4235,Z7356,(R (R Z508 u76 76) u106 106)⟩,⟨Z1409,Z5209,Z1409,Z1409⟩,⟨Z2237,Z5778,Z2237,Z2237⟩,⟨Z3051,Z6654,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z755 80),Z4422,Z7559,(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z5341 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6062,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7092,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4620,Z7734,(R u93 Z1076 93)⟩,⟨Z1830,Z5510,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6354 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4131,Z7251,(R u72 Z288 72)⟩,⟨Z1309,Z5118,Z1309,Z1309⟩,⟨(R (R u103 Z2025 103) u104 104),Z5657,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u56 Z2856 56),Z6518,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z556,(R Z4274 u20 20),Z7390,Z556⟩,⟨Z1450,Z5238,Z1450,Z1450⟩,⟨(R Z2263 u60 60),(R Z5852 u106 106),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6724,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,Z7598,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5364 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2441 64),Z6118,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3452,Z6863,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7145 u104 104),(R u1 Z92 1)⟩,⟨Z1121,Z4691,Z7761,Z1121⟩,⟨Z1859,Z5537,Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z6406,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4166,Z7310,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1350,Z5143,Z1350,Z1350⟩,⟨Z2138,Z5693,Z2138,Z2138⟩,⟨(R Z2970 u60 60),Z6558,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4326,(R Z7508 u88 88),(R u12 Z581 12)⟩,⟨(R u93 Z1486 93),Z5263,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z5986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z6768,Z3211,Z3211⟩⟩,⟨⟨Z924,Z4506,(R (R Z7644 u88 88) u104 104),Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5397 u20 20) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6178,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z6946,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7202,(R u65 Z130 65)⟩,⟨Z1160,Z5063,(R Z7803 u104 104),Z1160⟩,⟨Z1925,Z5593,Z1925,Z1925⟩,⟨Z2780,(R Z6450 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4207,(R Z7337 u88 88),(R u65 Z440 65)⟩,⟨Z1374,(R Z5176 u106 106),Z1374,Z1374⟩,⟨Z2206,Z5724,Z2206,Z2206⟩,⟨(R Z3023 u60 60),(R Z6604 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4374,Z7532,(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5301,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z6819 u88 88),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z968,Z4535,(R Z7667 u88 88),Z968⟩,⟨(R Z1759 u106 106),Z5432,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2528 49),Z6208,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3563,Z6982,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z6994,(R u1 Z7 1)⟩,⟨Z980,Z4550,(R Z7676 u88 88),Z980⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6218,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3847,(R Z7207 u104 104),(R u72 Z173 72)⟩,⟨Z1172,Z5071,(R Z7810 u104 104),Z1172⟩,⟨Z1940,(R Z5601 u106 106),Z1940,Z1940⟩,⟨Z2785,(R Z6460 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z459,Z4214,Z7343,Z459⟩,⟨Z1384,Z5185,Z1384,Z1384⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R u124 Z3031 124),(R Z6614 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4382,(R Z7539 u104 104),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),(R Z5313 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6035,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R Z6824 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7045 u104 104),(R u65 Z34 65)⟩,⟨(R Z1036 u88 88),Z4588,(R Z7706 u104 104),(R Z1036 u88 88)⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z6262 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z264,Z3880,(R Z7234 u88 88),Z264⟩,⟨Z1254,Z5097,Z1254,Z1254⟩,⟨(R Z1974 u104 104),(R Z5636 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6494,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4250,(R Z7370 u104 104),(R u12 Z513 12)⟩,⟨Z1414,Z5217,Z1414,Z1414⟩,⟨Z2242,(R Z5797 u106 106),Z2242,Z2242⟩,⟨(R u124 Z3087 124),Z6664,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4430,(R Z7573 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1554 29),(R Z5347 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6074,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,(R Z6848 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R (R Z7110 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1095,(R Z4655 u106 106),(R Z7741 u104 104),Z1095⟩,⟨Z1835,Z5521,Z1835,Z1835⟩,⟨(R (R Z2652 u20 20) u60 60),Z6368,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z293,Z4139,(R Z7265 u104 104),Z293⟩,⟨Z1324,Z5127,Z1324,Z1324⟩,⟨Z2041,Z5666,Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6536,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4288 u20 20) u106 106),Z7492,(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5954,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6748,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4474,Z7612,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5372 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2474 80),Z6134,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3460,Z6872,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7165,(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z4706,(R Z7773 u104 104),(R Z1144 u88 88)⟩,⟨(R Z1867 u104 104),Z5554,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2736 56),Z6416,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4182,Z7316,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1355,Z5151,Z1355,Z1355⟩,⟨Z2156,Z5707,Z2156,Z2156⟩,⟨(R u124 Z2983 124),Z6574,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z618,Z4336,Z7515,Z618⟩,⟨(R u93 Z1491 93),Z5272,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z5996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u128 128),Z6773,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z931,Z4512,(R (R Z7652 u88 88) u104 104),Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5407 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6190,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z6951 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7002,(R u65 Z21 65)⟩,⟨Z986,Z4555,Z7688,Z986⟩,⟨(R Z1788 u39 39),Z5453,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z6228,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3854,Z7212,(R u72 Z186 72)⟩,⟨Z1192,(R Z5079 u20 20),Z7833,Z1192⟩,⟨Z1947,Z5607,Z1947,Z1947⟩,⟨(R u103 Z2827 103),(R Z6468 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4226 u106 106),Z7347,(R u12 Z472 12)⟩,⟨Z1395,(R Z5197 u20 20),Z1395,Z1395⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨(R u124 Z3035 124),(R Z6624 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z722,(R Z4394 u106 106),(R Z7544 u104 104),Z722⟩,⟨(R u93 Z1527 93),(R Z5322 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6046,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,(R Z6831 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7084,(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),Z4602,Z7713,(R Z1040 u88 88)⟩,⟨Z1823,(R Z5493 u106 106),Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z6268,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3885,Z7241,(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),Z5105,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2016 103),Z5642,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6502 u104 104),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4256 u20 20),(R Z7375 u104 104),(R u12 Z520 12)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5224,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2247,Z5810,Z2247,Z2247⟩,⟨(R u124 Z3094 124),Z6678,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4444 u106 106),Z7581,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5353 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7128,(R u65 Z70 65)⟩,⟨Z1108,(R Z4670 u106 106),(R Z7745 u104 104),Z1108⟩,⟨Z1846,Z5527,Z1846,Z1846⟩,⟨(R u124 Z2669 124),Z6379,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z317,Z4147,(R Z7270 u104 104),Z317⟩,⟨Z1330,Z5133,Z1330,Z1330⟩,⟨(R (R Z2052 u8 8) u39 39),Z5674,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),Z6544,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4306 u20 20),(R Z7501 u88 88),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z5964,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3201,Z6755,Z3201,Z3201⟩⟩,⟨⟨(R Z906 u20 20),(R Z4487 u106 106),(R Z7636 u88 88),(R Z906 u20 20)⟩,⟨Z1606,(R Z5377 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6148,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,Z6894,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7178,(R u65 Z117 65)⟩,⟨Z1148,Z4731,Z7788,Z1148⟩,⟨Z1871,Z5572,Z1871,Z1871⟩,⟨Z2754,Z6426,Z2754,Z2754⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4188,(R Z7324 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1359,(R Z5158 u106 106),Z1359,Z1359⟩,⟨Z2160,Z5712,Z2160,Z2160⟩,⟨(R Z2997 u106 106),Z6582,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4351,(R Z7523 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5280,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6004,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6798 u104 104),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z936,Z4519,(R Z7657 u88 88),Z936⟩,⟨Z1733,Z5418,Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6196,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z6957,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7011 u104 104),(R u65 Z25 65)⟩,⟨Z1019,Z4566,Z7692,Z1019⟩,⟨(R u103 Z1797 103),Z5458,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),(R Z6248 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R Z7219 u104 104),(R u1 Z206 1)⟩,⟨(R Z1197 u88 88),(R Z5087 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,Z5615,Z1956,Z1956⟩,⟨Z2831,(R Z6474 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z502,Z4231,Z7353,Z502⟩,⟨Z1406,(R Z5203 u20 20),Z1406,Z1406⟩,⟨Z2234,(R Z5772 u106 106),Z2234,Z2234⟩,⟨Z3042,Z6636,Z3042,Z3042⟩⟩,⟨⟨(R Z747 u16 16),Z4404,Z7550,(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5335 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R Z6056 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,Z6839,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7088,(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),Z4615,Z7723,(R u29 Z1056 29)⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6276,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4126 u20 20),Z7248,(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),Z5114,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),Z5653,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2853 56),Z6512,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z550,(R Z4266 u20 20),Z7383,Z550⟩,⟨Z1444,Z5233,Z1444,Z1444⟩,⟨(R u12 Z2255 12),(R Z5842 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6690,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4450,Z7591,(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),(R Z5361 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6092,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3434,(R Z6859 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,Z7132,(R u1 Z89 1)⟩,⟨Z1117,Z4676,Z7751,Z1117⟩,⟨Z1853,Z5533,Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4162 u106 106),Z7307,(R (R Z324 u8 8) u39 39)⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z5687 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6552,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z575 12),Z4316,(R Z7505 u88 88),(R u12 Z575 12)⟩,⟨(R u29 Z1483 29),Z5259,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z5980,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3207 u128 128),Z6759,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z921,Z4494,(R Z7640 u88 88),Z921⟩,⟨(R u80 Z1644 80),(R Z5385 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2507 113),Z6170,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z6907,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7182,(R u65 Z127 65)⟩,⟨Z1155,Z5060,(R Z7799 u104 104),Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5588,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,Z6434,Z2777,Z2777⟩⟩,⟨⟨Z406,Z4202,(R Z7334 u88 88),Z406⟩,⟨Z1368,Z5164,Z1368,Z1368⟩,⟨Z2197,Z5719,Z2197,Z2197⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨Z688,Z4367,Z7528,Z688⟩,⟨(R u93 Z1499 93),(R Z5296 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6811,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4531,(R (R Z7663 u88 88) u104 104),(R Z960 u20 20)⟩,⟨Z1737,Z5426,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z6204 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3542,(R (R Z6974 u88 88) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7029,(R u65 Z29 65)⟩,⟨Z1029,Z4582,Z7698,Z1029⟩,⟨(R u103 Z1809 103),Z5464,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z6254,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3875,(R (R Z7230 u88 88) u104 104),Z244⟩,⟨(R u56 Z1205 56),Z5091,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1969,Z5623,Z1969,Z1969⟩,⟨(R u56 Z2841 56),(R Z6482 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4236,Z7357,(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,Z5212,Z1410,Z1410⟩,⟨Z2238,Z5781,Z2238,Z2238⟩,⟨(R u124 Z3080 124),Z6656,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4425,(R Z7567 u88 88),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),(R Z5342 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6064,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,Z6843,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7093,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4650 u106 106),Z7735,(R u93 Z1077 93)⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6356 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4134,Z7253,(R u72 Z289 72)⟩,⟨Z1316,Z5121,Z1316,Z1316⟩,⟨(R (R u103 Z2026 103) u104 104),Z5658,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6520,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z557,(R Z4276 u20 20),Z7392,Z557⟩,⟨(R u124 Z1452 124),(R Z5240 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2273,Z5855,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6725,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4466,(R Z7605 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5366 u20 20) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2447 64),(R Z6122 u88 88),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3454,Z6864,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R Z7146 u104 104),(R u1 Z99 1)⟩,⟨Z1138,Z4692,(R Z7769 u104 104),Z1138⟩,⟨Z1860,Z5540,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z6408,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4167,Z7311,(R u72 Z332 72)⟩,⟨Z1351,Z5146,Z1351,Z1351⟩,⟨Z2144,Z5696,Z2144,Z2144⟩,⟨(R Z2972 u60 60),Z6560,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4327,(R Z7509 u88 88),(R u12 Z585 12)⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z5988,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3216 64),Z6769,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z925,Z4507,(R Z7645 u88 88),Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5398 u20 20) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z6947 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7203 u88 88),Z141⟩,⟨Z1161,Z5064,(R Z7804 u104 104),Z1161⟩,⟨Z1928,Z5596,Z1928,Z1928⟩,⟨(R Z2781 u120 120),(R Z6452 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R Z7338 u88 88),(R u65 Z441 65)⟩,⟨Z1380,(R Z5177 u106 106),Z1380,Z1380⟩,⟨Z2209,(R Z5732 u106 106),Z2209,Z2209⟩,⟨(R u124 Z3026 124),(R Z6606 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4375,Z7533,(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5302,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6024,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3280 64),(R Z6820 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z969,Z4536,(R Z7668 u88 88),Z969⟩,⟨(R Z1760 u106 106),Z5433,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2529 49),Z6210,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,(R Z6984 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35317 ok35317)
