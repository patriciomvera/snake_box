import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658083905) (lf 91268994875406) (lf 57349)) (node (lf 156136825651220) (lf 900827139401121836) (lf 8560262142076933308496) (lf 156136825651220)) (node (lf 11585104751533025017898) (lf 6715389548831227346974) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8265118743802991411352) (lf 882790748243132424) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13356032135) (lf 3375413) (lf 107762206408726) (lf 13356032135)) (node (lf 11879620745) (lf 13087801408) (lf 11879620745) (lf 11879620745)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 11141341222) (lf 942183) (lf 942183))) (node (node (lf 711647915559436422) (lf 3514795) (lf 114362363281476) (lf 711647915559436422)) (node (lf 131403519221903) (lf 7084234350616960499728) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 109962840309806) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1098987171132375110) (lf 15906726091) (lf 15906726091))) (node (node (lf 17044108140563) (lf 878296495538143256) (lf 8707755012281399296048) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 6420178589958019465240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 116560447045686) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547829) (lf 7305793433487435923464) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 3178761) (lf 882783600880680974) (lf 1204363)) (node (lf 303139) (lf 900815587817930787) (lf 1071975467160813656) (lf 303139)) (node (lf 4094074925) (lf 9371729702649489375262) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019))) (node (node (lf 9731907717) (lf 3408193) (lf 8560172038198548529174) (lf 9731907717)) (node (lf 11745468587) (lf 954873083104755784) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276495052932) (lf 7896026213243641315372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750796) (lf 3195253) (lf 127557308317776) (lf 10035389090457605750796)) (node (lf 3288719377) (lf 6420241635954756255760) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921925) (lf 7084369478396991160372) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 1108016360619688046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985504407) (lf 954852741401444376) (lf 1062946277673500720) (lf 100615985504407)) (node (lf 101717107859607) (lf 7895981166252251250712) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 963875879145537600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 9002947931467330224136) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 118757188632596) (lf 4630814725)) (node (lf 15369347237) (lf 1144021519413788718) (lf 15369347237) (lf 15369347237)) (node (lf 8523341879) (lf 9371765731446508404766) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 828747553117241358) (lf 1826911) (lf 1826911))) (node (node (lf 3020005387) (lf 3457353) (lf 11006902308) (lf 3020005387)) (node (lf 90673421238059478307651620) (lf 123158389325900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 116559775957036) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1044926383417786406) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248256136) (lf 684626312694005776) (lf 135255903092846) (lf 936845489248256136)) (node (lf 1466419) (lf 7822203192758487072784) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 7822320306140008218676) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 6493929528659879837704) (lf 7449747505) (lf 7449747505))) (node (node (lf 13745439023113) (lf 819744752982736926) (lf 8560181070686570725444) (lf 13745439023113)) (node (lf 35737953542169) (lf 7084369463003828371480) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076770979996205891734) (lf 1144024264971223112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 6789068428839538032652) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 8560172037099036901396) (lf 4764803079)) (node (lf 15503515783) (lf 100066497495094) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 116558836432926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 1044920335634071572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 94567664820356) (lf 3490135) (lf 118759067680816) (lf 94567664820356)) (node (lf 8707709976289488437388) (lf 963886874261880899) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 9371756733043346669614) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 972878684984377400) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704425477) (lf 10939924496) (lf 8707836071577133973542) (lf 5704425477)) (node (lf 64325255864341) (lf 105562780467216) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 9371909858729212428340) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 135249057988616) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507017) (lf 1008895937332641822) (lf 1071964472044535876) (lf 119307280507017)) (node (lf 12953526453) (lf 7822320290746845429784) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 1144037459110920268) (lf 123709622509781) (lf 123709622509781)) (node (lf 16376365244) (lf 135249326424076) (lf 16376365244) (lf 16376365244))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 114358739402766) (lf 548871)) (node (lf 1288063580368977934) (lf 13087637548) (lf 1044949471350030416) (lf 1288063580368977934)) (node (lf 1548443) (lf 7822194193255813709854) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 1044920334828765192) (lf 1007709) (lf 1007709))) (node (node (lf 40133315338247) (lf 3408183) (lf 127553416003606) (lf 40133315338247)) (node (lf 15637717129) (lf 963875884313002048) (lf 15637717129) (lf 15637717129)) (node (lf 46734412161093) (lf 6715425585324827770924) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 13154607172) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3178857) (lf 130855037943876) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 7822104113566684741648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 963865983540887598) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 972891879123910736) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830433718279) (lf 878300893584719896) (lf 8707800048277673082928) (lf 47830433718279)) (node (lf 31339772796967) (lf 711652309108768792) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 7896161326730020814902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 8707745983091911983112) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 3326217) (lf 8781713106670514438158) (lf 1597587)) (node (lf 1351843) (lf 95662612267043) (lf 1071984263253835880) (lf 1351843)) (node (lf 12953559213) (lf 98966650126366) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 972862741059141644) (lf 1663131) (lf 1663131))) (node (node (lf 10268844169) (lf 3547567) (lf 8560226081394077073430) (lf 10268844169)) (node (lf 15772016811) (lf 963880277192015939) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 105564659515436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 891802896575283236) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059469) (lf 3277175) (lf 135253889826896) (lf 114908697059469)) (node (lf 4362477585) (lf 7379472327789397770256) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 7896026217641687826484) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 76974940848136) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 100615985488019) (lf 963877532842246168) (lf 7969876246530466807864) (lf 100615985488019)) (node (lf 135802505322647) (lf 783709903146827800) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415315) (lf 117660629778496) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 8781623031379431981064) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 134150351650836) (lf 13221568645)) (node (lf 99517413499013) (lf 98966985867316) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 7896071241543333707806) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 972862741193359374) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217707533) (lf 3391821) (lf 108862791794726) (lf 42334217707533)) (node (lf 130304007577771) (lf 14228414548) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 7896161321232462676012) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 91269868027942) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 16509829238) (lf 12013707411)) (node (lf 16308936883) (lf 7084360451406527102992) (lf 16308936883) (lf 16308936883)) (node (lf 15034097864) (lf 954862082686812212) (lf 15034097864) (lf 15034097864)) (node (lf 8657936465) (lf 8559964864919107715080) (lf 8657936465) (lf 8657936465))) (node (node (lf 48929945346057) (lf 864777994370547742) (lf 8560226106682844512324) (lf 48929945346057)) (node (lf 106115288719541) (lf 7822239225953552613400) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 139651399532616) (lf 53332287348821) (lf 53332287348821)) (node (lf 15638143161) (lf 90169349013516) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 7969885233938512265236) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 954863187500105782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806492703664571351088) (lf 7896161313535881281566) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 12987084341976316444752) (lf 738675561106538518) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 25840603766799) (lf 3359067) (lf 134152230699056) (lf 25840603766799)) (node (lf 61026184060967) (lf 1144030864524427348) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 7822239238048180518958) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 936856485035114564) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 954842291477438480) (lf 9002839867066505691184) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 109960827043856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 105565330604086) (lf 64327403610133) (lf 64327403610133)) (node (lf 1675403390463279188) (lf 7231916385199915925512) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 119309428007049) (lf 783720904101576748) (lf 936857582734803014) (lf 119309428007049)) (node (lf 12953526425) (lf 963853888912982040) (lf 12953526425) (lf 12953526425)) (node (lf 15101272279) (lf 123159664394326) (lf 15101272279) (lf 15101272279)) (node (lf 70927023792239) (lf 8560226075896518934540) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 130851414065166) (lf 1138821)) (node (lf 10551960982613777367054) (lf 954870334929666092) (lf 1098992666878574672) (lf 10551960982613777367054)) (node (lf 1466539) (lf 6641611579735509680158) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 698136016963354636) (lf 680011) (lf 680011))) (node (node (lf 9740205138888510980100) (lf 3277113) (lf 6789194535126662774806) (lf 9740205138888510980100)) (node (lf 15637880969) (lf 1144019869408149568) (lf 15637880969) (lf 15637880969)) (node (lf 97926681079912863791333380) (lf 98967589650476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 15570526312) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898509) (lf 3342697) (lf 114362497499206) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 6420178585559972954128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769540) (lf 117659421818926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 1044953871208480856) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371463) (lf 864774695835664408) (lf 8707836077074692112432) (lf 47830836371463)) (node (lf 65424767508519) (lf 9371657641756916432920) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 9371954895824997842998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 7674737322161552801800) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 7674521155976508391444) (lf 1409359877)) (node (lf 1351717) (lf 11677491246) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 9371756724247253647390) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 1107970729880502284) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 91270471270436) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 1144024269602144328) (lf 26941055131685) (lf 26941055131685)) (node (lf 963880284776317062) (lf 900814488574951468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316510998665) (lf 3416479) (lf 135254426697816) (lf 97316510998665)) (node (lf 12953460911) (lf 8264916043329066860560) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947084) (lf 864790089602433076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8657952877) (lf 6493920521460625080328) (lf 8657952877) (lf 8657952877))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 7674737348549831868472) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 6715425574329711493144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 8265096213702441074752) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 9003056017858387312648) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 7674638249566820237332) (lf 11074183301)) (node (lf 1368103) (lf 954862087988478004) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 109961766567966) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 10403086356) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 129753513033766) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 14362001475) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 9371954890327439704108) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 972874286937866288) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 878297594512916496) (lf 8707836070477622345764) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 7822230214356251344912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329702032) (lf 116560312827956) (lf 123159329702032) (lf 123159329702032)) (node (lf 7047094321) (lf 101164197019656) (lf 7047094321) (lf 7047094321))) (node (node (lf 48932092846101) (lf 89620801486878) (lf 8707836088069808390212) (lf 48932092846101)) (node (lf 12953526455) (lf 7379562404179991855128) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 14362001484) (lf 53332287348761) (lf 53332287348761)) (node (lf 1108019664322756792) (lf 107761535320076) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 8560262109091584475156) (lf 10134560903)) (node (lf 15637733541) (lf 1008906383028650038) (lf 15637733541) (lf 15637733541)) (node (lf 106115624304816) (lf 9371909846634584522782) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 891797948437413910) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 87420906365067) (lf 3490139) (lf 108863999754296) (lf 87420906365067)) (node (lf 61026049777679) (lf 1144031961552699459) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 7379562416274619760686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1098986071620747332) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 1008895936393117712) (lf 7969876242132420296752) (lf 117110136283269)) (node (lf 101716973625493) (lf 954842291477512208) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 9371810780636921724982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 8560081958509419560968) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969822186296669536392) (lf 878300894926897196) (lf 972886379753832518) (lf 7969822186296669536392)) (node (lf 516157) (lf 117657945423896) (lf 516157) (lf 516157)) (node (lf 15101272277) (lf 9371954912317672259668) (lf 15101272277) (lf 15101272277)) (node (lf 115457138711704186097745982) (lf 972854493916626956) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 6493992582353198022670) (lf 1138823)) (node (lf 999886538786652302) (lf 1144008871808360492) (lf 8781713147352444665944) (lf 999886538786652302)) (node (lf 1548349) (lf 95668115193886) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 10403020812) (lf 1810643) (lf 1810643))) (node (node (lf 9731907719) (lf 3506491) (lf 792716006379618326) (lf 9731907719)) (node (lf 1044936279761125512) (lf 109964249628744) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026937276696404162) (lf 7084369473998944649260) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892515) (lf 16510050422) (lf 1892515) (lf 1892515))) (node (node (lf 26939175837705) (lf 3457393) (lf 130855172161606) (lf 26939175837705)) (node (lf 26941189365777) (lf 7379409277394614468624) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443769480) (lf 8265096203806836424750) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 118755846742104) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 107212584878104) (lf 8781695110963702595632) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 7084324427007554584600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 7896107289032050409536) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783987) (lf 8781541966586139164680) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 101165002326036) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 963865988708352046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 100066161770526) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 10403037198) (lf 761933) (lf 761933))) (node (node (lf 11476787339) (lf 3260743) (lf 118758262374436) (lf 11476787339)) (node (lf 26941055082509) (lf 116559171977292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 954857684640301100) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 882796796832153638) (lf 16443580645) (lf 16443580645))) (node (node (lf 792713258540826760) (lf 3441023) (lf 135255500439656) (lf 792713258540826760)) (node (lf 11879686289) (lf 7084333429808762830864) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 8265006135112823734324) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 7674512142180183867400) (lf 7449944145) (lf 7449944145))) (node (node (lf 7896026202252887867526) (lf 878297595452440606) (lf 8781623057767711047736) (lf 7896026202252887867526)) (node (lf 1515577) (lf 98966247473176) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9371954901322555981888) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896665) (lf 78074720927756) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1105927) (lf 3490079) (lf 828743703887020052) (lf 1105927)) (node (lf 12282355879) (lf 1144013272338382900) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 954849988058906654) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 792718756500865044) (lf 17114587295) (lf 17114587295))) (node (node (lf 79174300680324) (lf 3539285) (lf 101166881374256) (lf 79174300680324)) (node (lf 8707709976289488486564) (lf 15033983072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 98967723868206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 96767426166832) (lf 7986798631) (lf 7986798631))) (node (node (lf 3556974613) (lf 878307490117713936) (lf 7231952430489609371686) (lf 3556974613)) (node (lf 64324987412517) (lf 100065222246416) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 7896161325630509187124) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 118756383326216) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560971784) (lf 954849988058832926) (lf 8707908145663846449220) (lf 10330573028832560971784)) (node (lf 1515703) (lf 7896071238244798824472) (lf 1515703) (lf 1515703)) (node (lf 53332287234073) (lf 1008922871206674508) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007731) (lf 127552744914956) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 90170020102166) (lf 11208351879)) (node (lf 12416508041) (lf 105564055633984) (lf 12416508041) (lf 12416508041)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 123709823844560) (lf 1071941933532561430) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 96217938927759) (lf 3408225) (lf 129754720993336) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 6346364587667236257808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906183) (lf 7896071250339426730030) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 936857584546742342) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230218758660702340) (lf 734173610880778264) (lf 882802292578353200) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 123154966773776) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 954863182198439990) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 7305739390291907379208) (lf 2007269) (lf 2007269))) (node (node (lf 1269907) (lf 864785697394393132) (lf 8781713137456840015942) (lf 1269907)) (node (lf 516147) (lf 9371900836136794882072) (lf 516147) (lf 516147)) (node (lf 14564368537) (lf 10402988040) (lf 14564368537) (lf 14564368537)) (node (lf 140204243140798) (lf 82472901722126) (lf 140204243140798) (lf 140204243140798)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 96766553096206) (lf 155653)) (node (lf 156136825651212) (lf 94568939356204) (lf 972891877311971408) (lf 156136825651212)) (node (lf 1564861) (lf 7084324430306089467934) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 891797947497889800) (lf 778333) (lf 778333))) (node (node (lf 7305658333200028598407) (lf 3391797) (lf 108861718052886) (lf 7305658333200028598407)) (node (lf 15637815461) (lf 954868685058244672) (lf 15637815461) (lf 15637815461)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 11812429872) (lf 843843) (lf 843843))) (node (node (lf 783705509597364358) (lf 3539297) (lf 118760409858116) (lf 783705509597364358)) (node (lf 131403384971407) (lf 7379382255796850196496) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 9371846805035894243374) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 1107994370387132486) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830433718291) (lf 783715955561054232) (lf 8781541988576371720240) (lf 47830433718291)) (node (lf 9002857884217955877012) (lf 6641539518842936737816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 117659958689846) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443416757) (lf 7674728314962298044424) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335435) (lf 3211529) (lf 891790800135438350) (lf 1335435)) (node (lf 319523) (lf 900815593925050414) (lf 1098997064925085784) (lf 319523)) (node (lf 499765) (lf 6715425577628246376478) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499205) (lf 3440961) (lf 882787998927192086) (lf 110510650499205)) (node (lf 11611234443) (lf 954873077803057219) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 792723704772952100) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605734408) (lf 3277173) (lf 129756331606096) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 6641602564839673528336) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 819754093328646196) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017663206) (lf 130852286627950) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118208171548823) (lf 954846689523949592) (lf 1071953476928258096) (lf 118208171548823)) (node (lf 135802102669479) (lf 9371720692151699734552) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 1008911876090331200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783927) (lf 936823497874341896) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 127553281785876) (lf 9463472261)) (node (lf 12148056197) (lf 819754099167117364) (lf 12148056197) (lf 12148056197)) (node (lf 4228243487) (lf 864777994974527518) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 882790748645785614) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140957189) (lf 3539273) (lf 96768163708966) (lf 1140957189)) (node (lf 90673421184014633310388236) (lf 139648916504652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852103) (lf 117659287601196) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1071947981182058534) (lf 16443547845) (lf 16443547845))) (node (node (lf 936845489248239752) (lf 878285499884830736) (lf 15972958318) (lf 936845489248239752)) (node (lf 3691421747) (lf 7895990169053459496976) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 7896107282434980642868) (lf 5436416017) (lf 5436416017)) (node (lf 8657936489) (lf 7231799291609604079624) (lf 8657936489) (lf 8657936489))) (node (node (lf 31337759301653) (lf 819741998096760862) (lf 8707755023276515573828) (lf 31337759301653)) (node (lf 1405154423445291032) (lf 7379517368183718068248) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798002144061472918) (lf 116561655005256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580633) (lf 8781316788803793485836) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 9076680871163843870740) (lf 1543626759)) (node (lf 100617059360903) (lf 12215148598) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705601592) (lf 117658348077086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695256) (lf 1071941933398343700) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1171471) (lf 3539287) (lf 127555160834096) (lf 1171471)) (node (lf 1433647) (lf 963886881576763476) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 7084369475098456277038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1071957876786708536) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704687637) (lf 9664225296) (lf 972868787567788070) (lf 5704687637)) (node (lf 64325524299813) (lf 7822284257551779889168) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 9371954894725486215220) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9127854088) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007063) (lf 1144003926154002462) (lf 1098986069808808004) (lf 119309428007063)) (node (lf 12416622745) (lf 9371846792941266337816) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 117661971955796) (lf 14564384981) (lf 14564384981)) (node (lf 15839494332) (lf 9396289548) (lf 15839494332) (lf 15839494332))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 118756785979406) (lf 548883)) (node (lf 1288081172555022350) (lf 954857684640038947) (lf 8781713142954398154832) (lf 1288081172555022350)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323))) (node (node (lf 40133852274697) (lf 3424567) (lf 130851950936086) (lf 40133852274697)) (node (lf 12416589961) (lf 963875879145463872) (lf 12416589961) (lf 12416589961)) (node (lf 55531042086981) (lf 7084360466799689891884) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 13288824902) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3211625) (lf 134153572876356) (lf 1187857)) (node (lf 8781505959783715651750) (lf 7895891089861657165840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 1008901980485681198) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071986469458493610) (lf 1044949473161969744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447000599) (lf 819738698689306648) (lf 8781587024572645507120) (lf 47832447000599)) (node (lf 65424767508531) (lf 86871619387416) (lf 65424767508531) (lf 65424767508531)) (node (lf 8117540287063797563540) (lf 9371900852629469298742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 8781532959386884407304) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 82473304375316) (lf 7158066364012550996100)) (node (lf 1368227) (lf 95668450983982) (lf 1071986462277091436) (lf 1368227)) (node (lf 1581245) (lf 7822230222052832739358) (lf 1581245) (lf 1581245)) (node (lf 999920077649821850) (lf 1044920335097200652) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110511187435657) (lf 3178821) (lf 936831194455736342) (lf 110511187435657)) (node (lf 15771984011) (lf 963880284506996808) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504384708614) (lf 7822284272944942678060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 972867689868099620) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015049) (lf 3449251) (lf 13959692368) (lf 97316511015049)) (node (lf 11879702701) (lf 774698305845559312) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630382) (lf 78074452492296) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118208171532435) (lf 1144003925751349272) (lf 8560172056890246201400) (lf 118208171532435)) (node (lf 135801968320663) (lf 95667712540696) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 123158187999296) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421719) (lf 972852294893371400) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 135249863294996) (lf 10000375941)) (node (lf 125906229502117) (lf 107214463926324) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1044920335231418382) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020005381) (lf 3440973) (lf 114360350015526) (lf 3020005381)) (node (lf 130303739125925) (lf 14227767363) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964745) (lf 9371900847131911159852) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 882802294390292528) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 774698305241579536) (lf 7969822192339821985828) (lf 14161191059)) (node (lf 12282388627) (lf 7379508356586416799760) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 963869282075770932) (lf 123159329702032) (lf 123159329702032)) (node (lf 8657936433) (lf 675614719486377992) (lf 8657936433) (lf 8657936433))) (node (node (lf 48932092846103) (lf 878307491057238046) (lf 8781587035567761784900) (lf 48932092846103)) (node (lf 12416639157) (lf 7896026202248525037592) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 7896161336625625464904) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306680024) (lf 91268860657676) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 8560181044298291658772) (lf 4764917767)) (node (lf 11879637157) (lf 954863182198366262) (lf 11879637157) (lf 11879637157)) (node (lf 869299194305118384) (lf 8265096195010743402526) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 747682760361295894) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603750411) (lf 3391835) (lf 135251742343216) (lf 25840603750411)) (node (lf 61026184060943) (lf 1144030862041055299) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 7896026214343152943150) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 972885282054144068) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 954870333050617872) (lf 9076626843361478115376) (lf 99516071190661)) (node (lf 101716973740197) (lf 7822320286348798918672) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 7822284278442500816950) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675403390463279156) (lf 7305703361494888349704) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 828746454143238280) (lf 878297596391964716) (lf 8560262136579375169606) (lf 828746454143238280)) (node (lf 1581241) (lf 1008889885857775640) (lf 1581241) (lf 1581241)) (node (lf 123709622509721) (lf 139652339056726) (lf 123709622509721) (lf 123709622509721)) (node (lf 115457138711704186634747998) (lf 8781587004781436207116) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 135249460641806) (lf 1204357)) (node (lf 105014031999119) (lf 963864884029186092) (lf 1107999866133332048) (lf 105014031999119)) (node (lf 1466523) (lf 6715398556030482104350) (lf 1466523) (lf 1466523)) (node (lf 1007691) (lf 698139315498287116) (lf 1007691) (lf 1007691))) (node (node (lf 9740205143286557491204) (lf 3359035) (lf 7674638250666331865110) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 1144019866924638272) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 15838961772) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 3285391) (lf 118760544075846) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 6641539514444890226704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7969930299079227113608) (lf 123156980039726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 1071975468972752984) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447049751) (lf 878307490654584856) (lf 8781623053369664536624) (lf 47832447049751)) (node (lf 65424767508503) (lf 6420241640352802766872) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 900825483691229248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 65427854778423) (lf 7969885227341442498568) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 90169885884436) (lf 2483101701)) (node (lf 29140078338053) (lf 13087653934) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 85221547442188) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3162439) (lf 96768029491236) (lf 1006739467)) (node (lf 26941055131661) (lf 1335372) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 90170356400164) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 3359103) (lf 14496563288) (lf 114908697043081)) (node (lf 11879702673) (lf 9371720687753653223440) (lf 11879702673) (lf 11879702673)) (node (lf 100344827939109294114897932) (lf 105565196386356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976913) (lf 6789068426640514777096) (lf 7449976913) (lf 7449976913))) (node (node (lf 6715326495144419672198) (lf 774706001822973982) (lf 8560181064089500958776) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7084360455804573614104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9371900858127027437632) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 1044909888931430408) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 7969786154746709934100) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 954862082686738484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292319) (lf 7896107270340352737310) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 9933119508) (lf 15101321375) (lf 15101321375))) (node (node (lf 95117487743115) (lf 3375445) (lf 130853024677926) (lf 95117487743115)) (node (lf 130304812884133) (lf 14362894422) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 6715425586424339398702) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 1044931880975925296) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 810737552788455440) (lf 972867688056160292) (lf 1220629)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1482805) (lf 1482805)) (node (lf 123159329702032) (lf 117659824472116) (lf 123159329702032) (lf 123159329702032)) (node (lf 8657707057) (lf 107761266884616) (lf 8657707057) (lf 8657707057))) (node (node (lf 48932092846089) (lf 10940039198) (lf 8781623064364780814404) (lf 48932092846089)) (node (lf 106115288719513) (lf 864774696439644184) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 15033172044) (lf 48934106505241) (lf 48934106505241)) (node (lf 135255501242552) (lf 108861046964236) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 8781623037976501747732) (lf 11208302727)) (node (lf 12416589991) (lf 1144014371850010678) (lf 12416589991) (lf 12416589991)) (node (lf 106115624272048) (lf 9371954882630858309662) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095064) (lf 936833944711200790) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96216999387275) (lf 3539291) (lf 114361557975096) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 1144037461594194016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013063) (lf 864786791067549742) (lf 119311039013063) (lf 119311039013063)) (node (lf 1621353597059760200) (lf 1107993270875504708) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 810731505810817156) (lf 1144003925214478352) (lf 8560172052492199690288) (lf 810731505810817156)) (node (lf 134702591025301) (lf 1143993478645645328) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 109963377180726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662517) (lf 8781442887394336833544) (lf 16443662517) (lf 16443662517))) (node (node (lf 972878684850667656) (lf 819749693805658147) (lf 8707908146763358076998) (lf 972878684850667656)) (node (lf 499763) (lf 123155503644696) (lf 499763) (lf 499763)) (node (lf 123709622493337) (lf 107762542403652) (lf 123709622493337) (lf 123709622493337)) (node (lf 115457101795695841518534718) (lf 8781713105571002810380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 6494001589552452780046) (lf 1204359)) (node (lf 999903581552459926) (lf 810743601377476654) (lf 9003074076237361938520) (lf 999903581552459926)) (node (lf 4362575925) (lf 7822203200455068467230) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 738675560435449868) (lf 1810635) (lf 1810635))) (node (node (lf 10268778631) (lf 3522875) (lf 7305739397988488773654) (lf 10268778631)) (node (lf 1044936280432230536) (lf 13423108168) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 954873085387358340) (lf 819749695282135084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990891) (lf 16509788278) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3482023) (lf 135253218738246) (lf 44531361882121)) (node (lf 3288719405) (lf 711647911062257680) (lf 3288719405) (lf 3288719405)) (node (lf 8560262142083443753096) (lf 9371900848231422787630) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523735147) (lf 1071984265065775208) (lf 8523735147) (lf 8523735147))) (node (node (lf 100615582834835) (lf 10939990040) (lf 9076843016143592292400) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 774702703892070424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 9371846814931498893376) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 891787501600555016) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 107762072190996) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1144009971319816227) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 7822239229252087496734) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 738675560569667598) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3293511) (lf 129753378816036) (lf 13624270987)) (node (lf 59926672416805) (lf 116553870311491) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 963864884029259820) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 891803996086911014) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 3473791) (lf 15570305128) (lf 936828446616682632)) (node (lf 106114751766673) (lf 7379481334988652527632) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223437) (lf 9371810779537410097204) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 8559955857719852957704) (lf 7449944113) (lf 7449944113))) (node (node (lf 7896026205551489900678) (lf 810737553727979550) (lf 1044936277210497080) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 7822230218754297856024) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 13422395464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896633) (lf 81373255860236) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 7305793440084505690132) (lf 1006706695)) (node (lf 11745419399) (lf 1144013269854871604) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 963857187447865374) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 882790749048438804) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3359063) (lf 107763951239216) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 17046986878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333810761) (lf 7822230230848925761582) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 882806692436803640) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704458261) (lf 900809545336029200) (lf 7969822193439333613606) (lf 5704458261)) (node (lf 33538930286629) (lf 9371765723749927010320) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 8265096207105371308084) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395719213236274) (lf 127552476479496) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84122774184073) (lf 954870333990141982) (lf 1044942874280263748) (lf 84122774184073)) (node (lf 12416639129) (lf 8265006119719660945432) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 1144030862041055308) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443613405) (lf 129751768203276) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 91269531746326) (lf 13355835527)) (node (lf 15637880999) (lf 107215269232704) (lf 15637880999) (lf 15637880999)) (node (lf 614467) (lf 7379481350381815316524) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1098963531296833558) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3440993) (lf 135252279214136) (lf 96217938911371)) (node (lf 97318524510351) (lf 6420151563962208682000) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502125705) (lf 8265006131814288850990) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 972886381565771846) (lf 1908965) (lf 1908965))) (node (node (lf 954862087049461892) (lf 711652308504789016) (lf 7674737344151785357360) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 139647641436176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237829) (lf 963870381587398710) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 7674674271766769500168) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 878307491996762156) (lf 1062958372301406278) (lf 1269899)) (node (lf 516139) (lf 9371909843336049639448) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 738675560167014408) (lf 15101272265) (lf 15101272265)) (node (lf 140203706269886) (lf 6493929531958414721038) (lf 140203706269886) (lf 140203706269886)))))) (node (node (node (node (node (lf 548869) (lf 8657838145) (lf 107761669537806) (lf 548869)) (node (lf 1279072875734794252) (lf 107213927055404) (lf 8707908152260916215888) (lf 1279072875734794252)) (node (lf 1548467) (lf 774706002426953758) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 936833943771676680) (lf 761939) (lf 761939))) (node (node (lf 1122313) (lf 3424565) (lf 114359276273686) (lf 1122313)) (node (lf 12416491657) (lf 954868679756505152) (lf 12416491657) (lf 12416491657)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 12349300792) (lf 942147) (lf 942147))) (node (node (lf 783713206245908618) (lf 3162467) (lf 127556503011396) (lf 783713206245908618)) (node (lf 131404458746023) (lf 684626313297985552) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 11677564974) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 108862054072390) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650343447) (lf 810737553325326360) (lf 891809491833110576) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 6715326495137909162008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 123157516910646) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 7969876220142187741192) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597579) (lf 3260681) (lf 8707836058382994440206) (lf 1597579)) (node (lf 352291) (lf 900815587818102830) (lf 8781713156148537688168) (lf 352291)) (node (lf 499757) (lf 7084360459103108497438) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 891797947766325260) (lf 1728715) (lf 1728715))) (node (node (lf 10268778629) (lf 3506497) (lf 7674737329858134196246) (lf 10268778629)) (node (lf 15772000427) (lf 954873085252239432) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 7379562415175108132908) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 828752501791981604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 3211639) (lf 130855843250256) (lf 79724190736521)) (node (lf 4362477613) (lf 6715389541134645952528) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 100067638165556) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 134150821511284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834823) (lf 954870333587488792) (lf 7305793459875714990136) (lf 100615582834823)) (node (lf 135802102669463) (lf 6715398552731947221016) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 1144019866924712000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 8560262102494514708488) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 129752305074196) (lf 10000343173)) (node (lf 15369412773) (lf 864790095440904244) (lf 15369412773) (lf 15369412773)) (node (lf 8523341871) (lf 105563719991326) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 891797947900542990) (lf 8523620447) (lf 8523620447))) (node (node (lf 3020038157) (lf 3244363) (lf 101166210285606) (lf 3020038157)) (node (lf 90673421238059478307651596) (lf 139646433067075) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 123156845821996) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1098969578946330662) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 734173610343907344) (lf 135256305746036) (lf 1543675923)) (node (lf 12282405043) (lf 9371729694952907980816) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 9371846808334429126708) (lf 6510223377) (lf 6510223377)) (node (lf 7315726417) (lf 7305586267904576503816) (lf 7315726417) (lf 7315726417))) (node (node (lf 48929945346069) (lf 878301993499017246) (lf 8781541999571487998020) (lf 48929945346069)) (node (lf 1405158271937331224) (lf 819738700165857304) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798001593970114710) (lf 117661166649416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 666609719254876172) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 882786899415564308) (lf 2617368583)) (node (lf 127005875364007) (lf 12214362166) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601584) (lf 123155906297886) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 12987084341976450695248) (lf 10403102742) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 17043571204107) (lf 3211609) (lf 129754184122416) (lf 17043571204107)) (node (lf 26941189349415) (lf 1008922875703066708) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135164195684672269221896) (lf 819750794793762862) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 101165472677944) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 8781713119864653971494) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 9371810759746200797200) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 7379562420672666271798) (lf 64327403610181) (lf 64327403610181)) (node (lf 1108019665060905138) (lf 738665114269679624) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 119307280490633) (lf 1144001175226966046) (lf 7969930297422576746566) (lf 119307280490633)) (node (lf 1515701) (lf 10201169944) (lf 1515701) (lf 1515701)) (node (lf 119311441764505) (lf 123159530176596) (lf 119311441764505) (lf 119311441764505)) (node (lf 134156258083004) (lf 7674584201973245181964) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 127552879132686) (lf 77978150488493595035746308)) (node (lf 1288081174635470870) (lf 954857689941966892) (lf 1062963869859545168) (lf 1288081174635470870)) (node (lf 1564843) (lf 8264916051025648255006) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 1098963530357309448) (lf 778315) (lf 778315))) (node (node (lf 9739988966106397196292) (lf 3178809) (lf 135249997512726) (lf 9739988966106397196292)) (node (lf 15637881009) (lf 1008911880586788928) (lf 15637881009) (lf 15637881009)) (node (lf 46734412128261) (lf 7379508371979579588652) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 13959913552) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3260777) (lf 135253084520516) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 9371630615761105649680) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013001) (lf 1144009971320061998) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 1071971070926241872) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327059) (lf 819738699561877528) (lf 936845488106897456) (lf 30238650327059)) (node (lf 34638441930791) (lf 7822131139562495524888) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 8265105215404137693238) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975260759) (lf 9002893888271801679880) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1089541) (lf 3244301) (lf 6493929535256949604372) (lf 1089541)) (node (lf 1400995) (lf 107214061273134) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 7896017198347805163550) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525))) (node (node (lf 13490069641) (lf 3195205) (lf 972859991474765846) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 1144024264971190307) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1044925283906158628) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059465) (lf 3187075) (lf 127557845188696) (lf 114908697059465)) (node (lf 106114751783085) (lf 94567664025616) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 9371765743541136310324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983726) (lf 81372987424776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 1143997876692082712) (lf 9076680890955053170744) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7895990173451506008088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 139650862661696) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310323415) (lf 8707908112678497615880) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 9933160468) (lf 11074117765)) (node (lf 125905692565637) (lf 12080930868) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 9371810767442782191646) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999))) (node (node (lf 5167489029) (lf 3457357) (lf 118758396592166) (lf 5167489029)) (node (lf 97318390243469) (lf 14228676692) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 891809493645049904) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 878296495001272336) (lf 882795695508586532) (lf 12013723795)) (node (lf 16308953267) (lf 810727102864588816) (lf 16308953267) (lf 16308953267)) (node (lf 14027391120) (lf 1008905279020564532) (lf 14027391120) (lf 14027391120)) (node (lf 8657903697) (lf 90169080578056) (lf 8657903697) (lf 8657903697))) (node (node (lf 31337759285257) (lf 900806791725080606) (lf 936856483223175236) (lf 31337759285257)) (node (lf 101717107974297) (lf 8264961083723387158552) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 9371900862525073948744) (lf 48934106603545) (lf 48934106603545)) (node (lf 135256306679992) (lf 96766418878476) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 8560226080294565445652) (lf 4765048839)) (node (lf 12416508069) (lf 963870381587324982) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 9371900839435329765406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709890961617) (lf 792718756635082774) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81604190059559036492267526) (lf 3440987) (lf 11812208688) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 1144030866671910996) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125765) (lf 8264961095818015064110) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 963849490866397200) (lf 7305793455477668479024) (lf 117108257235077)) (node (lf 99517816152213) (lf 7896107262643771342864) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 7896071254737473241142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972861642219094152) (lf 810742501865848876) (lf 8707836089169320017990) (lf 972861642219094152)) (node (lf 12953526425) (lf 1143997876692156440) (lf 12953526425) (lf 12953526425)) (node (lf 14564384969) (lf 139653010145376) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747966) (lf 936825696897597452) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 9530507278) (lf 1335429)) (node (lf 122606218043535) (lf 1008900885470511148) (lf 8707908156658962727000) (lf 122606218043535)) (node (lf 1400987) (lf 7084333437505344225310) (lf 1400987) (lf 1400987)) (node (lf 12765696389844770111562) (lf 666609718919331852) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 9740205143287027277830) (lf 3391803) (lf 7969786155846221561878) (lf 9740205143287027277830)) (node (lf 1044936280432230564) (lf 109956263641123) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 7896017206044386557996) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 15973179502) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898505) (lf 3375473) (lf 127556637229126) (lf 44531361898505)) (node (lf 1450033) (lf 6715326490739862650896) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 139649654702126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 1098997066737025112) (lf 15906676909) (lf 15906676909))) (node (node (lf 84022336846697872777953286) (lf 900809545872900120) (lf 972874285125926960) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 6641602569237720039448) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 109964048269376) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 8560181037701221892104) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630585349) (lf 3408145) (lf 91269397528596) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 954858789453594670) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 7379517371482252951582) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 698139315632504846) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3211591) (lf 108862657576996) (lf 9597722763)) (node (lf 24741897609229) (lf 622659) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 9371846803936382615596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 792724804284579878) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 3383707) (lf 129757942218856) (lf 114910844559501)) (node (lf 106114751783057) (lf 6641611572038928285712) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 7822284277342989189172) (lf 1712209) (lf 1712209)) (node (lf 7449976881) (lf 7231790284410349322248) (lf 7449976881) (lf 7449976881))) (node (node (lf 7895918115861830975622) (lf 783715955963707422) (lf 8560226100085774745656) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7379508360984463310872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 8265105220901695832128) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 8781713103371979554824) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 9002803822876323872788) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 963869282075697204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 9371846796239801221150) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 738675560972320788) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743109) (lf 3391829) (lf 135251071254566) (lf 95117487743109)) (node (lf 130303739076749) (lf 15033720928) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 7084360467899201519662) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1071953478740197424) (lf 7449927719) (lf 7449927719))) (node (node (lf 3556941843) (lf 864780748316999696) (lf 8781713118765142343716) (lf 3556941843)) (node (lf 31339638579237) (lf 7084369458605781860368) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 13577299093589848621104) (lf 108860778528776) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10330573011789929414664) (lf 10603749406) (lf 9002983993249698086980) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 105563317338136) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 17046683724) (lf 53332287332425) (lf 53332287332425)) (node (lf 134155989614776) (lf 114358605185036) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 1044916486001197076) (lf 13355786375)) (node (lf 11879637129) (lf 1144021519950659638) (lf 11879637129) (lf 11879637129)) (node (lf 106115490054320) (lf 6641611587432091074604) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095056) (lf 972862741730230294) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 87420906365063) (lf 3318163) (lf 118759604551736) (lf 87420906365063)) (node (lf 91277957943850287122169894) (lf 1144037463741677664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 105564793733166) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 107762542444612) (lf 15638257865) (lf 15638257865))) (node (node (lf 954846693886673028) (lf 1143993478645571600) (lf 8707746005082144538672) (lf 954846693886673028)) (node (lf 103915996881045) (lf 116557896908816) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 7896107283534492270646) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662549) (lf 792708309798223880) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684850651272) (lf 819749701120606252) (lf 8781695123058330501190) (lf 972878684850651272)) (node (lf 499755) (lf 139648178307096) (lf 499755) (lf 499755)) (node (lf 14564368585) (lf 698134917183275016) (lf 14564368585) (lf 14564368585)) (node (lf 140204243271902) (lf 81373390077966) (lf 140204243271902) (lf 140204243271902))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 6789194530728616263694) (lf 1335431)) (node (lf 999903581552459918) (lf 819750800632234030) (lf 1062968267906056280) (lf 999903581552459918)) (node (lf 4362575917) (lf 7895990176750040891422) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587))) (node (node (lf 13490004103) (lf 3350935) (lf 7674674279463350894614) (lf 13490004103)) (node (lf 1044936280432214152) (lf 13422362691) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1026930679425286276) (lf 100067101294636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 1269888) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398541) (lf 3539313) (lf 13288603718) (lf 44533509398541)) (node (lf 35737416622097) (lf 86871082516496) (lf 35737416622097) (lf 35737416622097)) (node (lf 12175328511995280900106) (lf 9371909855430677545006) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8523735087) (lf 1099005862830047336) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 10201096216) (lf 1044931879163985968) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 94568200896536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003847) (lf 12885524544) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 7969930263337716285448) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 108861583835156) (lf 2483200005)) (node (lf 12148121765) (lf 1144009973803499566) (lf 12148121765) (lf 12148121765)) (node (lf 4228309039) (lf 7896026205547059920926) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 747682759824424974) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 3342663) (lf 130852890460196) (lf 13624500363)) (node (lf 59926672416781) (lf 116561319460940) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 1008900880974053420) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 936839992360697894) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638247921714299016) (lf 3506559) (lf 135255768875116) (lf 7674638247921714299016)) (node (lf 12953460881) (lf 783705505100316688) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 900818886621462580) (lf 53331750395921) (lf 53331750395921)) (node (lf 8657952849) (lf 9002677715489687502856) (lf 8657952849) (lf 8657952849))) (node (node (lf 7896026205551422750854) (lf 810734798842003486) (lf 7674737355146901635140) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 7896017195049270280216) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 954873077803089992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798361) (lf 6051198665889813790732) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 7674728321559367811092) (lf 1543577607)) (node (lf 15503581351) (lf 1144021519816441908) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 1008893184392658974) (lf 1581121) (lf 1581121)) (node (lf 70925010280529) (lf 891797948303196180) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 94567664820362) (lf 3408215) (lf 108863462883376) (lf 94567664820362)) (node (lf 8707709976289488486540) (lf 17046683715) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 7896017207143898185774) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 891813891691561016) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 79169937760272) (lf 882796795020214310) (lf 46732801155093)) (node (lf 31339638464533) (lf 7379562399781945344016) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 9371900851529957670964) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 130851011411976) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 963857187447791646) (lf 8781713136357328388164) (lf 101715094462613)) (node (lf 12953526453) (lf 9371810764144247308312) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438467608) (lf 1008923970718318668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16376496348) (lf 130851279847436) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 96767089967126) (lf 11208417415)) (node (lf 15637733513) (lf 12886237248) (lf 15637733513) (lf 15637733513)) (node (lf 680003) (lf 783720898263105580) (lf 680003) (lf 680003)) (node (lf 827459) (lf 85222218530838) (lf 827459) (lf 827459))) (node (node (lf 96217938911367) (lf 3473761) (lf 12349079608) (lf 96217938911367)) (node (lf 97318524477583) (lf 6641512492847125954576) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 9371810776238875213870) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908937) (lf 1044943975603830854) (lf 1908937) (lf 1908937))) (node (node (lf 954862087250813060) (lf 878288798956634136) (lf 7969885249331675054128) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 9371900831738748370960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 1008906378532192310) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007221) (lf 8560117987306438590472) (lf 2007221) (lf 2007221))) (node (node (lf 156134677839884) (lf 900814494413422636) (lf 1071965571556163654) (lf 156134677839884)) (node (lf 1007679) (lf 6420241643651337650206) (lf 1007679) (lf 1007679)) (node (lf 15101272217) (lf 747682759421771784) (lf 15101272217) (lf 15101272217)) (node (lf 1148553160883421374) (lf 675618018021261326) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 108861181181966) (lf 286727)) (node (lf 1302559) (lf 11544059948) (lf 8781695128555888640080) (lf 1302559)) (node (lf 1548459) (lf 94568603549726) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 972862740790706184) (lf 761931) (lf 761931))) (node (node (lf 13745036271623) (lf 3359031) (lf 118757322850326) (lf 13745036271623)) (node (lf 15637880997) (lf 954870336271843392) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 12349038648) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 783713206245908614) (lf 3309923) (lf 129755526299716) (lf 783713206245908614)) (node (lf 131403384938639) (lf 83572547584016) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 954858784151928878) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 108860242092102) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 810731500307120152) (lf 8560226095687728234544) (lf 47830836387863)) (node (lf 1499191) (lf 7084261376612771282968) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 139650191573046) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 3293449) (lf 972855593428254734) (lf 1335443)) (node (lf 417827) (lf 900827139535339566) (lf 1062977063999078504) (lf 417827)) (node (lf 12953559221) (lf 810734799445983262) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 936833944040112140) (lf 1728667) (lf 1728667))) (node (node (lf 13490004101) (lf 3522881) (lf 891795198181949462) (lf 13490004101)) (node (lf 11745452171) (lf 963880282359513160) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 864785691555921964) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015053) (lf 3252619) (lf 134154378182736) (lf 97316511015053)) (node (lf 3288702993) (lf 7084324422609508073488) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 135250333139062) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 963853888912908312) (lf 7674728341350577111096) (lf 118209782161559)) (node (lf 135801968418967) (lf 7084333434206809341976) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 116561118134336) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 8707836055084459556872) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 130851816718356) (lf 11074084997)) (node (lf 15369281669) (lf 900818892459933748) (lf 15369281669) (lf 15369281669)) (node (lf 8523341855) (lf 7822284265248361283614) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 936833944174329870) (lf 6510338079) (lf 6510338079))) (node (node (lf 5167521805) (lf 3375437) (lf 107763280150566) (lf 5167521805)) (node (lf 90673421238059478307602444) (lf 139651063988300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 139649520484396) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1107976778201088038) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 878288798419763216) (lf 16375611508) (lf 10134659219)) (node (lf 12148170899) (lf 6715425569931664982032) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 12080218164) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315726385) (lf 7674521149379438624776) (lf 7315726385) (lf 7315726385))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 891820486949388356) (lf 31337759301641)) (node (lf 1405158271937314840) (lf 100065759117336) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1777753) (lf 123158724870216) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 82472767504396) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 7674737328758622568468) (lf 4764852231)) (node (lf 127005875298439) (lf 13087719478) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806492703664705568816) (lf 139648580960286) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 12987084341976450662480) (lf 10067337238) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 17043571204103) (lf 3277145) (lf 130853695766576) (lf 17043571204103)) (node (lf 26941189316623) (lf 1008922877850550356) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 100067235512366) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 954852740864573456) (lf 7969822198936891752496) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 900799095412162576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 864791189114060854) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 747672313524437000) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 1144021518340046878) (lf 8560226107782356140102) (lf 119309428007061)) (node (lf 12416622745) (lf 954846689524023320) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 139652204838996) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 828739305840508940) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 129751902421006) (lf 1106053)) (node (lf 1288081174635470862) (lf 954857684640227372) (lf 1071971069114302544) (lf 1288081174635470862)) (node (lf 1564827) (lf 9371720695450234617886) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 85221279006728) (lf 1007711) (lf 1007711))) (node (node (lf 79791760533807327459983364) (lf 3211577) (lf 10067378198) (lf 79791760533807327459983364)) (node (lf 15637815433) (lf 1008913531800387648) (lf 15637815433) (lf 15637815433)) (node (lf 97926090784102505085681668) (lf 810742496027377708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 14496784472) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854093) (lf 3309929) (lf 13154385988) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 6346391609265000529936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 116559910174766) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564993069) (lf 1107999867945271376) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47830836371475) (lf 878301993096364056) (lf 8560262124484747264048) (lf 47830836371475)) (node (lf 31339772698647) (lf 7895918115857467949080) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 9371909859828724056118) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975162455) (lf 882780302345797640) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 872488965) (lf 3162383) (lf 6789077440436839301140) (lf 872488965)) (node (lf 1466531) (lf 11678277678) (lf 1466531) (lf 1466531)) (node (lf 1548469) (lf 8264952079822667284510) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 1098963530625744908) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490135177) (lf 3293509) (lf 1044917585512824854) (lf 13490135177)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 9371810775139363586092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 3219847) (lf 134154915053656) (lf 114910844559503)) (node (lf 97318524526737) (lf 7822194185559232315408) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827885064449117683724) (lf 7379562419573154644020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976937) (lf 6051198663690790535176) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532423) (lf 1144021517937393688) (lf 882806690624864312) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 9371729699350954491928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 7896161332227578953792) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323383) (lf 8781695088973470040072) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 7231916391796985692180) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 12080144436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 900806791993557022) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1107970730014720014) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167751181) (lf 3490125) (lf 127554489745446) (lf 5167751181)) (node (lf 130304007577765) (lf 14362632278) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852101) (lf 9371909854331165917228) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 936845489918836784) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 891802894763343908) (lf 14161207443)) (node (lf 16308920467) (lf 98965710602256) (lf 16308920467) (lf 16308920467)) (node (lf 15034097808) (lf 1144013269854945332) (lf 15034097808) (lf 15034097808)) (node (lf 8657903665) (lf 96766150443016) (lf 8657903665) (lf 8657903665))) (node (node (lf 48929945329673) (lf 900827138461597726) (lf 8560262135479863541828) (lf 48929945329673)) (node (lf 12416639157) (lf 9371765728147973521432) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 14227767372) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306548920) (lf 101164465455116) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 936830094944108564) (lf 9597689991)) (node (lf 11208532105) (lf 963877534855512118) (lf 11208532105) (lf 11208532105)) (node (lf 106115624304824) (lf 8265105202209998159902) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 882790749182656534) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9961448974183116652550) (lf 3473755) (lf 107764488110136) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1008923975214694486) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 9371765740242601426990) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1071964473856475204) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 963877532305375248) (lf 7674728336952530599984) (lf 117110136316053)) (node (lf 103916265447589) (lf 9664299024) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007283) (lf 7969786148149640167432) (lf 2007283) (lf 2007283))) (node (node (lf 972878684850667668) (lf 810742495423397932) (lf 8781623065464292442182) (lf 972878684850667668)) (node (lf 1515673) (lf 116558433779736) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 9371909876321398472788) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 8707836057283482812428) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 6125057700878335901710) (lf 1597573)) (node (lf 855771350710796430) (lf 1144008874291871788) (lf 8781695132953935151192) (lf 855771350710796430)) (node (lf 855787295240175770) (lf 783713201681711134) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 698140415009931276) (lf 1827037) (lf 1827037))) (node (node (lf 9740205143287027277828) (lf 3473723) (lf 8560081966206000955414) (lf 9740205143287027277828)) (node (lf 1044931881714614408) (lf 109956263641155) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 9371756731943835041836) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 16375570548) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398543) (lf 3408241) (lf 129755660517446) (lf 44533509398543)) (node (lf 35737416622125) (lf 7084261372214724771856) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262138234951729288) (lf 7896161322331974303790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233580) (lf 118757658722392) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84023517546404981246148614) (lf 900827138058944536) (lf 8707908134668730171440) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 6715389545532692463640) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 7822320312737077985344) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390070) (lf 8707754990291166740488) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 96766955749396) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 963865983540641827) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 819741998700740638) (lf 4362592303) (lf 4362592303)) (node (lf 761941) (lf 698140415144149006) (lf 761941) (lf 761941))) (node (node (lf 13624254603) (lf 3227975) (lf 114360215797796) (lf 13624254603)) (node (lf 59926403964965) (lf 1597516) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 11543347244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 828753601303609382) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 3408255) (lf 130857453863016) (lf 114910844559497)) (node (lf 12953460909) (lf 6715398548333900709904) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 7896071253637961613364) (lf 53331750395977) (lf 53331750395977)) (node (lf 8657952873) (lf 7305577260705321746440) (lf 8657952873) (lf 8657952873))) (node (node (lf 7896026205551489900690) (lf 783713201077731358) (lf 8707836081472738623544) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 810731500911099928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 9371909865326282195008) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896681) (lf 1098953084459974664) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7674674278363839266836) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 1008905283517022260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 10603823134) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 747682760227078164) (lf 14967038111) (lf 14967038111))) (node (node (lf 774698310208405636) (lf 3424597) (lf 11141120038) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 15033172035) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 7379508373079091216430) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 1107982275759226928) (lf 7986798663) (lf 7986798663))) (node (node (lf 5704425491) (lf 864770297789153296) (lf 6789194543922755797030) (lf 5704425491)) (node (lf 31339638579221) (lf 819734302119346192) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 139650057355316) (lf 14430150867) (lf 14430150867)) (node (lf 13577380159482921353264) (lf 114358336749576) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10330573028832560988180) (lf 13087522846) (lf 972885280242204740) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 7822284261949826400280) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 963886874261880908) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 118756651761676) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 1071938083765469204) (lf 10134610055)) (node (lf 15637815463) (lf 900827140743299136) (lf 15637815463) (lf 15637815463)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 123709958062288) (lf 1044920335768289302) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 96216999387271) (lf 3375457) (lf 127555697705016) (lf 96216999387271)) (node (lf 91277957943850287122169870) (lf 5829855753602429288464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614601) (lf 7822284274044454305838) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908967) (lf 107760730464324) (lf 1908967) (lf 1908967))) (node (node (lf 954862087250813074) (lf 1144021517400522768) (lf 8781532981377116962864) (lf 954862087250813074)) (node (lf 134702859460757) (lf 117657408552976) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771155) (lf 12214435894) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662517) (lf 7231952413996934955016) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302683) (lf 819749694678155308) (lf 1044943973791891526) (lf 1302683)) (node (lf 1007677) (lf 8265096191712208519192) (lf 1007677) (lf 1007677)) (node (lf 119311307448473) (lf 698139315229851656) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204243271870) (lf 6493920524759159963662) (lf 140204243271870) (lf 140204243271870))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 7969822180245194080270) (lf 1597575)) (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 9076870059731589120088) (lf 8191210140077751713934)) (node (lf 532541) (lf 8264925058224903012382) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 792718755963994124) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432581) (lf 3375425) (lf 7674728322658879438870) (lf 84122371432581)) (node (lf 3154485291) (lf 13423370312) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 7822239236948668891180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1048699) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398537) (lf 3539315) (lf 118761215164496) (lf 44533509398537)) (node (lf 4362477615) (lf 9371657637358869921808) (lf 4362477615) (lf 4362477615)) (node (lf 128656485138570) (lf 9371954891426951331886) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203773485231) (lf 1108013062084804712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 13087473688) (lf 8781713125362212110384) (lf 87421443301511)) (node (lf 101717107957911) (lf 7822194189957278826520) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 954868679756578880) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 8560226073697495678984) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 114359142055956) (lf 4630683653)) (node (lf 11611185285) (lf 1144009971319988270) (lf 11611185285) (lf 11611185285)) (node (lf 4228309023) (lf 8264961087021922041886) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 792718756098211854) (lf 1810645) (lf 1810645))) (node (node (lf 1155085) (lf 3408201) (lf 135250937036836) (lf 1155085)) (node (lf 59926403915789) (lf 117653516156995) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 1144008871808434220) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 972868789379727398) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248256140) (lf 3539327) (lf 15838740588) (lf 936845489248256140)) (node (lf 864788446912544912) (lf 95667175669776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448785) (lf 109963242962996) (lf 5436448785) (lf 5436448785)) (node (lf 8657952817) (lf 82472499068936) (lf 8657952817) (lf 8657952817))) (node (node (lf 1253401) (lf 878300893987373086) (lf 7969885260326791331908) (lf 1253401)) (node (lf 35737953558553) (lf 9371756720948718764056) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 963880277192048712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798329) (lf 6493920523659648335884) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 7969876226739257507860) (lf 2617319431)) (node (lf 12282290311) (lf 864791194952532022) (lf 12282290311) (lf 12282290311)) (node (lf 70922862534705) (lf 1144001175227039774) (lf 70922862534705) (lf 70922862534705)) (node (lf 106390194929471084095537232) (lf 936833944576983060) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 94567463469188) (lf 3424599) (lf 114361021104176) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 17047249022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 936849887965347896) (lf 16577798375) (lf 16577798375))) (node (node (lf 3556941829) (lf 107212048007184) (lf 936839990548758566) (lf 3556941829)) (node (lf 64325255864357) (lf 864770298393133072) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 134149546344456) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507029) (lf 963877533244899358) (lf 1062957272789778500) (lf 119307280507029)) (node (lf 106115288703129) (lf 109961363914776) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792317210304249880) (lf 1144031961552699468) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16376496316) (lf 134149814779916) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 101165136543766) (lf 13355901063)) (node (lf 12416589989) (lf 12885450816) (lf 12416589989) (lf 12416589989)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 11007123492) (lf 827427) (lf 827427))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 108864805060676) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 6715299469142098378768) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013061) (lf 900815588086579246) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 774708756306296856) (lf 8560181059691454447664) (lf 1237015)) (node (lf 9002857885867424759956) (lf 6346391613663047041048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1144014369366573110) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 828737106817253384) (lf 16443547861) (lf 16443547861))) (node (node (lf 156136825323532) (lf 900814488306475052) (lf 1098987169320435782) (lf 156136825323532)) (node (lf 417835) (lf 6641602572536254922782) (lf 417835) (lf 417835)) (node (lf 14564270233) (lf 828747552714588168) (lf 14564270233) (lf 14564270233)) (node (lf 8658083937) (lf 90169483231246) (lf 8658083937) (lf 8658083937)))))))
set_option maxRecDepth 524288 in
private def p36998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210a044c4810b721bac25b40878d761262003c05d00be018402d810b0112021c08c90d1020e401c84190dd21920bf440986c9000d12c63558238800f09dc88a8007000209ac13990b521e21aac258481380b209dc88a822b000e0004139826921e209ac1d590b522361aac36684b18de6242c486880d1026217c4488239078a0abc22e833e820f0464085805d00be016c02c8481096239947fc907b20fa0bf43778107096e4a9c32b84530435177624092d28963120408c811b0216017c02d80590962177486f900921962f0c37792ad254d17762588119010e0224085805f00b601644338bc31ffe434c37385dd259613ac8634fff80b21bbc13b92a7257e0eac806901120261b34965872709d61bfc8029291201d2f0e5e190010602434a5e1c2ff05fa4042433d0032186439c18392be8963046408d808900be016c02c8007000212c486f900921960bf413b92a722420e841d5826b0d9643cc85b86ab10ce1bcc880890b101a217c11d835306ba0d7c81f9127028e014c2c3817903be1f4a258c10b00be016c02c90e909623ffc5e18277257e40327ffd2d7219d2f0e17e8277201912c6874848121a2021c044810b00be016c02c92971ffe40042ee8107218e13ac25881b103462f0a7ffc10b00b21bbc7ff92bfa54e1bbc24092ad820e06c425b5297a1d2046404380890216017c02d92970bba4afa94bc2fd0dde01647ffd2cb09d64014433826b1ffd43a62408119010e022402f806100b2430c37792d7258212dc96590e321c2165427586cb21b6219c96892972166158c2b2903721d2051c028837902f24bbc0d392aca5fb0f6c3e952fb88aa1fda968c00900024b4297cc34d082d4bde24084f50dc212d297ad2db111d4bce496890891cf204c47385daa5e3051c0dc52d992262242868c11900ba017c02d8059070e4b648688ff920f641f417e92a6a5b30e1c08c808900be018402d8059000e000480390dd21920bf411582690d121a4c36486e304d6445485a86ab0de6242c406885f04720abc15f8717222d434608c811b010e0224085805f00b6016424092f12196400486192d9020600442ee90c709d64b2c344849c8bbb016496090cd25ae433c240810b21a2434c37384b70b72177436690d4a5b34bc402f80590236432c02d90012582433408c90c3010e0224085830121a6434495fd2bf09d61532960c48125b1434602c92d7219e1b2c240810b0bba12dc34486930dd64354960852910ce434485882cf0e2d177602c92d7219e1aa42ca85dd0de54bc61c381190236016c02c92a725e2437c17e9008a5e301641c392a70dde046402f805b25e24afc27592caa5e30e1c02c92a70112016c97782ff05fa09dc1359011201a219c7ff52ef8dde120408c808900b60164801830725ae4b2c25b90e721c613cc2dc8867216609b43e952ed88fe08a402a802aa5d7158c2ed52e98d7e1262973c4ef25a94b9696f86f2a5c70a8416b4839925e20e2970ce4d0c554b7e96d890aa5bb1b1c02a849c915f23d445752978ace4a5a96dc92f10bd4b662d884f30961177648688130a9e239c32d85dca5af13d496ac6e125954b4e2d884f309694a8e028837902f1219e36586a9000e000495186f30192244411c8817902e219a968c6a90de64a342495297818e4a5a948c52925214b3e48988e6a59b120425852cb890212ca95dc6ef06154ace24092ba903f216c332881f120521469598850a5931c6418752c791ee1992962c6c10e2d4b0e37f8722a5831b3494852bfa00a436c17e90c6a57b09a437486ed0ff94aee37784b2a57308ac13452b7828e06ca95ac2a106560c3a959c93511ed4ac60b4816d00554abe150830ea55b437495390c2a557120425b52a989021bbc25b52a784561bbc134482d924e20b2952c42b08e14a8e3659290a54317fc334483b922620ea94fc92f11594a7647b88db926a236a470c84711f121d6498887491bf240447048199032237a94dc8af11ea219294cc6fd0a354a5e0048001091e176c456892f11c94a56442892b10914a4e1f586fd0fa54a4600480010d521244947c6f3251b22b4497890aa51707dc0fd8100a5130ca418f8b3a923324643ab528785420c2a942c6950d361c8a499c6890d161c8a48cc933126a245240dc81b12314a0e214846aa5030fa4235527f87be48f293ec411062549ee116822f082d49e61948b68a4ef0a8416e5261886a498293ac81b106e0482939c8a1108f24c44235271847a10b416b526f829e086a441c931110549b624184850c5549ae2aa85a4a4d30ca42325267868a4996150842d082d498e1928329165149861a1839aa4bf0f5c0f9525d82de07d292dc1f70342086a92cc6c3093d495e42e8905925a21a2395d23908cd1ca639486930e5504160828019020d229e40f88a6901320244828686a4a7494c3f8525587ae026c0d281f2a4a724ec43fc91b10fd21f649a887ca4a3051c015524f83ee0872926c5570b19492e1218298a4930ca421c8465248f083c922c89f248724d44285241927a21664808858a47f24d449943dd87ba48f6213846aa477119491cc933126a227a91bc437083e0c5c23280c5114a080c40ec81d109948d6062820324670484234c847126220d2233c46907e2119a918c633083e0802917c64708720832334c0af03e9199e33486030ccd48b61df843508cd) (ReplayFast.packedGroup 6 0x405aa04c411081a0eba9c9c19900554a3626a928c84af1b4411193f704ad0b860a3939285b70b6c20382e0a80f01d4955538189aa4e02a02c0b301dd500e01f9380a80301d4979c6e7259521a6367886925e64d5a9ffc6bf275d499e2289266a7fb05340dc484d909a1004480889891670d4c0bc4871913a21c2434c22308f221a4459825709520e1c2ca81b8a7f711741e353f98dca1bfc352528d807e4bbc94693809087191442153f7a62a1bca9fac01102054d2e35486cf26954d8e3759362a7e723e446ac93111a94e0623b86a927014fc611582989223017c379891127c54fbe9398460a7c311e49f053ed8ebe18ac0a78560a55302049545355829618aa2c2c58526a9124e23b8492a7d7088c12b42c98e060b229f4c6cf094d4f9e367938ca7cb0434048426980fa08ac1d58268a7c700c40e78092a7c31664254538984464e229efc6d127394f7608c8090a7b71a9c9ab4911922220a22dbd31d011916d62db85b4a7b31b8425c92ca89f301fc27c53d7890201fc2dc84b4a6d701a49b553d58dc212ce2408075096520be496882ea73f1aec9cf53d38ca219d29cfc581273d224e49a8893080120fe41f891310494f462278470a73b088c9ce482788f220a4413889d11ea22f443784a903164e829e1c59927854f3e35b8094894b11e425253cd8d361c9a9e1c4790db64f0c9e5c38f27414f260f293c7808a02c29e2c4810dc213f425945938f520eca2c7c58f0c32164a24fc47f093d4f0e9c884a8a783129c45bc0ef106222da9dfc68b0e4d20f6496883c8cff19fc33d838f04ad4ebe23f804f0939239603093af0125025e1118096915b22b42b3892f11ca177a9dec37302ed4dd60a2819689f31b8424084f926e94eee34b869900554ee61718102a76f11e41cb937b27424e469c888baa76b120435b804f09de12722dac5b50c550bee36984a685930bec16480b905594ece3cc86a4a65f02d409381028007000c0cb40978db24cba04ac6ff0e2d000604a8001012d4ec623b803509254ebe414889d117a4cb29d6c6ff0e4d4bc60ee92f0a7571b74393539f88fe4e7a9d4c84710a54e9e1548416a62f4c5c45653a5806a4c229d1c6e1090213e4259539f80a64e7a9d0c2230db6095a9cfc505093d4c7e11181c7071e4c7c04a539d85ce09529cdc45b0cb2086a9ccc90f0de54db61c7836125a64db29cbc00f003e1b0c2bf849ea72b16040ba539386e605e29c8c8f510dd4e3e16880daa71b20a444e88bd094d4e2e9818908a7130ba412a530988ee1ac42b284928b87120427893088b83170430f85c2a70f020495953858aae16fa9c1c75d0d861a929c0c56709254dfe361857f2615496623f9258a6fb0e5c9b64fe5806600bc7f2537b8dae167c2545379a6ae0184487937781260ed647a882687670ecc20583b4a5ff088497f536d84464db2418c92710614dd62d884b4a6e7004c00781b2a6e3003c0da536f8446095498e8092a6db1b440348256895f1204257536b844605140e1838f04ae065c4369369922620fa9b3c07b09650e163d087a3036d0e061c2840507014d960d186570b7d4d8e2d784aea6c3185c97dc4550ff106ee0dd9039039e43d20ddc1cd03a641020dbc1bb003606da7afc7a325f53d367968f5f06ca3d329afd35f208243d40e19086a6bf4d7c81c81cb20554d7e0e881c520fd4d760a38172a6b717ec33b535988061fea43bc91b10ed21ee454887aa6af1b3c37953558af218aa10ec4090806194c10e5353970e2e0c1dd8b84a6a311441d6534f8ffe2e429a6c5450a7e374a929c2f70fae494a488c89d12214d2e3799349921224b445984a68473088401c82bf04714d1e0a38178a68b02d406d526f83ee49bc3155343845609a637682688a67112c2995341866e19e61f584728cef19e430b8676a67f24fc44dc4011152226a99ec39b267724e4445c92b11154ce61f5846a8ce3194c3385337816a036299ac1fb01b115662ac8764924324bc4905333816a0402998c22d054600aa989c06126254cbe1c88256a65b1b6c253c479094d4cae17f8726a65311e403684a89247244c4915327868a105a992c409082a0b5a991c05302e94c8611586e90d494c7e12b931d920a20822d5c14f0b56158298dc28505ad4c66048885f90be4c5e4978822a62b2414484531388f2129c0489311916624b4410530f80360084080530d85420c2246bc92b11ad4c2e23f85072613012424f5307883e118a248c47709214c1642e9303925a22ca980c22104712c2e03880b095ff2c2c57f819315ed218623b86a909a21242416c82d10c11d7e3af862aa5ff0d74355803d04754bbe35484d50de54b4e1e18869125a2232968c7890fc14afe0a3817481c3196422d87fa81bb037400880e0a4b7114c92d50e9a1d2198a3d8c6550f621fe2956c43f030a083294bc44f25231e643fc52838f0a1dd435251278cca43a623290d191fe2404452421b83ee086a867c651216914ce150832d061d14be29786070a65432631785d50cbd431e31f877b0fc942d622787faa01f1694806c81910a911d630e8617043905f63f087e30eba1af4352417782ee004c0be447388ea100c2394fff80a6126a406c82310170034406880a97871c1428f4891816e036a044c07f0111219e3cc87f90c3e1d92421c6650fe2204e91f88f6896f0cb494141079256)) (q (ReplayFast.packedGroup 6 0x1624a77c05326f548f622483c9247953b619e94eb87aa11caa74c17f0f160ec2a73c2590611539603f92cca9c711241e9846ea623017c26586db01264c4425454e18d6a5182a01c4fd2805537ea3d835f25e9537602d81130119536e0e6945f10be0002928c07724a1536608f8000a9af1b6c12a4573918a234c2b954d5a8c2046498c54d3876a00020a4c14906a1534603c9442a99f160c95148958d5600cc411882125b62414258823b2786108414f8894a99b00cc08c9319293d532ea21830703620422003c093000e000244ac6d100be4f0c9f58343087a0bdc43f8894a993042c98954c78ca21fe2a62c07b25e54e0601893e3262e4e02629c56b18a5530e1da890f29831b4437954bf8da24bbaa5ec0b304a603b4a5dc18d101552e635580330da2016c411882125b62414258823b120e4f0c9f5834308420bb41778873912621cc16253cd8d2a4f320cac03109ae5142075c821107a2414411822328b60e3c0a2868304a603ac0ca46c786ba08d22d6c6c70b5952de3598365011a52d642f823a91671ad445954b38cae493aa58c14101b952be3b08350a95b012ca1d54ab88be0f1aa54c04b02f5529e46e85a0a94b013c24d541b89da506aa51c1132625528601881cd1251527e3559460a93b1b1c02a84a0a93700bc98942ad8e0e0ab2a4cc0350125525e315814b0ac14f96017805b27c952562d884ed126116b602a849e8b4f16b42d3862a907720ec11d549385fa4cba9ccc3b52731524627593aea91f16047ff548d8d6a5142a45c6b526020abc9a254898d7614049d7540f80a6503aa43c8cd11d1521635d9468a7131b549c4548381024b9aa40c6d5120151ee1af947aa8ff01fc96a547d8d6a1242a36c6e128d951c636a802f021a51c2a3dc6b304754f6e35a93daa8f31b4c017811b262551de1a283b0a5eb4bd41e1483b90760592a26c567289951d636a8254a8e71b5402f811528e30bc4a37c091263a0952a36c4f526cd51ae0978102a8d313bc24e546780b60bec988808ea8cb0784585546380de049405a93b8a8c300e415c9300a8bf00fca2ec35d0475516e034838f27d5511ea23890aa8b3185c2df545782de49320cec19d02a151569ce931525dd514e02086b528a20d7440bc8b1102e08eaa28c5670925513e3c1858ea89b1ad4980929b092506060c0880696332db458181871631239e9f0859911ce22e2a25c6d128934bfc35592e4a88f4b6c11d544580ea4f1241dc83b10c522ce02084930476158c4594889902222241cd5421920a4ee49d08021284121c636d806d05d221c29dcc6db00da24149dc8254a8870c1c37492b8a6931b3c9a44195828a070c0ca53e180d64f82a20c663112e23e245bc06705f60bac45b543f868a0dea476c8ed121950f615486a4a877161c250543985d62cfaa1bc61f0b1550d694287b4a86718f43ee5431908e48c21cfc39f037122b645688a8a85f0f640db542da6064cb2a15c45b2853196492754278d521bcaa12c90926ad23fe37f88fea8474a7c48592eea8430e1c0dc541f8d4e1bca430c03b10c1314e3588492986b30d462981851ae930d60c58187186950760c584a8a837160424f4831906203baa0cc049282f1aec24e5391871e4e42a0acd110326339a418c831101d504e3298218a823051401b80b31015503e2c39258a81b01d4966540380ea24ba9f6c659043d4f7e754862aa7b7149c24853cb80ca4f7a9e1c6d104a94ede37384b4a7234cb49c893a086af0acc1ab881090c3149c43053838faa1d743e9493580ce24d2438c87126594dee35f849ca6f311441d7536f88a64af6329924ea4c31b7496152358c3e163249ad32d0db60b9c438c8bd10e20952498c6ef096924be37084b481d703ac405492da4da4fb2495c05f26dd24a62669378924f109491a491f80da4f0a48dc22b2579244e26493da920f016c9ef490180be4e7233fc0690cfd23fe23f938291eb01b49db48f388f24dea478c06d279512c611084b0846f088411b4235844208d211dc2210475123e23b848e91df0eec93042538446094a254c4790951095611182548fdb1f5c3f647f38fae1fca3f7c7d70fdd1fae3eb87ea895711e425547f18fae1fc2454c4d52805216e454885a909f22a4427489992022262467c90111fd227648088ce90532274414481591ea205245dc8f51175233648d88cc9183246c4604837923620da442c92b1109225e4988896902324c440848c992622322462c9351189221e49a888691db244c494451d924e1472415c92f1055201e49688068eb7247c3ad4687920e1a1a30ac8f30c2923ae476861491d323bc30a48c591d2185244cc8f10c29225e47586148a3b231428e44019132100244ac8970801204644a8400801b2044006480f901e0032403c8070019205640a800ca8171b9c25742fb80ce0bea9d0c06d27414d9e240936684731abc11c45ab890a16aa996c06d26594d6632893589787120c5e14fff88fe3ffa25bc44b096d4b0603f92c0a5d311fc974408788fe021a2eec07f0bb905460fc8150855b08b4156451f8906147a127c229049d126e23f849a894311fc25044b5890212d21a8c22f06a115862428560843307dc10c421f83ee087a10bc1f7042d127623f849c893311fc24c53d78dd64f5a164c22d05911ec622a87b0a54f020495352dd88fe4b7280bc06700da) (q (ReplayFast.packedGroup 6 0x4d5c3a88e031bee3812366ce891d06576c20a81f9081207ec97682d70d9a386c35580331bfa242c48792db076a08ecae48353037e07240e78e171c2637fe029935c9bfb07ec0fc92ed1c361aac39d93570ea238b47128e271bef13ac97946cd8d7e37f46fb874f0d9937f60fd81f925da1afc39d80951d5d37de355949f25be5842366c02f293e533439d886500c2017c1da87170d9a1bfc77f40579d06015caed46cd9bfa1b9c3758f2087470184254405780ae208c1da929f121e1b3497740579bee00d479186a900ae4a7c485873b25de58449ab874f0d921b447728dfd1c4a3bfc7818ebb27ca0e8ca688e449bfb171c311862703f64aac6fe8ec70b7e3c8471894cb27ca393a6fec0891cfa585c7194057806a1aa424388a909264c242b18e851bfe04640038091037e015c02f8ec5277a395a02bcdff023202440308007039206fc0fc81fb045609b46fe8e5d00ae3c926fec1f71bf937fe7098e2f06e605dc0df81dd0126017470b4dfda56e05dc1b98e7a9bef3c8c6fa8dff1bee1b446fe826d1bf6527c43288af0d9937de01d86a903f21bcc946890b1bee4a7c96d8493261253842b18e0d1bf60dcc028817a9e471aa40fc8f270de64a34485890f253e4b6c1da8f231bea37dc01d94e109264c246fd85631c1a01441bc817a9e4f3c9c4118f230e9e383a793d29f0d993c96240802a9e4700d40e980072b911b3636886cf0d9a1b2c3a7961b1c1e4e947928f270d7a1d747918ec92c3b1bfc990561b89023c12b0cc22904560a52b0bc1c9000d585637f87faac2707e40fb85b10369015635486ab1d96015475156118d9a1bcab07c6bf09fe1272b06c0612c17074c04953bb83f207ec9dd5609881218743e187e0907f20fc0cb56078ef61632b02c85f011957c6af88238ac0704742938b2aac032ca40638cb0abff13cc97955fd80ba070404655e38812104c65c81632bc6323c1f1837aabf702cc08780d0abf33a2c25f8e90abef0284595811d1d1957d603081fb03ee04241838e1d0db65762af9c4b909be531477e55f190ca0ed400355efabde3be426e8efaabdf131c2658f08abdb124498b8090abd707ec0fb830702114dce1d09372abd3191cad055e780be4e22ae6c1fb03ee5732af2c10925c1578e0ad8b9aabc3578417582e71d85578631486230c3a189c71e82e925c1577e0fd81f70211577675c82e71c85576e204861d0fc557660fd81f702124a2c171810b28dd575e98e8090abab10e423155d383f207ec5018a05005557460fc81fb140e2826504802aab9f04b494555cd825a03faae5c0610d9e1aa49cc809093d707e40fd89eb13d200aaae4c1fb03ee0004a6e810b02023842ae3c18704154b4631f842f25a157160678202ab871afc35e8588ab83222c45155bf8e0a18aaadec22d04560c22a27c6332a4505c60b8944eab7719143eb8633112d56e61bc86c4ab6f0a9c18747778eee1e1c35255b588a6195c0d8821aab67190c3228db6ab6318ccacf55af88a6068410b55ad8cae068c10c55ab8cae068c10d55a988a606b410b55a78c66567c4708662ab4b18ccacf95a391c21992ad0c20f058f214433142c3858e0fd4161559f884a0314101559d8c8a191c62651c9a3923e7c26091e6ab3712ec2698f78ab3302fc071813eab2f0ccc0a055958aaa17342b8558d883a0c5cac646c58d8a093aac9c25b0525184630885210add564622c958f8f420c4632a87f8861b0c44206830cab1b0a7c162558b84b20ecaac4c2592b0f502418555858ca2560e22c87faab0318f49e9557f866604a4187557d8c7a1f8a0a8c55f02a154ee215863d2a761f82a71c42b29c555ee1f6846eaaf310ac3f1555f8896557aabbc0e916d1084632684470f220842abac42707be11baab9c31b053e1c44ab8c0cf058955be9eb8931075d55b638e956b888e19343f85569889e11baab3c53b123155963da87d2a4ff112c93f4873853e21ca95bc3a100fa4ada0a4c763029108460c987f324820842964c0e32591558e1f0846eaac31e8c3fc54ff8c7653faaafc33108e149fe19a927eaabb0a7c18d82c4aab717f433b555984c64d42aabc43b0fdd237e2a481428b4b237c2d255438c7a10c432884550fc61fe43fd87132a85034e06a80d2aaab08f41bd55538e3a1fc2069c0d30055554635f849eaa9f1e2c0bf83b2aa9b10c4aa5c63d0fc14cee99d87eeaa9305bc2c655478ca219caaa2c88b10a9550e372817caa8348fc3f8553f8ab60542a9ec84f11b154ee227865108de1eec3fc5539847a0df2a88c429065a5442a9bc5570b7954d631e9518aa6705bc1bf55318e3a2462a97c3ed08e554b62fe952b8a9a19da48cc9190fe150d63729434aa5311241ea846aaa2b1f5c3c883432a29549e22483d508dd544e2159512aa0f115ca8355258dd612baa91c159040154863068530aa3f1944a82551d87c211caa8dc77d0fc153e606794f8aa33193c2f48672aa2f1dec3f05515a67e1fcaa89c3352a23112c238550f8aee18aaa86c7910fdd542e1ac8892a9ff193ca7f54f989120814a7c852ea90f521c2955509a9f214b2102c4210c6a033c0b18204aa0b17c4a82550781f24af2a82c63b0ce5540e1f49501867a11caa7fc5e10ce553f619e8678a9f703e418754f9919a212a46fc8df127953de28f862aa9eb121c2954841908e2102a79c58d29e3) (ReplayFast.packedGroup 6 0x581c24795db082a1024017882b046237dc16b880b1dce4f3ca3c8eee901720b44058e831056102420a823105ae38bcb038b2b2ba632c409e8053092e32e4af18e5d005e07ec0fb806128f25354048867b10464b6c11a81092bb2058c72b8e6304b2510a415ce83105a015cb03848f2bb618a420a84090c461874313882b05ae4f7ca3c96269057202c0178e83105a38bcaed80572c0e123c70482711d76017c0488823104220ac48295fb27122a52704c061105a202c0178e831c5e015cb03848f2bb60244a3c8823105657ec54ac271045207e40fd8a95279e08fc01586fd15312a5631484150c46103c30e862703f607dc18595e49017202c410890510463a0c15c82af105a38bcaed80572c0e123c54a8e0928f2588cb13d3cf1d5d589623f84090c3a381c9905623a8f24a7c157802f03f207ec97693cf1dde587eb0f84909c130ae41578ea9279e3bfc9c482711d752a56741882d00ae581c54a848e90173a0c15c882d00ae581c247880b152b018402f8ebb04e23aa2405ce83005e20b47178090891f07e40fd8e2b1c123c2c77e802f1c5e131c23c80612c46589415c8ead04524bb428a8eed152a2a64060802b00a2398424788230121123e94f880b02ae123ab12ce2b1c123c2c77e8e2f2c460184263802f03f207ecb128ead04524bb428a8eed19622a6401580510492398469e815902c6023c98b848eac4b588c03084c7005e07ec0fb94790122535478d88230cf620acafd8e4b2bb204241838ec0ac470184263802f03f207ec2938eed25da3ab4b10d4d52c3f19ec989560780ae581c7484df789a637dab0dc76f0ec9585eb0b8eeb09a63c22b0bc4d709ba3ba2b03c6fd25a9577e76d81d31dd54ede048931d27114aee0298e5e9c1b397c0e68ede8b6f017c2db93889c0f1dbc3f04df7a9c24a6c9ed482d80ae20b474841e783f201441b881e702e520b60c08e83105a381a4a8ce1d1d863aec45b8e3c905b102420a882d05ae06047418e0d04e257846fb840f061e08a40fc81fb047e00ac09c89509e4b0c2caef4ee5805e00d47114e0d8812105441682d7030207ec20a840f03ee0424138830a905b3a0c4168e0d0302576c772882d0dfa3a0c20a840f25760c2c187827128da25bc13d93b72b723c9473f8e191d3a0ae422f8ca4ab733a242608e8aa76f1024207846aa5774aec960c409081e4ce295dd5df1d0604e47f2cfe5063e0c6c5934fe596420c9459c4f278da64c4a792ce211dba3b6c75280611e0b1ad4a6a4ee58d6e1874313850129de1264b049606905b3a0c0c08e0681a320b40684e079c161cfc7074e038f8a1f8251dca3b099613047754a3b9dce135c77d496f806600bc70d494b897213049798efc8d9b0144adc418180ae060474843a38b2a0e8a0c0c6dd2bb61bfc311840f03021b322d7c96f0b9225aa0c0c4090c3a1edc3f04057abb610540fc840903f6015c51d81810b5e4bb416b8e7c8b5f12e497985af09c2136426694ca8b5f380c25f8e008303576c51d86ff00ae12e4741841503f21024209862703f6393c23f86bf25da0b5c0c08df51bf6381415c84c509b604747018e070dce53149db813d0b5e252435284990eea1d920c0c409082a07ec0fc80571c9e4bb416b8a3b09723a0c0fb84e109be13347178f091c4e3f9485b8ef904420ae4a4f94c5276e2174432813d1c8e16c41da894b161e02cc02d8e7303025372727ce4f09b2137c7744e4f9c0a13447004a3b9476015c7418e4f09be3b9251dc05709723a0c51d8f05099a509c37892b29e0b393c7414a3b80ae3a0c51d8e4f8e76382a51fc0cf164128ee0fd81f925da08a425c8e83082a188c20784e109b213347758e231dde3b9c0178119090200ac0288e5b07a20c3c72180b300b60bac3fd8ef509024d8c9608ef31cde1fa4afe8145147e28ec40643d1882a103c0fd81f702124aec9b340579d06015c6fc8f251c9e3c9c01781191e0a0f44747ce7b284d0f467828df900ae3c947478415081e07ec0fb84f307a24b2c377830b021204e2b08ce4d1cc639e4483814503823b0c0cb83872571572639d8f12a9a3016c02e8e490bba38daa13c73b1dfd3c1602b8f251c9e509c74195db0dfe1b041148623081e3c1477d84810dce1a9495587230f561fe2782d5ff0e9e3c12a65ceeb2bfe3b9aa13ce831c9e07ec0fc92ed284e1d3c77a54279bf23a0c02b8f251c9e3c9c08c802f2b954ef61da890f284d3c9e0fd81f925da3a0c7148e2325de3c9c71652ef8e763a0a793c0351e4d393e7928e831bf2015c39d8e4f1c52386c71680331e4f57fc7128f271cf539f635f80949c9f3a0c39d8f251bf2015c7278e7d00c2533473f4e4f9d06393caff8e949c9f393c75552b3a5660a5a96fc4ff251b15fc24c4f2782164a2c6fb4f259d061d447464f23ac2639ba772c73b1e193b160178e7a9cfb1bc431486230c3a189c9ef94cd0e76017c02d805d1dfe3aec7228e7128860e8414e4e7b8d9e4c4a727d4cd0e76017c02d8f131d7e57ac7244e2f823e04647134e0d823238626fec09100c23a2a1e8d28b09e63a0c20a8409081e104c1878df71676578437792b9126217742d783b104da0f4416b8b5d062e2ca26fbc1130232384245bc0b3021e22da366c7f90e45015e74181f903f6015c3668df51c024bb46fd949f0e764b6c705890b03f607e49768dfb0d56)))) (q (q (ReplayFast.packedGroup 6 0xb9c59e4f258c9a083a782c4c72be53a8600781089d1b3b3c78693891d79395e92284629c5f3b4c2668ecc9c4713642708eea9c3722842304e0fabc22cfa516c5d3030e39d24fdc1f92729253622f8e32915f148c46241818996247a053c1c90b324c42051c0571d06386408781191c7201bc6fc4057814e015c0518e831c32043c4fd40a780ae060405680a71d0610540fc840903f62534015822905ae22bc4a4494d8146015c0c084f72bb6381405780ad0a1e12e474184150812250c70c8e891d223a2c3548e0f05ae28b4067894c9c1f1024207826f050a3a042358e8500da25641df8256945b39fc7448a0980821ad470794e093f7573c71c418180ae060405180a10a9927ae4fd89eb097e135477d49fb9dce3bb42648eea93d7282477e418183f207ec0c0882d8d1e1a440154181abb6015c20a81f9081207ec70d802b0d3a20b41448180905b38640fd81f91c3600ac24095db00ae028c7028e830812103c711809513d609e4137846d13f620b44fe82b91d5a3a9475984bf08be29da4fdc6d713f527ae20a840f06165734af089eb019e28b2711c1fb03f2386c01593bb2bb6015c0518e051d061054204840f05ae09bc7118e571d7238bc1858e8d1ddd388e20a840f1c463b0420a840f06163c6c746c2e91465395e2408415081e395c18595cd2bc2289c25f94269caf4eec717c415081e388eae783092759386eaed8415081208a434f81809c0b1afc0248503093932c6afc8e88941312f478840a380ae028c1158cb11c4e576c50486ff1d0610540fc840903f609e413782d71c0a386c015868f0e2d386e85b8edf0812104c02280a11cbe0decafb835d018e2c8a658c057014608ac6588e83082a07e4204841303f6386408e827d04f209bc16b8e1b090200ac02280a1014e02941bd8e091c4613444168e5b15f205645914e239dda3ab415c96029c371d447768ead1dfa149c01d82b90d6a4c0425d8e0fa5361242705c4c509a23b9a504ce831c1628247158e0d8e7638b2504ce8300ae028c705826f1c1e38347418057014608ac7058409082a09bc16b8e0f023a28240508b2c9c1f3c3439d8f0a941307e40fd8a089c1b0ae43a08eae9c17015c13e80a29c0b389c15c90b6905b20b471146d79d3a117c74240a38dae028c6fb48af9c0a3862051c6d701464a2a405c4f12989028e36b8e8300ae202c204841505ae028c45789fd015a53124fec6290c4618743138e2505724f7a457c0a12ba11b5e204841510160b5c74680571d06576c207830913fa1b5caf08df51c020ae4701949f10ca22bc70588612bb9382e08e86bf009232c44a480ad0939380e72582e71d81380675082e71c7537d637f93aa8daf27f420784150612102440582d70dae27a40678a2a95673a849e58eac8daf3a3474189fd023a103c20a83090146015c0fc81fb0dae2aca658c1f903f611fc024802a93fb103c20a830901463a3402b8e831c4a3874708811705ce12040fc81fb13fa4eec01592cb015a253a4fec0a1167d028e74680571d0610540fc840f03f637d44fe830901463874708811705ce28bc559cb3f014200aa051c40f082a27f41848df50812202c16b8e8d00ae3a0c7018e0b1c02149c5598e0d057232c405196029c1b047475090171c761b6c05982e727812ace0fc81fb156600aa705c40f082a0c24701811d03f207ec024802b153602b44b04e0383f207ec25d8e0100924eec015869f0e4e57845174e019d4e390c75c82b905ce31fa4fecdf50812105440582d71d1a015c74195db1c3237dc7008e0313fa131425d8eec93fb04744fe80a7014238265b380cf165127f60fc81fb13fa00aa701c1f903f601240158e0313fb27f4056928a93fb27f4702c2b91cfd380e20484130972131426195511d5a3c442bf858105723c74730838306ca27b2700d5db0812105440582d7279d37de20a840f1e4937d6204841510160b5caed895f8d1e1a7438b482d85723a9a405ce8d03f607e41148057008e00ac36b8e831c3207ec0fc8229008e00ac9768e89023a149c25d895f015a2a6236bc4811d15060616b871680af3a0c20a840f03f607dc41686d71c0a38bc0c08f0d00ae0c2c75e810905d2123e09e8b3e80af20b436b8e052c0e3be4030880b1d0638bc7138057091e07e40fd822b1bea42dc15c827b1dbe38046fb802b08fe3ba42608f049bef01846fb805309823ba2700cedf1cbe38346fdd6050d8d37de15c809129aa208c35a92db1dd21b1c95d4df59d0620b402b960704e2123a54ac6db26251b5e54a86d7101707e40fd896f25da3b9236bca952c0e202c71284c71d0620b471795db0812187498986c90da61b6c36b8e2d1c3a38c437f95f5045604f44b2817c9017202c2938df51d061d4c77a4df5952a00bc741882d1c5e202c02b9607091e576c20a81f9081207ec97682d7279e1d0429c8eaf1dfe0184b104a95901607e40fd8df50a4e38049768a951bf5202e741880b0ea6383a54ace83152a1d047054a958812105411882d71d06576c02b882d2c0e4f3c247482b88121874701829290173a0c02b882d2c0e123c40596092bdd202e741882d1c5e015cb03848f1016389403081f903f620ac70d92ed1dca388c0488823253e587a415c0612bb61adc74180330122208c410929f260651f471187411c5a1bfcb12932d1c39202e7418057105a) (q (ReplayFast.packedGroup 6 0x217c25844a983ce047c25488231bf912a608f8e930c52188c30e862703f64b6c06f82af05aa12c473d93de83cf3a4c37f81e7009a012c00782af01aa12a496d84b11cfd12a670681f903ee208c45a80910126044c0df8e8b0d9e12a42ca928b036a38d40e08e369c1b07ec0fb806100be016c75d8e45060e03fa0f3c04d0096013c0fb80dd0216079c41180910002018402f805d037e3b9c72e8ea91d7639c435494db26e63b720f3ce9325b6079c72d8ea70d5608ec38b83650d7a3bc20f3d29f0d5239ec72e8ea929b6314c4548edd1e021f1c77d40559d2607ec76680611c1a079c0488823076a4b6c4878e3101be01549ab4e319d260abc16a84b11d45079e0fd81e69c1b01840fd810b1c1a00b406c4e0d821607ec06c810b1c1927ee04189fb021638c47668061266a00b4706c6cf009a3a8c06e82af1c1938c608586290c46187431381130e764b8499a800f251538362589305094d27ee04189fb1c1a3a3a717c2af01bd27f60fd89fd01b2037c0948e2b85aa42da706ce93005a00cc39d8e0c9c3f18a4311861d0c4e07ec07793de9c1b07ec0778eae93fb07ec0778e3a93f7020c74981fb2bf6079e01681e684c304a494541e780663a8c077c2d501bd020e02b808300f203bc0f395f91d69079e02b808300f203bc74981e704c227ec4fe802f1c1a387a4fec6d100ae01640518091104224149e189fd05d24c4c76649fd8da2028c9898efe93f7015c02c80a31da638ac7608f1b005e4eda130c057001e38bc13096071df9098626689fc81df079c02b800f1d2603bc1308e2f2c0a27f477e426181063a4c37f805700ee01e40f38059014609844fd8e251d7639c40178091104224149e1937d05c6574c78149fb8146015c02c81e7010601e403b8e930dfe09847628e1884c33bf47158ec11cee00bc36d88f501223c7c41095cf2ba503be74986ff00ae020c03b807903ce098471880ef1dfa3b0473b88f52ba63c7a077c1e70106098402b807700b2003c05180ef10de0ed445d809100023b940178031037e389470b8e1313f61b3c9f08e2881df079c04182611c623a4c37f805700ee01e4ae980ef1d7639c49be8f0281df015c041807700f2016405180ef005e024441093031dae1d4475e8e7311ea3c3a76bce6d11e63b5a718c05700f201641718e311dfa3aec78293c29c63015c02c80a31c6238ac760802f0db651ba718c05700b2028c7188f0527861d4475a4f0580ae0164051886f076a02440178e189c63389c75e802f2bae4f0a130cf051e16133477c40ef9c56385c70e8e31099a23d2041c1e700ae01640518e9304c2020c77e8ecd1c8a389405989fd27ca2084482882f27963aec07782e305d63bfc37493ac9d5b05f4311840f0ff127f625c84d925ba3b9a041c05700b2028c04184cd0d9e526c36784cd1c224e34afb48ff8d521242041c05700b2003c0518e931da638ac725802f2c0e02444108905010639dc03e8ec1116f1b6c48040839d263b4c7258e2b00ae003cb0388b71e361bfc0518059005e0244410930304c21b040f3801f010a05fc47980831e3e1ba499088ff05c61e6439648ff9d26003cb038059005e0244410882f280909860f3805700b2028c749896f1c5e024441192db04c23bf476689fd09623aa2130c0a312de3a4c0f38e2f1cf6015c042829704c201f4051805912de3a4c0f38e2f01222084981882325b600747698ead1c56392c73b94e129aa22dc4798eed0d663c6c78f88ff1e3938be9928057001e38bca1384cd2c0f58142638f0aa84f3bf426c8ee71cfa509ab02c4cd09961304788960f1dd9580e71d82fb1d5d57ee7178ecd1da63b54365931283cf015c042808103ce0a5aa40c4eb26f551c676984d91d953b6636a938904aa0bc471f41e7881e015c03d841501020c2403f805901460214749829b1db2388cae681e71daa3b2c75a8e3f1da6387c26c947083cf079ca408e4d0e76392aa40d5f710422414afc890729023c6aafccec10e763b0aae6c4eb25b9388e37f86e70e4d079e25c92dd1dca5734afc84d91c463ae473781e7120e396c43783b52bf957e6ae68ee51c5639dc7608e031dda02cc26b95f8ab9b392c26c8e429db3021402b8081053601ec03f8059001e028c76c95cd2bf6392c26f8e46abf712e40428e932bf6137c72784e11ce6389c75e95511e1200bc05982e70b0203b472f88212bf957ee7158e771d82380c785802f01661374afcc0ed1e2220840f395fd1cc1573603d807f01020164afc8e2b1cee392c7608e032b9957e602c808100fe01ec3a894799c8e39cc7138ebd2bee00bc05982e728f157de9f28e189db33b4c767874d1db14bae75e82e71c8d25464a88eb49cd30f3c1f381b691731afc23f8eab09c208ac31481f90c46187431381fb00a64eac01593df00fa1b3c73481c90b324f8445c92cf25d61282afac05313f557ce3e387e0abcb1ba417f93aca82b0bc4a0a8c18abc71df41c1482d83f207ec41655dd8812187438b86bd0fc1576e0fc81fb0d3a1a7c01555d38dca1c9aae8c4b90121573e17195ce90771acc1b2883aab9f241412a55cd805e4f94059947981da2082a21c2e7038e0e3ca6e931d04a54f0642f92fea75707e40fd822b010200aa9cac6b500824c6698c9300a5db0c0408240ed844620bc482825504a603b4341818d100d4aee9dd92caa02f) (ReplayFast.packedGroup 6 0x79e02a86dd1d261bfc4548061005a1adc20a840f03ce4cd408580911042241439382e329ae27f418493210dfa2a7a6fbce891be74e5473f49fd860e3a020f3c6dd0dfe079a454ce9300aa22a4483c75d00ad22a603080a30122208498189051d0601544548907262619ec3698e2d29aa09c4b0148a98146015c03c88a892a31b4c36d8ec2920f128c4a895e129ad22a654a93130da63b0a3aec01d003e1adc254c6ff0dba1a940f3c7230c46103c948419589224a6c98040838a024dea016ce83001e015c026804b009e00b402a808303ce0654254875d04f622a4030890713fa07346f980931172208498196029be73bbc721811328cd27f60078057009600b473189fd1e4d241e7718e4112031b4ca5148b993f607349bb886491533b9c72e8ea91c8a3b7435a811329b520ae411882125b64c0c253867b0da64c04757475d80aa020c0ca84a9001e00b4945810b1d163c9c74a44a9801e015c02796091475065602a81e70dc6065474941e78952020c749805503ce003c02b804f1d723aec260802d1d8637dc36994a31c791b66311840f0ff512a6007805704a2013402a80851055079e36e81958dfe005400b84090c3a3ab43914083801e015c02a80850106094425493a300be1b84026804b009e00b400a800f002e3a4c35b961703ce065472a8e5f023e02449ca8821055e24149c493cf1cc50656027961700be01340168e930eba208c410929f120a4e24454811f0db206547558f13272a0abc9e746d9809a3a4c33d86b504aa3abc17186d8915342dca468f088ebb02449f1811f1e111b6600a80170812187437f8ead0e49079eb0b805f1d26396c7538ee91dd6079c08f93e30b6e52dc4108eef1de2241437f86a50eba3bcc36c89012bb2390a041c055001e4b5c740808300aa003c02b804d0096013c4548907023e09ec45c490780aa003c02b804d01063a04454804f005a241c13d8df3039e00044118825253e4b6c96c8dfd1db652347524dfd801e015c027804b009a22e4313861d0b1637f475385670812188c207861d08da19bc759845f0cba36c26fec35d13f652ac77a4df39dd63aac7708ab38d6a536a4fdc6b528bd252e0b1815b15f9241e00780570096394245ccee91cbe42dc76f94531e1122a600793a28953003c02b804d03f2188c31381f725ee0a4c1f787bf07b21f240d985be87a31f24149426190ba20f40cb41e7839e0f447754083801e4f6402ac0851d26020c02a84b927fe51c40f384cd09b2393c7738261001e013495943d1837e0704791426189023a4c0fd93ab266a037c75c8129055e0b543688e431d4e240401992570961079e02a80831d2612e49ff9471010a07ec77684c11dfa12040f393ab0951079e26b8f1109a63c2c2608efd006a12e420a840f001e012c0f3894b1cc23c6c1e88e4b061e016c130808d0b6e2084760883d0dde24c495385dd0b2a0e1c9ba8e7684c306fc0e096131ced079e08581132516392a02ace910106021474981fb00aa120445c8261005a00d401980312756079c06f8df31c55098645c805501063a4c454890713f609844838e930902128c9d595eb009e012c0268e431dd23b2c72d8ea700b6044ca658091039e208ca5b92db1c1a3bc24fdc08300aa22a424089fb2756013c765873b1ddd27ee0418055117222a44838e9313f637cc786873b1d9d27ee7658eb91566017c7658e43022627ec0484df38d7e52424fdcecb2bc237f2483ce93017e07ec0078059010201ec06f9335120e0b5408594811d4e02446f98eb92972390a454c05501063a4c20a840f03f622a44fd800f00b201ec1848e23266a037c08582af05aa02449ca8ea31c0237f2483cecf120e3af24fdc8a9117201540418e9313f609861308ebd00be38d2130c415081e388c13083089c6b1b4471a49079c8e044caeb89069c6b3a4c20a840f1c46576418449fb915222e402a8481010602144fd8eb500be38d402682969c6b07e40fd93350056037c0858229055e4e5475149fb956657844fd805b1bfa38c608980909bfb208448293c32bf12ace07189fb8e7627ea454c8b900aa020c4548e831bfa02040898ab29bfb12049d5804d00960204af589fd1bfa3b3c70fc1131c8d37f608595ff01ba0abc6fe805b02264e047684dfd9c76513472449fd9cb2044c71a48a98106015424093ab009a012c0408e931152396472a873b1cc61bfcaf58e3500b64e5415795dc9153015424093ab010601343548081117202146fe882310424a7c96d8905107a124c62988a913fa57ac70f90b709620abca584e1f9d2657fc7558f151c1b12c435e82af012927f6040848127560134354804b010a10542078e0d061e4a9c14e83a113fa3a8c0b1823a93fb1bbc4fe80810e765724786961109e616544984e0d81c627ec39d82611d9d37f637780810122000402d81cf13fa57ac559d2ef13f527f602d94d11c8d27ee31486230c3a189c97082611e1922e63a88e828953037c16a829683cf3a9c72d86c105aa093c1b8829a80ab020c0428e9313f601540f3802d006a00cc0188e1f095214d40fd80df05aa3a9c72a86bf27fe12842c0851889533a4c0fd89fd01be0b5485b8ea71caa1afc250960f0b0e3aac45c8eb115664c5448941e783f6079c254810b01b112a625481e71cf63a4c0fd8ef9266a04a406f8e45055e0b5402d8ea90122))) (q (ReplayFast.packedGroup 6 0x31c6c947fd8a7e04823aec7a10f9d1b5e03c93428da7031c101465d8f3e4eca1c4c45b27d9093e1ff843508c20e24179404d809a0b5412746298d7a58722efc0330d5624a22dbc05f278512ae94f92db116512a6029943a894b14249ea448f80821ad424943d180e2051c0ed81b8878f1bfc3738722861738640868e3883cf0d9411d40ef8d7e4b7a051c00f259501561c78256805b00b402a8df8813b0fa4149405580aa03bc749809d013212e424780572776079c9ff92cb01463bec77c84cf1dcd028e0518eeb09863ba2051c4bd09763c2204ec055091e026405685b680ab123c02a933500ad015604e80ef1d261054311840f0c4e0c2c02b80a300ea01cc0378071061216f402a83d1094a3b4c7668e6d1da20f1c2cc8b6c894b03bc18580570146103c039841500de0c241e8805500ea188c31380710b7a3a4c0fb8e03078e129404d8b18894b39ac1738e36878f27ac70283c7098a136c77d43d180ea188c31380710b7a07dc59d8b431622026c5168afa80ab0c2c02b8e930eba0f442078073082a01bc18480751d9a3ad44a8805487a3015c037840f00e6105418480a31c1d065635a81948617123c99a42fb8d6a01041e840ef81de0bec03a84fb091e4aea0f4c0b103d20a5217dc02d1bf212941858e93091e0bec254805727fe12ac2dbc1f903f62a6c54f802a8957382c77c84bf1dd112a617d84a5061612a425587511df112ae0378e390616129417d84a900e601c402c848f03f616dc255809901b2028a2dbc4791d2612fc2628ee91d7a39cc35f930b27fe088c9e585811c4e21aca088e5e895702645b444a9881e01cc20a806f061207dc7668ecf1c7e13146808c51013255da17dc48f061658247498415081e38140f382fb00ae01cc0378309095612a474144ab80de38e2254c07319623a04173809916751296b048e90891f003c0218056832b01040ca43d198a60d9440b430b805a37e4185809d00ad0f1e9758ece8617010c056933483cf04cc99a40ef805a37e2041c0410d6a4c0202acecd00da3b540fb806f00e238fc76c8e6d05e221bc60c88bb013612ac0c38baa805b3a4c02a802d01de079cb048a3b010657ba17dc10b266a028a0f3ce83005a01540428e93082a103c24093ab03ce015c051807b06121294af0848f090200b49d581e700ae01ec7418e9300aa103c20a8309094a578403f80ef0c46104c04182fb1d7239ac76184d71d7e1ef43e487fd076e3b1c7648eb707261fa467742fb80aa3a0c0778481005a4eac0f380a300ae01fc03d8e93081e105418484a501060bec37084b90616578402c86230c4e0f1c1e887bf0b7e12ba1e8c3d109ae3bbcaef85b687a339d4a218ee0878f028c0428409081e1f2423681390dae2ce2185ce431c7a393471b84d70b6e071c72487c91c81079e07784b91d264ffc240802d2756015404281f903f6079ca36807b2c2e00ac11483d083cf3a4c240802d2756015420a840f0612129407784b91d264ffc240802d27560154741808503f6037c16a82930f923a2426b8f130e7e3c5a077ce83005a3a4c02a841503f2103c0fd80ef01060bec0f38481275613d4a3683091c465784511802b00b201fc185933501be042c15782d51bed0c2e2078415061257845108a25014602444118821120a20bc1858ed90e7e3b22185c6290c4618743138e2d1d864b84a5e8e7881df03bc0f3c1e71d1503be185802d00aa3a4c24093ab276a03bc1e3928b021612a4744848103f607e4015822901be0abc6f944a980be3a021e3c481005a4eac1e3805f00b638f21e3c40f090200b49d5841506123a0c0fd81f901de00ac11495db0616015474993b50dc21c9c1e340ef8616015474993b5090200b49d58e83082a103c0fd805900f60c2425280ef078d129637093ac878f27f41e387411dd23a3401a95d6878f07ec7578eef1c5e4e52185ce83005a3a4c02a8085082a103c02b80a3003e0f1c9d5807b06160c2409e9325279e383a1e3ce8303ce015c0518059003a007c74980550d6e0214712802f0122208448283c700f23aec9c484a91dfd0f1e0518415081e391409e89071dfe0c3ca1c430b805a3a0c0f3805701460c2c02c801f1d26015435b8085082a103c9d5807f00f651a4184813d1dca02444118287078e387470b8e11288638821e3c413081e0eb40fb83c71d7239ac71e84770a4e02cc4ae8b1b29762d5a1e3c5df078e39bc2528e368bbf3b6c72084a58a4e405a1e3c40f08260ee41c79443075a390c2938b568617016400f8ef9275601fc03d947883cf3a0c016805503f2079c01780310616028c772896f1c264e7c1438e291c42074c000882525b212940bd8353129a0f1a252c0550616079c01780311c263b949cf8e29014625bc1438e2103a6000441292cf1d2600b417d8e270ac6177c32e8e328617079c0198e7f1d2600b40fd80ee85f700cc01a81fb01063b940778ea683cf018401680551d2607ec45481e70616020c99a812901be042c15782d5012220849819603272a390c17d8eee8617079c4548e83005a01541858271094a27f4030809103f638bc41544a58456128c030808503f207ec0fb8079266600ac084810b08fe0244410930326262a7c25286d30a2616540fc81f70f7a3c844798e7904b206f2185c415081e07dc18589511bfa53240824dfd92a24c4c4fec11f1c3d) (q (ReplayFast.packedGroup 6 0x111c92052eb868a0eb2749c0711d254b8610d8077249d430e861900305e2439a96fc2e922814b2649b8b3aa577216449e87eea56f192c2238b3b03263c1293ac44324e94ace37e82989d733ae4957c071037149061508309250e038c38c92411e494a6e225833707b94a468c9918f0e5e4642945c153070549d638e839524834904ab5526b8f46241a78ec6491c993c5e2e6926a9e2b19349564f0f886a0efc2314ebf8c461fe248dc65908b6246a75cc347028e0dea70fc41f08c933461a3837c996310bca8d41df8652077c40081df083e10ec23288a1108e3c3a57ac71d0e52439a560c3f508c107963c1816f0701077e0ef81e51bd90be62ff8f0a83cb10bc3be83e7037e042c22c882f0fc2185cac187f90e3e153c17c8ac1279e1c5c3ea86c10bfe079470f934d216e444489085df1ead0be63be842f0fc2185cac184590ff21c7c390882f07ce1c5456c8ebe83bf0f9c0ef83450efa10bc658837f06fa054c1248d1f1be2107c18e86370402212c43b882f0e1a3784063958d19a20b541678fcc84931e8c9b087e083bf3adc3be842f0492364468f81df19a2031441787e10e1a3b9c78a41df863a107c57a8af3085e1df41f38de1018e1b4c4258847106e2284232882f0fc208f472087150e26185c1c0840b06921a9429f82f90dee048463987d501c6077c10f42498efa0f9c085882f04923ae419f90ed1e2e4f3c3ea90e30bfe154c3a690de9e2f3ae4876810b21ce1cdc39e90e321be1bf42a94ac187020dfc360840b2c2a1c5a124c77d085e1f84316861d0c2e20bc1f3810b04921c54389832924ea2b0478b82d501b20df40118025081619743fc4ac182a60384483845b28521b943cc927b01c61a94560841f1e3a080293ac77d1d8549be3c082450701499629f8ddca1b33b743695017a4da05f2807c24306f53c8e12183809e434fbc3694f158c7e3c5278fc33f21b13c7629f8f1b818e48ca78bc10b020a3ab46e980c71f713c5620f8dd90da62c6465e4f13883e1b4a788c63704053c3e3698dd29e1b078c10d4f0b8dfa1f52744ce89127d3c263f78f05a4820832781c7ef29d20832780c5ff03e13bfe42982089dfb211c1918efa9ddb05bc1a38eec9df722842324ef9aad64b247924ef5854a105a758c42d04961e041be43958c9a3ac217ac39505e93bce0cf93929de3116c07194289ddf49d442b4eed833254fa775c443041d3ba60fc834724c93b4607e8ed0849309240b583809dcf5634772c87710953b8e3698d7c9dc31b4c6854edf8cb2496a76ed27308c93b6e01281009db306e410d491b923601e4a144ed78d124efa76ad14322761cbc89f4ebb8822101c20a8eba9da71044203837c9da303ec0154d8d843649bc0dc4bcd979a36340c38c3e9d9f0d147644ecd8bfe1f52765c3490ec93b2612c83ae9d8f1bf43e84ec586921dcc4334ebf885a116475f865d082608a41be4e918a9e3a42761c23d07013b0619582d89d7f10b4932927b06921a9275ec5f50fa93aee93d943d082d3ae618e832319093ade21b843519d93ad622c92ae9d670d2420b4eb181d2083a6ecc6d31bb13abe08290031d5b344c0748c649d57086c927807702053aa692284609d4f013c2504ea5804206e2751c11b1ec53a562a7912a9d2701bc1c44e918a36501c2884e8f867e43b2746c9072ba603821b5c36b082d3a2e39086a49d13229c2314e8188a6105a73dc17f03dd39e60c98e778c96083273ac16f0b1d39ce122829c9ce31a947368265075d39be1a28e409cdb1e743d386a481d701a40754e6b807a52da731c6c329593986368945490871f5c421491990022462308c05f2885181e30386109cbf017cb054e5d8996583272dc0392be1396626a9380915b13544564e55897e4d2a727c05f263d393622295529c9711344f5494d8c8625320f3c6b303cd3926215957a9c8f192cae34e45806257f2721c4232a45001e01780069c8310b4a9c46c7807a1b1a71fc03927b500fe01f9450873f05341cf4e3d809e4e3a3ecc06527391d6e3ec875a8a3b11ec28e4e3b83864db2705c32b1c1538e62128e008fdf19343f74b3b88822cea479c5f911e520be217882e9c6f01e4a494e35825e4bb2719c04128f938be03694d69c5b10acab44e2b89ae4e92714c1dd256d389e31e95469c4b014ca0d4e2180fe525270fc48126c5387622692bc809b1b0402644a98d8612a270bc42b2af9384e2849418926302044984e11889e42d49fc87f89c1b111c921923f1c19383e22695aa9c1b19343f7820d0f1605fc2df4e0b88b21c8412e92869c0718c429d86649c0318e4ae24dfd8c724fbcae24df78c72118c93995c49be74b749ff82d68fdf111c3f74cb1885e314e0b7878906fd2db612c935096771924a864b1b8ca24bea58cc6372b3d2a6e3269243247e08341c987ee8da718e43694a3b900619143314a2d830a48ba512c6430c66198a3f6d00f04190e5691f87ed072a224a511c64b030e0832510c5d10ccd27f6193892693d70cec238496f8c8e1f5c3ff8665108623dc38c92430a66038c107495d8cc6254640987ee929b1724935492988a2539a48cc43b0e3a0c7c48c49078cb2116c3fc48f38c2e187c459c7832a9122a60d08453075920be3be87de905710ac226957a85f303a418f88451096211c921887d106e2284104812108c21cf41c782f8902f) (ReplayFast.packedGroup 6 0xa8436990fd07de3174792956b01c61c64186826d05ae02fc5f54a8f951e319270fc447280d2fde1a683ae951f0cac12c8451248111a60ef921307de10c4a74817707b2042c1959545151e457cab0844108d2044c08b8bf72aea3cb42a9828507de2fdc796829108620cac150884105ae1c4c38a94672696387c5fb9575206a410c81d850d00ca39848204e1f84ba09e4352876f1e9911a60ef81771c3e11a481b521386560a840ef9545086253a48af80e312525584a2a83bb1b55457e4008c4b296e3762547c801151d3a26195825908a24a1a6eec43b1d1123d6120933705b511d622093150f22062c99e4365818e37721a7d45f086236c422b81f72642517c19582a12a2e105c93d836524ee0b5c389823f08ea0d3c95a95c106110d3e0ef81f708ae0a8420b95770e2a1c4c93d832b02163b442a7934d069e0534352825d0dee4a1c1e386e529d2484c8af90ab241247a49a588f5097e473223ac45706560a8412c89290696539c943436583be115c150810b2af60cac1b292b50612097423a87130e451d866b7843b24d111d6150845703ee105c3b084750fc91d86abe94ae86cb042cabd951703be07dc22b82a1082e0cac085958d10821c4c38a854f269a4cdc3b090b7009e012ca749211239a41bc2b583651ab555ee150832b04b20f64494957b266d570612e8722ab1b03ec11f80d8aafb053410b434f869e105aabdc23f00860a4aabbc6a100520d42abacbf7207d55864008d6eaa1b008406c54e7a66a3b42a64d243247e3be2990cdb12a22517a3b0c761295e4c840099336a7db1c643f54db19b6237b23fec3210ff936c6a38945f2992344c2188db127da0e54429884729d237629f6d3411b624fb418e84232a1a031c62e53ed8846312c1ca8853108e1b4c6d14dd98846376298ac64927d9436620f90d89c3f387c98a54c99bda344ca2f843129d25584a6481df064236ac40095751a9a107c06394e6aaeb106c23288a1108e3766a4d8dd8aad30f045ed8e42a8d3058ca345561aaba517a940c44d2501557619b844d2ab14e162f19384aab310a4238545fa8be3312aa9c43508763642aa4c3d9075d517e062810b01ba517aaa2cd391002358aa2fc10b28bd54fe2a78fd4808f0a54023829aa9231deca4855398bf207baa91c0e1060250aaa8bc8011b552fae36981fd02b22faaa8ac42b2abd543663994e7189553a631f9516a9cf10dc4008465113e228491f88471c9a180c10154db880a0ec2a6bc5550add53463bd87dc99db11841dd926b19d9532e071938188a64e02a64c437088a36e2a5ec7bb0fbd2fde0ac816317ed3806aae8ee51c0152ee1a1884d1c014f0e494841116d922a69e1884885e70a7c21b82f3102209441a088a886070d2c5b642ad86060ab2158c2b111251b1621e871d0c925452023c0470d8952e613183088ee30d2c20b45598ee21562a5bd3a91e4952b6921923f1e06104477c48efa95a23baa58c04703e152b6ae084608eff1dfc3ea549b884618dc0b18200a92b10d42314ef9888e3be2a49c04502e539e621f8e78a92317e43e7548d9676357aa3ec849110a0d9aa3cc1930c960e6caa2820ca8e3077c6aa5469a52a0da2a33c023002a0362a2ac10b28a9514622b943c997b4ea471c41dfa8a2077c0858cbd28bf153c9a68fd49c3f211c4008e1ea8ab153c9a690f2a8a3042c0ef80dca89b112ca1e544382b63cb2a1ec42f2ac550ee2258e489d171c7c7454f759eea3db43a68f70a873003c0ba542986fe01441be5427808a0a4a990c309061e4cd4990541b8032003c06d54198c9a111c1065411885e1e2431f87e49537111c54d4f25888e3c92471c84f11c5146e2ff851a9c3f228470f540788c6491478a5405886a1182637c18b030a31ba744ce890fe14fe608095bca7db1e443f94eff90223bfa9f1c1ad035200aa9efc07d0611403e025900ea7b7003c0814cbd818a031c65e42ad81720ab2749ce9301614f6620e8464a7ab21549e1c10703ad3c0e3268447248648fc7814eaf82163aba9dfc4552ac14eee22983ae9d030d1474052f78c96173497b53b784d60df295cc93d0fe501ce14a829d00e64ae29dac04502e9227644e8530a76710ec23253ab9dca0b1217ac44510fa0bd2791c16b1e454e9603b81b2a49b178c92653a38cae087a9cec44f2ae94e4e2928e32a71f111438e82f6a703195c0d8821ea6fb207449e480d901a024a760c251052536c6221844518e50b0e425887705851bb60bf81d685bf0efc6c241dfa5a20b7c38987150efa077c1f2823d1c820e041178349068e4c940ba86a5008a1bdc14c86ed0f990b7e3be81df085a1f9431f83e5047a10b472083811da60d1c16f804b02e92f6e93984628fdb192c3f6484185423b02234cdb117b5048e234812283b321040ec53758c6e4dd2788c41f1e214c5620f93150c6e37626d8c15b1b614c5620f8dd904021b4c0ad8bea83bf4c540ef8daaa6ef18dc20f937582b608029b9c06f00e60c229b6c1a52ab14d8e48380e10cb21b9480b531587c24c529a5c4a1293a013c16b53358d2e1a743915325802e00a40ba531f889a11ba3c3c42d0f0e1c543ef531588e610b4237840b085a1df441782cf06f93c263c5817f1e114c1606381fea5f715743cd87731d954bde2aa87ec9e0b111c3268f052ad54bbe86b839121f94bb625f8f90a483))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c7bf84bd03963e6c9eb8f4aac8713040e391f127ae42b2b1ec63b2c7959060ff963f91c21982b1ec5890c3e19ca8a7d14f097a4532b1dc42b0fbd58e60c2843f058d58de9d4820cac6b390c9d48a22ac670c949ec5533868a0f34a9955fb8efa57eab18c4590fed58be37084aea67f1f5c14f933f1c9958b62118200a60b18e498242f987de0be272ec0331cb94cce218933283370f5c0cd4f2387c63c8a0f3c03d03cd392e2148e4aa89f108ca27562b882a00b4386840905b94e36036938c90d301b4434496f888e25baa10c0772841522e020948a81db018c0764dfd884a37f2ab7c07f2add58a62208ce2ac27107cb0949b9888a26e2aa0c6452a82198ab13c5b12c15589621d8437086a33bab11c4250405588620183b0ac2f585c55585c9154907961f381e4ac3f006400780deac2f173c2ea8ae2ac2b38e464c561397b6080a0cec1670339584632286470c8631c2b07c6c30941539e07494e6ac1b10e4511530788724c1a5a1cb4316213bae0748eeaac1701fc25a56099e561992b03c647108a211c92188f9041e045c3324f85a37e3e12b02c645224d57a620f91269f0b3e14af48fa4ac071a2425a55fd884a0802afdc42f0fc955d6aba893c92a325443325541aa8223daafcc40b08060df2afbc14b02e957ae11495eaabe310ec42140b98172105a740c1f71d0137de2128df6abdf02fc8e7c41f040546fe8df91cf098247aaaf5c22d05b157a625f8f92a37f133426c91beabc318c43178d9eabbf18c43178d06abbb018472a55db8e1a00b20cec55f0339576635d849ea677110499d839cabaf575c5eb85d11b5d575e2eb85c917b1573e2eb8db2ab932ccc5a2831716c9571e2218ceeab8b18c43178abc92bb19144ae53f184524fc28f2c22923c9253eae2894f062e2522ae2c323063a27a2ae0ce791511568662195979c72300aa87c34508aa0eb20cec3470339480621c846496872cdc73c8b428afb15f4a8751e584560a4a7cec8471c713ca68f29201099a3e72753c6bf1d4d0dbe1b78f291faa04347ab4f29822204547944f2b90a208321b7d0091f72046c79542c78c8e0b1c106436b86de0daaac6c6430cc501560348054aafb0ee40f952eb80ee01e4975557b99f239e46715577a4864ab2175c2eb05ce434aabac8cf0cc955866788cf3091233daaacc647087255163328851041d545e72b820ea9cf110caf451b98daa4daa8b3d16722b60ba48dc50958c8e10e4ad05053a12a3dbc0e090528b43190c2d04ea580323a9277cd23f24860a8419784511df15346a4d94b7a75239e2a57c01b001e05ea1ccc443073152b671c927327b151f60549596a8f318fca6842c3819e1c441618e38a8e310ec21c8c729c03033c3888e0093d7113c21489eaa7b707dc9ed821ea8d317e495881f4910f058ca3e949a8733490c443889304120bb41cc545f86862db20d2c1a504c60eca5e6c6b70d7a1f3214ac295179922e601a88b8a8ab024c42f9300a8130f6412c94091251501e03b81b4a7f31bdc3e953dba642105a9d2d33d274949be1f2926e8ec73d343b15321874e4c82477c43511dd4f4600893daa70b113caac53639dea574a9a6c011001e040299ec021003603fa99bc15b1ab50ede1178027003a06d41db53338e2a1de43ef505586be0d7482a5321829a1d8e3b18350a62b548ca9752b5868610fca3c4267834a0f6c7038e6d0d4a099c1d9529587de07ca181c63f0b11066e0cd83028247031c09186d2872b11141ca52418852549a784c45129593b860ad904c9d6b0d0c7784eaf885653a2749c41b06d13a4602882d699db3dbc7b884c91ed531be0ae959496db0a7c2108810951f0ef41b448f588a20964223864d16da3c241d742c190ea20441ac82c0869f0fac237429598de2fca12dcced28be0d3c547829508b2042c6d5832b1d5e23d412d8eb50ff2185c1508e931d22381e2188e069db70eec7544eb5854211641958e930f323a4212dc4590fee1e6412d4eaf804600749fc4e9383be3abc1948e829d233a2c12084310e2a210212dc10b11ea116419582a103be3ad4ac192870c46096c080802106a23ab247ac32b08b20a8412c89291d121e8c1ec9549076608bc03b8edb11e9382e922949491eb0cac22c82a104b224a41ec9549076610141a680771d164ccc14bc24105ad0a56676945f069e077c085845903ee3b84070871f120e1964705832b054249acac78eaf2856086c32e830704821bec14a829707de1f0495780131d2623d435f8e909dc310c493d4eafaaee3ab6218841699db517c2188cec9bb3053c31548ef877623ba6d8c73721c533b66d88ced1d5a344c18e8eae99db36c41a7945f03be355420f8dd91dc2211c450841f19d9376618e8437083e2fac31f8dd9108e228423083bb24d63612676d26b1d6e0ca46764ef1884651a4a4d4ead82163bc47568105269a153c80452138046007407f4ef183be35541a783151b6249ac75b842329d237644258847106e22842308ced077635f40638ef097d7116c0fb927b17d61f8a8afd4af1e9b008400d81029de33bc43fe4ee38f424e12730d3a91c8536c65478daa97d71c4c9b14a8f869e517c3b0c429066e4f42234d2951c850d3e6f68db128be4c841a7947108d22a3c6d5841b17d60eec771884711421d825f5c43b0836118c4508847113e48fc92184310656) (ReplayFast.packedGroup 6 0x458a001d6872cc659ec13e90b90006458e8b0874b22c5000eb4396632cf60a4413e828f217259dc03686db23aa21ac0019166a3ab0a44144847f25b647548a9d65322a547568ea921b0d660aec90f823706be46a2b29c74b22a1486e8e89653236d000eb3d921b0005407e41e901ea43759dc36d96870fb2598c85c84b92d1215328ead1d5243e486ab44c12d0e964092b43d6632cf60a3c870521f8576020a8b3c69d0d2e4e2412a82e3243e025c3939166a43f1a7434b8727243d5a1615d9026ad0704cc05856818ca618aab3fc4572b5559e653d8489150d42e685c9678acfb59f48965679897259e2b3dd12d08fe59f4b3b50b9acee598c23f967b220642e425f8289225959eeb31813721c259dc23f967b2cfb12fc881567bacc61a743478717025a0abcb3b847f225a440c805827d204e4332b3cd52b0aa559de2409112aceb45c4260917cace71ffc4d75671830a062c4ef566f890259b623f90fea37f46fc26584e109ae4702b33c4bd09923e1a181c77b08fe12141814ae795ce1ffc576566388fe598cb3384bd09963d4ab34c4d51f29599e2408f552cc611fc24084d721fd599656f88011501598e240847f2c87440c88984c11eb15826323843f2c114bbe55e85d71331495e22b924ea28f0ae481350fd89024474b2184c1097a44cc7b180030f861f248a4914721fa0a2413e90c121ae4bbc02093a124ae51eab30c48108fe598487f84c52209598625d84d122294bb626c92ecaaab0d142169554844f08941138810aa13031ca84565f890211fc37e80af0a2d5966466852aacaf212446b856e95c710ec23145afacae2b8c2eb85450b5e26a2b2bc5c90ba226942a285af815616bab2ac53b156d5946328926cac8711fc88740698d5e01a2a99c6ff0e060c3aa8dc6890d261c5aa4cc10d011951be02d811509be0242a2ac05d28a950764829303283a4faa98cc06100664c62a2ac033038e024aa11c6530ce545363c495329413149c504510b8d5a4532824d0492106166c88d50498b32165c84645698ad240ec2b290488ad315a42b3910aa82f14ec6dd50218d5e40829fdc5f90b1d3a5e3bd8e969c9f1b6c263811f1c9d4f5e31e9022a7ab0b8c2db42e985d216da9a2c11900be51ba984d4232611453601d914c91cf072c47343d1870e16541e85223a53a1982908c0610062073404951ff8e3a37221bcc3790099478e35484d9276146be0939344a2bb4fec19f514f805e046c048514d8a521242856c4d92931429e9c58f4aa14716c4a7250998f4a16ea813c6db0fb2495c041502388561f82810c2bb26013ff603393e89f6f2f0c3154f7f8cda169a7b3c16316d53d9640195569e971aa425f93569247056c4549374911f1c7442148638872191c893485f885e18f4a8d476d889e1fe2340c653089a086a051c185255a0ef49ea406985765152001c00300d209f486b4069814612e4b2c87bf0f7a01a47bf91d72c863eaa034c7bd01461b7cb30965f000659643db80690d0209dc8b184d71ecd1b7eb2f96651f351a063db96590146000c3de965f2cc201a4a368f63006a135cb31922322c64654a6e82711046454c96d947a80d3478c8ae8f8f238e09c413b946d229a45e4810803329ba217ca3d40038146443c3de87b72cb2028c3df800300d212e426b84bd0dbe4f5cb2b8f9b23fe0a2414786b10aca453cb34804106be51ec42e8863120a248c3b686810fb220f481146df8f7a1edcb2c80a30f7e000c03484d7111e1b7c1448f62911f1ef43db965901461efc0018069097a135c8ff92112ca23eda36fc7bd0f6e596405187bf000601a425e85650dbe453c853835f111d1b7e3de87b72cb2028c3df800300d2159435884d70dbe01041af947b111e217443190ab1e962414491946d051e1db47fe90990d021f6236fc4b90dbe12cc7b2406984a212e48eb9223240601a4b2f8fab23e200d4b2193d728da42b4b31838f2cce537c141915280d30a241479153232a0104a3d885d120a01a49eb91f10db61f64446d027107b04b42a64069a8f6217448290ad11e20e3c03491f129be094ca3682e72cdd000e25c85352cc2595c144828f04fa500c9eb8595282e000c8eb922322a646548568041071e01a4a3d885d120a4e24129922105ce53148134003899e478c8a691af214622341c78069039620f400194dea82f45742679162911f072c1c783c3111a223c482867e911f223c4468921120a5952051c4b9282e59b425c86df014559b6709966cacdf409c0e58ffcacdb3d8c3de913309964472969d2d3274159ae029849cacaf595c8f491c7099e47c2b34d195230a12f48bc566789ae00d48b191950c2242b2b32d1c709ae47c2b31d02709ae4082b30d6611f1e3eac2678fa2acc3598426e84d7239959868eb84d32405597eb2f8fab0982475ab2fc4bd09963e3ab2bd65723ae12ec90156578946130cb2b514fa29e454ab2ec90527414f7601793dcacb700cc04856598f7e43f2994c6db2651595e8e684bd23d146be8d791e3229a428c8ae81cb071e0d7c1e156558eda1a04a2d5653808251eab28c07525ad3b7676e9230ac9f17245125575aaea555ab26d5a32461592e7b484bd1ed5592632387ff0cca204c3f755378c9e54dab23c4272bf211b24a8c64512a12d9e2a0854516cd591609b8472a873006ca1c4f7f9efe074c26b91ae9eff)) (q (ReplayFast.packedGroup 6 0x2692513c44714450e7e1cf84169403540c4af965114012816222933e940356342a849a9a9924b1a3fbc44f0fed2626b288988931f191456f495faca22b645028ab7131e257c891498f940a263c4e28a00931f263c3868a052ca22b642158eaf090a557c99c95c52c7611343e189a9000647fc513498f8e1a2814b288ad9050642dcb1d8fed0f861ffc4c74a0194021c4454c4a058d3a1a3c240801708fe0094b3c87170dfa14548b390b7015a0a0406d9189140a1cbc39a9186940b1a5c7f5918b057a28128c4c6972416481439d9188a2cf1bf434e868f0e2e59e434b8fed22ce482c39b9204a2cf1a7434787172cf23fb437e87430d2e1cc49034a058d2e11fc8e58017004a281429480ad01b63faa7f6c01708fe009490680df22ce59c47f65679aca2595456c5671857e2812b30c4c509be3e02b28c09727ae1f1c70b84730d3a1a3c19b871695a72b4c9364a338e3a28ca4b2c9d7146603a44b255f180ae49b287cd0e508be43e24bbcac7018e25daadcc5fd012d26e6ab589b90fe14cd6b3c8a76a657200caf84ab7956e14dc54f4a7b92b214f453d4ea99d525832992d1b5234e12fc8d85269a30e45bc25f917a957b2af4a27525790062b7a904c63314f62a1c4c980c710db175c436495992b2200c4bb4fef81f2495a770c4392c653b6621b84649d8718f4b284697a66a1a5c31e89888d2f4cd434b8ec315b21944b424ec3890a4cd2705d1cd23d212fc9044e0182a602fc0ff4ad3890211fcadc4a6f95b21ffc4bb8ac715da26bc0ad930494cf109470049df8c8a191c4f3446d885611b24c7c09715b2000c2428ab08d2f1a7434b898f0e4526fe1968fee9353025c56c80031562273c54c87ff088e14ec421498f812e26262428ad8928f10e420f9268928703e4a154485890a116cac7848524d6121422d86590b5e00a400f8ed8890b007c2d7802913be06cc24289471286275c5408805137e263c4c489a90776106c7058e78937f201400f8029036626fc84749df8b5e1a7434b8029003e11543d1958f0fee06d44e5872693b718ccb2f49cb87b2562a4e2d661090211fc8809111097e44824a3c3e5128d121624084850caa1e842e249bface229bc0c389c4928f16bc34e868f25a220bc3be93251d861c5a4a1d4fd12d6250c4a386470b5e00a400f8a81133e113cac781b515a626fc2e88a671cf2490c47b86610c5e3abc56649bf889e1e8c1ea83b1080a4caa4b5c54512c9250e2d78805137e250c2c893251dc225aa4dfc805128e0ca44bec633083e218a4a3c947139620142d7897d0b224c9477089da928f251c2a285af12fa113cac789df0c861744319965f287a26fa995c69d0d2e1e8c7af83d52a524cac1d95687ac7e526a2d7c5af0bfe5a0c32d96550a9244ac4028a80a1fb11fc87e910ead0b49b420784090ff21ee43f05683889e3922409d42b102603825b3c53b16cd5a062668f82acf71ef448341d9a6ea056c0ec45918052005c23f84850c7e1dec2c85677919a23f2868d0d108c559be7ce88f8acdb10c43f155b9ab7237e2b31c5d70cc223849ba4a4b88b6563a4f8ca4b1c7227c2493c633124d028e0ae80a2acbf1984470944e90a321443305635888658d2b29c15903ad39d63c185f91ce9164696881730b2154f6a4d953d0ae15916244903aac831e2ca3b56178a9e4492ac6c5ff2cbd55962b49040a967116cad5530d8efa487e217837ea43743c47a884cd21ed47562608f5aa36f02ac0fa458b8c7e162a8d4d2730401459e8e685291fd9458e1a283c908920eb28adc44d2ac543f6240911d21fa12fc89d515387ca3b0a4ccc99902b6033c4c04abd91c2199a4cccabd02b626628a5c4452a8116be001965f153d144e001914b090211fc33186650a6a144c2d79616a2972aacb0b958ca17314f4332501f82fe48ba76ac6451ec921b60ad9640902703e439345119026197a241c63d0906121428844cf9fc61d2c7e64097812e1bf4267451183ee5a02267ce27099e599434e86971c4e1c8c28884cf150225941948965156e1a7434790ed1daa1c5c16886a1818e3f8a288c48108fe025c2a38510899f18f433983eb0ca2193c34b86a1085611bc2249564872341248434097953e000e23f8003012e12f42649105099e005c25c801f2cc60e440588137203e21b42394391a03e598c1c8828f2a5d0e4623f80030722025a446c44d2965025e04b8a81111a598c267886d051e12e400f80172c8a54bc058501f812e2a02446c88d2cdd3fbe225930c911b000c26a84812229133e0018481111a12f42679110911b1204b36800308fe130c880486d8522598a1e2c45f21b9025e00196630902025c14883c5097a21b21e2c48108fe441426490fe812f025c0018481223a11fc25e910e812f000cb318481012e43c423f84bd21dd025e22f8097078a1204b37886d89aa44521e2c47f072312f42649104812f11fc1478097097a436a04bc48121b9000e23f91032cee000c25d911e800759dcb3184b908fe42e4b3d828904fa0a44b4380032352456c8db914b2d0a407a001d6872cc659ec14490b922a659dc8b196872cc642e425c847f0006475c90e96851119000eb43874b2d0e117cb3b916300da000cb31967b217212e400f801708fe47443db913d012e0e44435886d25b64b64a7083c51fde06fcb415163ad0e598cb3d827d2172) (q (ReplayFast.packedGroup 6 0x18ec3bd87dd211653bcb1e5431868a0f341bf5417886e0c5ca5653e388ae4af29c9c439083e24dc49e893f108e216445382031e4a043c232538b830e1744163538588ae03e410b53718ba2198a99fd1ff0ff14ce632190fc8b7f157c0d585be8f571eb43d586a4a66b17445125331817e49c298fc63314754c66957801328c94c5e06293ab2b613bf620f80c51dfa588a3f6c8030fd94a0e401928292df0a844b752778542263c197896f861249dc4b782d6a5fb0f9c0f751a9883e46a44c44dff8b1a37fc2c452f7a48648ba977d6770a554bae32a87f4a58f02a40fa52b18ca218f43fc91ff0ff54a0e21d895ca4af18dc92b526d8a8e19da92bc1632a7949460c392f685a7134c53a42cb85960b4c20b497184b625c253bc35d14ed48d63f086170c3a1fe493d865ca41b1aa402f94c32159482e01a84d300be57b2904c0b50096000a903c159148d38fe34983cf068a1a543448e3ea40b10c470393330fc61c4c35251ff8dca1f8c37f817c96371e8c58d4e3180b638c28e5c07b259946be37f86e70d4946268949013022a3d828b3c7a325f943f63178662a187155432185a2a11754142f892349e57191c7958660a01f1b0c3f24f658e023c3605b851e9df7131ca6c400380064942779c00328d1099e00182669da3000c9f14ec380063bca745c0031d153aee0018ed09ce3000c75d465d80061972736c0032c3918a600186289c7f000c7384e1f800639b2708c0031c212bb600192b08eef000c3bb40d38006034a573c0032a852b8e001933095bf000c941417d800605f2352c0030d4900ae001802a95b3134c9c94ad38da2017c355803315a64fac56c8093077a511ca604ad98d564e62569c6d10d564fda566c2d1235d225602f889514dd2b1e32a87a10fe92ac608a931295572aac7aa84bd1ea52aae26b84cb21fd2a96024849a953f051c0ed804509552a1e4538a818776525253dc3bf1c3d29de0e18bb11706064c5de4a759c7e4c5c8a74a6f80be596a52ecb6d114129062639318946737ac38e8d1093cf47fc68049dfa716244a4ebc439083e18cc10188472c0e3bea4e7c15b03fd27161948545224d26e6001845105420d149338ee903f658ac807802b25d652e24d7c411080e0dea4bbd07f1ea2070481c496f80061b04b0e495f80264dc234bc541282d16be29b9416802f332c2eb8ba28007005c56c80030b5e000cac68697153d25662cf91128d2f005c56c896f15be200c87e459186464f62242c2a10d1d0c0e07c95ae80530d14781402591ae232a00fc0c72a7d005eadc800392be000c181869715b212144ac8591002e19144018a7b2411005e001869715b21214012801701b200a42c88175003e25dc7dd46978606257c34b9664933f15143334997a86223e24c9c0f908ae263e150832f061d1fb620d83c108c51a5e34b86d91d851a760ad95fc8d1f115ca7d45138f52272a241c5410a22393223fc6571fdd025e042829c8007164404b84b912be00a400b847f02ea000c4c98a8702b64cd481d40038052005c0ba800315b2121404b847f0606200c5768ac7003e5912181d0fd012d007e4d7815b15d9000e04b80030d3a1a3c31e801f0cd627143e1954d0e2e1f7200fc01f15a619d409981372be1025e4af86970052007c1818ad9012e17ec2f485f10b8e29dc4cb8aab154a155424189cf036a10e40c387ed21161e2c84787e91562120632887f4860725bc4c78a9f0606571424289df1372144c2f6899f11ee490c91f84811465267eae28663159a175c4cf448189023d943c585c102fe48bc4eb4513890a277c4f385129373121492b498f890a263c3208a9f13722b7a519c48506062bb44d788f9108e4dda289c6630b8e144a4dcc3031372200cb2a89e70cc926e618195c4931f07dc242926d0c7e495c4c789b913cf23e4423899f26ee2b324dcc6332caa1992181c5f50605262620f8ae292df257c54049659eae43cc0e6903e92bf257c4b2833b2a5e25ba175c0e305d525be53789d72cf2279c573965115b229bc4c489df0cca23dc91f896f1372393456f496facf2279c573965115b229bc4c489df0cca23e442388f72486257c4b2833b12de26bc956944f14ea48f452e49b9a47e290451989b895cf59443198ad893cf257c4b2833b270a25944af965115b21ffcb3c8a6f0676277c56389e71d5e54bca75863115da26bc53a85d710a24ab2537c9651c96257a508cf0d263d25ae32c90b4911f1ffc4474965aca22b64242896b12ca594456c8a112ce63abc3198a6f15ce211c2eb88f9131e19824b5d65112d62b62508c965142226bc0148017004a03644bb8eaf02ea2bb40ad8fc49423284451996510d2e585a85cc321088a54c285bc633208b1ffc7f5496592ca257c2149281066e257a4b2c69712be009400f81010a66594456c896b0a9e259480443c988920f227f6c6451c993fae222888e88db113c2364ab7a1aa4504178901285d70bac8614a99830a5822508d51112bd280632290b893e3054c10049a5889a4a924afceaf2ca22b64242895e93330cd4a754981884a4dd24afca012ca22b644af92ef002e009406f802902ea1a743478717130241147ed8999019e28424c0c9810bae1c4450849818e2226024afd65115b2263c34e868f0e2e18cc500895f0a6a198447c8847105e26944f843c9879251da4d2d44f2936) (ReplayFast.packedGroup 6 0x11821f4c1f707d1255620f8bdb26ed2526323863308c6584c44f88a5017e490c467820f0cca038c29a813c8fe319143f8472d8f82241a34ec5d721f90fa622d927a85d70bac4cd89a085d7056c0ac8a5085630ac4194832512910ac64aa832713f10276a8e8aa1089a027422589b513620ac44dd8449004e0074a9781b312f20c6c226844913820ef411583eb22ae58648489169072e1edc8b5409d9542112c224844f089a08ac00e822900460bac52c8a1714e628f4396809d07d21a7407f897301d20c6480c901b203a0e3c7fd835d03b63fda396caa1089e112c51e8a17053e2964210844914e60d0c2268433003a009c0d989ab030a1cb44bf80e31cce3bfa4bfc44f089628f42248a7313560614013801d089a06cc115907b05ce3fe2396c44f089229cc4d58185004e007422681b320f90bae1588aa108960bac4f4952f0892112c50e8a1b13060614396885328311cb6224844b143a0ef41a18421110605641b4469d81520272175c2eb108e2a84224872d2a5e022c4238eaf0d3a295ca4d8ae48d3b211c3eb8aa1086625fc34e945f14a11a7631789ed0d3a2612396ca431d5e526c53442eb954210cc3268853041e112c227869f0d3208ac39682ea93eb191c775484d909a0812158c767002a008c55084030fc2037c31680271d5e05ec2258449089e1134219897f056229645398a3d15862ba42108343053e08140678163108a385444942b1804e00540bd82b11376290c52480cf2c462114921952f1e2a2612158c4210fae0ac451a8a6915720a7ca5d42b188421f5c11482b1143a298414f8205019e058c422950b1f790ac621087d704520d0c4f68a2b2936058c06788451f7a0ac47df49ed868610843eb829f11262114a4d497f95421124227844d142e27b44d889f5141a526c42292431e2a54bc4bf4aa1845a08bc21592c1082d0276115822901392936116822f085257acaed8416948f1134215927a9337058c4c249958bf63c2a4b3c22b003a009c11781b5277606e24adcaab2c85065634f86990ff206543fa4953845608bc9bc494f87de209e05491e48d470f64763419588b21c9a080c63b0be219ba045c1010bfa266c08085fd0be217a42fd894f0116171c0ca8691002a127c35180270ac205e431e815b003a1a6425a869f004640ec81e8e51097640fc33594f6832b042c00a802702f208a45238995154e05742aa81950846495c819835f03b106565538555132a291c00e8699096a0054013817908460574115822924ae40cc81a903d06be29bc02f86db104e248a045c1010be21a4400a85fb093e009c2fe81790452519c0458995240e256c81d8fbb2066031c0628194811704042fe80270be217ec00a801d0162253c34c85e9096a1a4424f81790452022c4c2816312a5022e114808b02ba254e4a9903d098240ea4a9cf371e6a3cbc25f8f3b0f921f0c799835f1e79022e4a9808b2885253e08085f1159104065268015004e04040b9894f159e26840ac8967129e26840ac86990d22005400e86770a8e128455092cb207640f425e904092cf519c4b38fbb018e2ae2567c163133641042e68ace929f1a7c34894e928f210c438b4101a002538c53e90b10872293420d863d28463f6480083db159e0074a8c86990ce64aac3208623045a08bc01190f521e216642cb907f041a43ec92183a9113e3f7c20b8461020210c418a95bd129d2b3e31e9519159d400631e95192846551c1f79000a16318f4a1189d29fb30ee47ec8fdf0c7a08b411795192a8e19cc31184170862400406d8960a0031a6400a801d004e1a8c0de87b503de52440bd4fdf802a009c33b8547211605ec9634fd98772005400e8027080653a40bd95350cee07bc0fa81bd07521f4c28780a92a553f5eae08a5e9fa7526c5414593834e164a7e8c77b24993f3e2fd926c9c37204470d4ee3884655a270cc6551dc50dde00a8027045e08a41be837b0f0605d206dc22f04520f641bb876701b610bc1be40db949a0ddc1ec8a0702160054114802301b63f241af8fce86ef0f64085822b04520ddc224845127e253bc50383d91fbe042c34c822b002a007401180b129f638641d981ef0b261edca0784b501b63f2c7e78fd71fa63f1c7ec8fd109aa247a70cd4ef0216005400e80b1037e0e1c50383d906ee114c22884030d3208bc11481db034e0dec25a8e1920023f3c7dd8fd31f920d749695001802a008c06d4e198216484c1158229218a42c48008e19206953ee11580150f7251941d954ef82160ddc224845107b21bf419f9618a7e30cfc1494e1986ba53ba1bbcfdf07b2281c085822b002a08b41178023070e0ebc1d680d71c32105c7e782291f9200543dc87b71fae4fc47ec92f51f760ddc0ed935ca5eb0d7497f81d125e93f7e08580150046281c06d8fdea9df26ec0748a1aa9b327b40ac897e821b04347b152b3815e4aca503c0c5140d42ee79f81cb1eb142ce15e90bb0572439215ec2bf057a42caa61c7b7075d52e620183aca56b0eec95a47ad8f5a4baa75ac3bb1d690296052823f0525515e3c49456a8d3151458350578a762f92818d0571e8e42740e69030a0af51a479c81c720ad51a60e181c11ef50c3e1878e6d06113e06b338f80a88f006400780d88593113432992e10d0238740fb842b1c2e4a9423782c9073d395e72b820c9ceb39d496e81e4a117)))) (q (q (ReplayFast.packedGroup 6 0xc5411882511fc224d425c84cd09923d8489880390086511c0f449359fc21b6c03689351ec200cc50d8905116e16dc80982e3025202d40818077211a50749c68092943700cc355882110ba02441939300926b1aaca1283d1920a518c9e59012824b049411bc7512271049649a901307a23f840219463024a2174a45910d0a124ffc89e82910d5e408415d90fb007a08dc825835f281e45121e8ca091c26443201cc6db026604b47f09013057200e43ec902710d6443496d8e13096244e217dc3d120960beca2991450f8644c21e8c6db00da2a7c43588b527d60f449944a17a2360a44846939121f5285608f8a0794de4c74af34a03825203724fcc5b1226127a6354828b050209d487d90bf21aa0154a2994bf211a278e8258a9f1215278653a88b91fc2482482549d3839e072482592092119274631b81630ae11dfe37d877e939f003c96640b7816e2f0a4e3c6b90d6e1f724ddc5811d4d26d6009800f037126c60fc80d32c551dc64d8944e84c71144150830904c610c44da80d303f21dc24dac43108a20a84b1592f924ed26ae20f90e893370f9c9864983877646a24b0c41f113e22849218847245e071410049538b92430a4a7c5e528ad251631b89ce91df109c8ad48b38996599a40ec4d125d9204e02f93dc8f571ffc7f6459387b6164a395c63f1fa116fe32b85be8d3f10bc8a64699898a3ff2348c40d1ce10bce27b940085830c5c179426788420b0200ec01d04cd0fce9708d8c85eb1f5c17a424f87e6093a2c8c41b11dd119e01c94d4880317e445943e987ce314a1dbc43117d50e0e32a87ab0ff10bc6215844f267e42d2175c4390b2108be227958e845b434433141098862266c116822f05d63ab2011c22b21ae0b8c34f8699003a008c393810922860bc480a4027943a26d400e8027037a28e40c9908e85db12e426692f32239034601c80d126010bae201809d129e53a406d8015004e08bc1148175209a578c17540db876e036c04e822b045e0fa4185846705da100c20c8431085e563c4fc8a450c660e0c3d189ba87072a244e3801d004e08a452f81bd1fae10fc1a1819310a6399c83c884710220ad410142ed81b60edc04e830b08ce1a444e38647002a009c117822929d249ec219845908aa287c52f8383150608ac00a8027148a05ec2118fd30686058c422881d1ca640d4921840105da083a348c9c70c3a103c31184091962563c9df94e9148a2a2452f94d11505119e34f8691045a08bc2158e2d089e48d420b87bb1d7d0fa61db809d29fa29ca1dbc0db013a022ca7e8a8c86171a7c34c881281b7027434f8699100a20040458af310261a7c34c822b13c2036cac78aef083e0c2c218842f142a295c192838d14e21e8c7af872712a60f6c1db438d88723b6c73c430bab1e2bbc34f869124f648d4311877d277e1fe452b8a7101ff1e2c95a40db93c208bc114840308aa53a45388ae5083e18dc06d8aef1cf253444298a57108e1df4945820081b719544d5409d813a258206cc31f0e5655b206bc3bb06863a4a04ec09d045a0c2c07f8457045e07dc20b843101b6042c00a802301ae10644c180d9045618cc1f48a7d140e3f2c10188471142119c232838d14c50fa60858015004608b418580ff08ae08bc0fb84170862035c4c1809d0116036454895231f9a201452340ff93060fa440283e9130603fc1f489830216036406389d1124f107c21c864712fa1194088924687d3027453e430b9306027418583e90a8a291c55043e9930620141858983021603641f4843713060c2c08580d907d2249c86c89d0924f042c90980e920290fa64a289b48617260c085809d011603642a289d307d250ac21880e3124e0c2a4e9c1f71306042c04e80d913a610cc521927b14f210c453449d394e6151431989d31436287a4e9c633083e292455c43838efa0df41c183e702e9260e0458ad492e31914ad14725877637f2185ca07142a27a450189f90a7a0c749198f1281ff275c4e9409d81fe0c2c198809c8617112c1968a4c81ff022c08589711456022c085869f0d320c2c219844f08921c944c18a3d01fe278c29a8a16947b28ac185844f0892260c085921301d2519c80a8fb9018e1ffc5614983845626d451e8a1d0c661ffc2a296092c9206141cb839313060fb4862430b885649ec0858a2b2426519c238846f06160a2c6fc4ab9a1b22b0a555c64521712a9e20f8edc9543287c4e38a0d86422832548c25b14e720143ff8a90949310ec5244a6993f22a44ad886450ffe211c530c8f91c0529661fd8dfc94a3108c3694a4990065812523c0c714f1290e21d8437147928d62b094f6945f14fc78d8f12856315d42d540d9802a008c06c82b08117217c04542b1845a08a418a8a2f056210c416b4a2f845a08a421582d7013928ae0fb8a4694372a44447c545111d285e319888e928b15144be40ff803a008c07f822b136a25144f085452012432c1789124941b27d40748eee93db107c31c8200938328bc7f68ad48ce318f433849bb876e0f6c1d749b1908e23e499a497f8f4625fa4d5c7a1032926862aa92569337576caf5482787963b3a1bbc09d06ee0fbc41382b121d90dde00a80270452008c1bb8173218243b482694d90572037c7f1437787ca10bc1bb4985a1663f6c15ec2bd1f920aec7e6497f845608bc22a954892f3191c9564973862e) (q (ReplayFast.packedGroup 6 0x4e5c8a2812900620d8472784fd2251034682580d1217e09c486a92e72236049c03691310a0a16b42bf9145050643ac14482871ec243ec01880b706c213f489482b91df513f605b94891fc2046404682b9904a4b64a559148824f4b9c093911a83d30a0c875412781a242fc1448f6104e2435482581cf0062132c47240d1a096034486a827721d6049c894948928da3f8488d812b857200f413e8f610232018413d90fb016e37ea093d04b01a2435413b90eb0d76049c09591310a0a09f47b0811f04f643ec05b928d209643ec1ae8f61046245141c08e6b15fa01840f584f9223504ae82580d121aa049c13b90eb025607a415dc5c7010a047c26e81cf160609ec0fa412b8b8e412c093827721d600f425c850909de3d8488d811f039e3bec793882322824b6c183827b0cd243ec57d831b0d8d049e29a827721d61b8c115803d0216049c898812b097214242778f610286446c0e780611e4e01a47359141227a451437f8adf1d4d04ae13b8127226243ac09581e984fa3d82095c10b0a6a00f404284dd039e050c00093ff104644f496d9020824f042c29a90eb0a0a09f47b0814327fe520c89e911b0d5e0aec52040d1807243ac1478f61024e446c277892f298a51b42ca914122521b5414690fb01a24dac26e89f92119049e01c90eb007a03b48948501025e1532076c03921d60a3c7b080ed098e042c0938a6f1e4e3f84411914125b60c046fa82392279049601c90eb051e3d8401986bb001e01dc03d908d2236029c8988505273e4e5c24f904b228a158c0e08145107503b601c90eb016a44e41478f61051a43ec07684b9098e137488d9131125e53149cf85b10b2a450482591b9211903b605a9139007243ac1478f61051a43ec05b803300be024c411882125b64c0ca3d914501da412ca0784ef02374cb488d40ed816a44e401c90eb051a43ec1478f610066017c05b8093104a4b6441192db06ba1b1c11d82af0cf624ac171915c81a300e4875828f1ec200cc02f80b701262084981859526524b9c88d40b783a60734898939f209502d601c90eb016e3f8405a81271c7a1d1489e40b781c600e474d80b71ec2137c08d8739112902de36886ab007243ac037812b016e446c26280d10a0e44c4057828b21f6247ca24908d2096051c43440d1809200e487580b1051643ec068913126fe51949e49145211a38ec82540d18da2247ca2480d0816f012401c90eb025601bc36886ab101613c48a080b10e660a2c89e90fb2aa202dc89884db28920154068d04b03b6423205bc4f10bca472a01cc039223602dc7b080d1221a129489c8871016e3d8401c911b01a2443425280ec81a30344092912881a3034480980b71ec200e488d87412282531427e8236824b034480980b71ec200e488d946d01db0bcc89c873b2281034605b8f610072446c03a80d122521d449e2913881a302dc7b080d11fc2019401c911b05e604cc8a0938910d64b6c04182af01b9034603286b5016e3d8401c911b0572538408780b310ba03444828527271244a41799140816f00e488d8033024a44340f491390dc21f6426b84d3226244a42ee946d211a404c05b811301da3f823ecc1e92272049488686b50066017c01c911b08ce3f8405b901328da44a408f8a1524164e548a08525055e4f3c89e40b7822602da0f4c125221a00e488d874703d21cec89e82e31c464502092c05f0072446c09291390fb24e249e591412026531427588718ea244a23ecc03310d6241496d8a1b293e408425c82fb9fc20b9e9ff913c824b00cc02f8039223613bc09282fb20260b9c718882310424b6c482902104aa44f433d93ff28c23f8217dc039223651b4a629129142a4502092c039223613bc35d86e100be0494809946d298a44a48a0811f09ba4e24898886f1c4a589c1da904b1c8a4232092c2fb22621374092912885f700e488d84ef0dc200ccb13908d0c2204a63e490fa816f0b9c01c911b016e4084041913d055e07a4094913883d3017c26c85b7120a286a094c085062a08c412893cf2282281c14984d70f9244c205bc2e700be3a6442e8865120a0ed49c482551c62450436484b909ae134c8989129016e12bc7bf854881db010417394e1016603b442e41258072446ca3684f50dc20c5425286bb291204e496b800f0aa212bca7f849e807308c40f4812500723d8426591310f920c547604039824a12e40f486db00da04a48868041097612f4894913100720a4487d82fb10d6128e96d947b0f86451217dc2550fb2516c1719013211a01bc9fa94648253384c0f4412583d21b6c0368315046204a47b08125225200e428782fb221a3814a44913d05b63f8415e823916522174482832104a90bee0f481291ec2128c50b82fb052243ea094c1e90db601b40198871225204a47f0846702324d143578a0705c644f46fa914090e300cc0f486db00da21c408f914114de1b74411882125b624148108255227a0b8c9d64129806607a4a44910d0d6a04a4410885d1c624c0480982af140504a636d806d120a4e2412a87d922820b8c8098729025202d408293b900ee4e6a0f4c06d22721aac0f48a1d1ec21d4423389352251287689c81e9024a44a450e949f285a21720f4d1390db60c5411882510972133426284bf09923d84894910d226200e450e804903d2527c037885d202624143ec4a1da272) (ReplayFast.packedGroup 6 0xc543788096823344a427f913081d70234875806722360184367822b007a12e4018826d21f603ac7f0802f023202dc04840ef89524512075d11b0d9e00f425c80eb211a03bc89888e70ac65272077c03113760162075c0312412404c08980eb22621604a4e40eba2361b3c01e84b90062074c00080b7876a12a4487941f22890236033911b007a02dc8a0827321f6023489884ff22521d14af2913c816f019c88d80b7226202341ae40b7807a13fc39c9128811b074c2ef826b217d019e01e84eb2252079c01e84eb2252019c87d827300d31d448754067807a13ac89484ed226212e401881d30ea243ac13582ff217e4a9c019838729be4514af2913d1cb6398c7f0405d84de42fa01ec031291e00f41dc86f10062503c3e8403d8062503c8a286a721f600f485f82290b5a158c2c0827f050a09b489890eb1ec2435427094c10e762424486890f2282241496783b52796204c8098fe1298a48244e990490bb500f687d803100ce4354a4782791ec200cc13990eb007a00c4898808d211a01740e494cd00d20bea046c1471c52077403e83a10372195c7ff8579270e16ea033d0fb007a00c4a0791450d4e3a6c368803921d60a2c7b0803300be019c89894c104ae242c484890f25b624141da84b104760954049835906c610f414f81c91111019ea478030807b00c401e90d5007243ac1458f6109c2523c898403d84f23d842668066806300f488d826101de423404680b721f603ac87580312272412c0929145294238ec11c8f60824b098401e911b016e43ec09280312272412c9bf857f1ec216b42669211278242fa130c125006244e427f82b881df03bc046c125006244e435586a7217e02348a240ef807a446c05b90fb024a00c489c904b04c242fc97f8865076a03bc8a2937f1ec2133490840ef816e43ec01891392096098485f92ff25b6242c01e911b01de049407590eb2942507c7b084c50092519409b912884c300f488d80b721f603ac87580312272412ca5082811ec100f605b90fb024a03ac87580312272412c276803d217e09ac2d690d50afe451471d8213a146423201ec12509da02dc87d80eb21d600c489c904b007a3d84024937f228a084c8468e3b047309d486a4213a8ca589c09b86e72252079e39c9140807b03bc05b90fb006244e40f390d5007a2b4a0f3c125025313b49c340ef816e43ec09280eb21d600c489c904b0d9e1b44365911b21aa4504276826b1c4224c413a82ff217e42342ca8f61254e4bfc02e81c1028a0e1c13040b781d643ac018913905ce03ac87582bb209604a485f80b701de3d8402f82130022003c0278fe1047245140f3885d10ca24141da825514de4f94171810b0206404a11cc7c70249084e09490bf006244e405b86ab2096084c8a292e503cd084e09286c30afe1282077c0eb051643aa05bc129217e03ac875803d05163d8201ec4b9006244e4128812501d643ac02f84cd09be446c894803d0022003c02795ff1fc202dc42e890504aa0b8ca358ab6816f049482581e704724514077913c807b049407590eb1d32520489e803d055e0afc7f093af026a1a24a52941b112215ec2d384b4807b00c489c904b007a0944258885d120a09541718213156e02dc344849c84271b9c393868b093904a6075827f21d5049607590eb025243ec1098031227203ac875812921f60b9c89881251ec2138482586ab06c2244486a436181d643ac094835d84e643ea173c6d1057709cc86a41298252446c0189139226204947b084e101d643ac82582bb217e2b4ca2492f521aa1b2c1c3914105fe4a9a15dc031227204a488d95cd057344a411ac74d229104a68259131024a3d84018913909c2018409490fb27ce4842094c0312272412c89881251ec203ac8758129042709fc85f4129839e177a092d131024a42fc09480eb21d600c489c904b04ea0a2c86a944b21f504ae9c390d4825300c489c84c909b6446c8948e0505e644f43979140824b03ac14090ea8173040c10980b8822f4cb486a40eb8062034689c874f229102de2759366811b15fc2d640798e8e44e2033d387223501663a3913c8063412c02c901300f243ac033911b094a3d84018948321aa00e485f92e700fe4234308828721f5019e03c90eb2096019c89494890a023f8404690d525ba04ac85f408d8a0200e496e90be80cf01e4875806704fa435401c8289217d019e825807921d601648098067022e02dc7b08031098e2a5486a80d10f9243ec9088127104619ec96d808c81a3016403c853502823d84875904b057644c205bc4b90a1214147b0913100622a540e790d5011e208c41092db2606129c33d808d84f609c487d945d217d01e6092904b00b201e4068912920260454018805b051a0a0c13b90fb217e435405b835d011a208c07592db211a08ec27c867b2236049e2638ab081a352243e48fe121f600dc1478f61016e0a0c13b90bf06ba034203cc079024b0a3c7b04079a2620164809904b010a016c01881cf051a0a0c13b90fb03ea42fc1ae80d12252462426e808f00f2208c88d92db09de08ec58186af05ce04ea068d0d52026016ca448fe12932208c41092db120a08d411d8239055e19ec89e82551cfa2ada03cc05b011e2084981932d04ee435202cd04b01a201dc037807b00f242347b0911b21aa049485f81e90062016405391310a0a))) (q (ReplayFast.packedGroup 6 0x19600191390da204aa01ec0032272019488d86cf007a4354000910d04de09e485f90fb00d23d2ca2489e280d342340358067800644e40008e5522190196095803d807a42fc000910d000644e414090eb00ca404c35493cb120a2424a604065807a42fc14090eb009a20f4894404d800608da01ec00322720134485803c809b00bc88d803921d600048868041000644e494f92db09620abc0268909120a01a489e951b00ca44a44308fe102620372032c25105e64d9c809806500cd01a60019139000244340208055a5b612c494f871111fd01360019139007b000488686a9298100be000910d000644e48538003227201b49f4401583c24c62001c0151ec2000c01790d4802b005487d803d050e42fa01ec00321aa005487d8039051a43aa00ac00321aa017c000910d006a005401e886f076a22ec72f80932262071c84684f90235005600a90bf0002443401a800321aa130426b84d3223644c489484f928da0a0c02a908c807b000c86a805f0002443401a803d115622c498188291cbe024c0489131037e071c0858083211a13e488d93290b2a508201ec015217e000c86a805f0002443401a803d223601a484684f900fe44c496b8e2b22524514046867b0d5a0954026913c811b00048868491007e1494293904b227a0de47f04069807a446c00a90bf0006435402f8001221a00d41c7945b0cfe094c36a849105c645046fa913d0a4a44a4141946d00ab43ac3089012807b005485f800321aa017c000910d006a3a644788e2f27424234171838700aa22f44148e5f007a024c0489131209606fc0858051028e533c8a286b12762158c0bc836d06ea01a4041c015217e404c08981e880d301dc05c93a480ab000c08b404d85c6000c86a82831bea4b7c87540158006435402f8001221a00d435a804d1172412c00a882310424a7c96d9303010608eca3d82af06aa0d6c02a912900d251b408d4069a28a1ae41578001221a38cc2479303120a000c86a803921d61ad411184771d36404c0338095227a442c15b870f1fc204d4a0d92d722361b6c717932910120bbc2aa889b0eb5019e86a9141156e51d202ac001221a000c86a803921d6017c01a8a7515b23f8489e804b279e2b348a094732025005600190d500be0004886804d1172412c1dc8035010a397ca2a8093012244c484681bf0216051c27c911b00aa44a48c489e1002a259c2558595116a4ca202ac50b0a99013600190d50002443401a84c109ae446c89884f9211a1f0c0e3838f29be4512001c001221a09f4138827704f63d8485f90eb21f600d400184c109ae134c88d9131225213e4a36908d2026071ca6e84a31045000e026904b0002443413890bf0d6a09f47b0803504f643ec13b90eb0456015488d806108ce3f84034882325b640840418067227a0abc00193cf1e4e4502034c001221a00d471894550249019e000910d04e242fc35a827721d609f47b08055223601842338fe1006a4084041913d055e4f3c50191411202404a02ac001221a09f47b0803504ee43ac13890bf00aa208c96d9021010644f415793cf22921cfc8a04055809a412c000910d04fa3d8401a827b21f609dc8758271217e08ac718945520264234a369209225228247f0404d8002443413e8f61006a09ec87d827721d609c485f81cd13f621941da94dd202600f488d946d2252000c2698ab2807b130490840338bfe07d2001d1291ec2047c13b90ea800300047b08003227200cc13e90d48067000c89c80011ec200be147828921d600e485f4003805e42fc0008f61007a140c8948003223600cc48493030d32404c05a90d504ea01a2019c02f217e1aac01e84b9000600c69ab911a805f00c4077803d0972000c88d86cf00023d842839131005e42344ef93e0805f00047b0802f04de4352017c0011ec200f4018814703b600bc8a286a700e212e40018869223500be2c392a2800700047b084a509e200f489c4001800244e4026908d0006446c03f92e6800700c40009139006642fc14390fb1d32014c026908d04e243540a3939f2262074c11484cb00aa404c03b920900063f8405d802f000e4c444108595120a4e841c381bd042a1614a4e4055806642fc0009139006209c486a939f2262132c14390fb03a607a445b811329a621ba026c031000244e49cf9131006642fc14390fb009a446c0c0827121a9013601880012272014ca424033806600c40009139273e44c435d8053290a127488d85012252013486a80a70db64234093901300ee03b2026c031000244e49cf913100a6521488d84a9228a013413d90fa809b1acc0198e5d06be52d2000c031007a12e400090d500ce446c36784a9228a013427f913100aa42fc2ef891303a6072448490fb211a4c0c03e83a107464bc202ac00101d64352026d129000243540468068800302dc02f803d097202140188001217e29bc02684ff09d644c488d84a9228a4d24489404da25202d48c44001800200f425c827f21d6204c7f0803100020dc4026913d04fe1d1c87540018da200f425c803121f6025c56990eb217e08a405b81191fc20b3436691450d4e507c02a8909211a4c0c9048001026a0372000c4b9010a462499680012236074c2769130816f1b4401e84b9016e00c208cc02f00be12e48a78e5f0231025e04b83150de2021414d4125a11a4824809409781d6) (q (ReplayFast.packedGroup 6 0x212c3a59658846b107c1e093ef1c85084655a8e271d3e08d410842bb91421c3413142118c72107c21c847d08f622644628257127a229442288c702fe575423282010772094c0a981c32ad607bc4d641e38422078c2a382ba84ff0efc4aa41e392c60b3429a81e304fe2ad2166c211057717ec33842b988ee11f415bc63702b6595c9bb421184222752146c13511ba168a143c653050b18f433a41e3842229fc4ea842b0c7a1134340865308de19cc0f185e7059109fe23b847b1e2618e4a844023865e008a13dc73d0e821192108c2110bf609e67138adc84232ad42fd86770422151c4b14263919214aa129c47708f61cd43a0852a8423098c2fd821104a62672108c63d04f229fca71943b14ca19cc518864f0e3a08445684279888e09de400827284c7111c0748a3104a62674131943b14fe09ce19490d884c72004a1d8a7e84a719343eb863d08ee11f423d8253100229fc9eb8cb11d5e1d9c5278acb02ba18d42b942538bf6094a130ce391425095e23e847b0c2a216c1064255a832083421c8a9284a719dc23b8479223a13ac887423b815607b211cc15303e908de1dc81f4822311f423d861510b6213c1078111040508d63268adc845702ac0f8422988fa11e40c385a28447109c9934215885e1df412442138102087a0f4c43b0fae0a7c20e8e1a83cf031c77580e906423bba0cac31f100a25f20c0c345243d05f608988e114a104d623d847d112d04c62289588825743bc87b84bf21e1049e31e87c70f821f8420194c6824b01ec497411f8c7a1f9208dc04b2a1a05d208cc32b1251045e322864718d9044e3188a00821b10745244109881649f2081c459065e4a1a077c5fd284503b62a295a481d703ac0ac816317c103ae5da815b1a81036e35e870100b5008e011826281a7008c4d840d180460bc205cc023070502de01191ae816b008c8ff40a78046481204ec0232561025e0118e3e8127008c4dc409180463bca046c0231da1022e0118ec28107008c745408180463aea03cc023202d01b6011865c80d7008c70f406980463842033c02315d90196011877680c3008c069405f80462b9a02ec02302f9016e01186a48057008c01540598c2e086a02ac1c5039e3d02026c44524a5008e01180db02120dda011c09d067a008a013d2ad248a48b2011c04d00aa036c02c80230caa0274199897f004d016606d809d277e065401187a10666009a02ac30b0139013653e8adb083e022c21d80db013a0c54232889f247e0ccc4e04041853e4e3a01fc41b071900f60678ee71c7100e6222888e8063490c91f94192a9e1fba017c4571d59001e80a810d1fc5000e03180b31061000600191390002443400384d91ec2134489484bf22360bcc8a08031217e0a040174031806243ec00384b900024434001913909a244a425f911b00ca13647b0807509aa44c401c90eb270e04dc86a93c920964bfc42e890528b6084a01cc00301a100c600191390002443400384d91ec2134489484bf22360bcc8a0828b005f1cec8754007800644e415c80311ec2001c88d806100cd001e01790eb000244340188f61006a00f4001913909e644c400386c90da21b2c17390d5228243ec17f80812bca074c95392ab04d644f4ada90bf1c6a404c02d90ad00aa208a003c001221a000c89c86a927ee00f42799131000644e4000910d00623d8401a9309228a00bc8758039202604bc03d803f00823f8400381bf03a607240e790fb211a412c1b9827321aa16dc171810300224d72020c02f21d600c47b08003227238dc99793d521a900fe000910d00064ef489c4039807a13cc89880032272000488680311ec200d498491450d5200e48f18563273200c47b0800322720004886805b1cb2412c9f290ad1fc206fc0e981c9009643ec170908c8073000c89c8001221a1aa4947402f805e435400191390e764504374803f227a1bfc01c83070e4d00e60019139007244c401e8751225213cc88d86cf000244340188f61006a528c809403f800601e201cc00322721cec8a0805900060004018803d0b8e145c01790d50dd202049558e23078e0c14188402f8002443400191390d5253040188f610002443400191390ea244a401e802f223613cc8988039217e08a402f8909121e24141da93cb215a204c80989d31fc100c601e800322720004886803121aa0104894850d226252fc01e8041225213dc88d8003227200c486a86d100d243ac000910d121200fc1e8803b1fc10106034804d21d500c6001913900d243ac01e80310d9e446c27b8870806301a48758001221a000c89c86a900821cec3a8914122520bcc018803f8002443400191390d52242c94f84930ac62424981803d0a1a13dc898911b261200fc9f09145209642340ed8a9f028e4a8c85f404180024434020805c80d300f40019139000244340348003046a44e2034d1290a1a27a4898403d80d201ac88d8001221a00f47b08035000644e448783b500da44a4a379013298a079a036c06d1fc2020c87581350a99020e48783b512122414035911b0002443401e8f61006a000c89c8e31202653149b391410dde0ba486a406d800644e4000910d007a3d8401a890b253e243c1da806b223621849f2912920264d9c37790d500be0244085854c80d70004886803d1ec2000caee913880d30004886800322721aa49ab86f32236) (ReplayFast.packedGroup 6 0x18fc0b282e7289e3c642fc89a682cb04a42b182110c6600941ae86470cc623dc46d82cd0d0a11f4341867d08f20aec2d08797124a24843b48e9682530844319802506ba0fdc323866311f2211c10083fd058e05fc46a88f711b60b34342847d0d0611e41b0938b057616843c58797124a20e449081652936268c53583db05f63c1c78c81290765059610886330d0a11dc005800508fa19f40b2876b0ad90d8601282110c6611e4253882f05f63c1c78c84ed25d108ae2fb822a86b718fc012847720463bdc2bf8f1883cb08f40f242cd956a0844322802508fa11ecadd8a6080d3084432184fc804b01a4012835b10962124423884f119a235c47c84a5158a3abc57582110c6611dc23d853b0a560b341b0871112ea0e3450c84b5867654ba252c2110c6611f423d87d70c8a18521adc0691d5e0094108835b0ffe2baa1adc069004a0844319847708f6526c1ad8a5b105e0f843be870d158a38e450c93330e2614ec29588cb1192235c47c83610b8e17243e784a515e10d8610886330cc20d84323815b13ca20ac4d6435b8ffe0842130c261157d01a601284b504221ffc5494025896a0d6c10884b514fe113c2778eaf15c213942538cb1105e0f843be8ec50c2e01a43608abf26660e0429d8a1302a6033c01244e5896a084453f8eaf089e1392277c4b5042229fc22783731d5e1396724838286f30cd4a974373842213bc53f84e506f20844319847d08f213f4330878b11ee1fdc3b688db0c3e185c2d1837302fe29941a6957920460f5431483b289cb29fc483878b06f213e427244fd842218cc23e84792446168227cc7e7042218cc23e847910563abc1c685a1103223ec33084ef8a762ad2272c7e7042218cc4158eaf134e0e3455f8ae10a76056c33093f306c10de610886430c8e0de44e4822f13b90dce1088a7f15a2275415d8eaf06e5138e955808900f60e221a6c34d2c3512d6402821089631e943e744ab86e60842253cae114aa0844a4d81631092235c1b044a58f4a1e6c02d42b98422175c15c44a38402054c3954493aa364eb2248c30b249d123e3fd86d9080601e431584678e021f8a1e8c7150fc90f1e0d18e18876b1e2c3b643a38102493a1d0c63f0ef632c46ff43838742175c1c143a193461744570438f88ee11ec318853b25de380a1c6c38d0bae1744575822f15c10e364d689a3045e0e0e2e489a686f3116cac78ad086ef2bc42e48aea86eb190c568437395a21724565437192da17244b4436d93ba17244ec436395161724542436188ee11f4317856e86bf10d4116435986b24e6a1aec47d08f6191ca20435b845e29fa1acc9070b6616e48f84355900a267a188c0a903d50c2e07a80f100550aee23e84790575085e22b8081042d0c1607a95a885ff100ca7442fb88ee11f423d8ef72881093e127839a81a318fc06842f180ea580c2e14181879e0602177c80308c50a36044911c845311f423c85a1253a4ce2108cad703c7078c1088adc804b11dc23e847b00490846a9d821083c70a3417886490fae08a410882ef03c611dc23e847b1c2e1c3417d85cb290e2a5a17dc21127ae1d9c177847708fa15b417d88d2845308a4146c63705dd08a629a863d27a62b7429a863d05e219d432086770b8e556c3eb821105de0bfc114828d08920f54a93878b02fe536a17fc7d708ee11f423d88eb0452235c3c8856f02b6263217dc47d08f61f5c32488c4845311f423c822885e354d456842ef84223abc56542ed867648f2012c6350a5a00942b742cd88ee11ec06386390a5908461088a7e851b11f423c828c8577064c73c900d0b4508461088ab484f7166c3f74279895e4b34344800f0939098e31e867284a74d942de87a526cd08a609a94a6842308442f882530c6a08442fe85c704f2268c11485e915c10846108827884a711dc13187d708f611f413c864d118a231c13d852b0e1a200409a89372ad6094c44f863d0872119420c87e284f7098c13c88010c9a1f5c09a89372ad611ec23e88c5113e10e420f827a84c709e40f1821105762abc16682630a6a5602166c5c703c60ae41148aa30bc22aa215dc63d04f208442e384390a72098c11482bb059a17a4173ccb114a90aee13c82110b8e14e413182b9045218e421c8ee3057629549688ae08577178456542298c9608a4806960c84c709e410882630bfa26b2131c2790422098c325899d0bd62b42131c2790c72084415d863d0ca209e465893bf0bfa17a44c3898d04c6269a15dc279083e18e410885c70872078c23b847d08f211ec74f889711d2228445f88cd08ca14ac3a384e3153909e64ea8279057618f417342e988763b8a173c65303c611dc23c910f223a5414a8c82e1939e126a15dc80113ca194c31e95050ce62bac2e385fd057226b213cc2e1057609e422d82e684f30b8415d82791c4e17f44bd42e78ca21fec3fc86e503c611e492794c522221534a83812f275a43743a5911685c3078c29c8a9c8577107c31c847708f60b84201843308b611644db863d063e1f8c15d846485c3389c2e386510c72078c23b847908f6027458d87fb086210bc17088c311a214b406789b313fe139427192e105d90b8620f88a7109e38e44fb8a8113dd09e60f189cd0a72217c58d89bd138610d416642118422200413c426388ee11ec73c803f10a61d2c13142cd8c7211dc23d8e43046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13be094830889db4ccc03644e58c62175424486612cee14ba271c62f0c62375a255c0dd05723f8a252c4a51bd1129e40287ff1b6d08a61148c70894b12944028da888f34ccc0708479120d12965bb84a38a8a3a52247d333014e381c041879f2c6111f60cb847ba6d2003223cc7990105075e20e85450c62032438884791c06183429888d1114e21ec0eb4479883a23e44818875114e075e23b83fb2c6505760ae81d688ef032438882c487fb337485b8d60874301f40dc438f8e2a1c4c02d438d87b21df473743839206106c54343778846080a1bac8e11e250dce03881bc824314fc090435183421e8c4e542bb88760aea164c4370591013638e804c85f70bec1a8436d8c8e318a166c2cd18c50ae606380c51975093e2a292648413093c104878b10ae490c240887f113e1c6415c424f88720efc0c2820910ae2154921887f1116227c1274361887610d46c74005887610e46384003800a000a1aec00510190d6e002880e801b00140064359800a201a1a8c0050d0d0bee002881485ef3bac9568cea85cf05640ad8d58859b03a4688412181d20484419883524862324a908eea859310d467542bb886e347215ccac105ed0a36191810c83733ba493381b884c71ca4519914284c310ec77e42579dea4f6c7a68350823b175c333410f93ae249c087811d2ab10956227956284974ea4a27422980723072108c5fd2a8d03be31e80ee841710c404e41e38c0618343c494110b1e1c34a7a416588760c7c91d8e4c826b194c226842b059228441314129829a044208ac31f086e449a088c07d037102e637293ad105d01a61a283cb11e90096b378e0280171bac2714005859a2b740888acb00160ae44ce800529660092005c00b14fd0096088800b004a084409481350f1602e40348a8503c62a2a05cc025042229ac0f18a6c80d3009420f80b9292a0eec0128211026a1e2c0b281e3022a04440348aba83c717241144069804a084429d838f00d21c342e4882f14a5059608a802504222954417870d071e2afa09ac907000904a69358004822b0dd41084111800a009423b847928f218fc070890714960edc37f879f0e2e1afc27191c6817302e44ce88a1108e084408a923102a6044445288cf004a18cc99a8e430e5618fc1734115822202e445288cf001600941088991266a2a2c70c85570bc60e82088c0b9114a233c0028a4b001600941088383144a2b8454582b9134d02e645288cf1142211c0028025042202e4525811109562892088c0051496038422d800b04222b84545949b246229540a983e70efa20bc21783810dfe48d412582608173228442385f90575023e201958e800b00144ea400b8172002c002808f08ba08bc1b989dc81730014047800b042208bc757836c811f002c22786590436009423c828d0ed9002e166800b000a20ac4f2400b804a0844319847d08f6002c12a808f06b603443209440811f0954005808f04aa002c01282110c66078c23e847908f6510417d8f191e0e13b41178600811f00144ea82110c86009423c835915a1002e757800a801302a409e40058252001400482110c6600941ae83f70c8e198c47c88470945002609480050aae18fc2e380090caa02e4ae1808f0fc21dd408892eb0f5a123a088c0b5016e16ea047c655011d02e632a85570c7e1f743f18785011f100c20480b92b7e1fea004c2cd000a4b4452d8423025200941088eaf0e5653a45498153086210e476e83251431001610880250c66001474f835c800b009423c911d004a11dc88782110c8e00943198165026a23e4332853508f611f430a885b0b8e04a41b084f1001200141f8841f0846095c1078a7f02fe038c7b1811500160ff40f9814107be0cec648400b859a0e34108400586c213c41088647004a18cc0b2813511f2199429a847b08fa185442788a710b6080c10080bf000a10e40888376800b0844319864708f611f40b28615109e080c05f820106c213c425c8025026a23e4332853510b604a42ca80050422191c012863302ca04d447c866502523a8c1fe400582160012004c36109e212e41088647004a18cc0b2813511f2199429a847b08fa185442788a710b604a42ca84252b3e588c10080bf06ee0ff4002c13b0422191c012800b00120014071820f04163d8c21f81c5107e023a1fec255045e255a1bbc1530b8e084432380250872118c9178377041e0ee40e8817f062a038c0f8813d12810d8610886330c8e11ec23e81650c2a213c1b883611c72084454b85d515750dde012920086e310c424c92e90d861f7a1b0c211141e17544ff4255859a2b72094c0251d3e0ff41bb8129042209541c185c70c8e0094319847d08f6185409a885b114e23e43328361087248bc231811102fe0ee41b88363815207c21b0c211025209541b0836307050ff6094821104aa0d841fe838286ef04a4108825506c20e0c1bb83fd883e0d8eb41836286ef054c1088647004a18cc23e847b0402211474f88c486c30b341bb821084ab04a42e382110c8e0b34012863308fa11ec75781650c2a04d442d88a7109e23e433282bb15262bc412a841f0872583423192310b9e05fc08889ad0772054c557822b12e90aee3bd863f042218cca7494790806106410081530b1e163435f861f0ff21fec37f806c82cb009474f41298422191c012863306ba198c47c88470252) (ReplayFast.packedGroup 6 0x18cc1b2448b883e48c40e195d486cb0d9440f811d0916191c2d9448ba08a319a1b2c365023a205217dc48d09160bea08ec11d109a21845d487b12b1e3394201818529d2577cb0448658c8e0c7c0138d76909b213408e84390c8e18c433288f711f2490c423820d02fe219451688610f6238649bb8ce890cb2eac430c84d032a047640f8c19109a207c3d8958f08062e2c61c831f245a2294a7488cf023a318242ec2a3054a147a42dcbd3255a359a426c7b11099215e7218c24909b367440f883f17aa18c433288f7248635a49568c44907f191c62248238c62208a406c29f101920f60ad81591a6920d671c8e431915207e40f8805106920ee21b883c906b292c40f86571076341441a86331baa213465b4835886e18cc41a483b9496207c41d8631107e20e2428ce39172520fe41f8828909b107418b8a48907f18c4a0b8cc70c8a199447c884724624ddc0a9872b198120f618b93d8907718c4525881f0cae19fc41a883997563454322866511f2211c918937702a61cac687483590663b8c2d986451aae0c7c32e8aa702b6379a419d04517e920c69bb8e4319b520a6a0b8b9c904b107ca4a481f9b3a207c67a4823819e21b240fca4b0c6220568228dac90272f1c1dd8bb8901f0184938480d884a0d0c426480b8ffe3692404cb3f0e3a2dea193c3271951201e1938ca68fef29245bd47ed8ef616223ecc4d924191ece31886b28f5b1c748a547a5967e41145bd4797a5ba37cc16c47858a762dca3bbcfa32156070483747758ffe128a3b6d2ad19dd1da6132876886d70dac16b476b8c6621b23b4c7b307651ce6370829a8de71e6c39c44a398ce03a468a433789460cdc379475b897a279a3a8c1f50e8b12a428b47398f4a1eec1c787de8e67071c79641bb83763cb47a881d11eb11c9eab2912f0ad6440a392d67d22251c3e54d90f48e1708f476992708e0b2eac37cc0e917151bce23983eb09451bbe323885113e90cde19b84a28ddb045c33288f7248627d48228c6c8db7211c6ce8a511a651b1e21186c68bab18cc2ea96868dab0d0c0ac8a8e8da32f3c75a8bf88d8f18ccb3144a389461b1c365c80516c11b1e25186c70a8a196c2a786cb0d9f1ffc6d646cb9496564435646c7900a128a35cc1070dd917de2fb913a8d6b196c74a46b38a764112251c6830cb6128a358c6570346084a357c63f129d1ab608285e720111aae6b58d67091235922f3c5e718891aa62058e408d4f1df434c46a5871e57ea34cc37f28524afa343c435086e2cda342c38f105d1a0e32d854f0b1e44aa24bd37d1da905c624b81708cbb178c97d8557282219741c784ad21311a0621d8435188119fe21d84371a2919f61948a488cf7151455546759bb6056c5f6417d82fa3672233c31d1db101e623380788ce310d4771410f8c66043a32ec5e30aae18fc218877b0e5653c48634615a93634ca308cc1102b22e022fbc4bf2239179e0748cf48bc336cca4d8d3a8bbf058c8d445dd8c8a55d22edcd97293634ba129c1a30cae094a017c2a1005d170e0bb85a1209916ee29e81968b73526c5a445b78b6e16e425f91d48b73445426c8f548b6f43fc88284cd1ea50f46218877907a116ce20f81148b63486c024812a8b43252c584815916a1163e29d8b6e8b0f191caa2458581d2343a2c0c7050176147a0a4c7f90ff605249b1457f8c8e315a2bdc43b11ee240c54d88a705dd15e658685d716f915ce30c94588adb1c2c02d452d88761fb2295d1c9103a5a048de452788761114b14450987c62f3c1dd8bbe8a0f1bd437c805a8427115c10943e3877e0f04696409b87c60cac11e809b2b25138e20d8a8088f70d2c75643fd8d3a373a1b2c6311b390bde2eb8da6816314f46ea406f8162519403782188103195c22b924f043606ac04042d58a7a3672168c62f0c623162127c3df287a1df4417952f059e57e2114c5372191079e2f792fc832f191c40f89f480530844a888b77042218cc23d85092c22196c127822909c60bdc0df83ed03ce0b4468e8507070e112433288f70052065a168c65b049e18cc271836503ce34742838ceb2c9258240be839307fa3f9c417877d05a20b54b2342f7842210ac5bb952705ed1426aae821088f72ddc32d824f0a9e1424935847a8a1308445bb9511059a0414804447b8422113c21581f708f2196448380e1252e13b405c870704ad11de3c593ed0619065e31988f711f2490c423847713ea039c0728a371a3a3374a0c962d028a065c0af847a86cb0d941278633018e138e6ef90451a110bde17b825a82f3006c0078178894b1ffc6f742f7ac22093c25282f7248623dc75784e30cc219943ff8bfb0bae37ba17bc9f505ee2eb2283c7ff1a39129662d8631045111de4fa8f251a3909de12c83d717ed08462528da916ee08446e882770a5610ec00280ef17f509de42f841f065209dc1fd83f90876358478981590782212c4248877110a11dc7498ccf05771d9caa64277865209dc29342119ba212945bb8da9057618f42478b1b10be107c19485090a0e08445de8bcb0e4a2e82283cb1b083e0ca4283450986520fec21a8ca11e263b9423b42bb8a12374415d852b84ee37aa293c4f91ac114266e88b1b0652217c2848527059a28ba293c63d01de0edc5d6852594ce2e82284c2c9083e141e7908505877e0f0469444fd886253a227cc6390469)) (q (ReplayFast.packedGroup 6 0x191c2458631011e19d45ee853b1c06556447c890301c6211c4538ee11746008c150832f179e138c5df9331239d19d624588d31206229c223815f0cea2e74b198bd48ceb122c46988f71206229c0af808f1df219d22aec55d2c3519d65ea8bc7153626220afc53b0cea1ad20aac15f02aa000a469c6470c62415c33248c7883e15ea3f5c8470bd9122e047959109161fac44a876a8bc31ffc4028cae89171fac2458337011e22542f048bf819e2c9c4018b32912b54540474823ab22023a3f6c43b2c651fae245858f09161ad23cec25905311a862289326891b1a847f180cf161d0c3e29e888c852f0a5c187448b811e122cac88675091a1dae622880318cd1236047848d0bc32014ac886470c621ffc6578365019e1c4442588470a76233447c8661104614bc2e38db3090e155c31f87ec891b2014ac884fd0c8e18c42f0853b0ffe12322f0c4fd065e191c47b88f92486211c95687ff0bc2024c6b8448b8cea023c3b5848b0f3a22fc47c884726ee48c471c81530e5630223ced59711c22252245c6310c8e1e7424581cb0cc5122e47b88f91206490c42388a709151e763238e030c8e23dc47c9243108e4ab4b0a845111f2211c47b87eb1c720d141e78f030f6232ba3b5c08f0f3a1dac45fd5911132380a44ac83f1c051dae04795910ed5224609c80ad0a911dae3ce88910ed613c448188a711f2211c20f93772462118c0a983bf0e5630ea3b5c79d011e0cbc049876a91231e7433a8c4481270f3c049479d8cea023cac88647112a380a0e5c41f11221e74aea884503964bda44ac8f711f2240c9218847114e122c32388f724864ab43188d6911f2211c47b832f1df2008c72180f71a76034c9334891a462107c3ce81d12ba91fae48188a711f2211c47b92430c6220d4245c48b245d1db61dc8f028147191c05143dd8c8a0cd422583dd1c061dae47c8847112919d6a89808e8c1b23dc47c9243108e4ab4419460b9c8638e45ff45719c8638e464b451191ee23e49218847255a0cb67218d2c827f02fc1964043827e050402180de88e3191428887ea811f023c117860b08e215c43ff8d0c8ae3182c238808f0c623abc3ff8baf1a3614ec2eb860d0ae22d12306ceaf1a36175c3188531019e321c19d8e4b1842191c33089db11ee3384921923d0ed9182e319808f045e19d22b8c53d018e14c60ad876b128a1834305884b1092233446b8531117e15c233ac8c711220cdc4698cbf17da2dcc0478eaf0162376c2eb829f0632567c4308849108e1c3446b88f92af258ec330863f0ece182c6ed86750ae1234e463889114ce234619b8cc6917f1c3445f48cb9c72033c9d548c78ffe11c2051c5d70145230e2159526916b14f458348b1888a1f5ca2f447188e234144588471011e18bc45a48bf8ece58ea45ece43191d22ee34e88e1130122c64488471011e163c7f588b091730cdc65b48b788520ceca9448b59d5e373a458c22f1ba922ae19b8b2c913319146334897990e0bb467048959852513c5c54891a9fa023a438c8711721214633388f9108e38e44288abd18e91c26384851e911f0cf41ee45af957a3042238c4710b5e11c432d82dd8a9244aa126c061071e0b7416d82a515c6093402d4871957a30c2419ce39194515e631888330af221ec00b959f2b4a212c30688cd0e2214c2436ce39181d20ce29e87848f4b18c43229045004a2ff2376c647004911c629d84708bdb38e45ce447190da023c75785ed08e253f4318865b0a9e20cc3d292030bae1bb46874471811e21b42158471066e21c2446ce391659222643d8fe2910b031c51f487b818e033c59948718c62196c394854f241e21c4322866511f22214423887a90e321c468a48858c62411243fca67166511c6226847090f738e463f48718e3a299c66347098e12105a419c631106521be6779639184120ce4198baa90db08bc047486b8df22c1a238d12b08e204bc44648698386265a16ac2d516c1209e2518b7a8de710c437945dd90061772177c43b05dd0596400816481b3200406c479d8c662582193c329064d1b5621186d48b1f15142c7427788a209da340c3ef2541010618d804084471124111467b8ffe19ea278c4390d0100a619b802885e313c4178434d8f3a0d3212ac42704a90466150811886d71144413409788a2025a196c4b70542112c196962b08520daa160c41d05810076999801c90cb10e472b4861884a4c5a049c42d012521363198660907310dc21d843918410bde21b843b1689023e17b8805011e20e417b8d0517ca315c32388650f6237540b2841d083632dc1c68d46816302c45bd4839811e0bdc4028a4b1a0a375420f864502c92096319881f883e08b2047c53b011d1ae61df88248a6f367429b8d948cab38e465442f7811e047629d8d9c811f047440282f7023a207c6798ba7182a18c404785c58ffe33f2047c7b119c610fc0c28f2b0bae33dc04794e885ef0474402811d05ee1b3a246d5cf0cc10d9671c8cae85ef0d945ea958f080653a4af084432b1e100ca7487b105ee3cac0c28d6886cb207c08e83650ffe31321b2c81f18862f54ac7840329d2311c2eb863106ca309441f965e86cb563c20194e9188e056c2eb8ac70f421954318877d25f620bc658861914ce300c999883f1bea02dc33087cd0b8a23ec1dc86b8823b12341b2811d0c6620e2246ccf506cb) (q (ReplayFast.packedGroup 6 0x10ecaa0871925061e2c322822d21d20ee418a83250c62322429d9045026231d2246c41f0c8a18c42e8843b21d20c5411692830f22550438c8a3b11fa230447c884711ee48fc2f189ed040607342ec8485091a1acc418448d8f221dec3d58cd30e321e2c2e88e89091a335c29d873b09d2139c291859d2b7517663188c230a76411474486108b5f354c299c6450a5a0c3e45288cf1c05010e18780431b5912ae74083cf0e064b14769405991ae181a021c4ab0c620204021830f0422178c2e895b30cc623dc47c923f108e2cecb0a959708a614cc1a283cf0efa06042178cb129d250a495f80588b4b38e459345338c62020410885118ba2198c47c8847106912ae318808100860c3c10885e30ba256cc33188f711f248fc4238b3b09564c140a986db096f35a40c0c77d030112ae3188b1716aa390c0fb853b208a2d249338b38861f010c187934101ba2222235c15326190fde2b783f7115d0ff63c885a4861f010c23583fd0ba21914318866311f2211c18783fd08d612dc31886450ba2198c47b923f167623e4ad284ab11863abc64f44b78c6219142e8866311f2211c2e8864513b638e459184ab25a22cba255c8d5108e1744318855502b62514add85230add11aeaae846a891b17d435143fd81020ff223bce39190511ae318808107fa178c23580dd091911ae04083fd0c6219142e8866311ee48fc59d88f9108e178c9208b15018e25147578c3a88530f5425b43fd96ee00a425543a198922a646b6426d8666096423b9408827f08f43858e01070102361e7877d1d6250a4035808d28ed037e47c88471c8614446184043827e09b402180df1b59098e9ef81b881bf18c432185d10cc623e44238e43089a037ca1e857081bf1134214833b08d60f846ab404384da04fc02185d10c8618c433188f7247e2cec6b486310c86174433188f7247e1eac67a80f9004a008c65440438ba2020432d83a107fa0cd407c938504c626d475280df1122010a1fec6310c86198c47b923f0f562cec67343a18ba211344cc86310c86198c47b923f0f5614ec45b943d10a109b60408deb027e07dc31880810c8a09b429d80250cca411465688f919f20cbc423845701f24e141508e4306120e8469b426d827e020432286310a76380c82288f9108e34442ec826381f210a425b8533137e4a144998e6d04da210209fc6310102584413185af0ba2198c09f88f711f231341fe9243108e391cb1c836501c6008c6b8413fac2219740db813f18821a760c5908e827f18c42e8866311f2211c9c581ab0c1a14441f8886f027e080a32ec6312c22174433188f9108e1974436853b067648f4438465d8c62174433188f9108e23dc92181ab1c8e038c31880251c86225c19a8023247a325a2d7d6110c6236dc6388e03004a23dc47c8ccf2486211c19d92ad1c86363c91e8d6087bb4ab46b642ed9d5e345a131c0810c62197413180812c22174431885e30a76197c47b923f1676411417683dd18250bb62e886310bc614ec4cc85af05da1e92131c0812a26098a32ecda9188a178e223938a8bb338e466143fd989a33f40d58db6835f190c6f541ab88864e2a040c01701022f920b8c43b086a35fa047c3c1115502064728805002e23940e58c570102292c6ea40818356023c00b88e50396315c22b865704360204ada833702e2178c45f41718c6610ec7718645263e1a742e385d91b7622e477e8b4d02e22dd20d5c1ab100a023c0d59591002e225440541ab811e21a422b80f927464e0432b88e5002e18cc0d595911afe0efc21a89551dc6376c6a7865d0bc506ae472841f0c6621a4047845701f24e8c0d781ab2702005c322843b1dc622d42f188bf07f922d619788b490d3239400b8c570397107c31986470872072c331822d10d20b1a472c895002e3672468ce431a6122fe47c8903108e229c9bb8989077e35e245dcda5194e367c32288ba916b0a844c780610e3249c46ee88ab877e348a2f0ce43184d057e72189811a91007e5cd95a51609005e29d801f02be005c2f08a4b104720143ff8bdc8bc3007c00b822f0ffe2fd2064c7ff1745005e32d801f002e208c19b808f0a9e56442f080dd1faa032445f488d865e263c0308431250a25ba00bc08f02be195c7f78337003e196c2a7822f1d5e0374191888d0c621ffc00b43238ffe2dea0aec3bd02b9007e00f8823116a0c8a446c0c91fa90c8e0af8a4b06451fde1ba81128647007c4118337064517b632280248af32f545ce82eb8e220c9417543238c622fd44b885ec803f007c525815e83af0c94a56401f9046163c00f88230af223440eb88d1083a18c419287f683af0c8c0eb4579803e18c4322843b0cca240c4539633003e18c4322866511f2211c4118f13115514c620e841b1645007e411858f003d144e0d88512803f14c4411833701ba196c00f4531904622ac29888d3004914c641183370c623abc446887b0af214c45be488d866e18c4322866511f2211c446401790f6332c00b853091bb390c59148d38c8a36b2411c15f0cae3fbc04745e38cae07dc2ab85e30c7e1dec3158dff0b1257ec35f87010e2d1ad637493a3035606bc2189285049919d61df8df68917211c41942eb883a52b41fd88ca82bf057c2458b8a82bf208c2458bf50ffe122c318815f0cea14ec32386651206229c19b8b07173a0bac5ea467582be) (ReplayFast.packedGroup 6 0xa5e29d863118c6190c2e8866111ee23e442388d50c1638e418782968497020427486310c8e092c2e881870a76198479588f907e210fc4238eaf09e638e49ba8c9e84970204274844f0a763abc279943d0c62092a279c42b277e09247af86170ef20254abc44e9889e13a4279853b074213f42e886310c86198447c88d5108e23dc4ed830f185513ce29d83a109fa30b4634836d0d8d13a671683b9089e18c432384e90ba2061c29d8f2b07e210fc92083a109fa276c4918d26849713cc2eb8d891ab2092c4bc44f38c8e19844ed88f71a52490c4bc44e993d600a206fc0810086125cb0880df0a7618c43ff866111f2211c1b2886d0856549c30640df8102010c24b853b01bd12960ac88a8892f17442eb84a71d5e129206fd6110c62125c06f876b1d5e1ffc636866111ee23e41cfc84711aa0c3a06fc631030e198479588f711f20fc4223843f2486211c2748d7101be4a6c1cf44e9886253a492093751b65125eb0884a72482198447b9243092e25e43ff8c70892f1ffc6c7448d884e549a06fcf2b088e037a23bc53d0ddd10a60c5818718650166422884900b223121fbc15b1ab9037e06f8660873f4ab4ae38a2286eb1e0c75e436b8e3204c2193c64326e10b2620e81ab8a760c944314149864e3f92021c1490356010c040841f0c620b24935836b266a23e44818847114e38e472193771e1e32249688c9e86d7107c6618e39108e22847878d828593072c3188c63266a23e44238e3926ee182c14bd2d1181108f629d823d0049052604080430356196c0a485d10a7644ac899854f0a92143427f850b09e6042c25c8f63221e44ec88e80352b95098e22d84ef07110526318814904c6116c935847907420b247718cdc829313f421882e3052e07dc22d865924d6038448383a10a0a052437282e7275a52f482c42978a7618c41b685b28223116c0fb82a11dd20cbc07c92670712044418442638396318a0d5c65b035614f40858e94835706ac0408263052e36a431886430ba2198c47c88471c7210bc31886430ba2198c47c88d5108e23dc18794e919550cb673c8c98855b38e45974297865a098e0d586310102098c5bb86430ba2198c47c88471c722372131c1ab0c620204a7e8da90c861442123c247010508f638895208373196422d92e1273650ac0fb842b12d638b4156839e82bb062c0ae41ab852e06ac19680430c62020411e821116aa1744b1c8b1703ee116c32c939b25c23a940dc8eaa847b010c040836b27360ce422d81f7047a0a8407c8262847b10b448d823d07ca0dd21d0c42d0efa20bc999871324690dd675c829286d702040db836b0d3a30cc0c3908e86d718c429d83a0865b095402141ab852e010c040836b0c620dd46d481ab0c8617441508459065e198c47c8847065a58e442b81f701f20e241f1c30900fa4ff4756437584221dc45a441ab8c6236a432185d10356198c47b88f911b6211c196818b09fa241c3c58f17289e34d2196d44f1a410a5e14b821500850a5e14b863101020dd46d486430ba2198c47c8847065a18c42e886430cc623e442388f72486008c07180f91c8e215a1bac429052d0dae3b08042852f010c318829706d649ac0d5c6430ba2198c47c8847289e06aa1b5c8b70d050a5e0408296835730940d58cd4865b390c5a4430f8aaa4dd44a2815b07ed0a5e5bb88b71b510a3615386a083c7138c6c34113994620ec677404380860204089845d0216084429e83751441044e08980430102078c146841f052e4cd447c8903108e229c7878832852f0d846c78675199d0a3608980430102078c6f586310c86174433188f9108e13a42b841e38c620c3c14681e30c86174433188f9108e10b420f820326ea02fc1968433086a58942788b5b1b160a8407c832f03ee50447598296865b107c3318903114e23e4423846321d20ee418a848c83c718c414683611b1e107c1df949512aa22844528def108e2324467923102a614ec70186670b8e078a146c3e3051a190c2e8866311f2211c40f843506590a361b0828c861f18c41878deb0c86174433182a38a4623e2046c34508a607dc75682a3085a3bd4046430f9bd618c432185d10cc623e44238e431aad0a367718d608227010c3fb81130102010c146830f0c62174451d8903114e4a0c3c8843b06d658cc64e438d8822101c1bf436b8c621744941878b0cb60f3c3be92d10f9e1f3437e8600861f0a34021808106d61914187843b2c661ae4650436b8226010c040838d0a6211dc2eb8533131207441b589ed0f16125a299d2d11a2d0e361c685319142148e42384e9a462139e0a9818088ef18c49418a3b0f1623e4423836b08ed0e3641d8cc2851b044c0218081051a18c41c685d125061e445ac86310ba228ec47c884706720f94246c77d027d0e365bb8645061e18c429d932b208a1c641c6832f090a072c4c483bf18790e3635c8cea851b0e34089c0430c62123429e8113051a240c453852d1922010c24681131206229c29686310a7a020422e810b042217743c88d250c6214f499587191d12044c48188a70a5a33643188038891b010c21d8631010214cc2d785d1250655043c88719091a2d1c273853b208a3a2459a44e79476240c453843b2a821c64941878b0c8a2c8c298883b27b208b459a8315077204c2246c6310ba24a0c3c8848d09ce107464844e78c62)))) (q (q (ReplayFast.packedGroup 6 0x48223dc3272a224f5ca9d833b08e61ca428287c5087f10fc39f8db0887f439c3a79136864f385c9eb86bd0e2e1bfca9d885f1d5e54540bb832717522fb45db8be70e3a058c823432790be3abc0bb953b29fa0374125843f17262e8c5ca8b9f0e3a058c7e142f5aa3204d2020c327008103fe199892880832f5407f847b17362ea442f8bb700822fb458d8bc507760e7c450884729362f9ca74947909264d62020c29f083a0c9440081650e3a20ec3268649113e2e245f4887d05ea0104a658bc488f72e7407f843f94ce2eaa1aec18f06b903fe5ea8be501fe15e45ce847b10be1c4420e84a5163610fc46583fb1026118221fc7eb1141057e1258fe281ff217ca8385791002057c1928b7f172a2e8c58d959108b22e5c5d080ff298d057e400950710be057c5bf8b9517462c6cac88b97007e2e820afd50710be1c4420e815f087e2c6c465935314b1057e20e885f0c7a10e428384610772129458d95852b22116438f94c700da1de44e387d50be205dc65e841d087211840af82c306664152283cf9d114112e631c91ce88f70c941948af8864f0c9c5f243dda3960f7221fcb8710022e421afc2a108a211ea193c63d064e141c21f85fb26b619cc39485470ca604145d5835f10d6404221fc43129d218f43f187e10d7a1264282843f097212243948bab06be4422283c43129d2217c0bb863d1c0e1f8c38987e10d7a0c9c150850b0bf6141c195934b0a1a12e428885230e9e410c2b3912c8a4740dc2b390e08a1b4134887913b115a44ca285c50b086253a442f863d0fc61f8435e84992a561f0c195850d087e12e42448511a1b61d3c882450d82ee170c82690ed221e0ca4075848917ad142e150863d014e10c4a74885f0fc61f8435e832f26963f3c285843f0972122486d873f0e9e442436e91048a1705dc826910f01d612245f745058e52450c1af8baa89d33e148df8f8089732f5c4008bf8894b20045fa449797ae058c5d9443f97a220045f143dd8dce4e1c186435f8e3a2fd2193c4310c7a1f843b3805f064d0c861908ba706522bea190c31f06422c02193c85f29d22ee45ea8bc71d6a2fba125c0c7019e2be20e5c71d175504865d78b0d064204820afcbb11cf22ef203ec07d053100ee05182e9008602040e5824b064e00ec22d89070f16201431985d11ace062c0af8d3125a20e846cf8ca7129a238c4c0403b8086028c0e5808105d20c9c12585d1036e13fc8438805008618cc04080a304961744174832709fe057c321865b1a62359c621885b25a210fc42988550c02367c795884711aa041c40c84b90aaa056c92889530ade25142a281d50f2600ec9894327a77e190412585d1042a20141ee8d30849720146d0415f9c862124083815f061e359a0e5c2e903730fac716415f877a03462528e4281470344051808f085e0ba4021815f0c8606e40c58cb129d2241c316878b064e23dc48188db114e3c5c35c8d9e8373057c051808f085e125c0218d67083e4cd447c884726ea53a46bc415f8146023c2178497008602046bd8da1086a0efc4aa84e881a3028c24b8043010206dc12581ca8147023c12a82e8811f06e424b80430102028c047821081470ba40518659008606e4040863301a205dc1af832711f2211c14b815e86bf2ddc01482e7057203747e241b9892e0ba40218081014606e4282808f8ba2190c3b88d231a6218cc20f808f06bd14166bd86331a9619c46d040a3892e02040db80430146092e27f908e814735ec62d8d4b0146092c0e544ff8316061c61b44f38a8a2cf2274d4e91bad125e174926b092d129e0ac815b1a91125e17482150086020431988c303960c9c47b88f92486211c7218496839736840e58c5a892f34c4b0685e087fb108c1de892285d3010c6ea8043094e125c1748043010237446bb85d10c8a11043c883fd0c0a2572174c043094e0ba424bc80310150ba624b85d1094e010c17481f708a613a421783451d020f3c04682cb117618cc3539641250513a60218633064e23e44818847114e23442968d4685d30ba40c081530c66178c193899718850ba631985e318860ba461344978086125a253c0810086230c6e88eaf0c661ffc19388f711f248fc4238b3b0f5635e46728e431302348c94d8c9a859750443c4870306fa0b2c9624497810237421fecb3b03160ff223ccb57018a326a125ceaf1bad057e0af88bc8087010c402824a87e30f0420d8460873f107421b8972861f0f04b29424b849602041cf853b0c6236a432185d10cc223dc47c884711aa20d471c830f25a232aa1cfc24b01be010c040853b0ffe0e7a05cc47908b60384483939b0172574c9908ef4873f10c4318839f08b60edc31f95d71b52190c33089db11ee23e442388d5061e13a21cfc631092e56cc253866129d223dc47c839f1b650f7608e89da869f211446d894c852f038448386e50cb210ac22681f724d60e842768479275a0a9477a963b22be4f6a0dcce4b0371092e21580df089a0d3a06fc0df0102092c1ee82970a76191c3188da90ba2061c3308f2b11f210fc4239615042a20d21eec0df049618c404083dd189214ec32185d10cc213f447b88f9073e311a1eec631010214ec32383dd0ba2061c33089db1e5623e421983f1108e4dd4274c3a109fa34d21eec64709fa575c33089db11ee34dc921821507b9092e04084e90496) (q (ReplayFast.packedGroup 6 0x312c7308f2481a7035c00e8277049a034caa980f3077e091c6a68d63100218e435c89552352227c6ad8153247e1caca464247803a09dc06b824d01a60cbc15081bf048e07dc34780f908ae00bc18486b502524e12123c0f3037e10c414a84fd266605dc0ac934b207620046398df1048e06142b283fc852b106caa9835b08a903ceaa98d9110020a52069c277065e0a84218802301e603dc069835f00c200ac11f82d6852b34ac1ad8d7c81af36ac1f880d705290e6642e862a852b007469583bf19be3adc13b831f083e1184450884726ea13f46ad40d787e23adc00e827701ae0a5405c85230a62200428e4295983e144462e40d7803a0f041f881bf04ee10c410383990fce53a40bb815909f24ccc14a80d70de61654ac78ac70ece0ce4000840b081a4f343ef87e126961d6425280b71bea40ec364903d20863d2c4768794873300741e081bf04ee042c27e833909da0c7c2968d1e81af344c1e0841b1b0a0d0c06b818511020f3c1cc43f19b560fc400e843b100214746aa8531863e10ec20d81650c0608d228ec51d1a1514b60a28d0a87e30fc42968db924d6312a296c01d04ee10c429194e924d631ac62e8c2f183e18d418f84370469148e00e8de11ac6347c21b851087e336ac00e8277086210e46f694e90f6237a4b0688532486211c44f841f26ea356c68c831f07e114761ad8cde8a2318e418f823489f306fc0bb84f9266e40e21adc6391dc5007613b8041096a0072133d5ad033a0c2a065c637084a227c4509243108e3c94a0c91cf0402018c06580c104cd0c1628e835a847356bc0d08305079a08e2286c0f32b6d142e20294b8852b0a540db902a89f305dc0ac903889db05dc0ac9036895714d409d448f8152497a23ec4252ae511ee18d887288d7155c6ff427784ee19e419e827784ee36aa20ec2b3112507f621a841d08c207f445044559bc231746be880114f507f60ac834303f90da604487d086cf37d43e642bf87de3a1a15ac1610005079e0a981e684cf055c23e41fd9106211c10081fd06ce0da430482bf056a099a16fc76f10cd09de13b8dd2852717344914277998a117400e827705be0a4c40082ea8527554c1498d90879f183cabb42df85be114c0fb827708ba00740df845501f211ac21783451d021df41e784ab05961f943538617043d11ae1928711083a0bac4008d630c72232c1fd823488ab0bac4008a671a3d0b7e13b832505be10bc1a2877d079e0df411882c285bf51c4192845d003a0bac40084f91ac509de22e801d04ee0c94388841d11960fec16f850485270efc2824277a4d608546328325087218e411a8d5484a702d43fc424984a656b2123cd911d6a37c211cc0f10152059c0f5401d803a374a112c3330a1902962ff87ce803b00746d5400da5b2003200ec01d0082092413b82250c72200405287e708aa30fc19980a90876026c61783bb2c26091c8d442259002029417180a902160fbc04d8639083e05146c292b7044a2a6c6af88450bde08e4100427790020bac66242498082007440083ef0152092468983390fce0c7c57a4249852609dc20f81650c9209240d185ef03e509265338ccc828b107c400843b0fae2624450822702890896400841f08761f5c27183bb068622840a282251021026e3be809b049211ac8a941458c9a107c31c843b1312584c43291a9113e03340a292430006083a235c02102cd0a4e400829287bb107c0b2429384ee107c0b2864d14ce303213bc3dd1909090637d82410539007600e8daa83374e1407c8199033e018427640a5865e09640cd811907ae0292123c153017e1a0446f41a58bfe1522098c3db0f4606940548333281209640cd829304ee04c407982470055007623d801d1bd911569c2845701f206640cf888c814b03dc07980a500550ebe73a85f907ce02ac92e401d803a093622c848e84930cbc15085108207116419782a10862008c07b80d306be4be412682650e42040a00ec041003a02e4020824918c90d2e2e08573016e1f8a05cc43103ee02e2124ceb709fa11acac787a10bde102c291401d886211541ed87a304923d7c9b0876f0fc61c4c3148df5003a0ebc1d99167069617fc0f080610a920ce40a144ed81520ccc09c447b8a1611ec4a18dec88f7142c0208ded2b22141c23d8c64806702ac019416782ce05ac015448f891e185cac187f90e3e13b2291c41f1a2636146f2831f0a46211c450846107720eec3e7877d1aa9148e4f6949b02a6266c6aa446b89fa37a46c28de51cf253444298d55108e0e841f389ed081611aa288c09b101d14361eb93c288f733146f4847b1b09142e6628a671a25141e9df87a31ebe0f6c30f86170e421c7c1a6805b0ef22f343ee44b18bde4bec3be83e709621a12282c3251bf9129630c8713071e1f6c276876488f752dc71c43dd94ce0bac67d439f863e0c6c5cc409d885e02721cacba50f222eb2193c6532a090bd631e82f4862f0f7425741e9886e0eec1a18a5d073d04d618b83bb068607a2020cbf30082048619395112a7618f423d885f1d5e04845d48bed160a2edc5f3949b108a490c1ca82f517110486757885f08f60c9ca888e170e1a54ec215863d2a4e546409a84a5024211ec42f8eaf0856549c31e9519026a129419395112a7604145d5871d0df21ca480844a5836e05dc2d08aff205504865c88639018e) (ReplayFast.packedGroup 6 0xc09f825f0302054c5539231108a211c91f88f92ad61d04332425f8c8e097c7018d072c9e342212fc7d7083e10e432388f711f215ec9218847044e33a4675922f041e48c48e7818f0569000e1f380cb0c661df4138813f0fae107c21c86470216097c47b88f90af6490c423822719d248bc10780032461097e7018d04827f191c686853b1c0604fc4be40cb8efa032a0b0c6330efa0f9c60a8c17083e14ec0ab8c210c8a292409f8e0282af1df41f380cb8d520e8201bd2d1011a159460c80370149000e8e7816102ae000a01bc037100a1df41f38c7919e61ffc71c8cfd108a08540ff92432af500de319810b037e33d412f82a3019600dc138c5ef0efa10bc1f383450f52164c138837c806f107c323803718fa31dc643857b1c0500de21c8ee105d6227c5148d0d006e3392151c4390c660a8c6408d1b256e33a40c08347864a0aae0a98aa6854710e4b2782a30555032e21c86331a3a345c6418a371dc2227c01b80ca84bf10e43be863307ce08540ff825f055632041758d0685571724b2782c71206064c276425f99060bac68441ff8bde1d72052c56507ce0234155842d066e02940b785f90f060fa4a18834703df07bc1b9925c814b0aac2b2808d06aa00a4321842d07ce1df40ff87df26661c343898805167233dc67985450ffe031c2728cfd19e201b405241ff8efa18cc014864303fe10e412f8b410b920e54b27425f821e07fe3198029167233dc679964f018e23dc47c9243108e097c27381fe86ab00a460a8b111836172420f8c170da623841aa42ab82920cfc06e8fcd110a31f40628b3c84bf00a473c83371686043c671418d82ce07d20b9c427089e05cc111834507be11b41e4950f0f5e097c135943f06fa059c1558064806f191c9218a9b245e083cb0991a9031a00da291c53b0a4513b645384ec8acb33642b3856500760f843ff8e2d175d159e2b2803b100a2e9a01bc037000515960518baa89db13b4671452383265822276cee118ed11c62f38b38854b20ac67a423991c256c2046c08d11de08e466c408d8472023467a423988e220ac11c425783ee3a341528256847308e40468d3288e308e401d8bb8875f569c648439d8ffe2efa11cc47504710c660bf839c847302342768523063208e46d642678b92369a0ebc31b03ad08e613383af04721ca43198d691b52369c3c887ff0e3a172423892210a8217fc6ca452389da20ac2914533ac9e2dd2296c5c92b4d148e0468dad16c218cc01c44ed811a23bc1748bd489272cec5e04319889a223a159d5b51b51023e18c84ec811b023466c8805011a023c15994b31a8e18cc21b852d1aa50ace046841f1aae19140b28d56811f0234402808f1771075e322871d0e22559a046c49303ae14cc0468565075e0f9c31982392c4a20143be82b31a1e34442e4964f0c860e561f8813f91f20c54423813e856720142b38643056634340128c868567201411c9625083e0ebc1f386330fae0e5442382032462054c4cd83411022343c29185c905664a0c3c88c768acf342468e85ed19050e5649b88f91676593c674408d8a6600ec5d48bad0c8602345d7845b100a00941d08b92811b2eb43218633100610ec29d802512a22e4c04683948a67099c040427184e21f42249c53308eb11d4217877d0fbe124c0704565a73650ac078808b013e116c32c92e102ce3b7c48d83e703ea59ec925453d8c862fc2299c1d7100a14742988267086e107c18f8465114a233c6ea8deb0c86380a298c437014602045f68bfb0c6214b629d8643083e0c7c8934523883e18cc3228aa714920fc40a986970b8e46da28ec64507b90ff6174882284cf17bc133816b04ce068c04f81ec86930cfc0a490ec86431724b1f41d783ae00a41908349166a023423a8633167a1a1c59b8805168a14ec288434983ae0c845a784750c66107c40280290c8604540b287848643075c014832119b2190c04684752c4a0ff2190c0290c8610dc1fe41d7864211740a4851d167e201421b83491646075c5a6434987ce18cc3be842f086e201420f8aa708ca054c44f88a107020dfc91f884706921eac8e7852301c2241c417879f0dfe1b0402d452390f62dca28ec3210a3a33642a2845d02920cfc402865b0a4618cc20f8a490a59148e3be83e70a4514b63198c870cfe3bf2291c0e1105e46349e78ecd0aa5147621b880508ba18cc1fe8efd0072190c1088a4b198d14463c8895084c318cc401826089f3172433044ed853e2182252c62d1961115621a83fd900a18cc20f89c486430ff45d583fd0642115457e8b050a7618c48228b0d08eb116c1d0445586420ff422a845b07422ee222ac32108620ff422a8bbf007219ec317870d218e2eea22acbf5007219ec316870d2bf50c8622e83fd0642201474743fd900a028a1f8c63313550f3e025804502710d7e07c80a928fa152437e85ff0ea21f4214ac4391d5109de0fa86cd0fa906f6009800f0379094e820902b03923cb2123cf9f1e5213247c840d380223a8202ad05300aa40b40e48f30803b034c00e81bf04ee0ce43be83e522a63904385834701aa4b440ba41738c3a188c12986d881a753f406940f3936a4d7206bc00f02e5034e00e827701ae0a8419780d31a72368c31c824d1b7203cc0118d6f077a0d0c123868f08ae1c6418484750d6a36d2123cc4b1cc23c52079c0e301f2))) (q (ReplayFast.packedGroup 6 0xd4c94d8006812f025c01d806906a6001c154d511104611641d0409780d20d4c00382a924ce025c313861d069a1a92154c03b003e0d4c0038069253600a419b824d28d2190c31982a90cca046c05b88f7248639e412542a9970e2bdc22a8b8485032f1471c8b9684c72c7cacf8c0e80d30d4c003944d00d2091601d880517a9046e0518081056a0792034c01f06a6001ca2680a3048a046c131821500d22f745d182eb17d9098e0518081036e423c0c98bc51782092e4c5800c848b2e245c382eb16fd02de05b8bd88473190c1b641ffa61e501a00fc353000e07fc94d801f08ae0e841fe41ffa5a207fa10bc239109907fe1a98007003e00ec0ff88232a4607fc1a980070076007c22b8823105e4e6c0708ec501064f3c14041ff86a6514400341af9f0a13a48df88b32cd104a632281ae803f4b4400f411b814602040ff80b300570bac5d0401f86a6001c00f8333003e0d4c003832b005504463c0811a8057196c2a780a328d2020429e80a30495007e1a98007003e00ac22b81f7054210b475980f9090a25bc06a92670102044418486e90e463bd47748129042d00ae1a98007003e03e4122868f010200ac131426b8a3e3762131c45706121ba40fb842f082e04a4131821f0e46185ca9995fa848b0d4c00382a9003e03e422b83e50efa3b4c1228717082207dcafd861704d6087a08dc08301c1007e1f2877d003e1c2c08d9152803f0f94239801e84bb097437b829a803f020410886430146007a1cad203215616648f4437f898e47aa015c33300550dce32d8551059f2d9c89542cb8f860e02141c1c30e650a061f2926f1ce6011495f4161972e2cec5d1415f89262f7200fd46901ba057c00f402b80560582125c0dd003e092c7ea41ad884a18cc100416187964f0a07fcbd3064a2e6a015c25901fe06b41e581a9054e0584015403da55200f4186426b885e0b2c34c426388220d141314243a522090c39a873b2429090e90c8747242d05861219427135d019622b81f7274e01941bf40df882213ba01ec309250a24cc3738690800f033401b808d007a00ec0038161269e3abc417877d07c2109ca1e847308161124afc86a7059e0a0ca4e828101be42241358f3f20f61f64840416184aa00f2065c68d0d121ed2003c08d006e033401e803b04aa001c757863329da0584b2785c911ee032c91f8f1d1721001e2ca83e1084e1df4a1e8eaf08161124afc84730d4e4c34a148281211e046c0ba8aff267a001a1b1c42511950c6e3828b0682c305845c640cb8886190c33182c711ee064c91f8f1d179d02de5e092b717b901b637e829c807b00f406686430b2a023401d831b10461e1c4178cb10efa032c10a86330e26186430b90571cd201b476587f5016e412433088f7248620145c38e7917810c6e0468037019a00f401d8bd5085a190c1b194e906350d8e1ee853086372e2c18f8437042a0d8c5f7403d819a00dc046803d0636110c01d8823073e0dcc0c08153154e2f521b9c39f1046110c3218bd5083e119444f92431cf205945e743638c8618bc2e482c703260fc45e0431b8c8600ec5c883dd170d0ad65e292b717d905865e492b717f100f621780cd0b2a00dc046877d042a00ec3ef81b70e1a00f406f908f100a2f4c5338b9881bf064c5e28a67172d00f65c48b87007a2dfa066c08d02c2005c06680df096a00a206fc45d03fe037c5f840cd806e058400b80cd0f66299c12a8cce819b023401b8161002e318c15a80cd0ffe5a0c6ef40cd99760f7c31980cd16ee0c6c7168dde86371094319871d0f563c1449b817f05a3211c4f88310856b07fc00bc161056a005c1ef803706c60dcc18d82d1066d0c6ea7e831b0ffe14ec1be887b14190dce01b836302c20ad41b9839529fa0cda1cad4fd0c6216ec1bec7b310fd0dce117816086c7058415a8037011a53f419b831b06c6299c58743638c62299c01c8c0e86374e7400b42b5856a058401b831b29fa0cdc11783550c660cea1aac7ff16e50cee3238eeb10a6211cad88039197d0c6e0b094fd056a00dc31980cd16dd0b4619d8472856b023462b42a38a82447a0ffc03b17d107960518be882c300dc0b088051b5202041f387ff100a1df425881ff195e299c405416182c200dc04682a304220ad416883e7063e110c323841f032a2a9c1f884650a7615040a985c7113e07946df42d181462fa429d8194856b18cc6d080b30a760f9c5339045195a032c6db42a39892316c13883e70a7618c418f843714ce57a460580cb2c2109c60518b8e84bf490c73d922e83cb02ac921901f03e1058601b808d02c20794323808107ce1df40ff841f032a059429d8dd483cb065c04083e7063e10dc3be86af03fe0b4444c95e8832f14ec62b4161806e047404083e70efa1abc0ff95e1102903362a281968167028c5ec4063863e0c6c601400d883e18cc21c86471c0614ec47b88f9120655649218847114e48bc73c84b908c6018c0c783c30166033400640a582fe054c1dc8362806f3364001c565011a000c01b824f014904fe29d84f2814b53f4052813f02c21ffc5a241618a8a1dd431987ff13fa321a09fc647027e191c2a295a518fd04fe5908025167902965fe8c210c8a305c3ff8024806f0954001c565011a029401b83e7019604fc0f28002827f20142e2400387ce032c319877d021605843238cf50872) (q (ReplayFast.packedGroup 6 0x4e1407c8303025206643198113066a35440a081390a6a02fc33288e106ed044e09480031aa204ec6c48dd7199236bc1b081128277369c319800302e610ec1148a250cca171c29a813b017e52a411b9612845323dc47c923f108e2cec8e78c9f019e35e20b9cccb1b16376c0b8c43502270eec6fb40598c5e05c4046949b08462114423923f114223e4089882b00b1044eb27808d0c5e044c0fd925b034219040b98662822756ac21981a32b5a56d404684e308c6044c1dc86452aae28ec3c585c70b7e07cc111c09f061507ee2718ceb107632820b8c82b2cfe04a418180f9015218bc001805902e207ec032949b108e22842718d8283f7593c0fd88f9087610d424541718c5e05c40fd8ddf1a9635ec0b1898283f7107c31785c92c9e43a447c8315108e57bc09c40658006354a02cc0591b5a07ec159800300ca367465485270fae35a44068cf483f759fc6d44065811a59fc69b405980ca000c69981630fae15542e4864303f636746548059040907ee32f88f91b3a32a4423820480cb15542e486430b2a000c6d28caf1a7608140b188451092211c46b88f900ca197c11485211b3623142ff8f1883df000c5a7419d8f16064e1ed958a8303068424741738b8e123a07dc3b5129902de3218da880cb36cca6b8db680c735a46d488b1259100e64698e4c801b2cec6d44003894a018c01c800d06a6007c1f38065019a190c0468003016e198cb2785c70b9e05ca05bc8f91206211c453883b2b41018ea7e8255001a0d4c00f83e700ca03343218595011a000c0b785c70cc623e442387ad04c500e61a9806500060034046803904aa300c21b80cd0c8610bca748c0900c617241f84039801a0d4c032808d181e0d4c0328003007200340668643011a53f41ee8c02807301941a4800d06a601940468b0f00720954607403986a6019401c8002801b12941a98065019a000c07d800d016e17242e785c7003e0f9c0b9c77d25a21f5437e8d97282e36f205bc4430c860b1c331819311f2240c42388a7107657f40a984b6801b0d4c03280cd016e03ec32185950006007c006869f042a09bc1ee8270801b0d4c03280cd016e172407d8595003e06fc0fd92d11416003465c40b786a6019406686430cc623e442388f72486000c22182c7032603ec00f81bf02e608540c0815324621eb405b41738b2a326c4f9800d033903ee1a9801f07ce0194066859502de171ca7e80fa82df32c430e8617105e1df43e787d50df64f3c85a951b0e2e1a6c38182230f6903ee07d86330efa10bc1a980650006110c00f83e7019a0b1c0bf816f068a53ac9db916282df190c33188f9108e110c163819329ce38e45ab40fb8c663abc1a98065000603340b785c901f505be65c85bb165d03ee319835300ca000c22180cd003e539c1638b2b02fe064c1be8173164901961a9801f01f60194357869f0c7e05bc1f385f90802156c0f741fb9932329c2918cac83cf23dc0c8d2431cf235a207dc25d03f6092c1a9801f01f6064412e81e704e2330c2e492b7193d0a367018cba84e3332c2e48cce84df32ac2e48cac83cf09741388ca903ce097432381f19c0632da0f3c43906a6007c32388f711f2490c423820d246205fc0f341918c8e09740328353003e18cc33188f711f2240c9218847114e0f9c3be824b01f6064420f9095245e48c40b380e302fe054c18a930d07020e3420594c90612328c1378e7903e217bc667419186a6007c07d824b0c8e18cc33188f9119223dc921825d051a0aa464c8ca313e6327c650927f105e111c4ae954128323c940c78b2500d21c3464d878d0f1e1c6c0c8854501ca0bec29742a987ce490c73c8ccf195a2a6c93f80dd16ee0ae47f3428d86a6007c07d824b0c8e18cc33188f704ba0a346578c9906a6007c2f783e70c8e198c38788f6851b17bc93f8cb101ba186430b8ff11c1a21ec65f425d80ca097414682eb18ad0a3612e8065049609c4ace8025188509c61a9943b003d097e192818c84bb09741a9801f07ce097a07dc3e7085e03ec0c0425f8872191c192963307e22a9c44f85c702a6097a12ec353003e191c01280ed16de49fc6ce424b88b20d4c00f865b07ce1df4658882f0c2e1fec9e787d50bfe084e34b82dc83f70194603419d865a32b20c6c64508760fc20b3c4f108c9046e06380c5180904460c9886481f70d149b680fb02cd03f6323889881f707ec146406586a6007c32d845700ca56ac4a18303270a067c05483e70666097495580fb03ea059c286943506bd03ee1a9801f01f251f432d81a480cb0d4c00f806507ce0444a1580fb01fa059c1c0811b051206343ea411b80ca046ca1541118ee6044208dc06506a6007c1f3811b2cf603841808307053506360f0939a823703ec07e818c80cb0d4c00f842f02360d140d083cd26da3a049a882a704ca059c032411b86a6007c32d83e70efa046c791821304960674167424b85f2152a109c4571dda23cc1d1419d8bfe02bc37e92990fa2032c250416b855a2dc208dc3e70cae068c2f7819d042605aca588380816f0d946d240938b4a2d7a034c0c708f1007e003806900760aa40348353000e025c197809300d20d4c00382b50076007c12680810c6609c4195811b016e148c125432b84e218cc5c48b91170e2e1429d843b0a2109c6040961104e22fa40598bcb17f6231c70142b580d2) (ReplayFast.packedGroup 6 0x244049866711f2240c4538066813f23e44818847114e526c2718c3b181220ec0988c1a8127171c0058633012610ecaa087410319024e2a085ff18a902460018bff04be30c203cd49b188d019e423949b06ee58b4604807918d901660bd81f926a9002e005806700ca016201ec6551b39002e02c803d00ce024432d854f0b1e116c1e3877b29d2067420280e1120e51e416f808300161afc3bf839503ba4fea048c5f900b1019e415805900ce00f4108865b0e56153c2c7816d02d21ac419f8149231901e621087d7087604341ab82ee80cf20ac01e858f0cb6153c06e864300ce56947ea80c71baa024465340678c6601642fc803d0b1e196c2a7864300ce447c03c8665034223e484288470b36024c2ee8b7a81231514319841f0cf901e65ac80ed1939019e321806700f2151431995a50cca240c45384e3195101e603386330c8601e433280b102762d8203cc8f7120648fc4538b3b09c62d92033c633000605c4220879112a215145a7406581c23a3437f9478807b00f49cd942b01e2022c04f845b0cb24b8402c83ef0121018ead680f501e2019c0d185e5047605ca01ec0590cb617e4032818100c601e40a880fb026a00f40f4844503ad00f623f803c81f70164032806302a201e432280fa82a317e40c0819f194101e62fc81811b0d018e02c85f90302019464e806500f2190c2ca80590bf2060432d80fb007a02340a8950300c505467578ce2826b20ac6b3403d8bf2060401e8d6881f701642fc8181087603ec212816505d6339207dc0590bf23fbc30f86170ef60d1c2c6407980ca01642fc81fb030235fc7578d71282e328a032c05901f601e409a80651d5e067c65640658c8a01941dd84e302a22294467828c826b03ec03c864500ca0d0c02c8421026a078c50281e98ac6067c1768cf883c70e1c32d847f007a36a209ac633088219141dd8151026a584c6fb81e3017e342433280f9015212aa0cfc2ff2b550196046847f00c901e607d80590bf207dc0cf8079199d067e0f48237000603ec0cf81ef08fe05f20f4c0fb0006067c21a83bb1bee377c23f82291a1901e632b95ab0346155c2de93650c7e100c03c862a833f023423f8d6081f7067c171808d03d22cec49f88a70496138c07d424b83d22cec49b87d7033e0b8c0468343087a2db20f4ccc7033e0b8c04695031b5a3a7c0f4423785c602342108343087a08a441586331b4a033c388853b08fa11ec43c8613113908a61dd82bf03d1067e0fd8b3b127e229c11484e3054a08a41a18b3b1272222c3c8844100b2190c22b938501f202a40bf819f07364cec1dc825101220a9c199830884532cec49f88a708820e1c2ca80030cb6023401e8c912c6634ca0fdc0590bf216540b881ef03f6060467741fb8606361a0f7c059070e07bc6868c870c623abc67e96250776033cb0941ef998e0e1c32d803d1b5a0bac6ea403d815203e422b833507da4a0401e81410272101c1af94352afd05f667e8e0f1a3901e6375807882e7155c12441138c86361c6b985cf090503ee4158ca880b3044c02c80fb0c86292c0ce40fb81f605cc0be882b195505ce0898a4b02e603ec02c819d198207bc31992371a1d07be5a0883b114a233c299417382e603ec0898059262a32ac525819d0c8605f602c80fb01da2dd20b9c113149601640ce864301f6044c02c835102e603b422a8c9e82e72cbc1758b7081f7044c525811308b6196402c8173033a190cb2788f711f2236c423949b01f607ba0b9c1730c5e044c02c845d0422190c2e4964f11f2211ca4d841f2b4e02340018351191210d44e241738226116c32c805900062ddcb2788f711f2236c42381730b7203ee10d817f01f505ce02c8b772c9e23e44238173293602320b9c05916ee593c48188a711f2211c089800329362c8c0b98351168d05ce21a9632822707ec707811302e6379c0be8da683f7044c0b9812901da33020bec261198105ce089805916e9044e02c8173022607eca4d884711f2593c0ce8e0f02fa2d820fdc11303f6000c7078d3283f7000c5a78d530c8a000c2e483ae83df000c1088b490a5a322a089c1131c1e36b2089c0030226211c47c964f033b20ac10841738c5e01640b9808d2936058c4228847247e23e40ce86450876199455387410fe10676046949b108e22840b1841f033a119c68a419d88ba0bdcae48aa682e701640b981a103f607bca4d8845247e067476a41ef800607bc1308c9083f711740018113108e23e4b278513042105ce31781730c8a07eca4d884711f2163c33241fb887618bc00181ef1dfa32420f1c43b0fae107c47b88f9120648fc42388a71daa080c4c493d9071610720b9c0030226211c45081e302e3000c6ab4113a9362d4c58c8c9680b3540c08980591b4e250c0468edf02e23304a0b8dce82e3320467481711a0d044e02c882b12860234a4d884711423b7ca5988f92c9e07ec6d4405982260234319842302e6496c0d0864100b20f4c0c085c70cc60b4447c419982a60c4202cc173022601640cc8da71a1e56bc0718cc10fae20ec44f88a110fa0f6c160419980b2379a0b9c059022620ac0b98da7011a379c0a883bb1b01054632295ab0866102c0d195ad0c6646a441281530b8e054411181ec82e702346d381731bde362466481351a2d05ce6f38d8102772cec91c84e282270164001967f0152))))) (q (q (q (ReplayFast.packedGroup 6 0x63496186172656431c3f287670da1001e0518003000e018405f8bd31732299c5d340bf80c2000c04080a3017e2eb4292819c817f000c051841b00c218cc321809b073e10dc0c69126813f49ac483878b0b220a0204dc0a3175200945c940618172028c001803900c2024e5e987b3174d0186001841b00b100e60518039175d01663198081014614f40c68115175e072c9954039814614c45ee400d8542008c1f14007800e02345c14003800612d401c86470c66018408e866511f2211c00680030126369ca4d809b1a650036030811d0126000c1268dad000610c486380930072191c319866511ee48fc92180590bf20a841978061088e25440d68ef928321e2c2058d6902fe156400685c1095a0e3a02cc0390c8e18cc03085370cca23e4423800301260cbc73a82a10c6601640a9962d1a65024e0308039013e02fc6d686470c66000c0ab811d0cca024c47c40bf80c200e4319844703c5027e27e800280db526c6ed40618072000c21894e9013e0ce405584390c8e18cc0b483b900da0184332409f8cb6084a036c8f711f2490c423922f246205fc0a9809e80c31a5c2ff80ab0a6a000c030824100da4a6411f84a0813f02ac78040618872107c32386330772545cacc96128073018401c40638e3a36b2030c339000500e600180390336311401c80610006066c12680fd18ae318470188f9108e526c04d8c2880c301842ff8003033618cc126877b18ae319c29d85dd0f160fbc76340618006066c03086970cb61524001819b054210c43cb8c5718a2318424491cc80c31a5c00182a10c66093402c80fd02a6593202cc4310ef61e5c9fd40398072069c62280590c8608e40668c19185210dc18f8aa702a6058c3958c6080b3107c3198c19032e045201cc00300720d4c09e8c45083e018201cc003007201642118c4500c303f460c816518cd01660eb8036807301642ff815100c2234c08e86330072018c32f808b84ce36a2031c0f111ed00e600184310bfe06040308063027a431c3868cf51b5a0474211871d007224e449d888b103636a46b487570d8a0d0c3c882e50632027a030c5ff030202ac001813d08465894030808b0c8a04a468a81a3063e0aaa030c8f91206211c453923108c6054c1dc803280b3000c02c865b0a921a5c09480bf0c6603c447b806081e348fc67a80391b5902fe001813d017e03c202cc5ef049256b402c855f044503c6b128729224a279c3198129146617542e78825223e0eec2fc811319d102feada81290331018e2938cfd087a35c2030c65f1b2a173c6d440598bde0924ad595ad0cae018c0d186190c4a157c201840d01ea01640308e90811718cc00186650cc614d42e38141028603c405f80d5011655f4b09419987b618cc0c081a10b8e198c47c8847033248c20bec17d1841078e08e884303bb1c7467a41d7827a309428e8c308347068c0f641ad8c8a18cc4d441a78172000a034c10b00d102ce04080b2834b108c443419f88a2561a087c3d9021d067604081e4832b0ca4517418da0ae0102005c4390015005e2ca8016805f07dc01741738f361572003c353000d007e1a9801e819b0d4c0664171837e0ba2051c1bf014500ee0df803a82d7042c3564169883e252208ac80502290556401857a82a3068c04f413d8336023209ac3ed03e500262e782a28007002475781350012000c2ff83ed08563924a93844b015e4a4c37e866904ee0a64a579342826b04d41b9413b8c8e58dca4d4135a9fa0022098c1a724bd0446322843b0459043e22c87a31d9100f601e88528127211c30a8da68017111c2218cfc801318cc004800b107e0474049410d96c6031465540fb83e6033e0a3817a813f02a494a40098012038c04f86470872083c92188f7113e3b840f8400980160024067800b0012000c07d810f169e043c32386330b1e199447b88f91206490c42388a7245e48c4a4d930702fe054c0b583b92a7103ee06e8b1d02363f8a067c2d5107e18cc049c66500cf23e401ec8470079002603380091952191c0128d9c80cf002c6228009813e019c0048067013e10e41928ee112fa2a9c44f8153248648bc0bf869707de08aa004c41f0c6610e4323865b03e223dc47c89032486211c453922f2462473caea846502fe0c541dc8153017e08ac2a480088123300c6218a671829019e033800b0122311c65586ed1b3d024631980030122212c42388cd11f2024c323811d0cc9024e6018c43019e08f2048c091012503b6921923f04f65062058c2051dca11f2052c3bb0221019e04f80670c660294076841f0c8e042c07d8cb91416380c29d88f711f255640ca9243108e02c491740fb8872191ca4d8163108a211c5539243114223e418f922f09c6380c63e817f044a326a076c067013e18cc052843905d60c9455381631b9d029620f8647000603b464780a51c0503b600182eb1a8d02c610081550405029647b88f91206490c42388a7245e080405295d4813f002c62b82eb180d01e6a4d8c6080cf002c00185c70c66019c03c86470cc623e4423809e80f3171c6128079108e23e42f78a251891027e0488cab0127526c64540919c7206b46cf81631a61019e03386470872171c319866311f2211c32d83f1239e0c5405f80a9034a04f2033c6330b8e002c0338091013e198c333853b0afd02460018bff05d6309a033c5c70016) (q (ReplayFast.packedGroup 6 0x19c32080ef100202040418c0681175394966940d295e07b2040c8010a6a10c41b887e30e1a2464040832f062e020c05486df18a1020e899911d0b32165c95d94188103200439491332286279c2e58d0e80cf1deca79947880cb41244ac80008087372c31b85de8077000c6e34037887648ecaab402b8006077a014c00304b500960018b78801b3abc108400988b649ac218824d120e1e6400640038012000c32d854f0b1e0024895401786520c94597400d8cb2095a004c805001a1b3c402800d004a00241268ca88013005c0068009011a02da012c025055e037400b85450cb60314a9f401781460036014802b006e005c477800c802f00a41278029289a00dc01d882b0052046c01280dd0a8a0f84004865b002e05bc2ff85531fa900de014944d004a00a401d80970056002400b8037049e32c431683e102de0cec2e38476807700a4a268025005200ac04b8355001200dc127837c80570954014c009005200ac01d817110560e72015c009005600940148297185100ae015802900760024215955f011900ee00487ff186100ae757802b0052002411785450076010c4158080808730ac5ff8065185900ae0148009004a2c4c41580428053009401580670052020c2e48545001218cc3779511006d020e0dc8eaf00121ffc6ae40678856557c0334081972a2ef40328d5080cf00ac004803713ea214c42381b9001256c43ff8c96808700240128afd00862d32015c009004a2d3a004c7ff100a00ac0048dac80b31b8c1d9402b801205c4215955f00ce4d0404180090116024404f808f0e1a58ec3b380810056016204fc0090ffe2eba048c0090191022e75780670012022a041c067001205c400480250ffe2c32033d43b0106117400480251d5e20ac04f80910ffe526c42388f90c66019c2a28c0f066e00a4b0884f880cf526c42292430c6627d409f8c8700ce00a2048c009022e02440528a51108a490c77587ff18d9029600487ff1bb5027e004809f014a151403287ff02fa299c62f40a5ab62211492189f50ffe009409f86330012128c4fe409fab6221149218009022e0244775808f0e223162048c0090ffe346a041c02500120c8a034c3bb01210196321809e807b0f6c03587d2801320140dc803d049a0094032865b0a9e163c06e8009120e03843cc80830df601a4a9190de80d31d3c40380c71fd100260dc803d049a0094ac8821100ca196c2a7858f01ba3f5412285070012046c03494d1021900263bd85f905f2002440b4065804a1b2a01ec80503720d4c0528025016e292c108926b08b60384483865903ee3a340328707007a10c4756876327b502de012865b0a8a153c0b540b3867e052480140a58372028e0128b60813f172410b409380e206d2033c6430642526a01ec59505aa18cc05b80670079024620d9404804b53f4012408b8ffe2fe202cc7ff17f5009640286cf011601640129591019a34ca045c6cf00b2020402c85ef011605fcac7840329d210cc5258c450276369a045d58f081605cc20187a1158e0d2c2b987790fc101664028da9004b53f401288050d9d00f60458660804b0094a898245004a0de40128943100a141c1268c451ad200f473c4025a9fa09144028024805717244d040258ffe36b40128f5f07b64efc3d182150c2e5244049876704ce0162012c6330056009431f84fd0ef651e4a7485f90122546c2018419275a1fec30f858d02a608040c88844804b1654622808b0c660474012402b840e02e423a80650055026e202962081270d9c3ee407b837a033a030c83d092d01666d3855524ae34ca01cc55513a100ae6ce8c451952369c6998907273608143c5817f069d009632181e70cc1007e03d8138801b05c49a7400787b21f4a001d4fd0006028c5ea8025000e10e4001801f0c8e0204051800d176e2ef4318853b1c060b242c388f7172a038c92180231cf22ec2006c025000e000c00686470102028c20d802b17d202945e2810301fe18cc051818d10c500ae00386470a76380c1c18631000e00340018025083610e432380a30b0e199443180e311ee240c18a9243114e48bcaea817f07724f0c164824d172d00960018007004a028c5f28647014620a404d40258006007c0518bb9000610c400f80a329d205dc826816317dd0036006800301462fd2006c00301462f5400180a317ca0034001801f01462ee431880070c8e000c04080a30836009470181ab11ee05545d08ef9179500960018007083618c42238647014606340128315224d0096051818d256e18c4323866511ee03b408883b91e122f1a006c003014600e40498003083e0162003c00301462e2c003833d1349001e00180a31716000c319801f0102028c0fb800708ae03e40128bb3176e14ec1758b9513260cbc38c800d26560e245df402581f2115c0018081014600ac5e980b30c86380c01288f71732008c017923f065e037c1c4815e8057000c04080a300c2027c015819c813f01840518003017e03c407f80f9071205fc00180a3031a190c31980a30cca23e4423809e81e3000c32180a31c06009448188a709c649ac5cb40bf8006018407c80a317ca190c00180a31c0623dc47c923f108e38e45d1826d02c1018607c845703ee000c040832f00c200341c4406193260cbc22b80f905420c24374871903ee000c3198081014610c4011800d043e) (ReplayFast.packedGroup 6 0x260638009009a00ec58d8083005e217c6b980030be217a4093817701d60efc0db8c35205d002605880091b9100be713803a801300ec58d8d7310be00245a58e27005e4a2403488a3020e00ec22e85c70be217a42fe8b6b0422057458140098076389c01d885f163635cc04e802f251211742f485fd024e084400180bf077e062c78f8009189e06dc2a6853f21390276680802f819a031c22c803b005e10e40718dbb0c7202741928d3f046a020c00140cd805e36ec0668b6881df37f41fd8362805f02c46e48c510076541c328802e81c7031c22c803b041632ca068c85f0075031e0588dc8805f1534080802e8163048c01d402f90be0bd4077800301d605dc0688d2f1b2e364c0b2804d0c6a2944063884911ae02c4678815305ea217c697954d012200bc3b38341022e31bc7788d731b320ee40d8876881630bd40b2885f1a5e294442488d7109620dc063863501621ff465280e32a9a1d9c08b8c6f1ae64e046cc40d190be03bc0bb80eb024601346e480ef000618f458d8e27076e1cb46b980d101ba0efc7e04123900210ec20f885f024613f40b78003010605ac42388a124f211920b5c801087605c413989ed1ece05aa0b8cd3d293636f2091c0ed0876107c22e885f02de000c041926301a21194939812282df10ec0b7835b078225546de416f90be34fa0b5c85f169505a60c583bf052505960268b5c82c312bc34a869302c1058e31e94330fc61dbc203856c818b031c0628cb882c34b3400c801b1469057e07f8002819f25dc14180ce823340d48158ff5282a411a052c1190149048e2ed82030972048a0a4c6210ce5046608c906b0976418208cc4c509a2416a070c17726bd03460a4960080d71f4c9af806b074e0ea477a40cd887211740858329019a000c20f8f13032a43640708845108e038c07380e901ca200492188a1005217f431e8cb11c4e2ab46818d4500d235cc12c81190b2632d410882c304660d7473b40cd80520ca422e810b0c7a217c0b08801019a351420d83c1052a546410840cd805210e458d8d73017e06141df8e270c7214140af85c701a209340664161887209ca0afc3bf086a217c66b8cff0c72141408b82bb18f503360668c8c802f005c5b1415381ba3eea013c64d004d00ae0158024825709f4186411b825616c492c40bd817a105a08bc4690da904560a980028227044c08b811502363e4a084c10909fe35ea0abc1b701d630d481541558e7a1d4c3a4874d21ce439493090e282a705dc0dd41518c7a00720a4c2af018a382209dc13b20b641ac26a9068827704ec83884bd20c104ee264813a827f1264974900e827b0744878413b897e417a094d1a7236213047bd41238c6e36f208fc3cb2aa9027e32785e9013d04768578fb3038241d208dc117098a3e9208bc113022a136c2618f94822b137c26e837e8227091c79484e10996479a088d1371eba511488c410d89f6503207ac0f50a562074b30410989fe061462d410383a6421a07fc25301fe07040e7908681ff3d640e28f3e81fb4b54a3f801b001e07cc0f683e702f503e6361811e810718f442f9519010503d629580f509a612ec7ca40f59f0e131c8e0406383ba018c67e40f1882a0e6205ac25908a2506405a8f2480b30f6c05383d10d261e9c02c803c817302e4b258f6e817359d426b84cb22d90206676808122fa13848bf4081899613348c7404d809a03d4001404d8076013458d81bf00760134a15865308b6292c3fd85810c7a0fca026c0f90172200401d80810e3a013407880f52a0e194c31e951910be541407980eb0e5241da05cc04d0076020407c8437017203f407a8be309fa217c6e6850912a903f665a8dc101720bac07c40b98076020407c8437063e53f4329950501ea370400180b910be18d411a8d44809b03e46e4803b08a64af407195b501020c7c4008dc50c9201341fa816481e303e46e4880101ea00ec32980f10202086c22984331ae6370c13f8bde81f353f46ca40f1807653f404080f1063e3652078c03b0ca60864097950701e103d6077803a81e31ca44f390e6810302042268e1d0ca64a9409782848103541c04083271a1d020604095352a0e3442040c207010203c407780030b9a155414395070a8e340424482b681e3541c67a40cd90be00ac06640b581c605fc0c983ad080a02d408440ed8be2422a066c01d0199038629f812281bf41d485781c32375033e4bb8f3f039a40aa020c4af12621ce2001c003008103360018b308193000c5f940bf877e061421c831d01d2082205ccdcd1002365a05bc5cd03b1029682e906d097e419a051c8590c9a4ae204fc63d0cdd025e20f93ef26ed024631e80a6811f1164a63408381060076001801c810717f471380438bfa010c31e80ef0cee19cc29a85470c3e019c04580831baa02363888d571b9253e46f340838bfa19dc2a385350106315c3888c2918a253e463040839002020c1758dd081033414a838c56808702046f58801198617f431e86770ce6187c2a3806701164ccc0538371011a0cbc04780971a86010c1dd8d74810317f431e86770ce6151c30f80670116020466385fd0c7a19dc2a386730c3e019c04583710121025e34983db007a1e9c13286dd033d02462a385fd1b9202a44ad408f86e202a436f408d8e5244cc88e91430eb6443a040c5fd0c7a19dc339861f0a8e))) (q (ReplayFast.packedGroup 6 0x303c5fe810f1801040631b8033003a18f4a1987e30ece1064aca88d9109e4dd2065c01d0b2a03b43bd801d01a217c419c86fd1e161f2c1ec80ca81a3547c00e407b81b60cf462240438086037c0898f8e80873e6c09491c68073048c0a38fa0806700ac00e807b1636000c03d801d0bfa00cc054801d0262010a019c3d7007200cc00e403981520f5c0b581010262123c01c80d11ffe539402640d1891e02a41eb810102620cf419c816d29ca01349bd813702e500e60b580a907ae04c492a8039014b03b400e403981520ccc37b86fb125e007408080a50de2036c19e8339062a18f4aad81490ce61ca403180d10a6a058c320870d0eaa245448b891d247e211c43a88d5035600e46308c43040a309201cc00b1b5a1f5c3f9878b0f9e1d9c0d383ff02ae36846cf8d31023e00e20d5d1d3238a045c7c541a7884a226c14f95608347333c6fe8dde82e705cc0d1811502363e9a0d1cf9701ae47b20b9cfad242a045c8f9407b82e601ea0b5c5fd003901ee001809100f504de6ce8711195102f605e862a825f04bc7cb8fa701c63e22097c12f23a2045c8e1412f801203e48f6407b803a17f406d802b2ab605ac09b80ed03e601ec08040db803a0ce40d1812f28260874048865303ee18f4a7487e30fc2546c3b780db1259068e143801c834303ac6ce415b82b631820cfcf59022a3d5209fcf5b027e3d620ced10f2256037c88e419ba94a2a940a14195832a066c88280df2229066e09180fb21fd066687890ef01e643da0cbd1b5234e03cc8d84195a2224404079912082433e8c07c91e88193048406441939ede03e48b84191822e038c7b4418d87de0a7209fc13f1ea506067aa80e31ea505f689081472201019614d829d126201920bdcda7007636720b9c3ef000505c61d986aa82df50348e5814082a744ac887812301be054c89d40338dfa00ca0b5c5472ab505962f885fb2aa1057e7a890f5039241fa0aec03b18c1055e2129570828b1db40a24153ac5e44720a8c5690e4d05360a69115225a038c882414d829a045409f90fe829b444c07991028297402c80380e32009032e06587bb2866546c38b869b0f69052630d81488013135c004414789b2002209fc4d5001104ee2a180088253134c004412389a2002208fc5cb0011046e2668008822f132c004411589920022089c4c7001103ee262800881f3130400440f3897e0022071c4bd0011037e25d800881af138400440d389be002205fc8010fd902e61f792b28057217c01540b1877e07f2055c0230e2d029635d966a8117006c06b408192be4d72035c0090172021c0404029aa6a009600e8029004901962d680688067151c2ff80ab03e600cc058851b09520da202fc065072101462f8866d0cd6525a022c7090c5501060a386fd0082076c1f5949306ea4ed2020c5fb00821d140a3808900fe1f4c1f683d507c206cc193817680831f541f683d507c205dc079863b08d5008e00e80410a8e014401195352819008e00e806b0bfa10c40a88041003a01ac3f0866b00a204cc19c80230b060112011c43129d2007442f843102a20074020805100d61f843e180030116151c071812d29fa002419c80d300be008c052405f80d6034c00e80410006022c0a884310fc2151c02880e329fa002419c80bf00be02962f481b701be0294078903b097e40f2078c83d038641f422f908e81bf037c05290e32086117c41e40bf817e1ca421f913a817f1ca405f843f0e7643b205fc43f2285029608d8008811705442188041003a01ac3f187130cd6014419c81332c5604b495e821908a60784a9a80711d4a09aa035c43129d20144054801d00d6217c0bb4045808a0292035c01d2a6a0144054815108621f84001806b01161f149af408b803a010400180510862022c2a380e30012217c05f406b803a0104001805102a219cc32984310fc2022c2a380e3025a002403881b7029a047c035840d017e0a4413e94c2817f04ec17385d30e4901ae020805102a210c43f18715067204ccb1582d7017e0a24035408b803a0104028843102a2022a071c04901c501c603892af26de06d2045c7e30ce63814a1b4051886253a4078808b003a10c407c86530202014442f80fb022904060fa81bb000503e60a8801d0ce603c6048808b003a01040a88339086219ac3f187e10e1a1c4c01680bb0c5615f43af85ab0ac2052c0f580cf00050246a9a801c81170074aa6843129d2022a028c33900a202441e7408b82a200740208547086204fc06980f10c9e002442f87c5035e4b34a72808b01eb50e40af40f182a20074069867281ab07b40af40d382a210c4af940bb9eca147c05d8138817f0ce4099931a814b05dcafb80f124e1027e05f800881230ce406a92e301a5010600e843102a20104af986768083007427e843101220ce400e81510dee53f433b809f10be17f42fd800302ee002409f80a5281a0102075c5390011029605284a7107a14e4705926908be4c92071d37b01f21272015c01d00550346a818ca8819b00242fb910e818f05640ad8c92817f04a4acd8f77098e4692058c5190226002204ec5b70011020ea83801c80d3145407a8008809b06bc004403b891200260048d9500760bd401d804d01a201a4215863d1d5e05dca93951902ad01a65ef804daa5e0cf4a96803a805f00bc3a5874321c500be87687472275) (q (ReplayFast.packedGroup 6 0x38c102404b83b607bc0eb81c5037e04cc0d6962f0216012c0f487dc809707bc0d681bf026658bc0858191035a06fc09981ef2c5e042c0e2800303aa1f24067804b2bed07be0e28627037e04cc0d681a5013a169c0f741e98c4e07a2065c74b0e8e032a0f7c4af259a1a5400d81d50ac1023e0f7808f2799036606c80f302363e3a0ebc1c5034a075c09986b703221f24001821f01571a6c055421f830606e431380510b56033a0ebc21f031206b425781ad03ad087e0dc81a483d315dc49641d7826606fc04e41c5800a18ac0168e9d0e963a0a0dfc1ad000a4ebca5292dd009e4ffc34581b31e1a07140e485750c56102420a81bf105907160d681c50266067c09981ad2912071408bcf5b225a045c88a41c5a94a075c13c41bf85b2587a0c2c1ad038a04f206ccfb301f2476a068c0d923ae03447d54153a10a054c8414155807630da0a9c0df210100ce0d38183006600140cd8152806753f40df821d000a53940f4802303e200ac4af934700660554063818500c107a60d3800503d206dc0cd967b032908760c181a6842f41840698f34842b44d489180fb222d06a622981a90921084e8b7917301f645b20a0c14120d9082e7a38f4302463d2201ccfb100723e32104d17b01e645ba103c95f1615002609f912d001244120cfc19f01ae046c8894141a0ce03cc82e4125800a500c0928140840b03e47d4418da3de06ac0048f9882e7503c0fa4157883e480209ec0a9000a013496e818c81b705cc12187470e6a47d408b8fae8123036c09e873102ad0096048802480e301c4012416b82d60092101c995004905960b28024840354dc012404180820092028c051004907f6aa580248293052401240ed81da00920fdd51f004907c61438024811f023c01241ef89020092093c127004907b69ad802483d750cc01241e9963600920f3d3e3004907969eb802483c7556c01241e19c2e00920efd54d0049077695e802483b7546401241d7a9fe00920ead5050049074ea95802483a3504c01241cfa19e00920e5c64f004907263358024838b17cc01241bd8bd600920dcc5e9004906ce31d80248363194401241af8ca600920d6c5470049069e33b8024834b19cc01241a38cda00920c9c63d004906462fe8024822b1bc408a811b028e45b20c4c0232a3502ee38080ba830b0c9486f41838be200920c0c5fb004905b684f90a501e642a20b4d0f520fe1664878414f827603ac5b7404d8a2e013203ac6e7003f4b2c0028075003d02fe05f814f032245b2085c10b1eb2444c07c9102829f02fc0c880091ed5050e00290ec826f5764050c005014204da081c08502be071c0814121a1261d3484b40438086048209bc04f028502f68c280f322f100de3248036808b02f402240cba3b6032c7d941159ed23dac0798f70815b045c08a80e31e9e438c70990da803b02b4287828905e604cc096827d000a04dc3e1801c826f04f44c28169026d01c62f4866b0cda01c4010814f1f6d02b617980ad220e44d4079911682d717ec3ea4169a20e038c88b4163812e4402058c0b122dd048609091cc82b71cd491091fd01c647820abd179230a038c8ca4145a43247e407191dc827b45d48c080e3232104de8e8915123da4094813916082170604004811721fd036e8c1917701c6464a06cc0d9022e00248e340d99f36038c7c740d181f247c205fc19322f902c67b680f922f50076a19801c812f3d5c07c9110812312040478ed6806b3d4c08990fe806740fc3a99036804f31240c28d6c800b025c06880db006a024418a8137067200140588c630346025ca748403080a036c019803501220c5409b841f000a118444f810b100203640138d83028a3742058c137006600d404883c10056354a04bc091006a04dc20f802b016210e46f18091006a00cc19c801d062a4dd431b8097108e08d41df88a1192a34a405f8b1b1ac102c60158137012200d401980db0672007418a8c61181630b431b80b1046a30f458d8004826f00d419e80911b5104c67a981231eb5043e79d80fb1e6d041e81f904301a63cb2080c107020204a40918f7c820f469c7bd8147236904067bb80d32355032e07c91f6818342a409490a0806b00ac01a40a5a07a04f4889407b8f920b2a01ac01d006a3f3c0524035818201ec00e8033006a0cf441e81010b8e17ec0658555030e192c513885310aa2354083881903aa168c07c86370add040603d80c10fce0ccc19e8033107a06fc0bb80cb0b9a018c394907281970cf46d340c180f6165400e863d006600d40c381bf01b60cf406080cb163603440db8177107a40bc0939546819701ec19e8dac818300d4325807b01820cf46d68033077a0cf400e8b1b01a235ac19986372c6a338a060c033067a0ce400e8c8b1a76109458d80d11a4234d495693a926e901ee01a803306720c54b06841f10a6490c14a8847113e0efc1e092011002030403d8c96818300cc00e8b1b01a24dd4693407b878238e46a74035805601ec06d80cb18c200cc0ad8339003a107c9bb8169108e228401a8bff184602fc58d8c30806b007431b803326ee212446b95950ece552c20281071096206c43b85cd0aaa0adc20f816902021c3406d8339062a042c1e08235061e07641fd83f9086e10ec0c18189006a0694110810f058a03041698359104257440a387550e324d641998838821f) (ReplayFast.packedGroup 6 0x153202ec1b903064c2c9bf868d0d123b5c3e681cf0f69016e2859526806341bc836874f20a1008601080e900ba11c4014805b01d207ec41384470306200419492b719ce019418d83db128e107c44f8037248600c43c58e77255205fc02f40659002289c921889f02ad0176757802080b70b345bb40218b0a318200cc0210031014692c87cc8043008481881c1039a044c84d40218032014481881c31e9203ec7a2401980420064835811320d9015e001814f12c90066010801901a6419a011c0230281015610580c1028e034c84f40519ef63de407d8f7c807700ec0cb40338012001401980b0803b00240028051003900d601a80df02523d52028c21301be048c8bf403b8076037c09191b2809700240028064808b0024050849e807746ac07d91a4806700cc06f81291ed500ce7b4811322d900beb2e8908805b018419280c6804b01ec2d040118346072424d849900221a3434582b129ed008e01180fb0246416a011d06b01be4182010c10f1e71007e002819a80030024002800f037205bc10e8001014204dc0b2802f0429007600480050412461a000c00f0322000c0dc8009006600140b7819d032a1f243de80010ea6068400e90da800300040048195033a054c10e80052202437c879809708be0e4c13e8170803b003c0048005090e037c0ce8195078a1f248784019823603ec79c40138012078a007c1a7001300240d680ec801306b4002800f093200640108009032202a403a80128013002400dc02b02ed004e00d80be801300ac00c8003035a004c0078021093200240028025003e008c00e84cf21b640dc29484a6803f00640018025035a004c0078499001200140168139003e160403b81a303921f243de80570075009600c800300ea06b4009800f004212640048005004a00b409c858100ee015c00d81a303921f243de803b8c56087c0479284805b00640018075035a004c007802109320024002812d003a0a2404c82db00ae01c415e80c7207640f40719040804b06b40098019001e008424c8009000a008c00e82890e960b6c15e80c72099008e07f87c9019d007e05f947f00a9006600c8189001e02ac02d8701002653f4002870d005a007c01181a303921ef43e1819103721f24001862b00a2087c2d5812d0512012c13e87e103a2142c03d8119000203c417390f10b3e41fa011c0190312007c0d680050046004c0d68019001e12640c4801f004a09f4144812d010a0024378803b0222052c7ee90bd21a6451c884403b835a1cfc88e913301c6443a012c09d01a1008e86e80ad000a438200cc013035a003c24c80050032008c012803b234245d43e4847321f205ea01dc025000a00ec39890e68077050c012c0250e961cd48a14025804a1cfc89f4025803206b40078499002600248fc91dd1fe603e47da812d205209f41449165228e4552011c0910046009439f8144804b47ec8ef80e32439008e3a5815a803704bc3a580d08033004c0048005288a51b409c4013800a004c00d802300ea00ec00c91968047006c00981ad001e12640028023007600940658fad23b203e48f9403b8032489c39f9224804b06b4007849900360014017801c8047004c00290e2803700140078021087e44ec009c1ad001e126400280130e1a0624010803b003e02f439d801a8043008c04a4013835a00140098021003a01d408a874f01b100860d680050e861d1c03a80bc8027001400c8005002648ac39d91a080271d3c39b919e801f001400789330df600640098689035a008401d8025226d00ee3a78737233e4ba48bb814701e63dcc2599182804b1cfc8cd91970fd24ba48b98dd50076379a010c6fb2276001400789330df6006434481ad00421cec8d092e9003e02f2010c005001e24cc37d80190d1206b491592e9003e006e8f080f323f9006600c801b0e5e1d1c8d1401b803248a439a919c80331cc43a587432331004e00789330d161a3400481ad000a008400d92e90936006400980d70175006e37d8021001e24cc00d40218d12007a007c68b0d1206c400780250ff6100c0c9805c803706b4002843f019900660438aa501b601aa007c00f034601d406a400f800a06b476b800f01ee00645e18025003611640d8868d0012008406a813926e610442038415008a035e2d4856080434e1ca058309082a16d2007c1ad25e60024002800f1dae020c34580d5004a544c3e081910df60e1400180f50c4a147c05d802102ea035a07ac68d0012001402b81ad25e6035401287c11dae020c0c8838500061bec0dc9513001e014406bd26f033203c406b904281ab003c0d686fb0299003e76b8083036200240d68005010e2a947ff849b0022003c5e1805725e604ac3158025034603d41c280d4825706b424d80130d1a00a42b04075801206b403a40fd8306126a07ac009035a001409e8185037a126424d868d0d16004c2b080ba803f00240d6801e81af40f4079903a817707240d18011001e147c02b862a80970014096812a801306b409981bf0096072c0e480092c5e042a04ec73f0319002602581c9037e04cc0d68008809706fc09981ad009606cc0d1810b013a002609f8009028e035c881409da5aa51fc07e80f4809706b40258f0d0d26052404e81b9095d02760258149000a04cc05d81bf035a02743e187dc81b303648fb91c7028e3e6a0c6c18d0356)))) (q (q (ReplayFast.packedGroup 6 0x13f4a3c80272a361a6c1ec87b4801f072c0d781b7001e00141ec81af000600040e580190056020200cc023039606bc30f858b0376140c103400f8002069c0e581af12be4afc0db8003000200c401181cb035e257c0db800f005a4afc1c381ff0006000410880850a1e0f6405282030fa60eac1d487a70032173488190cd225a00bc7a54019804600043e9878b2706072c10881af0362185c630802b014e1de40238315067e1a441898719003a36b46ae83c1003100b6000802d2c1e1f2c1d287d4801f008c0e581af12be0004103810b00025764007403187b206ea00bc02303d61c340fe843103ca03140b58b2f16de2d8c00b83b901dd00b62808086804b0004012402980220322013c4fd0e2d005600983ef000207ca009c013000202bc0e940118002078c00a952f00520784702828f015e004200ac3ed004e00b40148014804f0fb4013402d805a00c41f687cf03ea07cc020940f021500c63db81e4805b00b427a81e2805b1b84014960b0269009e0fa804103e5003e0cf8116801b003c0af8025004e13dc0b482010019009e00490f2804b003c0e940238002003a00fc62307520e9c20b401d888e028c5134019883e0a5405b8c60802b1f4c3ea952502e60132008d40d029900260a7853503d900160d3800180ca00043e387c9030206e40c8818300120794015812703d6007c00895510d7e4c2c00a8061000a0f644da8777100201c200ac6bf2616041a002c0010f8e007c0ef802b03ca01943e481810322060c035802d004a00140f880d303820054090811c802300043e3801f03be00ac0f2800900ca1f240c081b90322060c0088019021a008c035802d0039006600c8069004b01ac01680051ee90066042812901a6085c035802d000a45ca008c00100ca1f240c0817d0002002403287c9030206e40c180190022065200cc0010f8e007c0ef81270056079403287c9030206440c18019051600c4012802d230d00963a78737041250048c5401980723e0c79c80610ad620040ac8d5c802b00040dc8191285d0046895913b0246034c88782f11ec500260c88002800300440c081b90322000c0008033003200240d18027021a04040e381311ead002600081b9021a00240e48033003200040c88003030206e40c181611d0a071c6fc4009800206040dc9525004a00cc00c81810372000449881910006004400a8183001200d40fb81af02c100d608081c70766042402580eb04223e0c0c3815c806706048518000804f06040dc8001125e500c0c88183034650e40928056803306e400c81812c5e0002012c077000100660008011030206e40c1800900aa07240d18e6502c1002600081b9021900060c08065001200440a980190f7a019400481910006004400a81810372060c2e380270002009410880050066021401d83b3003e107c01a80430386419422f904e808745640ec83971b1100ee0c08011002a06e4108827d0067027c021845f006500963de8011003e00ea000c015030206e40128001042100960c880030302060c0c3818b004a01140aa8c60808b01940f8402580321ef43e18009004900ee01a859f234a070c82d4035a35a070c831402780ca07c400c87bd0f8600240c88003002a009c0128428804f00643de87c30012064400180150372009c012c09b03f90066032801103020652004c181003200242a64019832206040dc8019004a51940f8895e804b00540c08000803f06440c1801a8033060400880350302058c008c181037206440c1948f002200640018aa5019d00664af849a802300640e4805b0302060c00f84530022086a00fc019039200240c081b90322060c00f803b2bb1007e0c88181003200240e4801f009201ba00fc0190302060c2d681b903220a6414e801f004a07444da826900a10096004818103061b5c3e693d124b1007e17e81e6803306440dc8019004a06bc00f805d007726d410c821b08ae4f42012c0190076007c0c08183004900ee0c08183010d009624d804908a607742d6879d27a1007e00c81af0142007c22981a90435007e00c80050302060c2d68137008a1a2404180728033064400f803b0302060c2d681b900ba013c024805312be4d341b78019004a40f47968113207d00660c081910032000a02ec18101f9007e0c08183003d016e02d81912bea06040c185ad037207dc0db840908260dec7328e511cfe29dc742405b83f207dc0c081830b5a06e40c8805b12be024c0da95d900f9016e204840f08260ec43dc81fc807706e40c1818105c100560c081b90306016c170807b2a0200ec00a80650302017402a407b80b601de0dc81812c5d017602d9501007600540328191037203240c0818303ca00ac3e181010386071c02e903100d33cd40918f3a80bb05e4966405baa0200ec032805b00ba01a202dc05b00bb1f0c0f2405b8302060c2d6950100760054032819101920064a0781772646109c668403b88e6016c0c08191002a01940dc80c903060cc4147802b00ba043401d405b802a016a035c13b0b4100ee0bb8023007616840e1813b02d9016e239827500b500560328191037206040c1806b00ee1134239846f000a101400a8aa52ade0a3c0ca407792be06dca76946480d706440328181030611cc035800502ee015a03ac8c3036d01c60ac83f680d706e40c888ef091a06da032c0090302) (q (ReplayFast.packedGroup 4 0x55c18a89890772072c10892b70f16006442c893d2ad60dac5ac40198006111c32080188027000c22386410039003e22380030c82003c0098947113e00769218019841a00560bf8014802f155422387d7128e09cc20f8637113e228492482272726490c462884701ce0394ab5820d1e221c6c0c780c30609004e011800f0396084495b8d690026369c001861707b600ac69980172935004e00086170c3e004a00bc845248602d2007c8010002185c30f800f1b4e004e033877b05f2000a007c0230396000c400800f195200ac69982110c2e2c64a6888451ad2490c1ed80b4801f008c0158d330396000c00082110c2e029c27e81df266659b43898da70ece2684a68811f1ad21bd401e400d82fe004c0f9400780c64042001c00d0006009400086170c3e001427585890ef6000e015800d000600040e58177001e06bc0068001039606dc03f808929ca4aac37a8006801f03fca0684f70009003601180030002072c10881af001e0034002805f005600640f581df02ee03fc9af8e05004a1efc0a88c61002e03740c38fc68033008c01581cb0422003c000805f001a000c3dd80e0801b003c00180010032040c00690bb0056008c001800f000200649af808b278e1dec78540198046009430f80010c2e072c108800f00be1eec2c484950362) (ReplayFast.packedGroup 3 0x5c20f802124910036011800b036200240018b611012200400a8f048017008c0d88b7b004600340d781b10012002c3208827041e214c423800f1e26004a006c023035e06c40048827020a02ca004c023036200345bd80230396000c0d8800d0002084430b8dad065200ac6ab803f1b0e0f6c00482a10862029c02c801f27f100260118009004600340d88dad00060ca40e582110056355c01f8d87198e096400086170c3e375416182310172019c0464013805613f40368d4e801f06c46d6400d8046004c44f800f16c2000c4008447000219044c483b900321fbc49e8859001a083200cc023001e2d844008013113e))) (q (ReplayFast.packedGroup 2 0x1e2c423802b292201e4614400d836206bc0038c668017107c1948009000e06bc0d88167113e48fc6338023000e072c10881af167630e2004c1af000e06c4004880118cd002600381af1889001e011800d001606c40048729035e041400788010bce001a007c023001a002c00481cb042206bc320927519ea) (q (ReplayFast.packedGroup 1 0xc00281c90052004400d935e800f0fac001c023000e06bc58e8007035e31140118009000e000c0e58211035e0ca420f800b07b600349d980371142) (ReplayFast.packedGroup 0 0x6064c00081a48007000c7578003000e072c00881af00ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36998 : (runProg 6 (evenMask 217) (s36998,get4 s36998 0) p36998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h56 h80 h84 h102 h103 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3273 56),(R (R Z7069 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4332,Z7797,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5210,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2290,Z5990,Z2290,Z2290⟩⟩,⟨⟨(R u65 Z130 65),Z3563,(R (R Z7297 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1027 84),(R (R Z4524 u39 39) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3763,(R (R Z7445 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1184,Z4740,Z1184,Z1184⟩,⟨Z1856,(R (R Z5543 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6590,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z513,Z4064,Z7655,Z513⟩,⟨Z1357,Z4923,Z1357,Z1357⟩,⟨Z2177,(R (R Z5680 u39 39) u103 103),Z2177,Z2177⟩,⟨(R u124 Z2987 124),Z6839,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7136 u128 128),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4381,(R Z7829 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5234,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3615,Z7356,(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),Z4562,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1763 u102 102),Z5448,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3843,(R (R Z7462 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R u56 Z1211 56),Z4799,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1925,Z5587,Z1925,Z1925⟩,⟨Z2831,Z6694,Z2831,Z2831⟩⟩,⟨⟨Z544,Z4094,(R Z7681 u128 128),Z544⟩,⟨Z1394,Z4960,Z1394,Z1394⟩,⟨Z2210,(R Z5719 u102 102),Z2210,Z2210⟩,⟨(R u124 Z3031 124),Z6860,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R (R Z7195 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z922 84),Z4420,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1566 29),Z5257,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6126,Z2382,Z2382⟩⟩,⟨⟨(R u14 Z255 14),Z3656,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u14 Z255 14)⟩,⟨Z1117,(R Z4604 u102 102),Z1117,Z1117⟩,⟨Z1822,(R (R Z5481 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6426,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3975,(R (R Z7484 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1254,Z4819,Z1254,Z1254⟩,⟨(R u56 Z2047 56),Z5610,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2850 56),Z6767,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z567,Z4206,Z7735,Z567⟩,⟨Z1425,Z4991,Z1425,Z1425⟩,⟨Z2239,(R Z5760 u102 102),Z2239,Z2239⟩,⟨(R u124 Z3088 124),Z6906,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7251,(R u1 Z92 1)⟩,⟨(R u84 Z972 84),(R Z4478 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1627 u16 16),(R (R Z5285 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2457 u16 16),Z6210,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3722,(R (R Z7427 u16 16) u80 80),(R (R Z299 u78 78) u102 102)⟩,⟨Z1147,Z4651,Z1147,Z1147⟩,⟨Z1838,Z5520,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6506,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4018 u39 39) u103 103),Z7613,(R u14 Z477 14)⟩,⟨Z1323,(R (R Z4851 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2133,Z5642,Z2133,Z2133⟩,⟨(R u113 Z2928 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z600,Z4234,(R Z7765 u128 128),Z600⟩,⟨(R u124 Z1452 124),Z5014,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2269,(R Z5810 u102 102),Z2269,Z2269⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z6944 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R (R Z7074 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4340 u39 39) u103 103),(R Z7807 u128 128),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5215,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z6006,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z148,Z3574,(R (R Z7301 u16 16) u80 80),Z148⟩,⟨(R u84 Z1031 84),Z4530,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3793,(R (R Z7449 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1195,Z4744,Z1195,Z1195⟩,⟨Z1860,(R Z5553 u102 102),Z1860,Z1860⟩,⟨(R u113 Z2726 113),Z6602,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z521,Z4072,Z7662,Z521⟩,⟨Z1362,(R Z4928 u102 102),Z1362,Z1362⟩,⟨Z2183,Z5687,Z2183,Z2183⟩,⟨(R u126 Z2991 126),Z6843,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,Z7163,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4385 u102 102),(R Z7839 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6074,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3620,Z7371,(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),Z4567,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R (R Z5456 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6366,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z383,Z3855,(R (R Z7466 u16 16) u80 80),Z383⟩,⟨(R u56 Z1221 56),Z4803,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1943,Z5592,Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6716 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z550,Z4100,Z7690,Z550⟩,⟨Z1405,(R Z4970 u102 102),Z1405,Z1405⟩,⟨Z2218,(R (R Z5726 u39 39) u103 103),Z2218,Z2218⟩,⟨(R u124 Z3035 124),Z6865,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R (R Z7199 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z926,(R Z4434 u102 102),Z926,Z926⟩,⟨(R u93 Z1580 93),Z5262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z6142,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z263,Z3672,(R (R Z7414 u16 16) u80 80),Z263⟩,⟨Z1125,(R (R Z4622 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1826,Z5488,Z1826,Z1826⟩,⟨Z2575,(R Z6446 u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3990,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z4827,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5618 u102 102),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2854 56),Z6773,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z574,Z4211,Z7742,Z574⟩,⟨Z1440,Z4995,Z1440,Z1440⟩,⟨Z2243,(R (R Z5767 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z3098 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,Z7258,(R u1 Z102 1)⟩,⟨Z988,Z4486,Z988,Z988⟩,⟨(R Z1632 u16 16),Z5292,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2461 u16 16),Z6238,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z308,Z3733,(R (R Z7431 u16 16) u80 80),Z308⟩,⟨Z1155,Z4670,Z1155,Z1155⟩,⟨Z1844,Z5525,Z1844,Z1844⟩,⟨(R u113 Z2614 113),Z6538,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z4023,Z7640,Z489⟩,⟨Z1330,(R (R Z4860 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2152,(R (R Z5655 u39 39) u103 103),Z2152,Z2152⟩,⟨(R (R Z2967 u60 60) u62 62),Z6819,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z611,Z4314,(R Z7775 u128 128),Z611⟩,⟨(R u84 Z1456 84),(R Z5023 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 Z2274 124),(R (R Z5823 u39 39) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3216,Z7010,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R (R Z7078 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z750 u13 13),Z4344,(R Z7816 u128 128),(R Z750 u13 13)⟩,⟨(R u93 Z1493 93),Z5222,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6030,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3585,Z7332,(R Z164 u20 20)⟩,⟨(R u84 Z1035 84),Z4550,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1735,(R (R Z5435 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z357,Z3800,(R (R Z7453 u16 16) u80 80),Z357⟩,⟨Z1199,Z4770,Z1199,Z1199⟩,⟨Z1865,(R (R Z5560 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u56 Z2750 56),Z6630,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z530,Z4079,Z7668,Z530⟩,⟨Z1369,Z4936,Z1369,Z1369⟩,⟨Z2187,Z5701,Z2187,Z2187⟩,⟨Z3018,Z6848,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,Z7180,(R u1 Z37 1)⟩,⟨Z883,(R (R Z4391 u39 39) u103 103),Z883,Z883⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5246,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2331 45),Z6094,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3641,(R (R Z7398 u16 16) u80 80),Z189⟩,⟨Z1096,Z4588,Z1096,Z1096⟩,⟨(R Z1813 u103 103),(R Z5464 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z391,Z3875,(R (R Z7472 u16 16) u80 80),Z391⟩,⟨(R u84 Z1232 84),Z4808,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1948,(R Z5599 u102 102),Z1948,Z1948⟩,⟨(R u56 Z2842 56),Z6752,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z557,Z4194,Z7697,Z557⟩,⟨Z1409,Z4979,Z1409,Z1409⟩,⟨Z2224,Z5733,Z2224,Z2224⟩,⟨Z3044,Z6871,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z7230,(R u65 Z69 65)⟩,⟨Z936,Z4442,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z270,Z3679,(R (R Z7418 u16 16) u80 80),Z270⟩,⟨Z1137,(R (R Z4627 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1830,Z5502,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6466,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3996,Z7547,Z455⟩,⟨Z1304,Z4831,Z1304,Z1304⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5625 u39 39) u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2859 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z581,(R Z4218 u102 102),Z7749,Z581⟩,⟨(R u84 Z1444 84),Z5002,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2249,(R (R (R Z5790 u39 39) u102 102) u103 103),Z2249,Z2249⟩,⟨(R u124 Z3102 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,Z7272,(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),Z4494,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5302,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2483 u80 80),Z6258,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z328,Z3739,(R (R Z7435 u16 16) u80 80),Z328⟩,⟨Z1167,Z4691,Z1167,Z1167⟩,⟨Z1848,Z5532,Z1848,Z1848⟩,⟨Z2628,Z6558,Z2628,Z2628⟩⟩,⟨⟨Z505,Z4030,Z7645,Z505⟩,⟨Z1347,(R Z4869 u102 102),Z1347,Z1347⟩,⟨Z2159,Z5662,Z2159,Z2159⟩,⟨(R u124 Z2975 124),Z6823,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z615,Z4320,(R Z7781 u128 128),Z615⟩,⟨(R u29 Z1468 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2280 124),Z5846,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3235,(R Z7021 u128 128),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7083,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4367,Z7823,(R Z772 u80 80)⟩,⟨Z1500,(R (R Z5227 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3595,(R Z7342 u128 128),(R u84 Z173 84)⟩,⟨(R u84 Z1039 84),(R Z4556 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1759 u102 102),Z5443,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2514 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z365,Z3829,(R (R Z7457 u16 16) u80 80),Z365⟩,⟨Z1204,Z4774,Z1204,Z1204⟩,⟨Z1869,Z5567,Z1869,Z1869⟩,⟨Z2787,(R Z6651 u128 128),Z2787,Z2787⟩⟩,⟨⟨Z539,(R Z4088 u102 102),Z7674,Z539⟩,⟨Z1381,Z4955,Z1381,Z1381⟩,⟨Z2198,Z5711,Z2198,Z2198⟩,⟨(R u124 Z3026 124),Z6852,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R (R Z7191 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z4398,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R (R Z7404 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1107,(R Z4594 u102 102),Z1107,Z1107⟩,⟨Z1818,(R Z5474 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6410,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3883,(R (R Z7477 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1239 84),Z4815,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u56 Z2042 56),Z5603,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2846 56),Z6756,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z562,Z4200,Z7714,Z562⟩,⟨Z1413,(R (R Z4983 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2235,Z5746,Z2235,Z2235⟩,⟨(R u124 Z3081 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R Z7247 u128 128),Z88⟩,⟨(R u84 Z967 84),Z4466,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),(R Z5278 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z6186,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3715,(R (R Z7423 u16 16) u80 80),(R (R Z295 u78 78) u102 102)⟩,⟨Z1143,(R (R Z4632 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1834,(R (R Z5513 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R Z6490 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z471 14),Z4008,Z7578,(R u14 Z471 14)⟩,⟨Z1316,(R (R Z4841 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z5632,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4227,Z7754,(R Z591 u16 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5006,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2260,(R Z5797 u102 102),Z2260,Z2260⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R (R Z7293 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1023 84),(R Z4518 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6278,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z334,Z3759,(R (R Z7439 u16 16) u80 80),Z334⟩,⟨Z1173,Z4736,Z1173,Z1173⟩,⟨Z1852,Z5536,Z1852,Z1852⟩,⟨(R u124 Z2668 124),Z6570,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z509,Z4054,(R Z7651 u128 128),Z509⟩,⟨Z1353,(R (R Z4878 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2171,(R Z5673 u102 102),Z2171,Z2171⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6830,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,Z7787,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5041,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2284 124),(R (R Z5970 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7053 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,(R (R Z7070 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4334 u102 102),(R Z7802 u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1484 93),Z5211,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z5994,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z139,Z3564,(R (R Z7298 u16 16) u80 80),Z139⟩,⟨(R u84 Z1028 84),Z4526,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3764,(R (R Z7446 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1190,Z4741,Z1190,Z1190⟩,⟨Z1857,Z5550,Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z6594,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z516,Z4066,Z7656,Z516⟩,⟨Z1358,Z4924,Z1358,Z1358⟩,⟨Z2178,(R (R Z5681 u39 39) u103 103),Z2178,Z2178⟩,⟨(R u124 Z2988 124),Z6840,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z7144 u128 128),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4382,(R Z7831 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5235,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z180,Z3616,(R Z7361 u128 128),Z180⟩,⟨(R u93 Z1076 93),Z4563,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6354,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3847,(R (R Z7463 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1215,Z4800,Z1215,Z1215⟩,⟨Z1931,(R Z5589 u102 102),Z1931,Z1931⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6698 u128 128),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z545,Z4095,(R Z7684 u128 128),Z545⟩,⟨Z1395,Z4965,Z1395,Z1395⟩,⟨Z2211,(R Z5720 u102 102),Z2211,Z2211⟩,⟨(R u124 Z3032 124),(R Z6862 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R (R Z7196 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z923 84),Z4422,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1567 29),(R Z5259 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6130,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3660,(R (R Z7411 u16 16) u80 80),(R u14 Z258 14)⟩,⟨Z1118,(R Z4618 u102 102),Z1118,Z1118⟩,⟨Z1823,(R (R Z5482 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3976,(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),Z4820,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2049 56),Z5611,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2851 56),Z6769,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z568,Z4207,Z7736,Z568⟩,⟨(R (R Z1437 u20 20) u60 60),Z4992,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2240,(R (R Z5761 u39 39) u103 103),Z2240,Z2240⟩,⟨(R u124 Z3092 124),Z6913,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,Z7255,(R u1 Z99 1)⟩,⟨Z979,(R (R Z4482 u39 39) u103 103),Z979,Z979⟩,⟨(R Z1629 u16 16),(R (R Z5286 u39 39) u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2458 u16 16),Z6218,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z300,Z3724,(R (R Z7428 u16 16) u80 80),Z300⟩,⟨Z1148,Z4652,Z1148,Z1148⟩,⟨Z1839,Z5521,Z1839,Z1839⟩,⟨(R u113 Z2605 113),Z6518,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4019 u39 39) u103 103),(R Z7617 u128 128),(R u14 Z478 14)⟩,⟨Z1325,Z4852,Z1325,Z1325⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z601,Z4250,(R Z7767 u128 128),Z601⟩,⟨(R u84 Z1453 84),Z5020,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 Z2271 124),(R (R Z5817 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R (R Z7075 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4341,Z7808,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5216,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z159,Z3575,(R (R Z7303 u16 16) u80 80),Z159⟩,⟨(R u84 Z1032 84),Z4531,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R u113 Z2507 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3794,(R (R Z7450 u16 16) u80 80),Z353⟩,⟨Z1196,Z4745,Z1196,Z1196⟩,⟨Z1861,(R Z5554 u102 102),Z1861,Z1861⟩,⟨(R Z2731 u125 125),Z6606,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z522,Z4073,Z7663,Z522⟩,⟨Z1364,(R (R Z4929 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2184,Z5692,Z2184,Z2184⟩,⟨Z2999,Z6844,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R (R Z7173 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4386 u102 102),(R Z7845 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5240,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6078,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z185,Z3632,(R Z7376 u128 128),Z185⟩,⟨(R u93 Z1088 93),Z4568,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1791 u39 39),Z5457,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6374,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z385,Z3861,(R (R (R Z7467 u16 16) u80 80) u128 128),Z385⟩,⟨(R u84 Z1228 84),(R Z4804 u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1945,Z5593,Z1945,Z1945⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6733 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z551,Z4118,Z7691,Z551⟩,⟨Z1406,(R (R Z4971 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2219,(R (R Z5727 u39 39) u103 103),Z2219,Z2219⟩,⟨Z3037,(R Z6868 u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R (R Z7200 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,(R Z4436 u102 102),Z927,Z927⟩,⟨(R u93 Z1581 93),Z5263,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6146,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3674,(R (R Z7415 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1128,(R (R Z4623 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1827,Z5493,Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6454,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3991,Z7515,(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z4828,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5619 u102 102),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u56 Z2855 56),(R Z6778 u128 128),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z575,Z4212,Z7744,Z575⟩,⟨(R u84 Z1441 84),Z4996,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2244,Z5768,Z2244,Z2244⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6933 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,Z7259,(R u1 Z103 1)⟩,⟨(R u84 Z1016 84),Z4487,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1653 u80 80),Z5293,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2466,Z6242,Z2466,Z2466⟩⟩,⟨⟨Z314,Z3735,(R (R Z7432 u16 16) u80 80),Z314⟩,⟨Z1158,Z4671,Z1158,Z1158⟩,⟨Z1845,Z5526,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6542,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z4024,Z7641,Z499⟩,⟨Z1335,Z4861,Z1335,Z1335⟩,⟨Z2156,Z5656,Z2156,Z2156⟩,⟨(R (R Z2968 u60 60) u62 62),Z6820,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4316,Z7776,(R Z612 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5024 u102 102),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2275,(R (R Z5827 u39 39) u103 103),Z2275,Z2275⟩,⟨Z3232,Z7012,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R (R Z7080 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z767,Z4347,(R Z7817 u128 128),Z767⟩,⟨(R u93 Z1494 93),Z5223,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2309 45),Z6034,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3589,Z7335,(R Z165 u20 20)⟩,⟨(R u84 Z1036 84),Z4551,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z359,Z3823,(R (R Z7454 u16 16) u80 80),Z359⟩,⟨Z1200,Z4771,Z1200,Z1200⟩,⟨Z1866,(R (R Z5561 u39 39) u103 103),Z1866,Z1866⟩,⟨(R u126 Z2769 126),Z6638,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z531,Z4080,Z7669,Z531⟩,⟨Z1370,Z4952,Z1370,Z1370⟩,⟨Z2188,(R Z5708 u102 102),Z2188,Z2188⟩,⟨Z3019,Z6849,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R (R Z7188 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z900,(R (R Z4392 u39 39) u103 103),Z900,Z900⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6098 u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R (R Z7399 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1098,(R (R (R Z4590 u39 39) u102 102) u103 103),Z1098,Z1098⟩,⟨(R Z1814 u103 103),(R (R Z5465 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6398 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z3880,(R (R (R Z7473 u16 16) u80 80) u128 128),Z392⟩,⟨(R u84 Z1233 84),Z4812,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1950,(R (R Z5600 u39 39) u103 103),Z1950,Z1950⟩,⟨(R u56 Z2843 56),Z6753,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z559,Z4195,Z7699,Z559⟩,⟨Z1410,Z4980,Z1410,Z1410⟩,⟨Z2225,Z5737,Z2225,Z2225⟩,⟨Z3045,(R Z6873 u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z7231,(R u65 Z70 65)⟩,⟨(R Z957 u20 20),Z4443,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1591 93),Z5271,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R (R Z6175 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z276,Z3707,(R (R Z7419 u16 16) u80 80),Z276⟩,⟨Z1139,(R (R Z4628 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1831,Z5509,Z1831,Z1831⟩,⟨(R u49 Z2587 49),Z6470,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3998,(R Z7551 u128 128),Z459⟩,⟨Z1307,Z4837,Z1307,Z1307⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5626 u39 39) u103 103),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u56 Z2860 56),(R (R Z6783 u16 16) u80 80),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z585,(R (R Z4222 u39 39) u103 103),Z7750,Z585⟩,⟨Z1445,(R Z5003 u102 102),Z1445,Z1445⟩,⟨Z2251,(R (R (R Z5791 u39 39) u102 102) u103 103),Z2251,Z2251⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6937 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,Z7274,(R u65 Z117 65)⟩,⟨(R u84 Z1020 84),Z4510,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5306,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6262,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z329,Z3741,(R (R Z7436 u16 16) u80 80),Z329⟩,⟨Z1169,Z4706,Z1169,Z1169⟩,⟨Z1849,(R Z5533 u102 102),Z1849,Z1849⟩,⟨(R (R Z2652 u20 20) u60 60),Z6562,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4046,Z7646,(R Z506 u78 78)⟩,⟨Z1349,(R Z4875 u102 102),Z1349,Z1349⟩,⟨Z2161,(R (R Z5664 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u124 Z2976 124),Z6825,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4321,Z7782,(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5031 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2281,Z5915,Z2281,Z2281⟩,⟨Z3237,Z7027,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z7095,(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z4370,Z7824,(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z5228,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6046,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3596,Z7344,(R u84 Z175 84)⟩,⟨(R u84 Z1040 84),(R (R Z4558 u39 39) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1760 u102 102),(R Z5445 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2515 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3830,(R (R Z7459 u16 16) u80 80),Z366⟩,⟨(R u56 Z1205 56),(R Z4775 u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1870,Z5571,Z1870,Z1870⟩,⟨(R u56 Z2789 56),Z6658,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z541,(R (R Z4090 u39 39) u103 103),Z7676,Z541⟩,⟨Z1383,(R Z4957 u102 102),Z1383,Z1383⟩,⟨Z2199,Z5716,Z2199,Z2199⟩,⟨(R u124 Z3028 124),(R Z6855 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z7192 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z4417,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),Z5251,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z6114,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R (R Z7406 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1108,(R Z4595 u102 102),Z1108,Z1108⟩,⟨Z1819,(R Z5475 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6414,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3884,(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z401 u80 80)⟩,⟨Z1241,Z4816,Z1241,Z1241⟩,⟨(R u56 Z2044 56),Z5607,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2847 56),Z6758,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z563,Z4202,(R Z7722 u128 128),Z563⟩,⟨Z1414,Z4984,Z1414,Z1414⟩,⟨Z2236,(R (R (R Z5753 u39 39) u102 102) u103 103),Z2236,Z2236⟩,⟨(R u124 Z3082 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7248,(R u1 Z89 1)⟩,⟨(R u84 Z968 84),Z4467,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1595 93),(R Z5279 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z6194,Z2435,Z2435⟩⟩,⟨⟨(R Z296 u102 102),Z3716,(R (R Z7424 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1144,(R (R Z4646 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1835,Z5514,Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6494,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z472 14),Z4010,Z7581,(R u14 Z472 14)⟩,⟨Z1318,Z4848,Z1318,Z1318⟩,⟨(R u109 Z2116 109),Z5633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2916,(R (R Z6787 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z593,Z4228,(R Z7758 u128 128),Z593⟩,⟨(R u124 Z1449 124),Z5007,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),(R Z5801 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u126 Z3201 126),(R (R Z6941 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,(R (R Z7294 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1024 84),(R Z4520 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6282,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3760,(R (R Z7442 u16 16) u80 80),Z340⟩,⟨Z1177,Z4737,Z1177,Z1177⟩,⟨Z1853,Z5537,Z1853,Z1853⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6574,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4055,Z7652,(R Z510 u78 78)⟩,⟨Z1354,(R (R Z4882 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2173,(R Z5674 u102 102),Z2173,Z2173⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6831,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4328,(R Z7790 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z5046,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2285 124),Z5974,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7056,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z3284 56),(R (R Z7072 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u14 (R Z696 u13 13) 14),(R Z4336 u102 102),Z7803,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1485 93),(R Z5213 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z5998,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z141,Z3566,(R (R Z7299 u16 16) u80 80),Z141⟩,⟨(R u84 Z1029 84),Z4527,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3765,(R (R Z7447 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1192,(R Z4742 u102 102),Z1192,Z1192⟩,⟨Z1858,(R (R (R Z5551 u39 39) u102 102) u103 103),Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R Z6598 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z518,Z4070,(R Z7659 u128 128),Z518⟩,⟨Z1359,Z4925,Z1359,Z1359⟩,⟨Z2180,(R (R Z5682 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u126 Z2989 126),Z6841,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,Z7153,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4383,Z7833,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5236,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2322 109),Z6066,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3618,Z7362,(R u84 Z181 84)⟩,⟨(R u93 Z1077 93),Z4564,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5454,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),Z6358,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,Z3852,(R (R Z7464 u16 16) u80 80),Z380⟩,⟨(R u56 Z1216 56),Z4801,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1936,(R (R Z5590 u39 39) u103 103),Z1936,Z1936⟩,⟨(R Z2835 u120 120),(R Z6706 u128 128),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z546,Z4096,Z7688,Z546⟩,⟨Z1396,Z4967,Z1396,Z1396⟩,⟨Z2212,(R Z5724 u102 102),Z2212,Z2212⟩,⟨(R u124 Z3033 124),Z6863,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R (R Z7197 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z924 84),Z4426,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1568 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6134,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3665,(R (R Z7412 u16 16) u80 80),(R u14 Z261 14)⟩,⟨Z1119,(R Z4619 u102 102),Z1119,Z1119⟩,⟨Z1824,(R (R Z5483 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6438,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3982,(R (R Z7486 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z4825,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2050 56),Z5616,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2852 56),Z6770,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z569,Z4208,Z7737,Z569⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4993 u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2241,(R (R Z5762 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z3093 124),(R Z6916 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7256 u128 128),(R u1 Z100 1)⟩,⟨Z980,(R (R Z4483 u39 39) u103 103),Z980,Z980⟩,⟨(R Z1630 u16 16),(R (R Z5287 u39 39) u103 103),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2459 u16 16),(R (R Z6234 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z302,Z3726,(R (R Z7429 u16 16) u80 80),Z302⟩,⟨Z1149,Z4654,Z1149,Z1149⟩,⟨Z1840,(R Z5523 u102 102),Z1840,Z1840⟩,⟨(R u113 Z2612 113),(R Z6530 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,(R (R Z4020 u39 39) u103 103),Z7623,Z483⟩,⟨Z1327,Z4858,Z1327,Z1327⟩,⟨Z2150,Z5653,Z2150,Z2150⟩,⟨(R Z2942 u125 125),(R Z6805 u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z606,Z4251,Z7769,Z606⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R Z5021 u39 39) u102 102) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2272,(R (R Z5818 u39 39) u103 103),Z2272,Z2272⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6951,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R (R Z7076 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4342,(R Z7811 u128 128),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5217,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z6018,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3581,(R (R Z7305 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z1033 84),Z4534,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3797,(R (R Z7451 u16 16) u80 80),Z354⟩,⟨Z1197,Z4750,Z1197,Z1197⟩,⟨Z1862,(R Z5558 u102 102),Z1862,Z1862⟩,⟨Z2734,Z6614,Z2734,Z2734⟩⟩,⟨⟨Z524,Z4075,(R Z7666 u128 128),Z524⟩,⟨Z1365,Z4930,Z1365,Z1365⟩,⟨Z2185,Z5693,Z2185,Z2185⟩,⟨Z3011,Z6845,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z7176,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4388 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5241,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z186 84),Z3633,(R Z7382 u128 128),(R u84 Z186 84)⟩,⟨Z1091,Z4585,Z1091,Z1091⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6378,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z386,Z3866,(R (R Z7468 u16 16) u80 80),Z386⟩,⟨Z1229,(R (R Z4805 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1946,Z5597,Z1946,Z1946⟩,⟨(R Z2839 u103 103),(R (R Z6749 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,Z4119,Z7695,Z555⟩,⟨Z1407,Z4973,Z1407,Z1407⟩,⟨Z2220,(R (R Z5731 u39 39) u103 103),Z2220,Z2220⟩,⟨Z3042,Z6869,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨Z928,(R (R Z4438 u39 39) u103 103),Z928,Z928⟩,⟨(R u93 Z1582 93),Z5267,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u14 Z265 14),Z3675,(R (R Z7416 u16 16) u80 80),(R u14 Z265 14)⟩,⟨Z1133,(R (R Z4624 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6458,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R Z7530 u128 128),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),(R Z4829 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5620 u102 102),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2857 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z579,Z4215,(R Z7747 u128 128),Z579⟩,⟨Z1442,Z4997,Z1442,Z1442⟩,⟨Z2246,Z5773,Z2246,Z2246⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6934 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,Z7266,(R u1 Z104 1)⟩,⟨(R u84 Z1017 84),Z4491,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1654 u128 128),Z5297,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2472,Z6246,Z2472,Z2472⟩⟩,⟨⟨Z321,Z3737,(R (R (R Z7433 u16 16) u80 80) u128 128),Z321⟩,⟨Z1160,Z4672,Z1160,Z1160⟩,⟨Z1846,Z5527,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z4027,Z7643,Z500⟩,⟨Z1341,Z4862,Z1341,Z1341⟩,⟨Z2157,Z5657,Z2157,Z2157⟩,⟨(R Z2970 u60 60),Z6821,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4318,Z7777,(R Z613 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5028 u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2276 124),(R (R Z5831 u39 39) u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3233,(R Z7015 u128 128),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z22 65)⟩,⟨Z768,Z4350,Z7818,Z768⟩,⟨(R u93 Z1496 93),Z5224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6035,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3591,Z7336,(R Z166 u20 20)⟩,⟨(R u84 Z1037 84),(R Z4553 u102 102),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,Z5437,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z360,Z3826,(R (R Z7455 u16 16) u80 80),Z360⟩,⟨Z1201,Z4772,Z1201,Z1201⟩,⟨Z1867,(R (R Z5565 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u126 Z2778 126),Z6642,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z533,Z4082,(R Z7672 u128 128),Z533⟩,⟨Z1375,Z4953,Z1375,Z1375⟩,⟨Z2189,(R (R Z5709 u39 39) u103 103),Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z6850,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3393,(R (R Z7189 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z904 u20 20),Z4394,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z5248,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z6102,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R (R Z7402 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1101,(R (R (R Z4591 u39 39) u102 102) u103 103),Z1101,Z1101⟩,⟨Z1815,Z5472,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,Z3881,(R (R Z7474 u16 16) u80 80),Z395⟩,⟨Z1235,Z4813,Z1235,Z1235⟩,⟨Z2030,Z5601,Z2030,Z2030⟩,⟨(R u56 Z2844 56),Z6754,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z560,Z4198,Z7706,Z560⟩,⟨Z1411,Z4981,Z1411,Z1411⟩,⟨Z2229,Z5738,Z2229,Z2229⟩,⟨Z3051,Z6874,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z7235,(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z4447,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),Z5276,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6178,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z285,Z3708,(R (R Z7421 u16 16) u80 80),Z285⟩,⟨Z1140,(R (R Z4630 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1832,Z5510,Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z6478,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4006,Z7557,(R u14 Z465 14)⟩,⟨Z1309,Z4838,Z1309,Z1309⟩,⟨(R u45 Z2084 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2863 56),(R (R Z6784 u16 16) u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4223 u39 39) u103 103),Z7751,(R Z587 u16 16)⟩,⟨(R u124 Z1446 124),(R (R Z5004 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2253,(R (R (R Z5795 u39 39) u102 102) u103 103),Z2253,Z2253⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6938 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7282 u128 128),(R u65 Z118 65)⟩,⟨(R u84 Z1021 84),Z4512,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5418,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6266,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z331,Z3756,(R (R Z7437 u16 16) u80 80),Z331⟩,⟨Z1170,Z4708,Z1170,Z1170⟩,⟨Z1850,(R (R Z5534 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z6566 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4047,Z7647,(R Z507 u78 78)⟩,⟨Z1350,(R (R Z4876 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2164,Z5666,Z2164,Z2164⟩,⟨(R u126 Z2978 126),(R Z6828 u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4322,Z7783,(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2282 124),Z5954,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7038 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,Z7107,(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4374,(R Z7826 u128 128),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z5229,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3613,Z7345,(R u84 Z177 84)⟩,⟨(R u84 Z1041 84),(R (R Z4559 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1761 u102 102),(R (R Z5446 u39 39) u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2516 113),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z369,Z3832,(R (R (R Z7460 u16 16) u80 80) u128 128),Z369⟩,⟨Z1209,(R (R Z4776 u39 39) u103 103),Z1209,Z1209⟩,⟨(R Z1894 u39 39),Z5576,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2796 56),Z6662,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z542,(R (R Z4091 u39 39) u103 103),(R Z7677 u128 128),Z542⟩,⟨Z1386,(R (R Z4958 u39 39) u103 103),Z1386,Z1386⟩,⟨Z2203,(R (R (R Z5717 u39 39) u102 102) u103 103),Z2203,Z2203⟩,⟨(R u124 Z3029 124),Z6856,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,(R (R Z7193 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z920 84),Z4418,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),Z5252,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6118,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R (R Z7407 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1111,(R Z4596 u102 102),Z1111,Z1111⟩,⟨Z1820,(R Z5476 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6418,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z402,Z3885,(R (R Z7481 u16 16) u80 80),Z402⟩,⟨(R u84 Z1244 84),(R Z4817 u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2045,(R Z5608 u102 102),Z2045,Z2045⟩,⟨(R u56 Z2848 56),Z6761,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z564,Z4203,Z7733,Z564⟩,⟨Z1416,Z4985,Z1416,Z1416⟩,⟨Z2237,(R Z5754 u102 102),Z2237,Z2237⟩,⟨(R u124 Z3086 124),Z6903,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,Z7249,(R u1 Z90 1)⟩,⟨(R u84 Z969 84),Z4468,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1606,(R Z5280 u102 102),Z1606,Z1606⟩,⟨Z2452,Z6198,Z2452,Z2452⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3718,(R (R Z7425 u16 16) u80 80),(R (R Z297 u78 78) u102 102)⟩,⟨Z1145,(R (R Z4647 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1836,Z5515,Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6498,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,(R Z4013 u102 102),(R Z7596 u128 128),Z475⟩,⟨Z1321,Z4849,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5637,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z4231,Z7759,Z594⟩,⟨(R u84 Z1450 84),Z5011,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2267 u60 60),(R Z5802 u102 102),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z6942 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R (R Z7295 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),(R (R Z4522 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5422 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6290 u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z343,Z3761,(R (R (R Z7443 u16 16) u80 80) u128 128),Z343⟩,⟨Z1180,Z4738,Z1180,Z1180⟩,⟨Z1854,Z5541,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6578,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4056,Z7653,(R Z511 u78 78)⟩,⟨Z1355,Z4888,Z1355,Z1355⟩,⟨Z2174,(R Z5675 u102 102),Z2174,Z2174⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6833,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4330,(R Z7793 u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1476 29),Z5208,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2287 124),Z5978,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3263 u125 125),(R Z7067 u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R (R Z7073 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z724,(R (R Z4338 u39 39) u103 103),Z7804,Z724⟩,⟨(R u93 Z1486 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6002,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z146,Z3572,(R (R Z7300 u16 16) u80 80),Z146⟩,⟨(R u84 Z1030 84),Z4528,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3773,(R (R Z7448 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1193,(R (R Z4743 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1859,(R Z5552 u102 102),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z6599 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z4071,Z7661,Z519⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨Z2182,(R (R Z5686 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u126 Z2990 126),Z6842,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z7157 u128 128),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4384,(R Z7836 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5238 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6070,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3619,(R Z7369 u128 128),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),Z4566,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),(R Z5455 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z382,Z3854,(R (R Z7465 u16 16) u80 80),Z382⟩,⟨(R u56 Z1217 56),Z4802,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6710 u128 128),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4099,Z7689,Z548⟩,⟨Z1402,Z4968,Z1402,Z1402⟩,⟨Z2217,(R (R Z5725 u39 39) u103 103),Z2217,Z2217⟩,⟨(R u124 Z3034 124),Z6864,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R (R Z7198 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z925 84),Z4430,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1569 29),Z5261,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z6138,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3671,(R (R Z7413 u16 16) u80 80),(R u14 Z262 14)⟩,⟨Z1121,(R Z4620 u102 102),Z1121,Z1121⟩,⟨Z1825,(R (R Z5487 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6442,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3984,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z4826,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,(R (R (R Z5617 u39 39) u102 102) u103 103),Z2074,Z2074⟩,⟨(R u56 Z2853 56),Z6771,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z573,Z4210,(R Z7740 u128 128),Z573⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4994 u39 39) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2242,(R (R Z5763 u39 39) u103 103),Z2242,Z2242⟩,⟨(R u124 Z3094 124),(R (R Z6917 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,Z7257,(R u1 Z101 1)⟩,⟨Z982,(R (R Z4484 u39 39) u103 103),Z982,Z982⟩,⟨(R Z1631 u16 16),(R (R Z5291 u39 39) u103 103),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2460 u16 16),(R (R Z6235 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z305,Z3729,(R (R Z7430 u16 16) u80 80),Z305⟩,⟨Z1154,Z4656,Z1154,Z1154⟩,⟨Z1843,(R (R Z5524 u39 39) u103 103),Z1843,Z1843⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z4022,Z7636,Z488⟩,⟨Z1328,(R Z4859 u102 102),Z1328,Z1328⟩,⟨Z2151,(R Z5654 u102 102),Z2151,Z2151⟩,⟨Z2946,(R Z6817 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z607,Z4252,Z7770,Z607⟩,⟨(R u124 Z1455 124),(R Z5022 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2273,(R (R Z5822 u39 39) u103 103),Z2273,Z2273⟩,⟨Z3211,(R Z6991 u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R (R Z7077 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4343,(R Z7814 u128 128),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5221,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),(R Z6026 u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z163,Z3582,(R (R (R Z7306 u16 16) u80 80) u128 128),Z163⟩,⟨(R u84 Z1034 84),Z4536,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1734,(R Z5434 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2509 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z356,Z3799,(R (R (R Z7452 u16 16) u80 80) u128 128),Z356⟩,⟨Z1198,Z4769,Z1198,Z1198⟩,⟨Z1863,(R (R Z5559 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2744,Z6622,Z2744,Z2744⟩⟩,⟨⟨Z525,Z4076,Z7667,Z525⟩,⟨Z1368,Z4931,Z1368,Z1368⟩,⟨Z2186,Z5697,Z2186,Z2186⟩,⟨Z3016,(R Z6847 u128 128),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7177,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4390 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5242,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),Z6090,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3639,(R Z7387 u128 128),(R u84 Z187 84)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨(R Z1812 u103 103),Z5463,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z3868,(R (R Z7471 u16 16) u80 80),Z389⟩,⟨Z1230,Z4806,Z1230,Z1230⟩,⟨Z1947,Z5598,Z1947,Z1947⟩,⟨(R u56 Z2841 56),Z6750,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z556,Z4120,(R Z7696 u128 128),Z556⟩,⟨Z1408,Z4978,Z1408,Z1408⟩,⟨Z2223,Z5732,Z2223,Z2223⟩,⟨Z3043,Z6870,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7228,(R u65 Z68 65)⟩,⟨Z934,(R (R Z4439 u39 39) u103 103),Z934,Z934⟩,⟨(R u93 Z1583 93),(R Z5268 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6162,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3677,(R (R Z7417 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1134,(R (R Z4626 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1829,Z5498,Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6462,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3994,(R Z7538 u128 128),(R u65 Z447 65)⟩,⟨(R u93 Z1299 93),(R (R Z4830 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5624 u102 102),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2858 56),(R (R Z6781 u16 16) u80 80),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z580,Z4216,Z7748,Z580⟩,⟨(R u124 Z1443 124),Z5001,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2247,(R (R (R Z5789 u39 39) u102 102) u103 103),Z2247,Z2247⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6935 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z7271 u128 128),(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),Z4492,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5298,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),Z6254,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z323 u39 39),Z3738,(R (R Z7434 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1165,Z4674,Z1165,Z1165⟩,⟨Z1847,Z5531,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6554,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z4028,Z7644,Z501⟩,⟨Z1344,(R (R (R Z4868 u39 39) u102 102) u103 103),Z1344,Z1344⟩,⟨Z2158,Z5658,Z2158,Z2158⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6822,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4319,Z7778,(R Z614 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5029 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2278 124),Z5842,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3234,Z7017,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7082,(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4366,Z7819,(R Z771 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5226 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),Z6038,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3594,Z7337,(R Z167 u20 20)⟩,⟨(R u84 Z1038 84),(R Z4555 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1753,Z5442,Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R (R Z6339 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z363,Z3827,(R (R Z7456 u16 16) u80 80),Z363⟩,⟨Z1203,Z4773,Z1203,Z1203⟩,⟨Z1868,Z5566,Z1868,Z1868⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6650 u128 128),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z536,Z4084,Z7673,Z536⟩,⟨Z1380,Z4954,Z1380,Z1380⟩,⟨Z2197,Z5710,Z2197,Z2197⟩,⟨(R Z3021 u60 60),Z6851,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,(R (R Z7190 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4397,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5249 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6106,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R (R Z7403 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1102,(R (R (R Z4592 u39 39) u102 102) u103 103),Z1102,Z1102⟩,⟨(R Z1817 u103 103),(R (R (R Z5473 u39 39) u102 102) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6406,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z3882,(R (R Z7475 u16 16) u80 80),Z398⟩,⟨(R u84 Z1238 84),Z4814,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2041,Z5602,Z2041,Z2041⟩,⟨(R u56 Z2845 56),Z6755,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z561,Z4199,Z7713,Z561⟩,⟨Z1412,(R Z4982 u102 102),Z1412,Z1412⟩,⟨Z2232,Z5742,Z2232,Z2232⟩,⟨(R u124 Z3080 124),(R Z6882 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z7240,Z87⟩,⟨(R Z960 u20 20),Z4450,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1593 93),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6182,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3710,(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z294 u78 78)⟩,⟨Z1142,(R (R Z4631 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1833,Z5511,Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z6486,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4007,Z7567,(R u14 Z466 14)⟩,⟨Z1310,(R Z4840 u102 102),Z1310,Z1310⟩,⟨(R u109 Z2110 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2864 56),(R (R Z6785 u16 16) u80 80),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4224 u39 39) u103 103),(R Z7753 u128 128),(R Z588 u16 16)⟩,⟨(R u84 Z1447 84),Z5005,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2255,(R Z5796 u102 102),Z2255,Z2255⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6939 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7289 u128 128),(R u65 Z125 65)⟩,⟨(R u84 Z1022 84),Z4516,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6270,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z332,Z3758,(R (R Z7438 u16 16) u80 80),Z332⟩,⟨Z1172,Z4734,Z1172,Z1172⟩,⟨Z1851,Z5535,Z1851,Z1851⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6567 u128 128),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4048,Z7648,(R Z508 u78 78)⟩,⟨Z1352,(R (R Z4877 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2165,(R (R (R Z5672 u39 39) u102 102) u103 103),Z2165,Z2165⟩,⟨(R u126 Z2979 126),Z6829,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4323,(R Z7786 u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5037,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2283,Z5962,Z2283,Z2283⟩,⟨(R (R Z3259 u125 125) u128 128),Z7041,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7121,(R u65 Z27 65)⟩,⟨Z776,Z4378,Z7828,Z776⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5230,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2318 109),Z6054,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z178,Z3614,Z7354,Z178⟩,⟨(R u29 Z1044 29),(R (R Z4560 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5447,Z1762,Z1762⟩,⟨(R u113 Z2517 113),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z372,Z3841,(R (R Z7461 u16 16) u80 80),Z372⟩,⟨(R u56 Z1210 56),Z4783,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5580,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2828,Z6666,Z2828,Z2828⟩⟩,⟨⟨Z543,(R (R Z4092 u39 39) u103 103),Z7678,Z543⟩,⟨Z1389,Z4959,Z1389,Z1389⟩,⟨Z2209,(R Z5718 u102 102),Z2209,Z2209⟩,⟨(R u124 Z3030 124),Z6857,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R (R Z7194 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z921 84),Z4419,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1565 29),Z5253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6122,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z247,Z3653,(R (R Z7409 u16 16) u80 80),Z247⟩,⟨Z1114,(R Z4599 u102 102),Z1114,Z1114⟩,⟨Z1821,(R Z5480 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6422,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3886,(R (R (R Z7482 u16 16) u80 80) u128 128),(R Z403 u80 80)⟩,⟨(R Z1251 u120 120),(R (R Z4818 u39 39) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2046 56),(R (R Z5609 u39 39) u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2849 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z565,Z4204,Z7734,Z565⟩,⟨Z1419,Z4990,Z1419,Z1419⟩,⟨Z2238,(R Z5755 u102 102),Z2238,Z2238⟩,⟨(R u124 Z3087 124),Z6905,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7250,(R u1 Z91 1)⟩,⟨(R u84 Z970 84),Z4470,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1624,(R Z5284 u102 102),Z1624,Z1624⟩,⟨Z2456,Z6202,Z2456,Z2456⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3719,(R (R Z7426 u16 16) u80 80),(R (R Z298 u78 78) u102 102)⟩,⟨Z1146,(R (R Z4648 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6502,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4016 u102 102),(R Z7611 u128 128),(R u14 Z476 14)⟩,⟨Z1322,(R Z4850 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z595,Z4232,(R Z7762 u128 128),Z595⟩,⟨Z1451,(R (R Z5013 u39 39) u103 103),Z1451,Z1451⟩,⟨(R Z2268 u60 60),(R Z5806 u102 102),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z6943 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z7296 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1026 84),(R (R Z4523 u39 39) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5423 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z347,Z3762,(R (R Z7444 u16 16) u80 80),Z347⟩,⟨Z1181,Z4739,Z1181,Z1181⟩,⟨Z1855,(R Z5542 u102 102),Z1855,Z1855⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z4062,Z7654,Z512⟩,⟨Z1356,Z4922,Z1356,Z1356⟩,⟨Z2176,(R Z5679 u102 102),Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R Z6838 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4331,(R Z7795 u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5209,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2288 124),Z5986,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u56 Z3272 56),(R (R Z7068 u16 16) u80 80),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36998 ok36998)
