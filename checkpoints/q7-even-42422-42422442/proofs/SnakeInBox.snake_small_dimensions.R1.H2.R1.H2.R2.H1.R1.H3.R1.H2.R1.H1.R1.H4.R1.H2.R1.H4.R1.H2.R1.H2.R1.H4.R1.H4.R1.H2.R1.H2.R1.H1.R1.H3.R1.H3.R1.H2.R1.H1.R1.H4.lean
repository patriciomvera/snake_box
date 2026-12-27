import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s33805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 1130533262130511942) (lf 57349)) (node (lf 10478020865789331144716) (lf 1144003926154002462) (lf 8560181070686570725444) (lf 10478020865789331144716)) (node (lf 499741) (lf 7379508360984463310872) (lf 499741) (lf 499741)) (node (lf 17114587351) (lf 117659421818926) (lf 17114587351) (lf 17114587351))) (node (node (lf 13745036271623) (lf 3391803) (lf 90169349013516) (lf 13745036271623)) (node (lf 12416508041) (lf 954863182198366262) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 95667980976156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 16107618358) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 3211625) (lf 8560172037099036901396) (lf 96217938911367)) (node (lf 16174817455) (lf 131955624009812) (lf 16174817455) (lf 16174817455)) (node (lf 44535388905489) (lf 7895990176750040891422) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291503) (lf 117661971955796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 774708756306296856) (lf 135252279214136) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 7084369458605781860368) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 7822239236948668891180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 1130494776001740822) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3424537) (lf 7231790284410349322248) (lf 1204363)) (node (lf 999903581552459926) (lf 1008900880973979692) (lf 1153049061915164752) (lf 999903581552459926)) (node (lf 4228243487) (lf 7896071238244798824472) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 8264961099116549947444) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 81373390077966) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 963875884313002048) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 100066027552796) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 9371846814931498893376) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3277173) (lf 130851950936086) (lf 9731956877)) (node (lf 7717953587) (lf 6641512492847125954576) (lf 7717953587) (lf 7717953587)) (node (lf 1080987069898621072) (lf 7896026205547059920926) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248952559) (lf 9371954913417183887446) (lf 17248952559) (lf 17248952559))) (node (node (lf 87421443301523) (lf 1008913529116033048) (lf 129756331606096) (lf 87421443301523)) (node (lf 101717107974297) (lf 1080976070419251216) (lf 101717107974297) (lf 101717107974297)) (node (lf 1646745) (lf 9371864818334892130348) (lf 1646745) (lf 1646745)) (node (lf 2105577) (lf 13154607172) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 108860778528776) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 963865983540813870) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 16107372568) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 8265060178308352278580) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3490125) (lf 17181032462) (lf 42333143965709)) (node (lf 12684992677) (lf 13691805772) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 1080976071224557596) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 8265105220901695832128) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3473789) (lf 7674737329858134196246) (lf 14161207443)) (node (lf 64325255864341) (lf 7822122127965194256400) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 7896125284738862252062) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1130534357481406472) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 878307490923020316) (lf 17181884534) (lf 6715326495144419672198)) (node (lf 499739) (lf 1080949682676662296) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 7084360467899201519662) (lf 1826971) (lf 1826971)) (node (lf 14093884494345342271550) (lf 16510050422) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 7674728314962298044424) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 954862087988478004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412128261) (lf 7822131141761518780444) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 7822284278442500816950) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 107762072190996) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 15033172003) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 6420241643651337650206) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 7896161336625625464904) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516071190675) (lf 900809545336029200) (lf 107763280150566) (lf 99516071190675)) (node (lf 31339772796967) (lf 7822194185559232315408) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 1144046257351671838) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1130531059349127182) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 819744752982736926) (lf 9003056033251550101540) (lf 101715094462613)) (node (lf 1466523) (lf 94568200896536) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 7527136368864564609070) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 140754334040102) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 1130534362313244752) (lf 548871)) (node (lf 103914386137229) (lf 810742501865848876) (lf 8707800059272789360708) (lf 103914386137229)) (node (lf 12685058221) (lf 8264952076524132401176) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 7896161322331974303790) (lf 1843297) (lf 1843297))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 108861046964236) (lf 9740205138888510980100)) (node (lf 1908901) (lf 1144014371850010678) (lf 1908901) (lf 1908901)) (node (lf 8486466154191170060422) (lf 1080959578549895196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1080980471015964726) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908618) (lf 3178861) (lf 8560226080294565445652) (lf 783713206245908618)) (node (lf 1974445) (lf 1008923977362178134) (lf 1974445) (lf 1974445)) (node (lf 123709085556937) (lf 6715425577628246376478) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 123159664394326) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 17044108140563) (lf 864780748853870616) (lf 127556503011396) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 9371765723749927010320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150809) (lf 105564659515436) (lf 14430150809) (lf 14430150809)) (node (lf 140204310192311) (lf 1130531059885998102) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3440925) (lf 1153002877594271752) (lf 1597587)) (node (lf 303139) (lf 1144008874291871788) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 109961363914776) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 7527136372163099492404) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3293511) (lf 6051207674188580175886) (lf 9597722763)) (node (lf 1417261) (lf 13422362659) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 7527136358968959959068) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 8265060184905422045248) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697043081) (lf 3228023) (lf 6789140491931134230550) (lf 114908697043081)) (node (lf 12148170899) (lf 83572547584016) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 105563719991326) (lf 7718215763) (lf 7718215763)) (node (lf 17248952557) (lf 1130481580922486792) (lf 17248952557) (lf 17248952557))) (node (node (lf 100615985504407) (lf 1144003925751349272) (lf 17181573200) (lf 100615985504407)) (node (lf 12953526455) (lf 16107307024) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 16107536428) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 16845946950) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 130851011411976) (lf 10000375941)) (node (lf 12148056197) (lf 1144009973803499566) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151800) (lf 9371900836136794882072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 117659824472116) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3375445) (lf 7305649321597894688782) (lf 86321394720907)) (node (lf 15906218125) (lf 954875284275494988) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710733) (lf 123155772080156) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 9371954901322555981888) (lf 7315742763) (lf 7315742763))) (node (node (lf 29138736029715) (lf 3383707) (lf 91270471270436) (lf 29138736029715)) (node (lf 99517816152213) (lf 6641539514444890226704) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916741) (lf 116558836432926) (lf 14295916741) (lf 14295916741)) (node (lf 7852679221) (lf 1130481581190922252) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7231952429390097743908) (lf 7896026205551489900678)) (node (lf 417835) (lf 7084261376612771282968) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 8264952088618760306734) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 2097403) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 7674737322161552801800) (lf 4765048839)) (node (lf 15503581351) (lf 1008913530995081268) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943859833552900) (lf 6641602571436743295004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 109963377180726) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3440993) (lf 129752305074196) (lf 1171471)) (node (lf 16040452263) (lf 1966243) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 7527046288075924013086) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 117661435084876) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657349) (lf 9664225296) (lf 129753513033766) (lf 86321931657349)) (node (lf 30239992635415) (lf 7527055287578597376016) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 8264925065921484406828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975162423) (lf 16845537300) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12416393365) (lf 918823944785068062) (lf 1153035864956862502) (lf 12416393365)) (node (lf 2056347) (lf 9371720692151699734552) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1080969475362652206) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 1130531062167699512) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 140754334580840) (lf 1138821)) (node (lf 990895282651873420) (lf 900814488306475052) (lf 1153049061109858372) (lf 990895282651873420)) (node (lf 1564735) (lf 7527091320773662916632) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 8265105211006091182126) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432583) (lf 3473729) (lf 134149814779916) (lf 84122371432583)) (node (lf 1908873) (lf 900827140743299136) (lf 1908873) (lf 1908873)) (node (lf 57729259987013) (lf 7527082315773431414812) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1080987068085829686) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898509) (lf 3162479) (lf 1153056754470141972) (lf 44531361898509)) (node (lf 1581201) (lf 131956429054048) (lf 1581201) (lf 1581201)) (node (lf 123709085556881) (lf 98966650126366) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374702) (lf 139653010145376) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47830836387863) (lf 918817891968114712) (lf 114362497499206) (lf 47830836387863)) (node (lf 35737953558581) (lf 7822284257551779889168) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761433) (lf 1080969475228434476) (lf 1761433) (lf 1761433)) (node (lf 2023669) (lf 11006148635) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 7305586267904576503816) (lf 1409359877)) (node (lf 1351843) (lf 900815587817930787) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 112160387203096) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 9371810779537410097204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 107761669537806) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 954873083104755784) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 1080969474154692636) (lf 128106595147913) (lf 128106595147913)) (node (lf 197919140266056) (lf 117660629778496) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1204243) (lf 3342711) (lf 9076536757075279380502) (lf 1204243)) (node (lf 8929043885775664726162) (lf 5829873768000938803216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1080969474288910366) (lf 14430150867) (lf 14430150867)) (node (lf 17248952529) (lf 16845438984) (lf 17248952529) (lf 17248952529))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 17181769832) (lf 118209782161559)) (node (lf 106115288703129) (lf 1080981567977472016) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 1080980470344876076) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 208914994790460) (lf 15570526312) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 6789149491433807593480) (lf 13221666949)) (node (lf 125906229502117) (lf 864790088998453300) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9371954879332323426328) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 7896161325630509187124) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3539285) (lf 1153035863346249742) (lf 86321394720901)) (node (lf 61026049810471) (lf 1008918479804039244) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 8265096193911231774748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 7896125307828606435400) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496389) (lf 3539327) (lf 114360215797796) (lf 15944596496389)) (node (lf 134702322458773) (lf 7526983229984559317008) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803989) (lf 139648580960286) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 1130531059214909452) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 131952335355932) (lf 1153022670682914852) (lf 31337759301653)) (node (lf 1548459) (lf 8264852997332330070040) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 7379517380278345973806) (lf 794717) (lf 794717)) (node (lf 17249067201) (lf 1130511269750145062) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 8560226073697495678984) (lf 13355786375)) (node (lf 127005875364007) (lf 1144013269854871604) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 94568469331996) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7822338321638029361206) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3539297) (lf 17181081620) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 17046683715) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 8264916051025648255006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 7896161338824648720460) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136316053) (lf 954870333050617872) (lf 17181229094) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 9371729694952907980816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 7379508371979579588652) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386258998) (lf 1130512368053829652) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 253979) (lf 13087522846) (lf 1153029269094957112) (lf 253979)) (node (lf 4362575917) (lf 7379481339386699038744) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 7896107279136445759534) (lf 8523620447) (lf 8523620447)) (node (lf 3318163) (lf 1130512371275055172) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 140754334695542) (lf 1138823)) (node (lf 10551960982613777399830) (lf 13087637548) (lf 1153035867104346182) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 9371765728147973521432) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1144046258425413678) (lf 17248821471) (lf 17248821471))) (node (node (lf 10268778629) (lf 3178821) (lf 7231862344203410636812) (lf 10268778629)) (node (lf 7181033515) (lf 12885450816) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 1080962877084827676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 109964048269376) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851340) (lf 3309935) (lf 107762206408726) (lf 1225023080250851340)) (node (lf 1080969475363537040) (lf 5756068777307456864272) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 132506252353681) (lf 7084369466302363254814) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363565) (lf 1080987070099095636) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832447049751) (lf 13087473688) (lf 134153707094086) (lf 47832447049751)) (node (lf 1405154423445291032) (lf 7822320286348798918672) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14295834777) (lf 7822338316140471222316) (lf 14295834777) (lf 14295834777)) (node (lf 2023609) (lf 12348489755) (lf 2023609) (lf 2023609)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 90169080578056) (lf 2483134469)) (node (lf 1351717) (lf 11678277678) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 9371864807339775852568) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 9371846808334429126708) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3375437) (lf 129751902421006) (lf 24740957888523)) (node (lf 11068532865973856059404) (lf 963880284506996808) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027399305) (lf 7822320292945868685340) (lf 14027399305) (lf 14027399305)) (node (lf 16175145189) (lf 7896161332227578953792) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3375485) (lf 1153022669743390742) (lf 10134659219)) (node (lf 64324987412517) (lf 6715317483540607893520) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 7896107270340352737310) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103080490516530) (lf 1130512367248523272) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 100615985488007) (lf 878297595318222876) (lf 135255903092846) (lf 100615985488007)) (node (lf 1581241) (lf 7379400274593406222360) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1080987067414741036) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 16375513115) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 7674674271766769500168) (lf 1543577607)) (node (lf 30239724199943) (lf 918833290969448500) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 6715326497336932417564) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 9371954894725486215220) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3490135) (lf 1153003977911222292) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 14228676692) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947084) (lf 1080981568782778396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 117661166649416) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190509573) (lf 711647910458277904) (lf 134151425392676) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 6420241635954756255760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1080981568916996126) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 1130484879860072462) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038683667218452) (lf 774708756708950046) (lf 9076680879959936892964) (lf 1261038683667218452)) (node (lf 1564843) (lf 6641602569237720039448) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 7896026214343152943150) (lf 6241820701) (lf 6241820701)) (node (lf 17248952545) (lf 1130533259983028262) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3178809) (lf 1153049057083326472) (lf 11208417415)) (node (lf 11208532105) (lf 900827140072210486) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 1080958479038251036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9371864823832450269238) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3260771) (lf 7674674278363839266836) (lf 87420906365067)) (node (lf 1581231) (lf 1008922871206674499) (lf 1581231) (lf 1581231)) (node (lf 8707854107422429315212) (lf 7084333437505344225310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 9371909871923351961676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 1144003925214478352) (lf 127555697705016) (lf 117110136283269)) (node (lf 135802102669463) (lf 98965710602256) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 1080962878158569516) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 1130537656821645332) (lf 16577880279) (lf 16577880279))) (node (node (lf 1302683) (lf 963877533244899358) (lf 8707800052675719594040) (lf 1302683)) (node (lf 4094074909) (lf 8264925054926368129048) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 8265060175009817395246) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 1130538759554515012) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1130538759688732742) (lf 155653)) (node (lf 10478164998020038606868) (lf 1144001175226966046) (lf 9076689904751377694788) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7527082313574408159256) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 123156980039726) (lf 14967038111) (lf 14967038111))) (node (node (lf 40133315338247) (lf 3473723) (lf 91268860657676) (lf 40133315338247)) (node (lf 15637733513) (lf 963870386754863158) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575462789314) (lf 7822203199355556839452) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 139650191573046) (lf 7047274567) (lf 7047274567))) (node (node (lf 6420178585566483398790) (lf 3260777) (lf 1153029266679037972) (lf 6420178585566483398790)) (node (lf 16174669969) (lf 1144030864524427348) (lf 16174669969) (lf 16174669969)) (node (lf 53331750395921) (lf 8264925058224903012382) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648386740300103782) (lf 123159530176596) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7822230220957683957892) (lf 810737553325326360) (lf 17181376568) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 100065222246416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 8264961094718503436332) (lf 15101255893) (lf 15101255893)) (node (lf 16577781943) (lf 1130504671606538262) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3490073) (lf 7305577260705321746440) (lf 1335435)) (node (lf 999903581552459918) (lf 1008913530458210348) (lf 9003074071839315427408) (lf 999903581552459918)) (node (lf 8523341871) (lf 8265006119719660945432) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 1080963978207084596) (lf 17248821457) (lf 17248821457))) (node (node (lf 1006739467) (lf 3162439) (lf 6051198666989325418510) (lf 1006739467)) (node (lf 11745452171) (lf 1008911876090257472) (lf 11745452171) (lf 11745452171)) (node (lf 12101424440460528091144) (lf 7822239228152575868956) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15503777959) (lf 112163071557696) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3309941) (lf 135249997512726) (lf 9731956873)) (node (lf 3691405331) (lf 6715299469142098378768) (lf 3691405331) (lf 3691405331)) (node (lf 8855446076609772716176) (lf 1080963976730689566) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194321) (lf 1144046261109768278) (lf 16175194321) (lf 16175194321))) (node (node (lf 100615582834835) (lf 131952335323160) (lf 130855843250256) (lf 100615582834835)) (node (lf 12416639157) (lf 116557896908816) (lf 12416639157) (lf 12416639157)) (node (lf 1008923978503880856) (lf 116559775957036) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2105529) (lf 16845930564) (lf 2105529) (lf 2105529)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 114358336749576) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 1008901984982138926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 139648178307096) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 1080976072835170356) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3178833) (lf 6125057700878335901710) (lf 42334217707533)) (node (lf 11611185293) (lf 954875276826345507) (lf 11611185293) (lf 11611185293)) (node (lf 1053954476615417994) (lf 9371864809538799108124) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908937) (lf 1080981571198697536) (lf 1908937) (lf 1908937))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 8560181045397803286550) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1080949682139791376) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 8265060166213724373022) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 1130537656016338952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 918823944650850332) (lf 7231871364596804927524) (lf 7895918115861830975622)) (node (lf 516147) (lf 9371648634557661675544) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 7379508373079091216430) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 16846340214) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 8560172030501967134728) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 963869287243235380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 8264852999531353325596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 8265006136212335362102) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582794) (lf 3318163) (lf 108861583835156) (lf 7527046286980976582794)) (node (lf 11745452175) (lf 15033720928) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 6641602572536254922782) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930162339885) (lf 8265096218100487585864) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339626131) (lf 900827137522073616) (lf 108862791794726) (lf 99516339626131)) (node (lf 31339772698647) (lf 1080958478232944656) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 95669054717996) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 1130485979774369812) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10268893333) (lf 819741998096760862) (lf 9076843009546522525732) (lf 10268893333)) (node (lf 2056371) (lf 7822194189957278826520) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 105564793733166) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 1130511270958104632) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 1130537660848177232) (lf 286739)) (node (lf 846763051944411276) (lf 810742495423397932) (lf 9076734940747651481668) (lf 846763051944411276)) (node (lf 12685058205) (lf 1080962876816392216) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 8265096203806836424750) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 114358605185036) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 1144014369366499382) (lf 15637717129) (lf 15637717129)) (node (lf 1035945575395639430) (lf 9371729701549977747484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 9371900852629469298742) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206245908614) (lf 3195245) (lf 1153035863748902932) (lf 783713206245908614)) (node (lf 12953428113) (lf 131955757334595) (lf 12953428113) (lf 12953428113)) (node (lf 132505178579145) (lf 7084360459103108497438) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 16107880534) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238247673875) (lf 900809545872900120) (lf 129755526299716) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 7379562399781945344016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843415) (lf 7822284272944942678060) (lf 1843415) (lf 1843415)) (node (lf 9372058511608756486326) (lf 1130537656955863062) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 82472499068936) (lf 7158066364012550996100)) (node (lf 319523) (lf 810743601377476654) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 7822320290746845429784) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 105565196386356) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3342663) (lf 90169483231246) (lf 13624254603)) (node (lf 59926403964965) (lf 13423108168) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 105563585773596) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919140266084) (lf 1080976073640476736) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 14026940557) (lf 3252619) (lf 7231862349700968775702) (lf 14026940557)) (node (lf 16308936883) (lf 7822104113566684741648) (lf 16308936883) (lf 16308936883)) (node (lf 5704933395) (lf 7822284265248361283614) (lf 5704933395) (lf 5704933395)) (node (lf 16175177937) (lf 1130484879457419272) (lf 16175177937) (lf 16175177937))) (node (node (lf 118208171548823) (lf 1143997876692082712) (lf 129757942218856) (lf 118208171548823)) (node (lf 12416639129) (lf 139647641436176) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 139649520484396) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 13959913552) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 134149546344456) (lf 11074117765)) (node (lf 15369412773) (lf 1144021519413788718) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 8265105198911463276568) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 123157382692916) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3391829) (lf 8560027918612425900046) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 963882476215304227) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 16107405340) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 1144046259633373248) (lf 7449960523) (lf 7449960523))) (node (node (lf 46730922074131) (lf 3408255) (lf 101166076067876) (lf 46730922074131)) (node (lf 134702322573477) (lf 6715326490739862650896) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916693) (lf 117658348077086) (lf 14295916693) (lf 14295916693)) (node (lf 64329148440629) (lf 1130484879725854732) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 7305739405685070168100) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 7379409281792660979736) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 1080962878292787246) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 1130504672546062372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 8560181037701221892104) (lf 9597689991)) (node (lf 12282290311) (lf 131953476263988) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 6715389547731715719196) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 7896107283534492270646) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 3473761) (lf 130851816718356) (lf 17043571204107)) (node (lf 16040452239) (lf 1966147) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 94568603549726) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 123158993305676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 13087408144) (lf 130853024677926) (lf 99516339658901)) (node (lf 65424633258023) (lf 95667175669776) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419007622332438) (lf 1080959579623637036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826975031351) (lf 1130493676355878932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416393353) (lf 918821190502998046) (lf 7305793459875714990136) (lf 12416393353)) (node (lf 9224227824150015983770) (lf 6641611576436974796824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008927826794610844) (lf 9371810776238875213870) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260675) (lf 1130533261190987832) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1130537662727225452) (lf 1204357)) (node (lf 8117414155484147122316) (lf 900827139401121836) (lf 8560226107782356140102) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 100065759117336) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 9371909855430677545006) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 10268778631) (lf 3506497) (lf 135249326424076) (lf 10268778631)) (node (lf 1044936279761125512) (lf 918839888039215168) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 98966515908636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 9371954895824997842998) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 3211631) (lf 90170020102166) (lf 44531361898505)) (node (lf 1974465) (lf 131956429316192) (lf 1974465) (lf 1974465)) (node (lf 132505178579089) (lf 8264952079822667284510) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788341934) (lf 17047617662) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47832447000599) (lf 918841536568459288) (lf 127556637229126) (lf 47832447000599)) (node (lf 31339772813337) (lf 1080969473349386256) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101239497) (lf 9371810775139363586092) (lf 15101239497) (lf 15101239497)) (node (lf 2105591) (lf 11007123492) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 7674521149379438624776) (lf 2483101701)) (node (lf 1368227) (lf 918829986595848227) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 7822338305145354944536) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 109963242962996) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3195211) (lf 108861181181966) (lf 1155085)) (node (lf 59926403915789) (lf 954873077803057219) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 9371810766343270563868) (lf 14027399365) (lf 14027399365)) (node (lf 197919140249672) (lf 123158187999296) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1543675923) (lf 3449251) (lf 7305658333195195957270) (lf 1543675923)) (node (lf 1482805) (lf 6346382602065745772560) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 9371810767442782191646) (lf 16309199059) (lf 16309199059)) (node (lf 9445818464107210014928) (lf 1130494775062216712) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100615985488019) (lf 774704902311346204) (lf 130857722298476) (lf 100615985488019)) (node (lf 12953526453) (lf 1144046256412147728) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 9371900847131911159852) (lf 1827037) (lf 1827037)) (node (lf 208914994659388) (lf 16846225512) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 7305658325498614562824) (lf 13221798021)) (node (lf 125906229436549) (lf 900818892459933748) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1144046256949018648) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9371900851529957670964) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3359063) (lf 82473304375316) (lf 112709673787525)) (node (lf 61026049810447) (lf 131955087138892) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 1080980469271134236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8265060189303468556360) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 98966985793588) (lf 127554355527716) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 86871082516496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 8265096195010743402526) (lf 16443416773) (lf 16443416773)) (node (lf 13724904574675183108148) (lf 1130533258238197772) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301641) (lf 131951864864796) (lf 7305793448880598712356) (lf 31337759301641)) (node (lf 1548443) (lf 1080950782188306456) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 7527091332868290822190) (lf 6510321693) (lf 6510321693)) (node (lf 141304358904033) (lf 1130512369261789222) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 9076734907762302648328) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 1144021519816441908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 7822194192156302082076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 7896125297933001785398) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 3162467) (lf 8560027921910960783380) (lf 25840603750411)) (node (lf 1433773) (lf 17047249022) (lf 1433773) (lf 1433773)) (node (lf 8117504253868195217548) (lf 1080958479172468766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218402152620) (lf 8265096220299510841420) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 963849490866397200) (lf 107764488110136) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7084360451406527102992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 7527082324569524437036) (lf 14967038151) (lf 14967038151)) (node (lf 13798700558169410289718) (lf 1130531059751780372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 221203) (lf 954852741804097566) (lf 7674737348549831868472) (lf 221203)) (node (lf 4362575901) (lf 7527055291976643887128) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 112161863598126) (lf 6510338079) (lf 6510338079)) (node (lf 3326211) (lf 1130517868833275972) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 76974940848136) (lf 1204359)) (node (lf 10551960982613777399822) (lf 954857689941966892) (lf 1153049061244076102) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7527136356769936703512) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 7084369478396991160372) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10268844169) (lf 3195205) (lf 7305649320498383061004) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 13087801408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 9371756723147742019612) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 7822320312737077985344) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851336) (lf 3482023) (lf 108861718052886) (lf 1225023080250851336)) (node (lf 1466419) (lf 5829855753602429288464) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 7379517371482252951582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175194349) (lf 9371954912317672259668) (lf 16175194349) (lf 16175194349))) (node (node (lf 84023517546408279848181778) (lf 954852741401444376) (lf 135253218738246) (lf 84023517546408279848181778)) (node (lf 1405158271937331224) (lf 1080973871395962896) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1745049) (lf 7896125292435443646508) (lf 1745049) (lf 1745049)) (node (lf 2105589) (lf 12349300792) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 91268592222216) (lf 4630618117)) (node (lf 29140078338053) (lf 13087653934) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 116558433779736) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 112162266251316) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3391821) (lf 130851414065166) (lf 15944059559941)) (node (lf 11611234469) (lf 131954818441288) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 112160655638556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908965) (lf 8265096213702441074752) (lf 1908965) (lf 1908965))) (node (node (lf 12013707411) (lf 3391869) (lf 7305793441184017317910) (lf 12013707411)) (node (lf 64324987412501) (lf 7084252365015470014480) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 1080973872335487006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1130517864806744072) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 810737553593761820) (lf 17181818990) (lf 118208171532423)) (node (lf 12953526425) (lf 7526974227183351070744) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 9371954890327439704108) (lf 1827027) (lf 1827027)) (node (lf 1720444884563640382) (lf 16375832692) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 8560117987306438590472) (lf 2617319431)) (node (lf 56628540203047) (lf 918833285130903604) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 7084261378811794538524) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1144046258828066868) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3359067) (lf 90169885884436) (lf 112710479093893)) (node (lf 11142328842320922066958) (lf 14362632278) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939107644646129676) (lf 1080987066340999196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 123158724870216) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801187861) (lf 774708755769425936) (lf 135250937036836) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 6715389541134645952528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 9371909846634584522782) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 16845488142) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667218440) (lf 783713201077731358) (lf 8560181053094384680996) (lf 1261038683667218440)) (node (lf 1564827) (lf 7084324427007554584600) (lf 1564827) (lf 1564827)) (node (lf 761933) (lf 8264961095818015064110) (lf 761933) (lf 761933)) (node (lf 17248952513) (lf 1130534359494672422) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3211577) (lf 78074720927756) (lf 13355901063)) (node (lf 1515687) (lf 12215148598) (lf 1515687) (lf 1515687)) (node (lf 8412670172895966150788) (lf 9371720694350722990108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 116560447045686) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 3309923) (lf 1153022669609173012) (lf 87420906365063)) (node (lf 1433745) (lf 1008922877850550356) (lf 1433745) (lf 1433745)) (node (lf 8707854109071898083468) (lf 7527055295275178770462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994217999302828) (lf 1080987069562224716) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6641530511650192507012) (lf 734172511369134104) (lf 129754720993336) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 7822230214356251344912) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 9371756731943835041836) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 1130538756333289492) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 1008893184392585246) (lf 1153035866164822072) (lf 1269907)) (node (lf 499765) (lf 1080959578281459736) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 1080976072432517166) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 140754334285892) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 140754334302278) (lf 155655)) (node (lf 10478164998020038606860) (lf 1144021518340046878) (lf 1153030369411907652) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 98966247473176) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 16107552814) (lf 17114587295) (lf 17114587295))) (node (node (lf 40133852274697) (lf 3506491) (lf 101164465455116) (lf 40133852274697)) (node (lf 1515685) (lf 963870381587324982) (lf 1515685) (lf 1515685)) (node (lf 963880284776317062) (lf 7895990175650529263644) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 7896161326730020814902) (lf 7047274535) (lf 7047274535))) (node (node (lf 711647915559436422) (lf 3309929) (lf 7674737328758622568468) (lf 711647915559436422)) (node (lf 1581229) (lf 1144030862041055299) (lf 1581229) (lf 1581229)) (node (lf 53331750363153) (lf 1080959578684112926) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648378493627318318) (lf 16107864148) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957885309060) (lf 810731500307120152) (lf 108864805060676) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 7822239221555506102288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 1080963977670213676) (lf 14430150857) (lf 14430150857)) (node (lf 16577650871) (lf 1130511268676403222) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 3375389) (lf 7674512142180183867400) (lf 1597579)) (node (lf 8191210140077751713934) (lf 131952939393068) (lf 1153051260938453072) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 1080969473886257176) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 9371765743541136310324) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885787659) (lf 3211591) (lf 1153002877996924942) (lf 2885787659)) (node (lf 15772016811) (lf 1144021520621748288) (lf 15772016811) (lf 15772016811)) (node (lf 12101532526851584983048) (lf 8264961085922410414108) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9076870068535266164902) (lf 7822338327135587500096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940559) (lf 3342709) (lf 17181098006) (lf 14026940559)) (node (lf 92487031301390908245950482) (lf 7084234350616960499728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9371765731446508404766) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1144046261780856928) (lf 16175177961) (lf 16175177961))) (node (node (lf 118207768879251) (lf 131951596429336) (lf 134154378182736) (lf 118207768879251)) (node (lf 12953526455) (lf 117657408552976) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 117659287601196) (lf 778333) (lf 778333)) (node (lf 1908921) (lf 13288128539) (lf 1908921) (lf 1908921)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 127552476479496) (lf 10000343173)) (node (lf 12148121765) (lf 1008901980485607470) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028280) (lf 8265096191712208519192) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 9371864822732938641460) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3211601) (lf 6789140487533087719438) (lf 24740957888517)) (node (lf 15906218149) (lf 954875282128011340) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 116558702215196) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 9371909865326282195008) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3539325) (lf 8560226081394077073430) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9371648630159615164432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200348022960848916) (lf 1080976071358775326) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 1130538755527983112) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 918820090991370268) (lf 7305658340891777351716) (lf 7896026205551489900690)) (node (lf 516139) (lf 6420178589958019465240) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 7527082325669036064814) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 2097179) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 9076680864566774104072) (lf 2617434119)) (node (lf 12282355879) (lf 1008905283517022260) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 1080950782456741916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1080969475899523126) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3375457) (lf 114359142055956) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 15033172035) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 6715389548831227346974) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1080980472223924296) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 9663963152) (lf 114360350015526) (lf 117108525670547)) (node (lf 65424767508519) (lf 9371720687753653223440) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 7822203208151649861676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975260727) (lf 9932333076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10268893321) (lf 864780749256523806) (lf 7231952430489609371686) (lf 10268893321)) (node (lf 1400987) (lf 8264916047727113371672) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 7822284274044454305838) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 1130512370469748792) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 1130537662458789992) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 819749701120606252) (lf 1153035866970128452) (lf 990878240020267148)) (node (lf 12684992669) (lf 9371756720948718764056) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 1080980470479093806) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205143287027277830) (lf 3408193) (lf 127552744914956) (lf 9740205143287027277830)) (node (lf 1515657) (lf 1144021519950659638) (lf 1515657) (lf 1515657)) (node (lf 1646665) (lf 6715425576528734748700) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1080981570527608886) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 3244397) (lf 1153049057888632852) (lf 1187857)) (node (lf 16174817453) (lf 1144031964036055126) (lf 16174817453) (lf 16174817453)) (node (lf 114912724066449) (lf 7379508364282998194206) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374758) (lf 139652339056726) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47830433718291) (lf 900803493190197272) (lf 135253084520516) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 7527136352371890192400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255833) (lf 7896071249239915102252) (lf 15101255833) (lf 15101255833)) (node (lf 17249001717) (lf 1130538756467507222) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1089541) (lf 3490077) (lf 6124994647185017716744) (lf 1089541)) (node (lf 352291) (lf 819750793317302307) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 1080973871932833816) (lf 17114341567) (lf 17114341567)) (node (lf 876611) (lf 8265006135112823734324) (lf 876611) (lf 876611))) (node (node (lf 11476787339) (lf 3375433) (lf 91268994875406) (lf 11476787339)) (node (lf 59926403964941) (lf 13422362691) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399367) (lf 7822284264148849655836) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059760200) (lf 9371864829330008408128) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14026940553) (lf 3277175) (lf 7305649325995941199894) (lf 14026940553)) (node (lf 12282388627) (lf 1080947483116503056) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 7896071241543333707806) (lf 5839151123) (lf 5839151123)) (node (lf 17248952553) (lf 1130485978969063432) (lf 17248952553) (lf 17248952553))) (node (node (lf 100615582834823) (lf 1144021517937393688) (lf 134155988795496) (lf 100615582834823)) (node (lf 1515703) (lf 1080980468465827856) (lf 1515703) (lf 1515703)) (node (lf 778323) (lf 7896161321232462676012) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 16846028880) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 135249057988616) (lf 13221601413)) (node (lf 15369281669) (lf 819754099167117364) (lf 15369281669) (lf 15369281669)) (node (lf 581699) (lf 1080981568514342936) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 16107601972) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3424597) (lf 9002749776382260445198) (lf 95118293049483)) (node (lf 1433647) (lf 1008918473160097827) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 139648446742556) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 112163608428616) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 3441023) (lf 107763145932836) (lf 29139004465171)) (node (lf 103916265447573) (lf 7084261372214724771856) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 123155906297886) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 1130494775330652172) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 954852741669879836) (lf 8560118002699601379364) (lf 1253401)) (node (lf 1564861) (lf 7526983234382605828120) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 9371756733043346669614) (lf 6510321749) (lf 6510321749)) (node (lf 17249067249) (lf 1130537657895387172) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 9076689871766028861448) (lf 10134560903)) (node (lf 15503646887) (lf 131953475477556) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 7084324429206577840156) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1080973873946099766) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 3490145) (lf 134150351650836) (lf 17043571204103)) (node (lf 131403384971431) (lf 1966275) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 7822194193255813709854) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 16107798604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525703317) (lf 954852740864573456) (lf 134151559610406) (lf 117108525703317)) (node (lf 65424633258007) (lf 7822203192758487072784) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134471) (lf 9371729710346070769708) (lf 14430134471) (lf 14430134471)) (node (lf 13798732086116386390102) (lf 1130494775867523092) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 828746454143238280) (lf 10940039198) (lf 7674728341350577111096) (lf 828746454143238280)) (node (lf 1548349) (lf 6715398552731947221016) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 109962840309806) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 1130537659237564472) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3358995) (lf 1130537662861443182) (lf 1335429)) (node (lf 1302559) (lf 11544059948) (lf 8707800060372300988486) (lf 1302559)) (node (lf 4362592303) (lf 8264961083723387158552) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 1080987067548958766) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13490004103) (lf 3522881) (lf 17181016076) (lf 13490004103)) (node (lf 1400875) (lf 12885426211) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7822230220953321111580) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1144046258962284598) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3244399) (lf 91269531746326) (lf 44531361882121)) (node (lf 1974417) (lf 1144037459110920259) (lf 1974417) (lf 1974417)) (node (lf 132506252353737) (lf 1080962877219045406) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 1080981572540874836) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650327059) (lf 10939990040) (lf 129755660517446) (lf 30238650327059)) (node (lf 35737953558553) (lf 9371810759746200797200) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843413) (lf 109962706092076) (lf 1843413) (lf 1843413)) (node (lf 17249001657) (lf 16845668388) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8559964864919107715080) (lf 4630585349)) (node (lf 1400995) (lf 918829992434565166) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 7896125281440327368728) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 7822320306140008218676) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3244363) (lf 114358739402766) (lf 15944059559947)) (node (lf 11068316684945203691532) (lf 954873085252239432) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638012101) (lf 7527172387765978988572) (lf 15638012101) (lf 15638012101)) (node (lf 1908967) (lf 16107700288) (lf 1908967) (lf 1908967))) (node (node (lf 3422724115) (lf 3187075) (lf 7305739397988488773654) (lf 3422724115)) (node (lf 31339638579237) (lf 6420169578360718196752) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 109961766567966) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1130504670667014152) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 878296495806578716) (lf 134156257230956) (lf 118208171532435)) (node (lf 1515701) (lf 6420169582758764707864) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 8265105209906579554348) (lf 1810643) (lf 1810643)) (node (lf 208914457788476) (lf 15838961772) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1105927) (lf 3326251) (lf 7231952413996934955016) (lf 1105927)) (node (lf 8412526040113556504708) (lf 900818886352986164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 6346391615862070296604) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1080981570393391156) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 3408215) (lf 7674521155976508391444) (lf 95118293082253)) (node (lf 61026049777679) (lf 1144026466477916236) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 9371900838335818137628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1080976074177347656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 1335363) (lf 129753378816036) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1080950781651435536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 1080980469405351966) (lf 14295802005) (lf 14295802005)) (node (lf 16443662549) (lf 1130537656284774412) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 1144003926019784732) (lf 8560172045895129923620) (lf 31337759285257)) (node (lf 2056381) (lf 9371657641756916432920) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 100067235512366) (lf 6241820749) (lf 6241820749)) (node (lf 141304358904001) (lf 1130517866820010022) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 1153035862943596552) (lf 11208351879)) (node (lf 1368229) (lf 864791188510081078) (lf 1368229) (lf 1368229)) (node (lf 7822338331541218279556) (lf 7895981168451274506268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 8265060179407863906358) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 3195235) (lf 9002758786880050085908) (lf 9961376916589078724614)) (node (lf 11745468561) (lf 963886879429279828) (lf 11745468561) (lf 11745468561)) (node (lf 8707800064226900869260) (lf 9371720695450234617886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 9371900864724097204300) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 1008913528579162128) (lf 108863999754296) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7379508356586416799760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 98967589650476) (lf 14967038103) (lf 14967038103)) (node (lf 13798732086115580952630) (lf 1130533258775068692) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 221195) (lf 954849988058832926) (lf 8560181064089500958776) (lf 221195)) (node (lf 532541) (lf 95667712540696) (lf 532541) (lf 532541)) (node (lf 8523604055) (lf 7822338317239982850094) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1130531062973005892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 78074452492296) (lf 1335431)) (node (lf 855771350710796430) (lf 954857684640227372) (lf 8707908152260916215888) (lf 855771350710796430)) (node (lf 4228309023) (lf 105563317338136) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 7527091336166825705524) (lf 15101305041) (lf 15101305041))) (node (node (lf 13490069641) (lf 3260741) (lf 8560027917512914272268) (lf 13490069641)) (node (lf 11745468587) (lf 954868679756480547) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 7084369465202851627036) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7896107289032050409536) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250834952) (lf 3539315) (lf 114359276273686) (lf 1225023080250834952)) (node (lf 3691421747) (lf 6346364587667236257808) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 7527091324072197799966) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192074449) (lf 1144046260975550548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 17181491270) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 112159850332176) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843401) (lf 8265060173910305767468) (lf 1843401) (lf 1843401)) (node (lf 2007273) (lf 16845832248) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 101164197019656) (lf 2483200005)) (node (lf 55528894341157) (lf 954858784151683107) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 117657945423896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 7822338320538517733428) (lf 1925351) (lf 1925351))) (node (node (lf 24740152582149) (lf 3440973) (lf 134149948997646) (lf 24740152582149)) (node (lf 11611234445) (lf 1144024269602144328) (lf 11611234445) (lf 11611234445)) (node (lf 12175328511995280900106) (lf 7822338307344378200092) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145161) (lf 1080980471687053376) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161191059) (lf 3416479) (lf 7674728322658879438870) (lf 14161191059)) (node (lf 31339638464533) (lf 7526974222785304559632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 112160789856286) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1130531058946473992) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 819744752848519196) (lf 135256305746036) (lf 118209782210711)) (node (lf 1515673) (lf 85772107743256) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 1144046258291195948) (lf 1827019) (lf 1827019)) (node (lf 1720444884563509310) (lf 16846323828) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 1153022668803866632) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 12080930868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 7526983236581629083676) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 7527136373262611120182) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3391835) (lf 91269397528596) (lf 112711552966797)) (node (lf 11142328850567594852366) (lf 14362001475) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114897932) (lf 9371954881531346681884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564993069) (lf 16107765832) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83418980840614172431630340) (lf 810737552788455440) (lf 17181212708) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7084324422609508073488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1080987066475216926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 1130494775464869902) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683667202056) (lf 810737553727979550) (lf 8707908128071660404772) (lf 1261038683667202056)) (node (lf 2056383) (lf 7379472332187444281368) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1080963977804431406) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 1130537658029604902) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3277113) (lf 6051171644292049518604) (lf 13356032135)) (node (lf 1368201) (lf 13087719478) (lf 1368201) (lf 1368201)) (node (lf 47833655336967) (lf 7084333436405832597532) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892455) (lf 117659958689846) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3342691) (lf 7305793440084505690132) (lf 96217938927759)) (node (lf 1974447) (lf 131955623100451) (lf 1974447) (lf 1974447)) (node (lf 1712209) (lf 95668115193886) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 9371954907919625748556) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 702645109250031640) (lf 130854232637496) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 1080962876279521296) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 7084369473998944649260) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783975) (lf 10403102742) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 131951998820382) (lf 1153049060304551992) (lf 1269899)) (node (lf 4094009373) (lf 9371729699350954491928) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 9371864819434403758126) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 1130517868967493702) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286727) (lf 3326217) (lf 1130533262801600592) (lf 286727)) (node (lf 85837127663780156267462668) (lf 783720904101576748) (lf 8560226106682844512324) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 7896017195049270280216) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621446814) (lf 139649654702126) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 9739988966106397196292) (lf 3522875) (lf 107761535320076) (lf 9739988966106397196292)) (node (lf 1351817) (lf 131953610481718) (lf 1351817) (lf 1351817)) (node (lf 1035937878814244998) (lf 8264925057125391384604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 8265096208204882935862) (lf 7986864231) (lf 7986864231))) (node (node (lf 783705509597364358) (lf 3342697) (lf 8560181044298291658772) (lf 783705509597364358)) (node (lf 1417361) (lf 1144030866671910996) (lf 1417361) (lf 1417361)) (node (lf 1513262256791060552) (lf 9371729702649489375262) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735787) (lf 139652204838996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 819738699561877528) (lf 114362363281476) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1080963975791165456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 9371765739143089799212) (lf 1761493) (lf 1761493)) (node (lf 135805995245751) (lf 1130512368188047382) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335443) (lf 3391773) (lf 8559955857719852957704) (lf 1335443)) (node (lf 1335331) (lf 131954482970668) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 9371810764144247308312) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 7379562419573154644020) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 3227975) (lf 82472901722126) (lf 5033287691)) (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 9371765730346996776988) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 7896125303430559924288) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 3211639) (lf 6125057705276382412822) (lf 9731940489)) (node (lf 12282405043) (lf 7526956208386795044880) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 7527136360068471586846) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 1130480481410842632) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 87421443301511) (lf 131954482806808) (lf 135253889826896) (lf 87421443301511)) (node (lf 106115288719513) (lf 123154966773776) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 123156845821996) (lf 761939) (lf 761939)) (node (lf 1153056760913526968) (lf 13288824902) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 129751499767816) (lf 13221568645)) (node (lf 15369347237) (lf 1008913530592428078) (lf 15369347237) (lf 15369347237)) (node (lf 175926223011896) (lf 1080980469002698776) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 116560312827956) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3277139) (lf 7231862345302922264590) (lf 42334217805837)) (node (lf 12684992653) (lf 954875276826345539) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710789) (lf 117658213859356) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 1080987068756918336) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944596496403) (lf 3359103) (lf 1153035863883120662) (lf 15944596496403)) (node (lf 101716973740181) (lf 6346391609265000529936) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879316) (lf 9371864810638310735902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679253) (lf 140754333794312) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 8560036937906308562980) (lf 7896026202252887867526)) (node (lf 516123) (lf 6641539518842936737816) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 98967723868206) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 2097307) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 1153029265873731592) (lf 4764917767)) (node (lf 11745419399) (lf 1008905279020490804) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115941660810297348) (lf 9371657643955939688476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 9371810780636921724982) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 3408225) (lf 127553281785876) (lf 7527046286980976582788)) (node (lf 11745419407) (lf 15033983072) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 7084324430306089467934) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 116561923440716) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136283283) (lf 10939924496) (lf 127554489745446) (lf 117110136283283)) (node (lf 65424767508503) (lf 7084333429808762830864) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 7895990184446622285868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975162455) (lf 10403086356) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10268876937) (lf 900806791725080606) (lf 8560118003799113007142) (lf 10268876937)) (node (lf 2056363) (lf 1080958478769815576) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 8265006131814288850990) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 1044936275599491099) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1130538761970434152) (lf 1106053)) (node (lf 990895282651873428) (lf 864785697394393132) (lf 9076843027138708570180) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 7084369463003828371480) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193520556818524) (lf 9371900848231422787630) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9740205143287027277828) (lf 3440961) (lf 129751768203276) (lf 9740205143287027277828)) (node (lf 1908921) (lf 900825489529700416) (lf 1908921) (lf 1908921)) (node (lf 44535120453701) (lf 7379508363183486566428) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 9371909859828724056118) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 3342701) (lf 9076897043945958047764) (lf 9346855575561)) (node (lf 16174653585) (lf 1144031966183538774) (lf 16174653585) (lf 16174653585)) (node (lf 132506252353741) (lf 7527082316872943042590) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 16107962464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650343447) (lf 918823944382414872) (lf 17181474884) (lf 30238650343447)) (node (lf 1515577) (lf 105562780467216) (lf 1515577) (lf 1515577)) (node (lf 1761481) (lf 8265006130714777223212) (lf 1761481) (lf 1761481)) (node (lf 16577896681) (lf 140754333909014) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 872488965) (lf 3522845) (lf 7231799291609604079624) (lf 872488965)) (node (lf 417827) (lf 819750800632234030) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 9371846792941266337816) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 1080969475765305396) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3457353) (lf 101164599672846) (lf 13624270987)) (node (lf 33538124849165) (lf 13423370312) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 8265006121918684200988) (lf 13490512009) (lf 13490512009)) (node (lf 1621353597059760200) (lf 116561118134336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936828446616682632) (lf 3309943) (lf 8560027923010472411158) (lf 936828446616682632)) (node (lf 16308953267) (lf 9371630615761105649680) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 8265006123018195828766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175145169) (lf 10402988040) (lf 16175145169) (lf 16175145169))) (node (node (lf 118207768879239) (lf 734173611149213724) (lf 135255500439656) (lf 118207768879239)) (node (lf 12416639129) (lf 9371900831738748370960) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 8265096202707324796972) (lf 778315) (lf 778315)) (node (lf 208914994790492) (lf 15570108443) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 17180983304) (lf 11074183301)) (node (lf 99517413499013) (lf 819754092724666420) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1080987066072563736) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 139650057355316) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3473749) (lf 1153022669206519822) (lf 112710479093899)) (node (lf 25841409253391) (lf 1008918473160097859) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 7896161312436369653788) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 7822338331533634011208) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 3506559) (lf 108862657576996) (lf 46731190509587)) (node (lf 103915996881045) (lf 7379409277394614468624) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804037) (lf 16107421726) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 1130512367516958732) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 963859940924637212) (lf 9076626836764408348708) (lf 13745439023113)) (node (lf 1548467) (lf 86871619387416) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 7084369475098456277038) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 1130504672680280102) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 1153030365385375752) (lf 11208302727)) (node (lf 100617059360903) (lf 1144013272338382900) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 7527046286976412385308) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 112162400469046) (lf 16443613413) (lf 16443613413))) (node (node (lf 25839664226311) (lf 3514795) (lf 135249863294996) (lf 25839664226311)) (node (lf 131403384971407) (lf 17046986878) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 7895981169550786134046) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 139651667968076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 954842291477438480) (lf 135251071254566) (lf 99516071190661)) (node (lf 65424633159703) (lf 1080959577744588816) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 7084360466799689891884) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386390070) (lf 1130504671472320532) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 237595) (lf 10603749406) (lf 8560172056890246201400) (lf 237595)) (node (lf 4362575925) (lf 7084333434206809341976) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 7822320302841473335342) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 1130538758749208632) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 1130538762775740532) (lf 1597573)) (node (lf 10551816850382935736334) (lf 11543273516) (lf 9076734941847163109446) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 1080963976328036376) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 9371954891426951331886) (lf 15101321425) (lf 15101321425))) (node (node (lf 84122371432581) (lf 3547567) (lf 6125057699778824273932) (lf 84122371432581)) (node (lf 3154485291) (lf 12886237248) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 8264952078723155656732) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 7527172407557188288576) (lf 15638257831) (lf 15638257831))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 101165136543766) (lf 1224988445433233416)) (node (lf 16174817425) (lf 139654083887171) (lf 16174817425) (lf 16174817425)) (node (lf 132505178546321) (lf 9371756724247253647390) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 9371909876321398472788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371475) (lf 10201096216) (lf 130855172161606) (lf 47830836371475)) (node (lf 35737953542169) (lf 109960827043856) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745097) (lf 112161729380396) (lf 1745097) (lf 1745097)) (node (lf 2023657) (lf 16845684774) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1153003977105915912) (lf 1409392645)) (node (lf 1466531) (lf 11677319203) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1080976070956122136) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 1080973873811882036) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582155) (lf 3293515) (lf 127552879132686) (lf 24740152582155)) (node (lf 11068532865973856059428) (lf 963880277192015939) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490495625) (lf 109961632350236) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 139650862661696) (lf 16175145189) (lf 16175145189))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 7674674279463350894614) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 6641530507245635469328) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 7822320294045380313118) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 1130511267736879112) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782145171) (lf 783715955829489692) (lf 135255768875116) (lf 118209782145171)) (node (lf 12416622745) (lf 6715317487938654404632) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 9371909854331165917228) (lf 1810635) (lf 1810635)) (node (lf 1711431637323710524) (lf 16846258284) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 7305739390291907379208) (lf 1006706695)) (node (lf 1368103) (lf 900827139937992756) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 6420178592157042720796) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1080987067951611956) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 3424599) (lf 9002686729286012026900) (lf 112710479126669)) (node (lf 11142112669538808283150) (lf 14227767363) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 8265105201110486532124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 116561655005256) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 734170311808974864) (lf 130852890460196) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9371657637358869921808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 9371900839435329765406) (lf 16443416725) (lf 16443416725)) (node (lf 16443662517) (lf 1130538755796418572) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261021641035644936) (lf 1144021518205829148) (lf 9002893903664964468772) (lf 1261021641035644936)) (node (lf 1564851) (lf 6420241640352802766872) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 7822239238048180518958) (lf 761941) (lf 761941)) (node (lf 141304358772929) (lf 1130531060959739942) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 9076842994153359736840) (lf 13355835527)) (node (lf 12416508069) (lf 900819985864613942) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 8264916049926136627228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1080976072969388086) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448974183116652550) (lf 3228003) (lf 1153012774004375572) (lf 9961448974183116652550)) (node (lf 16174669997) (lf 1008922875703066708) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898132620) (lf 6715398556030482104350) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 8265105227498765598796) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 131952335257616) (lf 114361557975096) (lf 117110136348821)) (node (lf 101717107859607) (lf 7527082309176361648144) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650887) (lf 8264952087519248678956) (lf 16577650887) (lf 16577650887)) (node (lf 17114783987) (lf 1130534358286712852) (lf 17114783987) (lf 17114783987))) (node (node (lf 1286299) (lf 963859941058854942) (lf 8560226100085774745656) (lf 1286299)) (node (lf 4094074925) (lf 7822203197156533583896) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 7896125293534955274286) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 1130533261996294212) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 81372987424776) (lf 1597575)) (node (lf 999886538786652302) (lf 1008900885470511148) (lf 9076843033735778336848) (lf 999886538786652302)) (node (lf 8523341879) (lf 7822284261949826400280) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 100067638165556) (lf 17248821469) (lf 17248821469))) (node (node (lf 13490135177) (lf 3293509) (lf 8707800028486463782924) (lf 13490135177)) (node (lf 11611234443) (lf 954868685058244672) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 7527091322972686172188) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1080973874617188416) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3195253) (lf 127553416003606) (lf 79724190736521)) (node (lf 3557187603) (lf 6420151563962208682000) (lf 3557187603) (lf 3557187603)) (node (lf 1080987069898653840) (lf 100066161770526) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 141303419363537) (lf 1080987070233313366) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546408279848181766) (lf 1008889885857701912) (lf 127557308317776) (lf 84023517546408279848181766)) (node (lf 12416639157) (lf 7822338300747308433424) (lf 12416639157) (lf 12416639157)) (node (lf 1843353) (lf 1080976072298299436) (lf 1843353) (lf 1843353)) (node (lf 2007225) (lf 13153894427) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 107761266884616) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 954870335063883822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 123155503644696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 7896125296833490157620) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3457357) (lf 135249460641806) (lf 24740957921293)) (node (lf 15906218155) (lf 13690830915) (lf 15906218155) (lf 15906218155)) (node (lf 15772262603) (lf 7896125283639350624284) (lf 15772262603) (lf 15772262603)) (node (lf 1974505) (lf 9371900858127027437632) (lf 1974505) (lf 1974505))) (node (node (lf 12013723795) (lf 3441021) (lf 8560172038198548529174) (lf 12013723795)) (node (lf 64325255864357) (lf 85771570872336) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 7822338308443889827870) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1130533257969762312) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 864780749122306076) (lf 17181868148) (lf 118209782145159)) (node (lf 516157) (lf 8264843990133075312664) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 6715425586424339398702) (lf 2056415) (lf 2056415)) (node (lf 1720444884026638398) (lf 16509747227) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 7305793433487435923464) (lf 1543626759)) (node (lf 10847144912193109418018) (lf 12080144436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 55531042086981) (lf 86871887822876) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 105565330604086) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 101165002326036) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 14362894422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724082885) (lf 1144046257217454108) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 139651399532616) (lf 7315693645) (lf 7315693645))) (node (node (lf 86321931657363) (lf 864770297587589136) (lf 101166210285606) (lf 86321931657363)) (node (lf 1499191) (lf 94567664025616) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9371954882630858309662) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 1130517865209397262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 810734798842003486) (lf 8781695104366632828964) (lf 84122774184073)) (node (lf 1466539) (lf 7527046284777389129752) (lf 1466539) (lf 1466539)) (node (lf 761885) (lf 9371765740242601426990) (lf 761885) (lf 761885)) (node (lf 141303419248833) (lf 1130538757541249062) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122313) (lf 3359035) (lf 81373255860236) (lf 1122313)) (node (lf 1908903) (lf 954863187500105782) (lf 1908903) (lf 1908903)) (node (lf 12027736542807803314182) (lf 7527055294175667142684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 123157516910646) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3178857) (lf 7674728321559367811092) (lf 96217938911371)) (node (lf 12953444497) (lf 131955623100483) (lf 12953444497) (lf 12953444497)) (node (lf 53331750395977) (lf 7822203200455068467230) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324271) (lf 1144046260438679628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957885309074) (lf 711652308504789016) (lf 134152767569976) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 9371756716550672252944) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 100067101294636) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 16845553686) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286173) (lf 131951999082526) (lf 7674737355146901635140) (lf 1286173)) (node (lf 499757) (lf 6715425574329711493144) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 116559910174766) (lf 15101321375) (lf 15101321375)) (node (lf 3383707) (lf 1130531063107223622) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p33805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2224483532f8d5e4cb647f8935114611fa11fc22900720acc11f532b82720602994c0a9020d4c9e0548102a64b02a4070526b83f249ac2e4531d82ca4c72991c23326431a84139531f820e0a7c05482ca910f0f2c44b888692670dd44a68873926621ca98ec5e7088908460fb82108a6714cc3a1491f926e247a98dc235053e00aa982c05d26094c661b28262a62f007432753158d2211fe226847ea627113403484809243245c4905311864e0faa987c05102f94c36119869d0c9d4c2e0a085710a7520fe41f9309926e200a983c71311fd230e97688c2a60b113423f80892607228c49a8800a603128424a8f38a5ff3fb419e8f78a5fb150c97dc93f119b24cc46652f988a612dc97bc04708f14bd632787ab0e7e1722979c3cb1116252443f493b882a10fa3fbc93b0fee4bc6473860e8f630fd43d847af8ba21eba977c44b08c94bb649a88a2a5d708a411f52e980da0282971c7ab25c54b9e225865709361192972c70f053a0faa971c73b0b914b8619e8659007a090243cc399109224d443c52df827205f296ec221087210d438840e78c0a10e43e440e381c60044073524f8862493a96dd2c90c1d4b663d486010f121f1a96bc1f1083a063c10c52d5885a1ea43bb87d10f8d4b4e20a92baa5a30ffc37287b4a59f0fd42e885ef259b1844964c4430b5323b44778892844307e411044dd8bfa4b2226bc4d70b521372965c5cd0c154b263d487d7258f10b43e452bd8ad206163fc883482ff05fc0098184a2d7014423a51638da2130a43ec0ab09c203821bbc07b06ed20863d487770f8e16ec3a147ed8c221f9e3df8697928e23921cdc93310410dde22a857f0d3e122a041c4370f9500263358472800f016402d805d00ae04340418081022a1a5c00491912166446c8b182e706ee19f4003410b8cb208fa003c27f2326001c000827504f6453c8ba865902150dde02a827f232608cc003800104f609cc8ba82750702453c8cd86590d02042e357890112061f9c3f6883f10fa08fc1cd82a9056610ec8ca872b06310026086805900b6015c02a845500123df4853911505ce1a8c085848b252e180c21882208013115408a810d00b6015c02a8009257a42d48b283770d464b1c94b437786ee42b4175916a86ef0ba417390ba80130454041805b00ae01540038001257a42d48b282e704fe4a5c8cf837704ea19fc8bb91510cb20024357918712021f9c41f824106660cf419f90e5234a04e4028855b03c60602963c10b037a122a962c4330f894b0e2f284f6a5830c9c1c252bf80a2060295dc3f5088521ee959887aa57324d447f52a98272071a3e5c7a90f95465e48b887c8d2f016402d805700aa0d7c34b92bb214e445417392968d2f0d7c08a808300b6017402b8055000e00048c890b322c60b9c11982730c6618f433e869d0d2e09d48cb9193229e196400486af255224043f3883f047e0aa415992b923294af602a8846a5774aec02d8055022a4594423c455108d4aee1af811500ae015494b92bb05ce42d295dc6a300aa12b495552b989ce1cac37a44eb8ce213ac23952b78e561472491d2b70d5d244649a89108fe31fc449152b7a566240295ac67900a611da959c937107d211e2bc84ad0909002633f8657000e000400486af0186241c11f87f58fea211a958c02b016307f405852af88aa1212955c455090d4a8622a92aa8e7b0d2c33b873d0ebd1ff641d86110ffa23c2418d2a110614ab63d482730d3a1a843e552ab8d46121a954d185252e4582953c23304e54a9609c81c0a45f178c91752a3881a083a950c94911c94a7e0ba81650055083e2f3820ea53b1a7c94dc45509154a669468610a51307dc944529784661a8c13940098cfe0022943c1f7250d22760ae889d1033245c40c490d9256243294ac5e109e521be3fe886ea52724dc44d529191ca234e4a488d2a51f209c4734859927a2162946d24111cd236646989491271235e47788d88ff31fe446b528b91b223bc43b52898bd24a1e2038210a50b227c4718844a46317a491847c58f521f12004c0090002195c23292838d5e4a0644d8937120149fe36686f290db21b4499893ea4fb18fc322870ca4f7202c4a15279928e24e293bc38d07be0bc293ac0db042149ce11a823707d549c626085c88fff1ffc4388374a4a7104c929526f911a209e49e88269023497421f47fb912604643fd8810a4db0404111526b82820882435c345111a24f4435526988ae11642e452678a4e15a2932c32724c70a7420483eaa4c307bc2ef8202a4bf05140ec525da482223292dc40b24b305ac22252578422083420581809ba310542098dd0a4ab0b741e48374a4a70c741ba52518bbe1eca927c1f903520882926c67508f1492e41e8713926a2122388c7110c7a1c4a084c1090032042a924c95111e710fc44ac7fd11291f963f288f30c61218e48d886290bf252442f5247827200aa922c1f90445490e1248292a48324f449d523f911648f64a48830a477253c41cc8ef1071251e4a48946a4730f3c1c252378c6223fc49a88f2a46b110c919c9471292222a918c1f701ba48be2068210a45b1054915c3f303de110c05f8893040a202e3fd882c888f209c49e880a841f07dc0b6820e888b07dc10743bf888e0efc222522983de174c1f982028c2b07c42f984170431184e30a85a50c25489e1ca84130889) (ReplayFast.packedGroup 6 0x23e60fb925688cb112c23248f78d0a4e92171c68905c521e602d887891df0ffc9a048ed84664ab2471c4532779207e1b2881e91c3016c9cb48df889a4d72114c0692719042e114810a840707bc101421783e2085a10dc1f1043523762f49274848708a4121424184520902102c1ef0409081e0f78206840307bc10044638896118a234c44b08d1236e1c89252843307c410c425d84560972240c44d09010986115826084bf08ac12f4897886a49b241dc897107520be44b882e9027225c40948c191de23b2444c8ef1181208e4778822902b222440a47f391121fca433c8e310cd1fbe47187ee9153238c45448bf923622fa457c91b115d203e48d880e910724f44414853927a214a3f5c93d0fd522ee49e88ba910b25244424137929204da438c94910e114be48b852e902f245c40b48c7922e24b225ec92b0979220649b8880864b24dc1924869926a21a23f1c9350fc51ce648e87388c6323f431848b791f618c245ac8f90c6122ce47b86308b6323842d848b191be16c2442c8db0b61220e46e85b08a5f231c29744bd916a12f2440c8b3097921a645884bc90cf22dc25e43cb910a0f2a42ac8830795214e44083ca864b219c192481790d20c9214dc8530535205642a829a826f205409b47eb902e04da006c7eb00191fa63f4800c8fc71f8c00647ef8fde00323f9c7f300194e1e32286f2a6e707dc9c3533780d24dca243c455090d09ce11982728cbf08c499b45338f5614ca11fc65f047d4c2e22c930aa62b01a498a516388ae458a8b5c45322d54b1e3d492c6908f01ec42344eb88a613aa004c453001148be0fb922e828707ec0a147438f561d0a153c235054d1f0e3d487c28f8f1ea43e347c98f521f22261c4570985082e0fb820a841b07dc106421383ee084a12ac23104a911d6229847488f7114c23d46d58f5a1b52244c45509110cc611b83308a77116429d421f83f2087a112c1f9044908760fc821ca4a31004928447788a611da239c45308e54dee34f937a857f08d415f52d988664b62073c7a901cd4a5e03e9296a56b114c95a53bd89d211da9ddc3df07b20e129dcc1a100554ede07c802aa76b195c131c68504564e8c131448588aa157c242448b88aa122a9d9c02101bd4ec634d92aaa6d71a049d1935ea5734dac23f48498d06212495c933aa4cb10bc93253af827e071a416c82d079623bc44248a386660602428c88910a12126115844d1092228c131848106be157c0e353ad898213da232c03b018611929d5c1c70042041a041c60101054ea60578106a74f1a64366864e8fdb17c43f653a5a6324e8e98386aea743195c341932e8df717a437d534f8d3e4d3a9cfc54311ce232e49e88caa73b08cc149539ba4de10f22acd2e30b92050429d454d8ab21532233c44b08cd4e0e11582628d9f08ac3429382857f1b3c15f53718d0611fa171c22b05c60b549b85399821e0222990c07904660e04990533181561722403c80726621ab22a5c54b0b914dee22a807b0afe122247ac7050c62244c49b88f4a6a301949a8481f80b61a3c9bd400b8d0e1b143b98927126224dc44488f5103e18c4005819ca72f07541a08878921724dc48553958cc215043a9487986ca21e498c49159256245225ac66b096924964288753111224929c9c7d3272317f431244b58aaa12d243fc94910fe0f2a9c7c6450e1d4e361b19372a717079c02280a0a6f74c6439a877326f621429c4c785071111e62298478a70f179c10653858c6a1c3a40dc93510354e0e1b18262913f22a444f8772868f0d341a383eaa6eb01749ba808aa63308ac98c53818d8a1b9a9bfc2cd020d4da69b488a889db13b427185c885c71a2423f42bf85c60afc05682a6a6fb1ddc327537b911224c2497c93711ea18c244fc8e3125d1fc63f8889e89171e1424553798456016c98cc68f2631023e36686f4811b0234000808ea6ef112c01a8466a6eb201c44488ab26294aa6366870e83c3078495444b588a612d2984c8271065226e15283ea8eeb4c2444d47718eea18a43b844b580a212d29b9c22b0d22098a25ac4b508f14dc6454936904c14dbe21c936d8c0a0882483c90710a14d4e1b1834110f24d4a163c55502f90af616382bd07d54dae94988a4a6d3238c42753678b7a13c29b2c2c909de03822bac6530d5d15c62ba85710b914d8e97688fea5ef115425592f6a54301f495053618cea154c97c524d88a64932001c059033a000c045535f86de4d4a483c889120e1aaa9aec68d0ac61202402d33b00ba2414045838b91c620121c4c38907ae0e2a9adc043023e4c92970c22925c14d4e1159352a6b308ac1b28263260e1ac29abc70f0e2a1f343e34809925620229aac00f03854d4e342806504c5120e22a8482a6a308ac09981d106c6098c0ce884d103b245c40e448780ee121a1aec24902f20d661ae83cf06b14d3e2bb8482a69b18c43b688f5126e249a9a5c3f507fe35ba0e4c5b90b6610cc3e341c58392006c0e252c58f024b129a4d1bf22ba0d0c8785347a03e412c1a19038a68b105c2f992daa68704e40bd46fb8042033c92b46f78df618d437b53418bb6030c96886e505724cfe4a0885b9236216a99ec20d0272495a99dc6830d5d4ce614b82dca66f19e412a454d8a9a1722111c3d3079a17fc111509f8186427a139c431086a09ca99ac42f07054cce09c81c2a663)) (q (ReplayFast.packedGroup 6 0x4da41fb829727e54fd6045800701194fce342805b26d24e0c18e841b10ab0b744318854a7e31a149f7c6590d594fb62fe87c6a7d701dc9d84e6b8a8239aa9f4c03510094f9e33c84b311c54f9648293e38d0a1aba9f0c55f09054e3e31f938ea7bf12a423c536b8cf24daa27dc66509f54f763019244a7b723542b253d9809a11d2889c4a922254f5e32a93d58062075440248a1805e22829e9c67900a611ea9e8c0ab22c52286044838b11414f3e34184990066196499753c9854e0faa9dbc6d3054d4ed601a808aa733172409e853aa71b00bc02b9398a6ff15e4254891ca6d7014c23c535b805e19fc08a932f900e02222b6c5730ada1722974c1cf01154ae62aa916aa53b19fc997528380a24f22471c04d11c549d619f9274a4fb199497752758cc60902344c689005e045498246d5897e1b52936c327070d21ee43d8398a3c71a2c13051e1824a041a8efc1e525d1477694192eea3b701ac08f80a9224d476603283632705475e2bc93c6a3ab01a4342865709224cba8e9c8cd116147260208491239209028e7d1c512014736193842f070d472e0d28142a3934acc480933a9143241431347f591421fd412051c7a5c2196449151c5a56609028e1c363276944be0b5912d881644ae2f48444a253010432c86ad12024a4c95992ef25d61314154935a91470bac08344fb8082119c120853d114513d627a85b709f51fa63899127266e00843f451278d2201a4389937f04c143ce09c93b7266543369c690caa19310c41c345518d064cb22a5c5510a95023e04790aaa18f216c42a50c58c1e220c47350a982724afa496c32706a50a96152864e8fc7079c85446b18ab611ea047c08f0d620a0c8a946b18fc6018c358848d12591f8e3f1914ea187132c97350a98a7a05f284ec43307d5426e0c78e7ca13349f43c548a7904e48a2404c3d104211b3e03286ce885310a4224408f8d621b0c8a9808f051a1ac4246880921864314032836304c6195432b90cd26c2431a404c08f0d62452425b8809051a472432b8685012a1234357936b11fe473c9769315253a472a404c05f091a1b3c1b1884f11524c5425793b523a5023e04790aa88c723fc07ad2ed2629023e358848d011e44bc89380f5225a4c5497688ff091a189a07ac28d012a1234255929d2251023e14686b1012a027c246915101ea1f8c231880923b6471c8e691d500c64c541719359114a477c1af83652526071c8f1813921e600fc04785410f224782404c809238a470c03193a090134ae440491cb23924c5497688ff26b9202603088092632229c8a75097887234e63029244914f4c5497688ff0d5e195432b91d70f224762404c84f0e2622a447f931526ba474a231c4b70d6104c61af8262811f118c23384c5099619448ee82c90e36023a07ac6b1012a027c24691510fc6202425b88a701ea471489591c281eb08ac07a81310896474a453d09b212e426498a865725da23fc99d41318146018495c80f523a600ec0984809a3b6471c84e80f580c2028c088931526b2229c1af8809038a085407a47e3895e1ac2098d0cb11321c4c3f1938302621fa61af81c68d631fa4358926d24ea42a23f4c7e9050649d4358926d0fd234e486453cd82ce050a9a0c6550d5d432e01d9340a19301bc48e912d00c6432a854cd39215139ae33084669a7343246144d1b9a3634e40c78e6a9a37064c0c88d1aa1933b640c981911cd2432469a53c1832612029dec8ff0e264e0a889c55508f11fa69e3926d24ea0a3488940f78fd203da936c29124d94e962de8624a5731a1434891da8d634f1c358927504fa07ac889d14f2226452c8519148a4a7101c222513188560872865c92d225d4326218821ca1470d8c9ac507d8652050a358d1510d624ae25d8ce0103323752555cb8703322ec2358c6b100864f0493648ab865a050a358d27522a2494c0f381eb25724f1c358907d218e42a485190c5219222ac865879d219a0d641a085410b3638d2554c5e9041922ae03391308d6342048a8927524a6079c95c93a5278e453488980a300761334225805f1db22aa45558b97155e025c04886b11a6a065c8a787e30fe6226445593bca5734f1c8a7848f22991fa640487e8a26300ec9a08683257144ae341806300764ae49a05129a25e44a48959131224e195c03088f6a563195c47b46b3875e0e22358c21f0b764ac2313c6b30c4e1ac29e1c5ff043d494e8a893a52786494a9e5c65504c54f262ad924ca78f01c495753c580e2246a9e1d26d008e4f06335859b08f14ac610e821f07ae0f642de814325614cf63028224a4db454499e807124d94efe26080b0a4ef10bc93b53bda5de189c23f53a5a1560444840538da5024d7293ad27527194e5e9ae8657007e24049498466a71b0a348a5533da67a45429b4c68504c14d7632b86aca4eb45441489274a6b34c549b49336a68313349735275a4ea01b499ed2af24d94ab67368c2d072638da93ad2752156454c8a78063125b1a0c496527580da4dec48e90ab22a645248ad806111f91aee35d87970f3a1d0c327526da2a612548a75257819200aa929c09b172d2526218893d8bfe491249bc5e30816084249ac5e3041924b623f92ed11fe1ac240cc819001924ae48a8704923b1a8c244491b8d2a122248bc5d30c1d1566934855891fb1a149ac48058932201247dc1f72679) (ReplayFast.packedGroup 6 0x20561168814897b113c25e4881889e2202433c44f10cd21a62278868a6a707449a954c187fa5302aa2c5f92a89502620f9408aa2b1004a8a527d808249f2a6dc07b29b550f62eb943c9cd700fc735545187fe5142a01c40d2805503e2f3940ea2270144889537f80f64dfa9a7c455269d237e03388deaaa310ac49e48dd83ee237244bc1f9112d4e9e203820e8d6319d4358491d80fa247232fc0530cbd4b1e21692c7274e1f1aaa7c42b294d53062ee94c0aa9b1774220926f2981552e222821101524a7aaa4c1750425537e193817729bd551e44a92d2aa8b10943de54238802177c41392410406508c92855438bae05542008202aa83099499a54098bea5022a9fc5fd08661f1aa9ec3f10879526e23985e9293554ee2ec9212aa7317e491e894704320d9c3de55118bba5442a9bc5f10c1d54d606a9466aa671f54963553181ae5212a97c431064e06a41d0952d8f020e1aa95c5ef122d54a638595278f9a039a95ed2bd043154961b5887eaa47086c829811a82bb102c1074037814600dc0ae55218bee064410c551f8bfe1f7c312551d8c1e1a5e34b87bcaa37181421c87c6aa3316a43085517835210c41c155158bbe0812991c07526451536028854d2865544e2f48210aa23030410247c5886e1c2c3e2537d8efa4df2a87c4390c0a039c3e3870926f94cf621c933caa1b0f2420995090879542e2098297087a0f2ca84c36105ad2016019865910094da602d936889f74a4c95984fa8d630144358446780821994233550780da04e40ef81c6aa0b0d0c12054dd8ce25372a81c069253954061428356a9ff4e8c13054fd86c6098a58cc66516311fd633280410fe92c660208b1885c701a417147f59cd60d0c3fa5317808219949755285803e4c5a58cd2ef250a4baa40dc81b1642055459b481b82b6055c58c419d907a206c0ce54fb8cae4f8aa7cc8ff268153de32b92eea9ab129ca6a44e7894e139c95a54f58e3653d2163c051058d1fc63f89394a9eb1a7417492a897630b545d88cfca9e705f41ad54e383f607f4a71455b8d321c3a0c1c55b030520fe41f92e088ff124c23f54f185d60422a77c1d301191a2e34590cd89364332a76c5f9043553ae2ef84010f6953a691f8440a9cf145c084535b894219649ad54e590b6224240cc1551bfd0b1e0fd81f7058d1a2624b868882bb20640ae54e38c7218ec01554e189221a0c9ae548f82ae523aa6fc3a306ad52c602794b0a9bb12cc273855308e54f3e02e93ce83070d440c154d58ce25352a6dc1fb03f215e40e154d98d021abaa6bc671096653562738476a9a718f437c54cda99a08faa68c4ad2761533e268849f25dd5336422838b27e9532e2f99496a993027436084baa98f105c22054c58216530e95989010d55530606382048dd31ba4376864ea97f174440887b4a97b104c1b894bb888252e6439888ea96f174ca0854b5836a06ec01554b38be207bc2e98882a9630d44a4446e388a6115c27846dd8dc61b7491b54af8862180c0de82209d8b17bc2f88ec4a95b174c90954ab886206a410e54a98c0606ac10f54a78c0606ac11054a5886206e410e54a38ba6484ca50d28f0c1d527e2e99213251e1842a4ec81311e1526e33a928308f2526606d8212a92f086ca4ac8310c1d484e1fe80bf0409481e2f885f31a6541c690390710926484aa49c48f093a415aa48c26b0711523e2eb87510f6e4beca465237a46e1ab22b7c56f0b9152362938546a91705ac1ac548387e2520aa44c67704a9521e3bf86010f8d52160b69372a8cf102ca3352d18b9e4a649685483852e0ae2a40c26507111f4e3e987c98e161f22a3fc02b0c92130aa36c78928d91f2621b87c8a8fb178c92d494d929a1ef2a3dd2330f7951e606b820ca8ef10b43eb946ea8eb217c16b5473852e23baa38c3bb28a951be20183b10891511e9bd891d070924fea23893ea8db06c41c3546b884a17e43df546981660ad2a33c16b0415508e0a29422a8cb04f4a31c73f0a754e463eb9390a8c30ecc224545f8f021f1a432c83910c951762019132a8b71f6ca0b54598a1e17849c95457828a082aa2ac4070891202e42e880b040d514e06b9288a8a31b942ed87b6a89f176c968544d8ea221b2a25c7cd28931c2c962434587860d12a23c8cd0a8d51161379334a8871fbc45b46eb8dde1bac327544188321ef2a1fc511280950f61fd87510f6515a646b8568a87709141a95439864e0d5aa1bc5bd09ed50d692e87b2a86719c423c543184d60e0aa17d25d0f694a2e945837490db0fec43687b2a85b178c2225429881a50a2a15c535028550a62f19402a84f05ac1ab5425848a0d52a11c74506ad508606a820aa83f05141ac417182e20d5a43ac86310e95076460860aa1331a6484c541b8bfe493aa0cd33f056d505e21383a90891501e21a9406a82b10943de923b0435504e34f8482a823054c101486d90da0d12a07c177088950364668542a817178c92954098ed61ef2a03c0fd1279235e46b894ea80b130c2e444d9928222fc26c540381aa0842a00c18727ff1d841c353fd8bc64a1a9fdc5e304214fe603d92aea267109c1d38448a0a7203c41b502da266414c03480672059414e899905300ca40c2899c05900b6017489953c589624f1243dd275067e21ea923c073248d04ee09d8330a7ef1964019880310024acc389810b0482))) (q (q (ReplayFast.packedGroup 6 0x209caed436983e2085c14b836928e957be63b82d92bde3bee8978efaabdf31dca8555db9b72556c66d550bab0a0fd4a36d5f9088531de0868c772a1655f4086950b064e51b4ade840907ea110c445888d247a4904a11959f02d6509caf795d8ab3f57c4643558381ba567a63bd5db2be656141fa844318ee560aaf9c16b2afa561420483f50886222c446923d248257bc3d987452b4d560eac283f52b06110aaedc2d91c2a10e4302810d2b7e576c9698c77828a0fd4446882718ed576e08684390c0a56fc9699583911a49041fa95a92b4d554ead3814518ef498466442d99c060b64aa9832728da31dc969555388660c9c0d4952ca2fb105416f955325a50b66aed95852b0645f437e810d0c0a10e4adf8e7f1c060fd4af98da719922094413829703de217c43f888d05b20d8421e55f9911a209caf95583ab06576e08695daab0745f40869582ab131d6c1ac517dabbe45f263bd5f91115287e1fa841528ea4b4c63b888b111a177c42f88272482508cac482d704061ecc3da83d11b3a05143a286d70daa0d641258a1eabf7508c44655df8f9a4b12a85c409064e577a8bed5272afa0c248be950b1cfd51a61a985e9047251a4109550bab0a0fd4221950b2a4e56141fa888b111a48f492095fb1a06086c2f685a50f960f5caec9426abf7222c91e87cd0f86353430095f6aa17549cafd8e030efe0fd46a681f12bee20dc41c88632a16369aafcd23d2bf157eea939585111648f43bf95fb1a0655fc70855fb8efe222c91e95272bf33534afbd56d1e1145f6184917d1bb6360c65285df2459543635f8732a2fb0c24a93958507ea45f4221888b111a48f44138c63043617b43e687c2a2fb380cac2917d0efe543441295f2abeb556c6da550d87ea48f442f95f12a1a07bc43f829719e255b46da517dab0a0fd4445888d247a217c4138c6303e2085cab6917d06c60b5c3bf82971b6945f64388761215e45f499182d122be0da61b4887e98c733c4aad8c62abe7369caad8cc8abe3318cab68cd6abdf172c2d285db0426086c06e8d42921f177c3da48158d92205448786e6abdb223444581ef28460dce18d887e85a30f241688372abd7108410d55e9a4821ed2af3d24500964c92af2d12f1d51578e0fd832924c557862ef84012bba080aad7c1012b5d52660b99498aadb03c4210956cabbf10cc3d481f92a2e06a41f5933d053e01d408355dda4f64942ac8c5a12b21573e084957d215d56feaeb9466ab0710e430295cf2b055646adf8f111e1e5644aedd57d2bab04243e690c0ab233c4472595911e1e56fcae495d4abb31d143d94a1f943e193c14b8a46abaf49140548910ab071c243838409087218140fc92451222560c05486eeabab1f349d546ef88121bbc12882caaba718149275475882a4b4c14b947511155676ace8832aba30facae7d2452b9b02b448855cb82c605cc01555c988660c9c35e87cd10424b143c095a325b21c1c384951b070a0e1c2d09285261a00a40e155c7a4de110aae2d23f0885570e23584f4ab8348fc10d55bf85fa3c3aadec415082e340aaddd4b5044134e6260891091db23b403a8d38a70b18cc9c255b984ae36e470a8415052e4b4caa982d8ab6f1d143ae8a2394461ecaadad51b0f024eaa1f2d42319910a961ef83d107ca0a92ad9c267012a0a4aad8c3df07a20d52ad7c0ff005556b60b0802aa4d7088493581c696270c9c58955ab8326445a195c32b0e85288e2eb8f028fe31fc47354a1f943e288c3274b1384ca0e12411c823112511b6125846c96232c44589864e9df73becab38db890430cac3ab8820ab531d143ae87b324a2175c66855a7848a0d62041c77f01055696194802aab471d6c3d355a185ae0da410b540f8816503c37d8910ab3f17a4109559d904e556aacdc40b0bd249cc934864f06561cfc1f595930b9156660598212ab2f1d141ad559582c600aaac9c4bf09820a9aac7c4452b1e0842152d273054a0faaac2c4152b0956461da8e4aab1f0124070558d842211140249324ab1749bc1df5589a482209ca27951118ed561e35e8732ab0b104c6ed55838f52181421c9245122249cc01280ad0c9e0cac1f5558181e2086aabfc199042d5566aac835aaafb380c0788d4caaf753a496b49118442491403981068e071b1447f89110e0555e6026847aa757181421c951b044249143bf8073275555de01081c6aaeb147c8d4557380d64cf2ab8c60508721f2aaa5c5e72a9522263728888aadf104c408556d8bee086aab5c0f12ad3063c10b556787ea513c4778945078a2254221556588620faaab1c85b29055586205940eaabf06642fb8218aabb02cc1084f21830e095c9c48f20aab7177c909446d88da19ea138c64f0f0609c41c2555987be0b2aaabc349059555563a3892e8f071dec3c1864e9113030c15c485d91122172aa9c85f1115432619390c8aa07102c22254cd892a540a2bac6850ae952fe1fa94bea8ff115ca3f529d807253328e4c4952539199633291c8a74312449d046fb80221beaa6fc75d29bd526e33a949aa4cf17bc93354d98caa5362a82c6632a0911fe02e847ea8db10cca36548f87f6523aa0ac5f92829509e2059426a8230fe4a0853f5805e4fd2a12c4092849228e09288a2a6cb01349b2413783e604da297c4510a5d1fae0f987ea902f08bc40b4325845e0c9214dc22d0535) (ReplayFast.packedGroup 6 0x50d407887bb052e102c35f85470bd257942fc9581106620dc920880f10c60b743db86fd0dae1ccc27e952302320214061950929ce3b4a3dbc297267e1edaaf2d33f1df9542605982b32c7e082a2a3c35f2c52116ca2195610e8a102c086844504220514a5880b3021203c485b90ab0cb2542441b88cf2b02086c78d85a50b5a151aa84c80f10c6045c16b8081010a098a3ddcd8f1b760fd4aee923f0f7550d66118be518a20fc4b1095dca64f379c6b48e171c164a961f895dd0bae50d2779d44308b602946f38d8f052e4cfcaf241cba886102caf983132886102cb0f8d5d0396116ca21840b062636e470a84492c3e58a4213956b01e20a5c0f881cd021a0ffc748818f2a1242bc88b8073264e4a9410541cb8626313c086845b2886102cb0f816b226644bca33946f07ae0d4c124828701c2006401081ca879720e41e547b79de6175c1ff87b690af0ffc15c885710b648f44a0821b0b4a1edaac9d59307d555aeac0956b1d255926ac08f10ac8f0a5c99f8eeaac7f52c48555053a0a6045ab1ec8ed0525510e66485df2886380c916962cabbb10642215443abba3aca12cc25b04b2510a168c41b128e21c4168887eabbb58f420195dd08b60c4cb1f832706aa0d5c11c814508024984415885b1b7202fcb22c2970569590e3e887eaac7f58f418984032bba58fcb1656418636509ea1382b4ac7f0a5c05f83fd03de556c412882b10b60ad411c8e9106aa106c1b9563d86263852affc42d2bfd58ee21696398fa251bab1bd25d088558d692e9250abdb0c9caf6563388564912aeed5dd19914cfe1ff9451267e2222aeed62d0e8a5772b18c603037a0892b17c41b08463a4a77dd23d1df656047494f1faab6209491e956d1e3d58b622d8da6ac5736e4b148d5d19b6556c412923d2b023c92432d2592b02095c43255ddabba556aa84c833106e214c4319508888f02fc22356298842108c6af486590ca0b5ab13c1ef1059072e0f6859103954af629385f72579588e2ec9622ac4b17641f9962382aa080ab10d23f2b01587e2158448a4b317e42128327070a583c3b0818724b158762de80cd0161586e2009510ac3304248535617832240aab0ac40124c11de63a28354865714dc3bc87570655584e8b883652305584691e8216a0d31244834560f864e0e0aab9c06d2ae5565e2009596ac1b08840399244ac1710240b980d90415582649c89472811581e994821cac0b010c05056038022040ab00c06b265157fe3e88448abfb14ec2e44447aa2a111c08b523b8bee1094a04819924750d261a483eaa63f4aa498f424f8812093c0b98352abf30c9c3c08384aaa7554cafac06d038d57ce2168448abe3004c0e355d18c0a5742a18c1b928610a6614c87e48fd71e04a8d445b86123c3a0c5c45b0a89052e0c5814b0fd557be3c295ed837a0e1aaedc18f06e957660c38220ab9f17e496b55bf8bb6133c3da52378eca1da491b548b864e579c93287ab291556a62098395088156661da9182ab2f498492881452b2d55f6175808291db181421c88ecaaa70ca409c8352977f0efc22183f3177e0e54652550f86520d5292ac60501ce546c11092450dfa1d840c380e924a9542e1fa87b299e30434084957d21811eee67895811ad10b4616887baa9170c9c932842f0f5a09c2a36c75b04960d62a34c0e70e0e543aa1bc24906a5509e11c8354a8034e6ca8853b987b20b2a77dc0f12b4131de08695ce98c70fcca8840a5876e02921b4c4390c0a56fa052c0a506d231dc77d40a5a7720c9c1b48c77014a0fd413295412a2e061c0d88d5d082e110c445888d247a209c10c85f718c54ee61b48c7707ea3a44209946ca4b3551491dd23b0431335eaa29401043131de17e80a498c757d466b4a1f846e56923c3c41918ed1a8693d951486d30bcc05242d98b6650da052c10d014a0c641fa82d90832110c446924108120da4a3392590586172caec948a86d30b641fa84190886223492095a9104e554a16cc2d91e21029616c8369014a0c9c1fa93b90832110c44688272a160fd420c8443111a490442c888b247a0c9c08695810d42102c0b594272bb60d4c3a28cf104721ecc14b82b50b965662350c41907ea110c445923d2b0222344138c6307ea1064221888b128e0c9c21895170352095c11983870ec21a843de87bb0bda17d437e822501d251d46da8787143d4ee61fa8e171b764b4cab38297111a3bf441388592772102c0b59468814b0da41938409014a05aca1d43e58b96496a052c2d907ea0f9470b8c87083202921f2c3e506d10a863d682a107d5579e20482510eb60d521f2c41508120c9c1fa844307ca2232ad0c1f1247a217cad0887e86d30c24ac283f50886223441383692a1735a4ab3955b1bf244bc6434369ab0a0c241fa8443111a490416c810d2a16576cabe958507ea110c445923d06d253b46a6436987ea110c445923d1d2636ec1b48d5eabb7102c897946724b216cc2e587b30e8a509ca4583d72bcd56062fc9580aa170c24a8553b99b76556c66e4c7792722514a9c88f2902b069c9dc40a58886177c20482a9111a57b441392412a2a544492887b5014a196c40a42d985b231dcaf7832708661ea41fa95d32b7a110c445888d247a216492095db03ee102c0b5942707d60d4c3a2829504721ecc2e585a5042602cc6ae82b5043603c46b455db911a)) (q (ReplayFast.packedGroup 6 0x353473f841d281d1eee3dd83131d653576aad8825247a0bbc6d78d5d062634bc21987810f9a521c3e295f71bcd357675984330fa2521c6ae82f91c05357678f8d5c9b5f3acc17783130f7758ac70a82f91d8d0f263dd882885df4eec17783c91991360e14b841505ae214c12b831b2a2d24ce3e687ea8793029472584011b5e4d0c6c180bf2ab620ac42d944d2a5250d4ac283c9072224cc14b8ddaa89b36bc9a1944d1b07360c1c88d8ea89b1004aad8827111a3accaee83911d2550d673195651bcd4d0e6d784012c4222349a1951508020efcadb8e62a687548c05f95911b0536be6d787cd26854f2620095d0a68758849a14f25865a55026d7c7eb1e4a36bc9a1c88d05fa100475995dd25a6385a792cf25075a10c4052840f03f255cc41789451f9249441a0833f21e24574027817b26860954010832d0c6a55049e44f25875a460a6d7c8272ab656542cd8dae85df4eec1778cc89d230bac18c42efaa7a3c94adc82ef1d8e3a44209831d289a166ca1a55b99d8e0e4474842ef88023b1c748953d072256449379572815b0bbc0564f2588620eb4af881a91e4a18143c087cb29020e2476386fd2b713c962008f251d8e57744469621904e556c6d355f19d8e54f4ab98827111a0efcaf7c397189d5796412882b10fe216c1e453bb86263c3a1e4c3c9066a0ad2499c3ff03de20b4aad4533883e1dac499940885c30cbc3aa853285bf0b849dd42db85be0f1416d55c38a16570aae8c827248249841a09250ab9f11bc33d54bba976236aadbc827111a564475955738bbe55caacdc34324a156561fc85d902b6080aa1acdaf1d7650d4aad544d8bbe056ca26559188261102ab9d4112ab62f92aafc41d2abd55ae4138202aacb0c7414b83ff2ab6106cb13555d80d6041aa9ec0a51cad54e63ac864eaa47363c05f8caeaa1b055480f5501aa020d6aa84d4992be20382a76c00f02f9539e1ab804f06a9526600c800f01c1517e2fc8425043151162129538a8871094a765437a86e425a2e1c5e509f2170c2ae40a59e1e0bf4052543785d6039aa1ad26f2a7950c617e87e0a84f110491f95cea83f0a8c06793bea82b1d14a0f540faabe3c229dbc14504254c9e0dc9444a54b19bc3794f9982e6094c1ac4f21a4921efa77dc6730de53bce193875b0eae09c244dc7ad11353aa631e86f29b7306e40d9802a9a8710741b9436d883e17e4aa2836d0431340e024804b06b133c6a61824099af10e4aeb4a47801e041a052c3b5014902b605693b691df55cc05048658bd2102ca4c4837881605cca1b445b87e2110a052c10d106e116c052831890c720d43ddc39b03b1072eab0840b03ee17a489788dd0df61eea052c0a50fa2072a41bc0a50f9a072a052c0a51e1d1eeeaca95028f6f1d140a2948c814b3c443dd8e032c5a291c14b88ef07fe510c20581f7021a20dc19384311d663bac05292d30bd2503c44682110b7e216492080b307d656dc3db4857886257ba41bce032c5a291ca21956108460a5c47783ff08163acc7758f031cfe029496985e90bae30fc4468211072a49040598f990f661d1442b47bb8396116c3dd87e11b72380c41b84271e4a20dc14b962910ca357241bce912c523c941ff82971aba07c40789581282a20cc41b885310c60dac16b47bba886116c5238cd7014a56f43dd8cf11c060a5c19383f1088622349208859111648f4ab38d0301e25604ab694751e42085a681d5610816354c6a185d70bd21ecc10887450166509a678d5bd07e2110c445923d19e20a5c77d8d4c99e3340c70b8bf92b9e376a66bceb3148f1f6c0e5486581e2219235cc5f9084a48f44a38cd68397072c78742dd8866517a0e5c1cb1d52029416e87a90f72116ca21840b03ee0ccc0868cf10c0a10e4073951b0e0e1c24b168ef311da564452385e92b361ae412582932ae652640504a47821a56445234ef383ee102c3d48439064e5742769c3530cee0d5a523c71b021a146c73f8c3f1dd60e5437291f90a023b6a511c43107090b767888a2305ba116c0e5810d06323aa4052842325a6460c4458947148e30fa754c1cb1d65291e1ca8e7f0d7e1e9c3b087850f7a17d47844a4380f6071a511cf1105ba510c22d81cb14861d141ff95611d66577444692411445290e3a28d8f07ea4b4c44692410f66175cab08dae85bb0b7422d81cb2886102c0fb8de71486291c6b480a517f2559c6fc85e92ac2460c37d88dd088a0e540b18ddb00560c9c6afc43128611ede15a82392b61151e193956485bb116c0e59443021a1edcb1487bb052e151c6af82dd0631357e2058d2f1abe0ffcaee95671f8a22346a188570bd2557242bc8592c82214a16ec45b03961edcb1494430f7603c42059649247a0b7444580b3018608442f48efd1d520ffcaee42dd852e20cc41b8859101e218c08c82dd09fa1bf4a8686d707fe0ae21e5c3cb2b01151e22d81cb021a151c18c47b788b6072ca21810d1bce35a46818e1707e256f4aee85f9111655844a3932706321afc3de87450ec21e9a2a3c1cb0e8a510c22d9561264e58a43dd85471a5e357c9528d528a8f116c0e5874528863bccab093272c521eec14b80f1286a151cab58837101e218c16e86fd0f6e17a4b2347b788b61d14ab0932701e258a43dd829708160844059811909fa543436b88568a8f116c0e587451de6510cab093272c52) (q (ReplayFast.packedGroup 6 0x407685a907b022a4072a4ac5f3292a0862abbc0c3017e317284ec7a9064e4272ab2c06529f95526204804d00a25562a9cc415289952f631f853aa97701cc03a960ea973102c0fb9497a4e656941f5546d8e8a51361fa96372a15509e06b9512a81f0e54a5f53af8be6105c418c6111062086a9d5c42129954d662da8142a63f17cc20b9496a5eb021428284a2a4c317bc2b2525d803255da924cbdb289e306a3aac5e72805085e21081f1042d0de63aa953886e35304937845a859f07e41bc8224842f48f4438887f042e0b3c1b851e7835a09bc1c44523883a148a8f2c5e7042145f620395f29dc70cec771864ea18f01acb0180a08ce7197c12a867309e10de61bc83eaa0a30ed4a364855852e2152792c0d902d2082a705c4390fd6521c0e3437d85961d021bcc37d1c150786a8d84072c3e10e4302822106f2583484b80e703ee1ea470583eb015a0af4105948703c1291e0088a469e3f004400781049dc74a1401281029d8f008c0824e0b827e1d063a08330988b17a40b48c449bb7068c7924d39a4925022657c3f5072250f4652d25d127505c63ae8170992f180cadd4043808607b2103c1ef1e3e431c1034c87881a560a63bd43d1e05313e2f3840d01b25522625c4232b01311606d820c98470fd43da4bf98d3e4bd25e8c5bd1a712efe280811c933f055ca464873810a4d62291c83510e6148a487c29707ee214a291c31d0726576a19cc4b927150bbe1d6954085b71c4435242d18b1e148a15bc85910a60ce415b4299872e562ca08414d989e053214ac8db072252e4ac8419b8756545a0a6d565014a066c64b8c87195e0534969888b111a48f492082952b3d05360a6819b2aca0a6416887cd0336336a168d51b0ec218146578c87082a029464b83ed079a1fac65295d91c15066e0528e4b2aca066c177814d05a257c4ade83ed077a267a168c3ed05b6243cade8bbf1116223491e8827188a0b442ef95e50b0e2f44aaf8c4a921f0b6cade83ad088622349e48c7685b7379c6118d2f0bbe243ca08419b814a392c14c819b0f9a0a6430282db249e0bbc0a683ed2aca0ef47639585133f110c446882724824f241608861a296566c93042db833605341e683cf2aca0a6416d87cd2aca2184ac28bbf111a209c4cf48619846177ca07941085b71f3484b80e90f020eb4ab883850dfa095c16d942722fa0e5c5fc42db9bce0b6ca1393c910c1066e17780a50612395c0a683ed079a559414c810d1d66181411081870f8e1d843f595851c16376c9d5819b11193b0625f855a9c170e44a5d4295a87a0a52668c7592b9d243e0528e2d2bde3aec412923d2ada161c760433b8046007408142cb8042006c083414d85de0c240a68cda852b161c668414d85de0c240528e57080207bc0a682ef2be256f4221888b111a209c92093c92a2a4984487925101661b5c19d887f052a0b2c1428c76833f1e043e5414d85de0c2466d82ef0612029472b82ef0532559498f83f911da07bc18495ef275e0ef4a26951524c202cc05a80bb029a3b1cac284431116223492093c9121e494436b874f0e920cec43f822d052a1b241658287051216842cd819f1c162be49b58ee304b247948f3849f20a15136413888d289a379cac28442a89b4b4c76353af8bbe0fe40f782990c0a10e40fc95650f525834110940f05a25044622831d17f2513420d888b10fe0a542c393af07d5503e413888d289a376c9138ec69bb7376c9698e62a63f0bbc18480a51cae0a6417783090f0255c41d6810d281e06a499e838904d609b413a931ea81f0bbc1849565014a503ca13544d97f24b4c6115427933e209c44683bf1d8d0dd61c983749e431f44a0b4f1b884a509a749c32f07093a1e20c8f209c230c747084e598a4246a270ac5df2bc938461c894bc9b93190c324870c99bb1d442eb815710d90a6614c8c4f85e60bba622c3f9188a49824cfc3f9289a313a168c3f9289a30520cfd43d1d0d066e9e483bd230500160cf800503350a66ab280a52b6e385414c8c871b92385c6ed8de707e60e44220888b111a251c41394092b2a38442c38e0a853356dc70a9565014a0a6466e8e931cb23b241f98391087a223441395951e36177ca0895d08533559414c87e106120bba14cd5f12b6e38541778299061238540528cc91cae0fccadc844285332efc445888d05de0aa466480a507e6392c7e293c923060a3413d8285051e413c8b8915d236208ac02d868500661964975883d25661c4c48093830d5e0c74168808510fe1d944cf8298abe3559475955efab2a49eca1e55e5872e4e6ca0848f3a79223caadbd565014a56dc66e8e171cb23b242ef92d3111a209caca94111e3657462cd8c50ab6f559417783090fc20eb4adb9565014a57446438dc91bce0fe420c8443111a209caca859b1c1557460528e4b2aca0bbc1848cdb1d8e4b4cadcc88d104e56542cd8f18ab6f55940529183281f503c72b5573820e0892ab2c30505dd54f60c98532aa470cb41c3544d82a649823fdc7fb077d50d63b083ad0709503eaf78ec6a7770f3c1c35343886258c2863c33d066e431c15a4f1f87ee5792622c15302b6311270ad62f1bb6107c70b42ef85de33226d7c4330f021eee3e887c685df369c17787bb1e1e0bf4aad8827111a56f422d4d5d882e116a3ddc2ef1aba1eec759842d2ab6209491e87d1290e) (ReplayFast.packedGroup 6 0x16c1b2868f26f2074c426884f103a0e2c0438ff5006a022c246968508aa21e419982db04aa091c002864e84ab522412a900d0c664f8440f42db801e013c7b9848526a1021e1448fd726f2213c1c5884d103a074c1b287612d12001432f833310f100161448fd700b61ea418482c305e60c1c7a8802f27ea021c246810f1ec20b6c0848077042a4abc2af80048733000c03283e307ba0e0c1cc822909ce3e047ec836703a6194c7368c17091a127c7e8859b26d5139e1cc868100ca4de438988ff1e7e08a47db43998d02019418483990c4e1aac24684a1093e126432984e71e5a3fcc3988ffa9e5b4dac32f833310f2074c7b144e79faa3f447e984e71fb10e6647f8903120a1c4c8cb838b26f23e0402c836703a60e642bb83330cbe3f42736ce6d00b623da736cf8106ce074c73685a1182d08a63d6822880cb0a241438f3d1e663cb49af871311fe0194342828711fa1aac24686570caa3cdc7a18efb8aa64daa114c2c51df5000e14483e307ba0e0c14387ab0f52000c114802d1e8908a63d587a904523f7c016c69f005908a602d82290cfa1a7c8078f8d0d9e074c4278713071623fc2bb8ff91eae12349b585550aa65a422bbc49f276908a602d84550f5a1eac3d482312d12193c32882290aee00b4a7e8f8c8aef1eac3d4857684531eac3d482290aef00b480742298f561ea424f8ff9005b15dc3c5400385120f8c1ee8383050e1eac3d4802d2d12000cb4a96932d0a1e2cb43855f04520d8e24c849f1fe108a614390111e71000e816822900063cf479991c31e6d000e11480031f1508a63d587a91f123e347c38f852d0e1e2c2af848126c65382001c36303a6000c11486cf1ffd000e3d587a9109a213c40e838b0006022c2af80350f163fe27c5cfd71f023f4c7e881d30cae4fa2016c287205a0a2433e802d1fae3ccc7c08fd31fbe126434c8fdb1f160e2c48293410f223f727c5c1d309324fd40458f4d006a00c41618fd11eda52c47ee865523924f9c7ea402d8cfa0a1c8168289005a1a648078f451f1a400c24c86cf03a6213c389838b11fe3d5e9fa808b26823d5c0189017058652c47bd402d8cfa0a1c816828907c60f741c186a5005a0d8c7968f891f0e12642a88f8a9ec707542aa8f62a02312341438f3d1e5a12449a88f371e563e3e2aa936a805b00b48024f3f8ca61aaa016c67d27061c4c47f884f071621348cb863305120a1c7c59011061200b47c78f3d29c212543558f371e76194c02994d71e7d3e3e14381d309320e64b4283330cbd00b614386271e7a074c1cc808b066600b412a4f8b9e5a3e2424c93411f1e1e347c55011a022123485150119cda1e4c80884991e8d5a567a2900309263fe2b49cf331fa6124c7e856919ef64d4c80b51138cf2444ab47c6550d5540163c99004ad1b1a7c2bf878aad1715e49fc51d7895e475ab44c7ad0f5608c422986790c9d5a1e34186851fa55a167ff8ff509263cf2284d36b0a124f4ab41c06929fd018e0319370ad0318742b64ba18dca2e82b3fc40704151fc61a087f0a9ff1a14a7f4217882e0fbc18e843d042e222a1e4c1550792588ab3ec4170be64b32b3dc8932cf3230448b5639887258e2b3bd28f2a551eee21687baaceb17fc2158220848700f43318242a4c7102493182a10e1d59ce06b84f4ace301ac050566f824a1482b36c0330111215620d8854a6271a44989566b88720882b34d5c7245151ee20c85f528f65772a0ed41d2881479620391e4accf30dc5f380c717811a5e2f88696a9db006ca765665880658ac2244c978856325ab31c18f083a5252aacc409048a5562984d61526120862b30c31d2a79597e2d48612acbb1a54241565b8ba62cfa49fd43d0ea224fab2cc4232a39587e4938772abf30e8cafc55c98746572237dc1f70df555fe20e957e9bb70eac6ed5505880e587aa6fc40b29bd52de01e9504a1e70fe4a5b484980d221223f4c0730fd11aee03990f28d6b1ad435d544780f6511a6e7c41f1b9d503e209940e8fcf17c43f3860eacaf106420a84131bbd59561ff87b2aca70ff41025651879a0e1ab27d44f18d9593668c94091a6557a61fa95e8a39705848e54d5b8be217cc2f78d5aac97154c1ab53ab81e24eaa93dd27b289d592620b9520ac8f01e49995641a89e2d72af5c0f12bd558fe00c800f01bd41ee277907a8cf71d6c33d5549aa9211d233dc2510cf558c62f892ccac5f18cc244562d87fa080aa0ed41d129d1a5e34b8610ac570f5c1e68354ac531344845455d8eba1572b13c13d02f914d620c87ec865314d41945621810a076a2a3c1f90a8d55361fe954cac0705f41ac55f7ab961112af9c3f3040957c62e785cd1d4957761fa95dcabb701749d04d039a064c92940d35d250253da8e5c539239519b6a278b468cd319a43368354ab7356e423a466b8cd611e2aecc2492ba301441ac55cf88325132aa4c0532a9156ee2e785cd159154762f8951cab73102c0b9804d041556de2058a1f06ae0d5411895caab5b17a427855a587ea531aacfc18729294e76118939cab37104c96d4c5581823152ac5c477002a193a069c0d300554f36193843307050ca619493cca3970ca48e554d38c66534aac2c4170885560602495acaaf3452c159917a8ce319c4239507b8ce255e280ed01d20f65604845558383325252ac0c10f208541ee08881132035))))) (q (q (q (ReplayFast.packedGroup 6 0x239c41395430b42269a264c4ef155e177c0f786210c36184447288e7104e4904b0a951524a253ac29f888509921542310c4ef09ce2b9a30dc5ef0b1e2b7a2c9c45508a65322273c59309ce114c30d86211f463e84934468f89de164e229918689df2abc20085df09de164c2c7859d0b42165c58489a115f6149c34746a18c3e1864934468fac46055432fc829119a15122c9c5df0b26197c34745938bbe164c347c8e70b1e19da2c9c4fd08a6209ca8a80b3248253ac36b84f50dc61546aa185a1132513be55784ef09fa1a842c985510bbe1a3c473924129d6114c413951501661b5c27a86e38b2e2b22347c6770b0a2b622c9c4fd0b261a3c564455195f62b442f285508d432abc27e85df0c8e190431c84550c96114caf7865d11ce16742c786770cf2532458846778cee183a34cc41908811a3e2f085508cf325d40528a68899f133c8c546778bde2b7a32fc401104e4904adf951489df133426584ee8cbb209c92096150a824942314c745028a57822bfc6231f8e188c30b861d1f9249a22a8c45708a61b8c27986d7016613be35094ea89cf114c8c74485a50a041a240c54108d1118e2508657006a4bbc3ba83e980ae044c250808887331c4c97693c127050d8e203954a800b197400242e389fe3bb216dc401102253aa162ced91dbe39a491d8d348513016ca7f4255899a2b02002c03b000909261af855f2a0d091e47f92ed0d0611fa018c05d00620754045422986c63ce42488f3682633ea424c8f3081eb4c0479d84991ff902363b986c5125624a2043c07d29a1019602c81d30aed000e13a800280a71cd43f8402f806a430a001c28505123ecc7ce8003050e00bc0298f331e6e1a1432b91d51e72019400080611e521aac342890125260a1c04388471e75021e14390cd25ce3c9c262804b80960b0c039c1212649019614391d51e721a143d587a900ca23fc389931927063d141af968c80cb195c34286aa80a700bc029805d27423e8a029c02f1f3a000c11880651fa23fc402d805311fa12844238ff280a73fc43d587a91ff2014c2bf869f26f619443c5848d026101967ce80030cae127c032808700e64a4c48086af27c65a1c1bb8fde80e7000c7ce8065010e127c32b93770a7a01cc1c589050d5e4f8c3148fdd011a1fc47b6407380063e740328087093e03d403982291fba39ac7b64229893e195c3d587a900b6098c2bb835f03aa5a347b840f58cae127c9bb853d00063e7403280870272023402d82630aee0d7c0e68fa90af2290a046c139009e1eb42e283e90b7e16e41188fd31fbe11549bd8bf90b42092c0c04087893e195c1ee83e30ec21a041c286af120223fc949871326f23f4c7ee807b1cd63db42bc813903c6071a032c49f0cae00d43d687ab0cee021c34086af120223fc48292930e260e2c9bb92ef26f214f4262875f049209141a886f91eda3f640ea8065011602347a68057021a4c947ae40878cee127c32b87ad0b8a1eac1f485bf0b7208c404384550c9e2fe433e86af12022414949838b26ee01cc29e83510ebd021e3c8900280e73f7c7bd805b03aa15da029c7ad0b8a0fa42df85b91ff23fc422a8bf8805f021c114849900ba00bc0298fdd0f363f82029d6890cfa4cb49a0402f8452021cb448f9d0006091c34c857b0f225a2433e83d507c6014ca80865f06120b0c18380f5005e09540e681d500e61a247a5425589324dd2017c02f00623d2a07ad01527ae3dda039c49905c601cc9a088ff120a1fa41c58f591e9207549fa4073a0163de425981d51859014e24c96890cfa19e4029813903c6155423d936b096603d4804900b05c619547af8073109103d624c80f511fe4d0480a86890aea3d542779012848f021c11484992d1219f47ce824704aa405c231934084ab1e6c80c42478932017447e4229810e0a1c7ce80031e6608a43cd8f46845301a4b44828707aa0f8c7a1865504524dac29e85551e5654041a0865f06120c141238f4526321cd449242478f521d842bd8e2f1cb651ec72a422980d2123425988f71e763d14a6686991e81060e0298182810f19e422982871f3a1eb42e283e90b7e0f742dc83e30462021c7998f3917f20e147a28365050e0f541f1911309523cac9b585531e8654041a0865f0612388a043d689010e091c7e9900100b60b1411494d30e5613bc7fe8f4f094204544504247810e3e742df86790462114c2dc87ad0b8a0fa45fc83d507c6444c254936b0aa6540432f82c51fb2091c8db40878006095403d808684ab194c7ce96890cfa3f4c12a9005200509564839378848f3dd44709012810f15e425492ae805b00bc08a808880070a1c3d583dd0f520f8c1c1828900063cd47e78fe91f061a140438fef048e09547f1935d05b600b47f242db8d0a016c47f89050e264bb41c593370902064c2bb4255850e3cd41448fe9048e016c3d685c507d216fc2dc823108a619e45fc8fe50aa20a1c79a82891fd2091c12a87911fd909563429340848f127c24c8fe31fca1a7cb444087850e000c79a8fcf00b63e0c1448fe907aa0f8c9af884f0e260e2c47f8087048e123424f84991fc63f94889865f2c964daa123d4d91fda52c47b7803125d1021e14480031fd23f3c7c1935f0e2623fc34282c51e7e3faa032c02f0ca6533a002c4d125dd000e14482870f5a1eac11880030ec201941cc8fd71f12) (ReplayFast.packedGroup 6 0x2b043728a1888d3401c2348a909cdb1254250905e8cf319e43784a3b93e228ec078896a93f31f6431249c18bae149c0ab893e8e3f51ac3df85f513f100ee01d871982522b9a01dc5d10e3200ec38f8f40807739b401d89c115223d0437e8597062e2a6c20c95bb0fcd2a4656084ff155d27064b5803b1373140c560471f8dfa14d454d47199cda1164323864106021c5238bc7f121e500ee79e84c51cda1164323864108aa115c229803b0e2e1c7cad68719241a48649108f290d06195c7a1915123ba00d483a82790e2a47a416696828e3f39b479e850b1cda190432384590e2a0c04736871f08b21bf44dc828b157926e62e887ed08320a2c548403b807639b422c89d71e7a1bf42e887ed0832108c4e0830113713cde8338f3720dd3d0e32b804123b93cf622b845309fa3cf4ad681ea829b03f40a64f419cda11645794f3d8e3639b279dc4cd0996423a79cc7cf0c493cde24890789e6b191c31c86f29e6710542214f2da30e58a48d04f2ba7c64c1c12f4f2988aa114c906921909224882114c2292d09275e01d89d69e4f17c42f98a049cdb191c320870d02521c745734e6b81fa425a72ac3f525b5388eb24923f298d2ad61d6948094af295ca1e8ab48dc71b8c22a8453230e4644248919e9c171744b314bf98ba60fccb3e4ad98ba20fd4b3e4ad187721f448be44c7898e431253ec41d14d3066495e428b88a60a2c8c7484d885a2132513c0e70f2655c24d0c49920c1266620992ce92e31e843cb951a909b1f44a38471d95da116622c8591109a1c7456f484d92e2213238ec5ef08b21f344b88a6913e2105c38e859b12d62b6428285cd0c1a239491e89a12abe1c2c9628a7c8e3b1684557471788ae114c38e87172b5911664b88a69144e27c45138025003e1f3408284590052070c4cc896b15a2429c0788a3b0e161f14962879914fa0e5488b497183d61f344b885a108a6463c1458aae962322fc475497188b225c2584ce0b2cd511663e6845892e307dc3e687a90052007c4b882dd24d2071c2e58b092cd627c2584ca69082e2b44a4a497192e229a43028ac113e22b442e78b01882e525257dc7fd2c912b4e0c8949495a32b7c0c889988b5316a4220455d82ee1572564c439290d2a9617b891094d30c4c54d4a278f9a00a400f80250c0a54a421c8e0b2ae52136012884c939707dc2f49268934f1e442c781c30711268610d80f11475264e21881a924d92136302884c88b3521c21c84550052007c22c87cd25b218043bf81c10b0125d63a890ec92e3115c22985e90a26035c279492b8a3e4682492c45d230d23f60c790d28abb114c22c85e70ab920be201882e91c310e4a5348a18bd251e244ec327086654b243cc4932089213e13294810f2e0a4a426d529108f10e4488481187f62044a1e4843a4de080a417c327073a0d5a414c327073a109c1c1481f88565182145c455233a0a2c24891b0903b0ed4ad347f1a51e184a3f4c4230fcd1f8e7e48fc724d11eae4738775a48250f2393c4332bf11a8628186108d1f17c4a204679a4621bca32ecad30dca289a2c9c42b27b9145e3ed85208a1b10d4a5344c98b661112234c5170b2507ae01d89ca829b10d4922412982521674557412988aa04a201dc455099200ec094c12903d605347d3848f0a1907ae22a8fa909220a2c7d9414d8d421a3c286412988a63e8c8c78fa10d4100ee229803b08aa4614264877505164624094861311ce209cb0a8499207e12348c3924124a205340f5917303ca44649a9827d22c1053600f80170fc504a601d845308aa461426487750516462424c903f230e04a40968678825300ec2298455230a13241459189093240fc0ff83332bde2bec0a6812921c10536014801703ce05ea094c1530b36268201dc4c90eea0a2c246801f0f56124c248919f208a1fa48bc803b016604a4a8a938b104e20bc87388e7128a184c92883410cf100ee26487ab09221dd4145848d233e124c82287e922f246c400f8017211a00ec39387f12716477c05090e7223e0734099846911ce184c0a6897488d319749e4889d08d11fc6264877505161eac2488493208a04b48cf4469a4821974928866108d11c9e3238639098a13448d587270de11fa600f801703d61f8e09680a08f57132422a828b2326467424f904108aa1e4c3d1879b233645d48cc87350cae07fc22a87ab050e453a3d5c4550052005c020833f24ea210c49093950ea61f8c871428b88aa0a2c3d0919c85171eac24987a1209e1e5c3ce87a5238246fc8c1828b050645748b8961300824cdc92592748f57114c3d0918e8eeb132434787a10dc7115422986e3230a12548c446e3891e126c8c9468f88aa114c8c7848f2339188624f9068829b07fc0a6461b864e1024a1d457fa4f653022a8c22d045e214a277d2d3154913262648ae709de14362bf8fab1f5a1a848d444e788060c9c1ce9422899313bc55785df0aa2143427384c908a6239c41392410cba5854a8a925129d6051405987450dae170c56c450d8992143447388272482545426894ea8a1b13bc55785df0aa1139e277861309922abc473865d0dc5132655785970a1a132434784ef09ce2abc20085df15f62b2430d86111602239c28b88272a2225c22a8c61b0c2114363478aaf0a1613242cb8b0089931a3c27784e7155e177caf784c90a16143433c861b0c22)) (q (ReplayFast.packedGroup 6 0x5c1bc4ac1802e36e240ac01710292af600b8ef28397005c0e54ab9802e56ba152c01705492abe00b9468954f005ca454a9b802e552a548c01726f91bae00b86ea84e3005c1384783802e1e0a521c017258d284e00b94b48dd3005c37449f1802e4a7a35dc0170d751ad600b86b493af005c98d4907802e4c32327c0170c9d00ae00b802a900f1a1402d86590066241c9c1880701160e4c8e793e2900f196440349078d0a19649d148f7859201ca402d2ab0c7a130a38cc05b27ee26b233bc6010efe1f0a332c113260901ee09c81e30af2290c03d933308624dfc162846987464b02223c6812d1d0b162aa81e3215104c62aa92be81eb111c0988677142603d47e482c50c461cc4b3742c59f2e1e6c7ce8fbd058a3eb403b84a11e62048c8eb938b1efe4d4c7b444478cee284c07a8fc90f361c643c98f971f3a3d6c7e1868500c2241c98c413181ea284c33b8fc90262000c7cb8f951f3a3d6c32c806111ee111a098c677142603d4353800302620a4a223c7931f850f8e2e885f108d104c6035807f01d219dc50980f500060f542dc87a907c6048c9c5835302623e5c7ca8f9d088a3da434292e1067a4acc71c8c8f1c4e24042ef93412b9d04c600183e307aa0d4c2dc8f951f3a11147b4833d191e2dd418284471ae103d633b80f502623f243cd800307c60f541a989d71c6503d67e4867700060f541f1827d01ea1e6c1aa40f59f9219dc50980f5100a1e6c95080031f523e547d189f10cc9201695083dd07c601442aa84790c66201495f801b02724a9c3c98386900b000c0e68fa91f2a2014798413194264a8413e8130858b3ea424a8fac81eb09f42df8fc914264a8417383dd0f52099453986230b16491407a82c4951b149c49fc5d7127d29e6023847494e70be4a1844fb8272077c02284fa94af530c9704a4b8ca61c7a51fc89514770e44ac849f193e23e7250ccd790dca390a509cfb30f423f22502c3951e3527c619f8fbc93af000c4eb8fcb1f9a0d047b549d7a5fe0cfc1a18f6e937307445ff8bc70332301a4d6c05b2cd925ae0508045042510fe979843e9103196438fc2d500c253fa38ec90f11191c6600186590caa3f3233bc7a31f911976022806d03be0282323c41707e6174c303d5c7040915761cb8e2288af4b4c91f8c4a81a70f7c1e883528197005c06580d288ab005c068925688a7445c81e81cf21bd0bbe009935485c70b8c76a412989fe3b7200bc12915ce1c7400b428b8742473200bc2ef0b42005c55741eb8ba2183a00bc1eb062a005a0f5c1eb002f04a400b864683d704a4573865d051607ac4f8428b82522b9c22b8af30c26239491e841903d63c9c0f8821b0c2a25ac62580eb08a61734145445385de166c17e8a3e85170bbc2c88adf15e604a4573845703d60bbc2c884190c2623944a3871f0d1e1a1c793845508a6149c2b190c50d961c14489888108ba481439891fe83d707ac2cd82ee83d707ac177812915ce1c742c885a1002e174433b88e5128e239c920855d0516181c3f0455d85de04a4573871d0b22295c55c8abd24b650242d9924f14f113be07e94aa85df1c6422b88a7002e1c744d689d70ba20fd49a28a051372239447888d3112a13bc91383bf0886292c546838f072e1044539855d064e099458382ef10ae4b040c38b0f0ec2499a4e5d2270a06597a4dac5d12a6d258e2e88e54914f174420c85f11ca91f8e45388e68deb0fbc1cb84408dc70e8c35c46a18f0a2ad2325c3f52689191e3f0828a8c83180c0a646078f421cc4371451787e61a6222bc017153510a6821917703aa439200bc01715d9007e213801e854f0e749604255a2de46e416a90be802f0c3400b403b8be21a82014c1450405005e00b81ea804b0ff4b11401f873a49b200bc31305f2145ca29803b0252115c2148255139614842f484070c8e00a400f8017004a0a9c08384450302181c30191310a8e071a303cae70e3a163c303451782521f8c01d4429807610a42f3812b250d10a621485e7080e0094ac74459884a5482214d56128a6101c014864b0a2e505c1988429080e07dc12a8647004a10ac1f582f9054d10a61dc842908b1145e01d85170a162bb228bd453007604a428b4639a112453c159919488b31904323864b0c723b8c51d90c088af0c4401d81290626168429043cb83e210941e5403b82522b9c229803b142626d422c896309ea1b5c22b84f30bd2172c30788e724821bd2509ca13062600ec00b802501be115c2298f352b59284e01d945303d526e64b1860e936b114c79a84f492c717c457946f58f6a53ac1ff89b48cbb14144b5403b82522b9c01d8a910cba46844b186470c721afc37a49638c8e18e44b183130de9258e32e803b08aa114c90a9209243a12441888aa71426005c01280e1213e258a32ec3130cb900ee22a845313721b0c25d803b050e454201dc45308aa1b0c323863900761bd44dc865d15824854904921d0f461e6c8fc8a1924452b0632386390dea1974912403b8076191c31c86f90fb6561a4dcc12915ce2b044dc896a95830c5c5764a19867e19923f1c3110a3d09562df82550b722bb439887e284ab16e4229845704aa13c436b87a902522b9c5798a190be217441ff84698fee1ed212ac6470c72005c22980250df211a40708ac11fee401c12a8f5288d304a45738aed0c8e18e437c84691583) (q (ReplayFast.packedGroup 6 0x1c4c480933722ea4dec512848d0d824fc48bc425d80724bac085866322f21e3c8bf40078462040c8a5823322be192431d823706be0b342179541070a001c42592b3047e45ec17e86f2800f4cdc12f825d22ea1a14003937b22f212c481e4103942a0e3c0598233046a08dc118835f018602fc0818335070a0e0c242846b066e0f2c23282b31f2a0fac245850b22a213d408a84b7207111960598235046e3edc1f5848b0a16468427a8115096e411a1e5c10d002a007405084650566411c08a83cb234111961189039022a45441e5c72f27390cde11883cb017a02cc0868015003a0cdc050937b0c72119415990391346021455d4465871e08cc118915522d24cdc42592b324ea46d43ce939c866f08d419b8237046211ac23283ea88d73e4c1598fb488cb123405f80c301660434119801d0462008c24589c70e4a11ac1bb86390f820acc8a490ab229a449c370889908c91f06119801d0462008c8aa90b922d2462c893889924f91c9600a80270bd223e2245c9c3131e102c2038a59072e2a4a242c1030796192431d848b0de6043400a801d01421924321863b0c9a08c401186c105fa1c6c39487c10e4a121485547c1821a00740118107216d1c9624680bd021a19643e0890125264acc232824124ea4b8419987248f831ab433f91ba8e4b192431d8015004e193437c872503021d7c8764725803a008c23581072161122e081838f066a08cc11b83830f8204541c286490c8618ec00e8231207240ec379871b0e4a41248228659299a122c82047c1871e1f0441c8725273920e6324863b0de51f0605e80c3021a192431d8015003a0284379848d0466007401382310d821cac8b29151233e196434291dd230e21242559190879702cc0868015003a08c40748111021e20e43e086d710a602841e5872b22a1214e395901c90730444087810d0c9218ec37987c1802a00741188839056640e43e091509073005400e904723421f0625c80a0866f192431d82311f2a1bcc1598fb6866b04341e68427085e0cd4088810f063208cc00a801d04620cdc8a4903922a20a44050872b0e46454c24691551496455a19bc2b30466005400e82310796028419b8292879708cc24686c1079645a48d591a10cb21c7c39191b287971cac38d9165233e22048d14335886210bc19d84270466005400e8231215642b415990b906320f2c395871b273a42dc85a90bb0142196434594cd216212ac8594103817e0e3c11982372a2e21ec4d78103066a583c9e69335084e27544db8457137d0cd605f8233046e545c4d7810d04620cd41a9835503be0a4c7b982b3066e043c1e5878f07090f2e213842f06760c6439290b8866f3cc4797904724e61c94213842f06310cd605f8233079a496439389d4820721ec05f838f046608dca8b89af021a08c44dd81030796061c0ef81b1139e17dc42983850ec20cd419b878113a90cde4d781f1046608d42128219106620e44a787c10dfa243c4db8ec705e10cd619b833521b5214e1e5818707ee26bc0f8810d082210bc10c833b136e20cc078829710a60cdc85043cb87ee26bc1c7810d046608dc1188383266a10cc19d89b713aa03c414b90ab066a0f2a081c87b017e26ec081823104660e3c14982372a2e19247b982b31ef6412c823872525493dee086810f022a3dec392872f23413dee324863b1d8e1bcc85c4ec7803a3b1a7b9c10d003a08c40118f7a820708c4119838f046e545c086801d00460cfc1a0903921b6043c855810303c6550243dc38f1ee602cca429467071e08cc11b9517039a02f4061810d003a08c4011835f10f63de47bb8f7ba072043c08290aa9ef329643a88ac49eef08cc11b85e9155208440ef8f75879a0e0a7b9c0b328ce18ec32694850ebe192411982370462456415991b50df21bcc2f48aa90e5608448d283cd022a0e0c0ef904a9ee3109c7b7c40724e50dd618e83748f971c2c3e54f6d972e3dae2828ba897432e845b14f699ed240cc89b81d521a93da67b4902503a643e27b4c1d1039e41623a5c3670e953d8ea7482189ec30c9c1d083569ebf175c4414f5d8bfe227a7adc41506e13d6620b95c52bd53d5e21a893c9eab106420a8e951cd637727a9c5050c253d4621a80fd0439211e30288469e9f1b947a04f1b886a3c6a79cc5fd1e71046ea4e811a802f03e400b4f43880e178c9fd8f4308893d36922960d15353d2e2f78c069e93140c30940218042006c5834f478ba654da7a2d5f50026477a7a1d6751dc655427a0c3f5285e110a79ec5f10b9a1fde3fb943c906b523441a95208faf17f43eb842d0f8d210e1f988430a2d208e0a288272c2907760ee882308813cd691e86149e5318043e14f27883238561f78e149e3717fc49e80170441218e20b886304313bce20c951c906b233441a49b9867a26e2461c4950a0e230c9b84ee38152012400b4ed5a48a38e61e68210823f01ac08f938a84e318f41d183270c7e18cc1384e278f0254fa6dcc03d0d5a4e5c48081572389325e03b92ae8227469c85f81132099301e2e6860e806f585401b951491bf149c2f78566913f178428886248e97237c2b1889e8cc31984225931704821d2c36e4017802e491a1b1c01706c52ffe00b8c9696eb005cac54b0f802e57da583c0172b6d287e00b8a1e95e7005ca4b4aed802e52e2573c0172b012b7e00b95ca86f3) (ReplayFast.packedGroup 6 0x198e15595248c731e848c143c380c20f0c66e4627863a33722dfc5d12a1515eeb1a8440890b0fcc9cd96248797061c2b342098ba251320bdc20902f6266a104c209079629821eaca0f13020e5450642638ba2595212fc5f32bd5070624d91dc82f7260c0ad897a82072a5c2cf86490c760054013864d046205ec2f18a5d0b2a1d7c0c08445081a040c45086f90382097c13186e51302055c50d4263931e055c562425fa2aa0d0c8da41c1a1d243b43a88f790dca286a081c015004e167c2ca81810c7619343af8a5d02f6122c4ab896d0206055c10a826282f7167c31d8015004e19340bd85950ebe097c0e089bb14c2055487887d914d507060e081570797054c4e641c1803a009c876875107961f3c7138485038229fc47e89f2822f08cc00e8027046e070c51181c68207178c00a80270b3e16540c08445081a16742c5857b020625744ee811714d5040e2f18445081a007432184890c76005423c802711f2008c1ea897712da02844b080e102ae143c08143d58bc611141ea864d004e14ec0fb8649004622842df85ff280916fe4f989e913ee1b94a47457b944a256c4ec81178fb217fc2f1858b03ee167c00a80270c9a165431281810a76045c1ea84448917122c2ce863b002a167c2ca8479004e0604326875f021a007405087d9046215ec2df80852692260a2dfc231207e407c9a3904b0a8229822bdc015004e060431d864d0ebe262c5298ab102ae25d2245c48b021a167c1198015003a08c43d1859d0f42028414944f18bfe007401193c3044210d408344b1881a0382245c595021a122c25885e3004616f42cf86490c760054013818111f2111420686f301c2185c278859d08f112c62f1858b03ee167c00a80270c9a1654312818111f214ec22283d5081a21f42e4448b8b3e26542cf8027002a05ec4e88a5d02a643c212fc59f04be266a242c01d004e17fc5844465904e49049e4886085371b2414d43cb939a3c9c581438d8f9e2b2219dc643003a145495542f1846608dc21881bd0f0a0e32131c75104c60bc4500833588320182178c23321ea073400e80270f9e389c0e089e121ae064c1b789f70efe443a131c41700c30184a1e425f930657bc4bd420982aa055c4dd41178c92008c30b943e821f17dc0c888628207040c0879105093a43f2087c493092e43fa081d0232042123c812409f83624e22047c3f92bc901864a288950de9001e00a8027046e08c41aa83530eba05f2000c10d0466005400e82370462008c1af8007075a01843a28103011e027c1c1810f06aa2c1c1ac840301be077c84090830142198c246800105220c6484682cd0d0a3caa000c48d0cc61b04846862704c6240400091c4821f023c52e409f811e040c03f80610e8a0eb40038231086610c4217962b14de27740878a2b20a6312a047c10300c20eb4003810d04620ccc19a809f0676023c1198015004e08dc2c28181055e0f341c2857b0705023e0868015004608c400383ad00c20cec06f8103066a027c119801d004e08dc12f81c308620e1425c808f05fa1e4c08b408f83ee00741188023020e244404785bf067e0d0c1049272822f043400a80230462001c1d680610676037c013801d02060cd404f825f03865414218818700fe08cc11a8319286e37242cb82f101d2045c406839b07961d444cd43cb83ae0d040ed425f821a0eb40308231046608dc1c193350862097a19dd081067e421219ac103021a00548ef83ad046608dc081810d002a0074050951700c208c499a825f8676097c4f680f11471097e857833f2155097606f908482070eb408681028413082486f4103846208cc14982370d7e097418c842f020509761198237084e040e3cb838480c30eb408682330462040c213842f00c20a4c35f831880c309741d68061021a097a157c0150046037c89580e084bf08cc00a879123be0e2212ec3ad00c2040c2138431085e0434119801d004e097404f89a684bb08cc11882930d820c62081c06104660eb411b8791070901860118015075a007408680072122037c5838fbd020608cc8b6823122b245fc7dd8235046e0d7c12e831900c21afc2189517273a46b41f580a10d0a082424691c721d9097611891591f7a3eec11a8237085e0bf41f5820921da0cf45354061846645b4118915906760c6485e86bf00c246b432c8685277a1aaa087c9dd01e228aa081c1f71ee1001e12f8a39055e040c12f8007017e030c0868231066a425c08783a504ba03c44f6425d8166043412e828d10a60c62087d097086602cc119801d004e08dc1c28383215e1e2408780f1038640f44d78f7713d10cd600e8023020d0abe12f8007017e030c08180b3021a0cd410a833b055e0f341e580f1075a42ba1e5ca352a2626da157c25f021a0cd410a833b000e040c1d690af01e20abc05f8a49136e17e41e542af84620fb41578f951f2649ca1e5c1f708ca0f2c2dc8f6e88d717cc2fc8f10866b097c00380bf0186040c059810d00460cd44f681f9122216cc2df85ed24e60fb44e3846581664a1c1e5ca9715de08cc11b8419087a222c4a394350f790cde087904e866b0f3421889af2a2627a212fc00702060bf4324863b04621bcc1d6957884bb42ac15990b8800f0eb4081810d000e281c12e843113b20cec07890ae84bb08cc081915f0462452c11b835f070a0e0c12e883d2566)))) (q (q (ReplayFast.packedGroup 6 0x16c342803300624a0c8de8655234e047c089932e807b01442aa813122d605f41a684e909ca0842018c2612336067423b912308f600f48c08289235e43bc01891bd27aa4d4c12b904c80630674130919b007a460414491af21de4d842a9904d26d61264018883f22b50676130919b033a00f48c08289235e43bc24684b7209a00c41c58905268246f43cd91c088ef11dc23dc289235e196432a915b1df646f223bc261233600f48c08289235e43bc23b915b25c221141c5847b237a4d848268499006111ee01e9181051246bc877847722b64b84959890104c2466c0ce93d52682413424a804723be04b48d3447784c2466c01e9181051246bc87793d5050e4132130c03d23020a248d790ef095209848ad827526d645bc2a991bd26a60aceb45912284c3067401e9181051246bc877865914ad095e13e916e833b00f48c08289235e43bc34186850cfe466c8b791b9095209d49bf891d04fa0ba48ad91230abe413494b92e100b2073c099835f033900f614491af09f609ec877828522b6095c146904d00b600f4008800f009a424c3cf91bd296e20f44228713071609844d6938d059a043408390be807b0a148ad8289235e095c146904d00b643bc01e8fbf0566424c23b91bd0cea154c23c84a90966466c8d386890556208c0164477851246bc32c847721dd0ace142915b051246bc12b828d209a196487782b3237a11de49194b685670a248d790ef007a19d42a9847b08f213a425491a72336047c15590be84af0a148ad825705630a348264257891a0a248d7825700b61264250919b234e0ac4008800f009a534484982b3107a1c4c13082cd23c20952159d0ef296e08fc8de94dd236d0ac67e08fc329aa46dc15882a90566424c47184e9025618cc9ec949910fa153c2b68488856353548db8289235e43bc01e82571f823f0c085883d10821c4c4868261059a15cc8dc825510f60ac4262863308ed15ce391869b0e1e120c31a857311f915d603891a7092a466a27dc68504f709ec8b744a7a54245ba158c4a7090d0aae24b866485131e848e0411f8e32424c026812105124134155848d051a4d848ef811f0d224602155c06b0242013434286590d5a240447f92b30e26476c8cd84ab01420a348c092e123b213ea144c719212604840549365236e19640748fbf006612842ba8289120223fc16692b30e26042c12082b105564fcca66919b00ee4ca238cc0e91f7e2294826805b094204549ad8718914b01ac09184b7008e0a348c0936123be4e2c348d1bd22464d4c87744fba1de077c89142498d2201a427d884b114a4e0c124931292bb43bc27d890092b73b8c8774957801e4aba055c0ab09c2458a4a9c21f043a16cc71c48fd88ee11e427284df0a92172244ec5c90ada185c2d148998026003c0e34889acee43ca440c15b15191f4e1f992da8abb0e8c3e942e387de1572094c12905c5207e201881e890300fc240487b8ca64e02310c49b0c41218e1c9966090c319fc79f47cb886e1f2a010c01300410a9e21382a690a70e8c44e4063892a018a121c34304850a961ec82a490931f3c71348438836495215bc3f7056d081e1fe820684b308ac12c4839ac1a49aa411c05b27ed203692e95088fa710bc55e46718ce255223e3c40b161d0a561f782948f830fbc708478f87fe22223a1c3a3154d0f9eab095b882e30edc0b842a587ce0a92392c7cd155d0cbe19787428de705b464346c1885a1f44a434017a6da005c84b45a98b52183a314d5e9111904461f984170be62fe422181112b8115ee1f996688a2f26f405f8a0c88cb1064b1842f18832105452442db8a7650120cdc549261505ee1da962a820710042e896690686513204fc09f0a7a001c4e38233046e29940bd810311ca239c478923d128e209c44a858714c617bc0cd89832c92277421882db14de1e041c2838f077d0b6e11982372882145c3b0838f0709066e2f78953044e07340cd89dd082e086c30a805f032e00da0bdc3f3149a104c22188931182040e2c3952b14c5027e4e3810314ba57bc04f817a833708cc11b819a82f7174c0bd899b2452023c41384170826239c4f98a7f2a560bc457a409fabde08cc1de82db27920e444738a7f013e54ac57a42dbabde0fcc119823705b6531cac889f32a2e29fa16dc3f3046211944464103800e271c53295ef15ed001e2c5800681cb177c1f9844305b65132003c43b020603941e6859f000d039607287cf0bfa10ec08187c7002a009c118859f0b2a05f42bd4007800e00540138237046216543cf94f28af71e643c8835887070e7c58942db8e8a2234411835881cb2bbc4e380e5071e10ec081823105b61d141ac81452c2a209c44695dc85b7177cae7425d86aa18a41a940e58b3e10ec08189c70c8608cc00a801d004e193411b802305b61e2c1d18007079a10241c181c304ba28a407280bf018e25e43608ad484bb10ec08189c7046215ea072c25d000e102400a80230d820394842457b88320fcc2ef857a85b710ec08183b5004e007421d81030de6071c4e383f30462001c20482db15062c342ef84130af715eca0a88428df317fc11042db85b62a24ad589a885b710641f982310882222c4468947104e502450682db2a2a0acc54387d923a11bce11983a3022e0e2228cc51927251b262fe87d28d83005401382311eba1e8c2ca879b2c05) (ReplayFast.packedGroup 6 0x162ca8180a1038605144ca89ed003a190c244823315b6043c0c88395222a446c439902a80b7167c4b3805b13ca262400a801d004e16742c580a1151e2a840e180852c2d016e03185e30b3e2ba42ff89f90bfe178c0fb8ae90c92190c31d8015003a009c326850f0e5e0cec28a805b09e201745ba80a1151e08a42e485710a9614ea031c59f12ce26fc4c48015003a009c2ce80a1151e1654042817d2a1a2a7a02ec5e3002a008c22284b11269016e00a801d004e008c287947e80974c2c2e44041881605ac1579466807317fc28789f8806b17447a04031a1820cdc84a402f86fe0dec1f5402d80be028c07b4005851246bc018918d000a127c8268087005a4604002848d0062463414491af0936469c248919b023e127c8268071254204b48b7938b21de4b8441e871323b20aca016c289235e00c48c68005093e0ac2002c031231a0a248d78039209a00d402e91a7000a200c94994f7005e432c26291b72126470416487290ded001614480310072001402e84bb234e46348268035235e0fa485f8077005a016c8b786a3008100b61448005006200e402e84bb209a012c8c0918d235e01948918579006a469c1f490bf011600b40e681d52126045c4ad404b851200c401c805d234e46348268035235e01f4085806312022414949838b29ee00bc8658089098a46dc849804b0225018e144803100fa46349ae91ae80bb00e482680632336017408a4063895a001202cc4c90441010602c929b0af2448a01cc031231a0a248d78657007246dc03391a70996018c0e08041010d018e14491af0d0a095a01cc00500720a1c8ad8183237209f48b7807b051246bc38d8031231a00140ce91bd0fea43bc257919b00c6092485f812305d653c4388860525b9067638d86cd00624634337927f0de20aa42628b18830700c48c6828722b60a248d786570cfe019c8d390cd212644a485f871f04ad019e25c8004807312e48d340058306077c8cd819d00624634033904d006a0a248d78901120a4a4c1c594f7098a00148498039234e430c1f491b7217e4fac8dc867f009700c48c68289235e195c085804b11ee15dc8ad80491b7243ba01cc00521260a248d78031231a019c826803512024a4ca7b84c502561474033904d03be466c14491af0062463401a8901252653dc2628005212604ac0ce810b03ca23fc3898723254200e20f2cfc11f8601dc05492af0a362014b404005851246bc018918d00ce413401a8901252653dc26289050716077c8cd800521964e348db91a7217e121c351916f00b6022408692b683bf00c48c68067209a0a24aed91ae833b4604033904d0062463414491af030624141c580652246091cb45919a830700c48c68289235e195c99d86af2336047e14491af0d0a129a085c05b04f501f614484fb235d019e14491af0216466c341807d22de00c48c682790502456c8c0806729c2471c4ae4067a246019c08ac289235e00c49d0918c8217129c03ec07d010f0a1c8ad407d851246bc043890100f9021e018918d00820a248d79293256653dc08584c50552021c08a86f7236d04560438289235e00c48c6865700824acc120810b2526119ca7b8685045601fc22590c30dba134433091a70a520c8439c812d102604745cd4087851246bc018918d00824acc085929329ee021c37291b6810f0a248d786850062463432b871b0e5646e48d3868b0e3e424c89490be80fb00c4a7d918c80f700c48c68289235e195c45493e4807b07947a24039a2de46e412a91e2806300e48d780310522413201cc039006212dc8264031806200f425a91ae807b01f48b7803d233600e4246807f010e469c08a915b00f609dc03a8079230242fc089912300c64c0ca77411580fa45bc01e919b0d0600cc15590bf00ea01ea043c4b3007101f603e8087050a456a043c087071624143428039091a4fba043c039091a01fc043915b135a12cc8d3811f0225021e142807d8d0a00e424680312302201c8ad808700fa424c16194b1237a4d0447f92ed091a4c54254919a810f1a1401c848d006220041c58713120a1b3c9a09123237a04e435894b12462060a03ec05b091a00b425991a680f700f48cd8683007201ec8dc82e904ea456c01984b3234e0aac85f93cf021a0454994909280f700f48cd805d007200c42aa84b3234e47243448653212641ec8db403d895200e60188051250646f432a803d007201ec826819d22b600cc93a92b31202077ca1991b710c246e4043933b233601f49d84087893212848cd8087234d077e2aa8030833b3e3c018407b84fa00e60189283237a00f432a916f0aaa4dac8ad80392aca201c891904d03be067201cc0310aaa4dac8ad916f007a4a0c8de8039209a1264019919b24ea01ec41e91230e261b3a01cd16f0062155401e81e7033a448c367884b256600e20cec05108f218ec09c806d033a00aa01cc03103ce15549b5915b00a250cc8db916b007a4a0c8de823f0072424c05084e90ae900e6143812722b6424c01c9274807b00c401e8f8f22b500f68c0803d04f50676028916b0df64b7a01ed181051a413402d868504c200c40288fc11f8607a42aa916b286646dc0ce803d09d2137c272813d0272424c44e9123047e4a748cd8399107909860188fc11f860a3482684990942466c8d381e90aaa00f48b5813d09be139444e419da09a)) (q (ReplayFast.packedGroup 6 0x1144113925328a6051423d89e712b211dc2a2897f067e233a23dc027079617849298145087e0e2c1ea844b08a207c41f488c90a890f2e21f838b0bea0cec01383d5079627142f1822708ee27ac1478990879710fc1c585f5004e0f542258451090e07c423d88b9117a234c46683cb0bc6494c0a285448797009c228844d13620f2cb3a447b878a009c225844f08f5121e21f838b078a009c225844f07d222e423dc4d309aa1b9405993fd13a60c344d9443f8bae0f521e2c3d50bae009c3ee859d155a13f4013843f27222bc427e843f078a0e2a23bc02707aa112c228844d24a6101c0a2913308f50f1631285ff0bda009c1ea844b08a211342cf8477078a494c2038145282e11ee2a288c911a60fa42b281f10ed6278a1e2c9b112fa07c41e24477804e0f540f7847706c2077421383a9282e1d840c393ba88ef112c228844f03de22c41b088cd0ed615140aa898688cf009c1ea897d130e056c00f898488ab1d841b0443f8bc22afc013850115d60c5c4b443e988a2113c2fa888487ab165456b43c5832207721b0c451089a0d821ccc6170bc6494c9fe81f70f521374055854a8717162c56e43798bea0772013c02715310b0e25f808683bb114422682c2830b02140ee403981f2027c4504027804e2afc57585e1007206121b1c56703a211020c2c58b0b3e2b744f78185132d0d361e693fa867f22bc19f4231881a48bc066844501b208c2190c44b08a250f4140c75125f9009e01382810b2a0c8458b40278b3e1654013834d132d0d8613093da869b27241748ad6804f1f3c01385e30bfa1ea42c584c516160b742cf89a5030a27fc513843905574dbc41c925d22c5009e2cf82410bfa1f242ed858b0b3a0b74013834d082e0d844ce89870bee06641554361882e061455b8a41150a25cc280833f01e2063cb0888ac869b09042fe87c90b3a25fc4f3895913b614041a64027848210e49b7925d004d0d3620a82410bfa1f241fa834d087a0e541cb89e3149e10e4aeb8936869b176c2ce844b089e223444888bb115e134c26a86e501660cfc9178a10867f112c226808509450cee3ec8aea8503167c2ca8419098a16742258451089e162c19089a516162bfc14085f50baa01844e98a6d0bc6540c1f381451f3e474c2a243218b1613143ec859d089611348ce8321231d0a064d282e915fd06162fb8281030a592219bc7cf01cd0c864ab847485e3064c14a42e9889611442ec81550cbe5892164c32710ad0b0e13088d50acd0acea2786e5128222fc26d42b18bc200e2157c5ff0bc61892147c5f703e211442278f5f051d0aae0f88451089e16c441d8218851f235414042898d822b72142d40d11610a06228844d0322159a13dce0501e2353a13cc327073e20dc6af802a84ef106414b83f1087d09d613a92110926486a13ac49f09324812138c7b50bb6175c77a4261889e11444414201a736080212bd43d127e250c2d688c1180d09561fa956f2a15016e0f4880901610106020805a849317fc0c18220848f0f1415686068483178c28c423f8fe2550a11ec5cf007508de1f88464846b10341084017802e08d45dc815b185508d60a981571971005e6478c0102aa38d2000c001002d08ce0008ee28463000478d422b800209c2114c0011e99089e0008f4283d3000422a40cb8002032a0f3c00106c507960008bfe83bf00043e341cb80022b9a0e0c00115bd0676000837883070004560417d80022052096c0010ab9047e00081ca822f000455c411580021c92089c0010e85043e0008a9a82170004548410380021baa07bc0010f0503960008a4281bf000450940a380021ba204fc00113e1022e00086ba8113000435a40878002193a015c001005501f6105820d079a01ee2d9822080cf0fbc23240658efe55c2000c001062a2ba2031c40b284d017696b923f244d016e79d908680833cb479d84ce80670ffca2786e52831008e2818464803b17cc7ac400195d20c4c00040158ba2001e94c943c80032a5c574830912ce000402d8231000e45741199171002a008c00e89c701be425428b84130206027c019838f01c9007657482fd12ce000402d8231000e457411991711f923f147e383f50ba201740208033071e00745158a4d082a0a5c969836125e5007600a8235003a08dc118802308162bcc1aa841128d900ce8c1828d051e413c8d880330d0a19646784041941201041ea959880bb2ba417e89670002016c118800722ba08cc8b885d100c6460c02e828d051e281c506904f2362096c01986592989018e1c8833f2a7228ba02ec05b0462001c8ae823d046645c42e88227077e460c446828f248246c42df8c230d0a1aac3a486db120225544974007800e2b8a02dc00715c62a5c57485d10e621ca4390872d046608c41fa805b233e46848d1916522a2119434286590e061aaa02dc96707ea2ba43e685d10e5a08cc11382310a06141402e800115de1064aee95cf1e82222c32d894700b61a3c36d8a7b12aa48dc7d791670cc6454a02ec9670a0a140c1fa8ae90f9a1744396822705520bdc1788f41088651344458aef00b7251c32d85f10f7e1a3c34386c527021cd4484890b0fca240422784510d523ebc44240278bfe1b2448840078b16167c00385ff15d2259c00e8027004613c40e3800108622a92003c05b000e178c2cf8967002a0074013848b0b3a) (q (ReplayFast.packedGroup 6 0x113631486f488971d843dd443f819e036c01543dd87ea56121e5c5ef15b90f1e45080d70bd231140af83ca86870e4412a407d80fa52a40b4815f0945079630185310bce07dc10f92451daa037c1ee9330804f009c4e4845504c22b740f28591132d06ae206942080fb06aca5394a900fa0f5c1e680fb088a4d640f441e595ba17442f8844b08a211342278467078e431430783c111ce49043d9843f28a63e7c7d284a907ce4ad47c892b903ca3d941a189de887f174430788eb115e112c226843f03ca256497a858f13cd10fe0a2843f089611347cf8fa50aaa12a44b792f515650f1e54c85d108a217c430788f1112a113c86283c72a3a1f9c317862b244e1dcc49489150ba2183c47888950c5618b49698704887f112c228843e83cb180c225844d0b2610acb3f80a9044207940268579230908ce11982208913104c2d4448788721e24af6447babae4a2222ac02708aa2bc2233c451089e07c42f990c488ab098456e877f00f6546c3e68aea80f701ec4f74321994a513a142c539036a058c83e41758e1219da03dc5f30911009e4e4807b08f605d40138261153217bc1fa8486804f009c572832112d20a1455f85ef2cfe02cc225844f08cd0c86130816d02d20a142258451089a113c2f790c51f3e11547d242b3881a082a0bac47b00f605d4a4282b3050b009c2e885db159d06b60d681dd813607b20d6c1a3035a07a20bac07b08f607740ba85cb0b4a16ac2e8925b050905d6258815f02d20514225845102ea151446488d3056605ac013848b0642299a245c16b02be05a40a2844d11be061c24584c98946254a0bac02715f227d425184a7212e2a04582876b02e912c60138451089a12c457c89f5158e17bc159820b00fa10340c38a1d0ace2364a2744b1804e132456789fb099e034406484cb09622a8a267c02708961144a33820b14ce10343a88a210a864beca2844cb804e112c22780b301a2032406a817d14423d443728a4509b62174a4144c98bde114422682b328ce082c20684c911aa159c0c3807d0642277a264c44b08a2232c92085430ea2296ca278a0a856702cc06a8abf142e112c22782b2896305f419d41dd80f611ec0ee4455895211d20eec5f703e2009c2258451089e12c492d94672a6a172c0598885117207745108455159d12c62fb81f109120a160138af9050a299a1e5c211079a128c10e8ed5034e0f2c0be44a381f6128a253d4ab03ce128e07c802a891711444fa893f13bd11ee23d807a891307c422784510ba2431223dc59b08f62b5a243c5d108a2113c86283c725b511ee13085ef225e3114225844d14be0a143a88f9f1f4a3ee433a93de88ef10d408b821c8643175c19042858896114422785d70ea20a1221fc5cd0a8a232c978407b80f6265a1b0c4071e410cfe0f384310bce087492281b30b7a07a402d83d483cf03eca5241dd88a2113c0f890c482eb17bc228844d24c20d843fc83c7129901ee4e4855f04c217bc21f81dd00f62a642258451089e17441fa90c502ea0cfc7cf81d10aaa3d920bac451089e16a41e390c480f7101c0c8818700f611142f3833b13e901ee0c889ef030e064403d81e7085644c411085b302424a1a03dc40702ea01244fa8211085601ea0f3c1870322101c0c985ef03ce44c44fa895913c6179c98e9287016611dc4f580cf005607ac228844d11ca234c9308761074a524223bc44b089e173c233c5030c1e2c4426a41e788ce079c56b4467830e006c03b807508ce06044148a8088cf112c22685552309115637284da887f098422684510bde159c3fc88e903d50fa601c909687ab027c9b943cb8b7a016a01cc0fb00710f16203842b04510e2e0c1950683bb0774130407180e258bc97b41dd83ba0e2c29e855f067f009c225844d1f4a0cfc7cf438b8b9a17d4228844f21890de63ed881e867710ac03d9252851f207c0f041dd851e07745018027162a17bc2eb8451089a0c8419d8f4b14e21d8447288d30ace061c0c98a8b08620e8c93641dd83ba27ba19fc4a90b4507760ee833e86c710e430283172bae59fa19fd51b089a4dbc1bb919c86771144226926125223d2a0eec7d10bae112c22881dd0a8a232c4738f4b04c107762eb8321004e1144226844f03ba294453383f50bde301c86288e511e20f1c469889506c5077613085ef03ba301a130c02715c90776228844d089e239447888d3110a22542b383c70782061c0c981d10882214c53a407fa0a20452013c07f15e20cec01387d7085a07743cc945483bb27241c5807f04c217dc19f81dd06f206444d54379804e01fc130833f0bee07740cc8a8b084e061c1ea85d903de0cec1d39133079e11541c341dd87aa17640f781dc867f17dc1ea85d903de009c22a87d684c327bc03f8af1004e0f542269675030e176422584510fae1d842b588d5119615140aa815b132e51dc52f407f804e0f542258451071617d419f81ef0bb20fa4464807f06f20d842a28543030e1dac0a2815b0e8a59d44f1882f13bd01fe1c585f507aa0cfc2ec81ef04c220cc1f488250676009c2ce84252a4201fc4c6955f2b2a29dca2e8a5480ff0cfc212838b0bea0f542ec81ef04c220cca9083e9119222b40ff83c5004e112c228844d09460de41b0854500fe061c0cc8761028a119c1dd81ec867f27241e585e1087e0e2c2fa833b078a009c1ea859d0896) (ReplayFast.packedGroup 6 0x189a33cc5f30ffa097a33ac01b001e0602339c1cf21f507ce0f9831f04ed135e2e7845d0c1a2c4426b460787e6181a337c0d9005519960ab81d88cc70a8c9938b0682831cfc0a0853a8cc30e8c8e640d3873e0914193854701a6357c127829f02c600aa32bc3ef147d18b61fa93c9298d15de32d862a8ad7586c947823c853b10d414e840d0cb2016423b811702fa587492240598342057c02c44d5885611463ed947086d318dc9c3402d86d2167c016436988a23c241b485771d610da67588ba506d200b432b8f0b09aa0bdc2b5862c89ab15ac26a451588ee16ec0af88aa89ab17441fa82090886224c46084d50a2a166c8978f010ea2392232bc3692a523c2a2bbc3f50ba24d146a54571882e352a2b5c4191e19153e0d4878115690da67848eb1005a3c2c32b8ba50ba20fd418483690ae2153c446862d248215dc2b58e490a0a50f476c85991e0115de2b88893118217441fa912f0aee08f423285050b423b421b4cba506120fd421c8605249e1574221862d1116217c43883691c02392473e87cd0722210a2a7c4190a9d197e6578e7c8abb10542ae4659881a3c9232bcba507ea1694221888b247a352c12f8e008c5b331c2e8862c8ca71c0437f862b8c564e02327c0750b421e8429086730525193693c943c8c931f543e446478ae616b2321c5e92512311492980cf02be05f423b42c18be6352a15dc2bb05820faa31dc70f2ae100b60168c3c8c631afc3d3402d805a0bf4785462f8e0a24542d8462da45636922bbcef92ace36da298c41908263a3a26dc753124215d2118c773118e15d20c2c41709b503062f18230805b030400e802d030a3c2c7008ba528b214c45d292d3111a209c28787d90b2a0abc2bb8cc68c5724342d84185805a061406045319e1a115c6a541859c0248c466385df082a4b4c7a0944d111a1b5c3a288272be6585405981452ab214c2016c01d018206147854027804e00b201bc027006d18a6013955484b3009c12c400d804e00322ecc0270fe5002e013800a8b63009c45945ad804e22da2d5c027125d164e01386308aeb009c45a4573804e1fba294c027269906160c28ba51dd2559c6d24185830a2e947748c63104e223470083f5082a10f4aee83951e1a212473e437b853e060a0c2c1850fb22e94084837b1a0214a4860437ba5a6222c91e85ab1092352c2948574830b3ba42c983f5174a15cc64285e3081a0dec2ce84451bb237c40a28395030915ce9698891101e331c917859d016615cc76c45a5882e10546804593882a104c6428dd908db10341bd40c1987a11b47588f0b060203021a3d3b30385030600e8cc701823c2c1a38ba5061a352c29485930aea20cc413955b2a8616546d645938bfa36bc6d2959d0b4915deaad95431b5915d6a218f0c81833c2c00e8cc705f23ba45d2961b01822094415923d10b615dc2d68d4b061a164c2ba8e130a52510a2d6cba50bfa36bc2d5cd4b0b4b14a47008e7d084255a22c9cd67189636da2bbc7df103e0c342ca80e302fe15dc83f404180823cb22bbc15302aa39422bac2970f1d15ce0428bbe88db11b4758801d1a96101c3ee9417038a426c89245678cce19e2294c0f11c0113469ec916b126911b600e82271d610ade2ef9410803b0074784405da482308c3d885ab056d007600e84d11e16159c02e95290a5101765d285050a0617447008ee91db21054969944d006a223444987450dae490446081eb00ba181421c846d1e02575cae1446da87a392408a86bd08d915c696995dd1c25159e2b383f50ba21194a948f0c8ad7119478645679c021596b2f92d28abb104c6ec454f882a384a295c41b06e9052e01387350e9a22d445b88c70fde1dcc295814a8a7b045ca0f41c7abc649940e345319c02392420a808e8a53229c7864523883248aa28cc5f10a2f106496d45158a063ba227dc50325a11356308805d8be23c3200ecf0908a2007426a8d4b09a2017478544f1872a55ea02ecc3d0be60174272c70b2bbe39f226dc4131a4113562688d5b1e1a07ac47888952bb913462288eb0899f009c1ff84250ba218443f688e511ce251c92095452caa1ed439a86870cb61b6c47a401d9a962e9475883f5003a3802258c3f500390446088864688a30c4c785444f885a1f44a304289873a0a221dcc3b922710a3e3e8828e8733502c9fe85e303ee1ea42fe84dd0fae4e44055839928ca172200fc01f2c8e0a9a1bdc5e327f6111402480a988620924054893c86c7148c96b425d88120914193825c868f1784287951e827f0dec09f844e83c3425c30284390f5207e43ea830d2a6654140f09437015a0d1c1b1444f80f2071a1bbc10921810db621281f1247a251c1b6887e8513100c193942305110ba61e686b8851320cc4a5954528be1d840c3801e84c31f74a0b407b8d3e0dda013c4b115e2098456b828905d2265c03d88e1004d094e129958885130a2454c43cb91ca245a130c587004f009c13085d303de114422790c50796098203dc07b04c10a262678261004e174c228844f03de43142f78288899f12c457844cb8f0a007a258c2610be2009c228844f2966239c48b448b8eba20ba1bbd29b06ee01dc99e432f8f4e1adc1978086833b06743d386b705c2021a174c2e9004d119e3a28f6084671e243e540998856180c1198592812702646ed80930055115630180df0449)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c66ab8d170d762f5232ed191233e124424c9187008e410a2bcc505002d14e659d959516e514de5a295ef16fd0ace1598537092221e229bd193093e4102159d1852312126481f410390362d04595815316f503762828e371dca4ab474f83c31859014e2f98b52800f16442c382b300a603740038601081a1dfc3e692d902ea19dc38392310af216d429b8539088a040c04386b70cf6163c8b54579a24a00142c0858f254245c41b78b828567014c06e80072462182428f86010f72157c3bf80050b1e3db488e91a90f361e843d191a5233e45dc39a86810eda24c4463885112061b3c8b292a10b02464429c94e10ce2461a0ddd5710e42546a029c0dd000e014c2e881870f9a2b24a43841124621824a4a858f169e2d4428d84ff2351014e0c380dd0c1206ec918851f00a6163c2bc8f6d0cba1a32029c6092462147c003877f000a0374206820b01b2163c2bc8f6d27b2477c8d490e5208646448c3879b0f46124c8d2805322ed06ee003877f0f5210340fb8ac9087206d41ee81bb2ae2163c4b887a305661974395817313ae0fac1a4871929ea0a4a395c65d037a06d40c082f3009e58f2356c6330d590ace1ee82b28d5b18dc31a833125c91a368b591912086461c309849311ca2e2c79a8b4e81bb161c06e42d18be620c211ac2350d5a4d5a06ec0070efe1ee420686090abe163c06e857924620014337851b235246443cd87a10d1a46948cf87350eda231c48194e1230e45ac9ec820a846b18fc322935681bb163c003877f0f7218242af80dd254248c4002866f0a3645948d4911d06de1e843d18771233e45dc49888510d9d03762c780070c1208d406e866f0a364f6416887cd23510b46304858f0a3619bc3bf82d1223a461c8c880050f361e843d1868d234a467c8bb873509221d2a11ac6010efe08d42c047258da202bc261471f8be634f212bc5031d55001e003871f0e4a161c2c882568e4b229c2f8871f0b1e001c91885d117162e3427f861111ce49042c3871a8e3f001c38f830917651c7e453858f2462161c338800717222e2c5c6845d09fe182428d918685930e8c164471b972250f45b942358b6a08d212bcb2f175e2dfc0ab8baf04ae2dfa38cc3df2aad1c2e12895b10ddd1c0e20c86f48a9b12fc27c44f389e6153427b411b8236184a375c5031dd919c6206949b0ce10d5e3c6879506ad0d2600183488dd341c431089a123fd1b7620c84231b9d0f7606683dc8d9b141476f46bd872a0e5c71246898d12393a35dc15704ad1ab619882a084eb09d479b469f8c661d7a337c5050a063b321eec0d901bd02c62db80b083631a7c71541af83620a2a0d2c945112a0f72089c3ef259901861f78a3a807706bc0d24023819a19ba003c0232462164401d8eb7000e558462185d1082e17cc7778e4f0a06546437a40078046164401d8eb7000e17cc91881f70ba2310c35688e5247a097c96b8e0702263a0a003d231082e17cc03080068d5b301c30885031de9018678380611c9d001e2e88c39181a3124281800680771ab401184250b2217cc918855f0ba24c7c307951d0fce03c447392410076598c046c6870b7e308c39a808c8077157c01d4539881a16d429c8235088a03640c0403b807630c2356c5870b22008c91895f12a6e239491e825f28be1aecaf8953711ca251ca3595450d0e48f4a2f88e72482157c3568e2a8d77164401181f70b1e03d460e818f1cbe49946f146ad87f650f43d987b5183e3a9454e865b0e921b640c782308d37140c777403b8a0600ec29a93af11ca239c47880ed24822254345c9472a8a48f430a85bf1846569439a865b288a002a226cea5287a38a21f3c5031861008e1f38591004635442c39231089a1ab434d84190be207dc3458d3f1a1e0fd460385a90d760e540898d1c8d1748c434d868a8d7723c444a92d306123412356c69b083217c41f786a2889b1a6c20c85f1179a140c1fa92cc87cf16440118d2885a30b448d4402387ce008ca579231089a1ab4b058e45181a272c71246ada4621ab470392d3112623047a48eee889b161ca5782f3089a1a2674186271e0d11365fe8c49195e3062011c3e70b0e52bc918855f0d12582c011844d05ee3932226c5d10899008e91882a905e6008a344c68907cd113635d844d0d1638f2226c4190be2301c77987e711ce23c43439241112a4b4c2268dc48d771a2c60146af87ea1192344d2310b0e1ab4a5786890d5e224c460823d1dcd1abe35792d3244e375a357d2d317ed1a2691886ad0be252bc3448c31180e23c444a92d3244e374a344d2310c12140c18486538fc255d2226c3f50f661ed4913874d0e8e1b64516823080470fbc20c85f10ba21a240118ac31ce237d4619839106861134743874f0e92194a344c3ef083217c434486a304aa3042011c3ef00451a8e1cb85a887cf161ca5792310c121a8c6138ebf1d5a399c28186271c62163c1f38ea10a362492351c6a30d5d1ad605091df00d6087a357c5871c563abc9188ea30b1e1aba358c3d92c1a275a357c6a90c120f9c28d918708ba3a62356c603086a491411081b5022d1a8e2e892310b0e1a8c354c5031d451a8e2f8861111ce490434fd43d1d5d1a6e2e685cf1a7d1a462818d3c8d170fd40114689a87a4a3401d425587221d4412a468389fe4b2a041c70b010506960d2802a8cff275c1f546278726) (ReplayFast.packedGroup 6 0x1844472923d0432062447888950dea4b5c473924103e2157c1fa8c232a161b6436f87350ee6249c19285ab045a21fa3fec4170ba217cc30888f1112a1bd4472923d25ae239c9208dfd1bbe373419392d12a1656946b68745071e50923f9ccfb1a0e17c496887f319c11fe65fe8bc5083217c429a93af0c22239447388f1247a490444a82190d17017c34546479bc6001e2e8800688c3174c65d400788c21f1c23086ad0002191c6a885f30c2223c444a87e51b560c3c003477998f6329c64d950b048a0ed419384090ef1191e6b085f30c2223c444a87e50fe636a2230c5d11d6a000435692070ff219e47518b8f25a20c3c6c4445f88c2117c32347f9800234a2356c6ad15b2000467e86ad0002353c5e787cd25b2184c478889506121f949138ce480cb105403247f18be6174430888e5247a1fc44739241047e4b5c3fad44f1af91fc660d92d71cb91ab635692d90f631f3475a46ad8ba20004344861111ca48f43568c1c8de3316ca088d0a8d5b397c96b8d288d1317cc69445659bfa559c6b644d996b22da40da8b7089934b44a2786e50b5e136211fcc1b25a22f6a11ac5cf0b9a30ca000c4c9000208d43e38eee846b000432e8eec836b17c496840018002132411f823517ea358cab3944f16d625140588895295e1cac0da425587e256a211ac5650991037e20a8be100cb1b9401a4001899208fc2e780070eaa02c4a5780012cae019406f965f036b1bd49138dbe81bf2fdc5f5825517d90196a5780b10b9e037c34485f10c2223c444a86f5244e387a000c007280616e420680d5041652bc058860303f210e49b79097000219743bf8065036a014435682350c7a04943788040847f1fc43f987f50f6208fc3e38ccc847f3d6c11f85871b451fce18380068fe31fc43f987f59ac615fc64047f38cba36a47ad8cca8fe3001c3f8830f1c091fc63f8865d1996197420a85cf07e6023cb2f841508820e5474082c91c991fc632e8c408fdf489c74047e5882a116a3e5d6251e091ec65de8f5b17c119c61f99590899319c475187b11d6e17c49688d89000e1d5405884c88f6319c460e87cb09021ec45c746718ba230746f18a95195619c475b85f108461fb434b8611047e1bfc38088e7104e4904a08925129d6196c39a84da81bf180c3f281e501f603e408783d5079a034406f82208fcb02c4a5787e518260e4460247e58642304c6028c3b17c21d4418e840d01aa515c43647df87e224ea190c3f5064107962f3860303ca034476a47cb816252bc3018439212e4dbcb0680f9036a07a41ea8eaf1cbe189c71544c99d5e005471540b18c060a1405880d10192128c06f821e8163180c14281730992037c25180b082e7102c0b9820a8f8f174435747b18f62378a3e1cb1d244e2d6a3d8cea328e63622058d24507b202c476a479586561d6c043478f9b2651cc756478d9b56559c7774789880208123c1c3f50b511d0659486bb16f11a7e34f87a68cff1d0433f46738ce644e22b9c0ed01d615ca3b8c5b326cd1d7e3af8ef48edb140c71d475f9c8a1aec61c475383a6407a1e5d23d079515e65fa80f1179d132e0c384ca89030c1400341bf84de06fc9c4435b8a0637ea003c587000d005e24091b0800f0c242bc8017000e16442c7835b0c26239c413874399623af4aa18c248e7f0d04860472f8a0a3a62390d679129d1bbe603928f2a8515e600b8b8e86830d04694435b8a0a3a7a128c3270746508a00bc3091752161c00b420181ba396200bc01705ee1cfa00bc7210af204441f980171e6633f200bc0170af21cfc100872102221cbc6a8420186560fcc204877f0f9a521c794817507ae0f642088707010e09443ad86ef2bce0d6c059838f028a080239fc5790222353c390c3090e4215e42e987431e0a1cfc47388272c4a1644620474b88263a0a3a1d57d212d1cfea9b8f128e5f17c4b3d472b882610546ea4721802e0b2439596570af20fcc39084428e57005c2c882c90af21c8439583f326de061c39783c90e730e54740472fa5a62fd2395d2d31bfd1c862bc888d104e16441f98c412c463c122bcc57911e2225400387208e47551c4784721a5a60bcc6404579800e15e46658c5f05ee12c46404579800e33142bc8ccd0be2301a367d5ef174519c632e8eb4802f163c00b4655a87a3312316d5ef1e0915e632e8cca802f001c00b8b79167e57bc2c38ba28467180411940178b0e005a290c5d30b9a32b2121c5cd1989005e00386cf000e005c12185910c26239c41385210af23abc65595951c5515e6453861311e2225447386711c9e17cc31680151989148600385910c021dfc3e685790e461f0a240c49123390d060788de28487182400382a90abe14848d487e10f721dfc0028341098a16443d0879b02fe467c8d290e50caa1a0439a876d124e4a4c95984810486461c9b5915086831824003852123521f843bf80050f720aa42af85910f421e6c3d1817f233e46948bb90e50d021cd41a0876d124e4acc48f8243272a454495a91868e3317c4a0e46cf8a0a32dc71995ef1dad06c692081b0802f0c2400b465d8f9a2b2200bc58701ba18242908007002e1f848d440dd9ed63b7200bc77f1592425cab893eb295e238406e817f2322439400b87a1233e197424c88ef208515e60bf91a90af243c2346c5030cf119ee47388f1112a18b229bc537175d)) (q (ReplayFast.packedGroup 6 0x3b4c7cc802b06aa0a8c1a446eb87e20fbc6b946498826105c68e45358ba21922168c0c31976030c34580010d5e34f421a8603248a0b44abe8eee85a30b44061868b0ba6120429a851885a321b416846af87e6174c2f984170c1e16a437594948d1708fc0618ea28ce350447144665872a3872324d6631cb914d61f883f318dd13261f884f0878b239491e92d71ced0b460618eec847f030c3388eec84672cf4a088b76837b38748798c9e836b3174a088d0e80e701cc637411987261992061c0c305a204640da82d10186132459441b585a212045f080c3836a030c168834f0a0600043248233078a2e0c38c86a8818706d411f86c1037a0b4429a868b212e03a4a578ba901861ce43fd4535890236242648b8e837b06d432e823e836b0b440da858f03c106d629a82d1090206d43c681bc8a6b06d42e786ae837b06d4168823f000212040de853516ca2e2438cc6e5281d14d62e785f10c22239c4789241112a513c3e141bd87ea173c0de8bab0be21c64308876111e2225434c838f290106d616881b5069e14d2350c1bd0d4120b61c981d88a6b06d4168853509920b440da868b890236a229ac4810dee18245d0892a836b0b4400081b506021aa21e2c503078906d6168800106021a2c0da85348d1712041808d888a6b13245ca42d1847e180c0a68000847f08fc29a8bce847f14d46208001010614d462085350ce221b4240823f184e2cbcab38be8847f12042e7855f023210942f986110fda0b4411f88e511ce23c491e9241112a1a2ca2f46718602000229ac5350ce212040008609109e20b428180830a3e1bdc8d0885d8dca33ca427c5350ce21204416884f10ba173c2f985030c2223c444a8da91aba3ad242ec0830001213e3608534905b14d43388001105a020c1a7482d8a6a19c424080010c12020c28f884e8a6b14d4338882d10ba140c5aa485d905a14d4338848110ba33d42648b5690bb19c424085cf0be218444739241104520b629a8671069e14d44168f1290a3239c920883e905b17cc2e7861111ca48f44a385350002517caa281870ec22ad4416484f8dee20ae5d091a08fe30994149466da5a236f229ac6710b9e14d4336887d105519b629a86710902000447392410cda0c04a27850311e2225467388510f0a213a336c8e7248219b229ac5cf0be6183c2f986710902173c00082cd0abe239447388f1247a251c920889525ae0c04448850310ba1fc443c868f011a14d242ec78510ba513c6c995a50c2a0e3c0c3948090bb1e1442e4891907e109495d964090fb140c5a9487b885e4c4243cd2d11b0d202659880c7168d19c60008671101221e40418d4e90a323c444a88e7248220ec2f8887a90132024428867111e222549138d1e90f7489c9688ce490a319c400088511a9e08cc43ccd510be2301c439c5871a91213e4278cf490a32024478889511ce49043388001289e1e1442882f519e5214611982f71076213e381838319c5202642786718b9e21b433885f30b9e183c404800111ca48f4428861490bb2174a2f480990da202475a486d8606000242ec1871569215e35d8eae90a3061c350484f901234a2425c2f5000120b6472923d25ae3a02003c18f083a001a404c2ff0001192630086488647101ca2d421583de20b490941e189fe140c5cb41198a062ca2000c1191be61744000414b82960c8c2ec4073a82235ca000c1191dda046400081e10232202410a8d3d0902000403985f1173a365ca518cba842b202408c8001042a0424425834f0cf22e72425cb9d01e221163ed90c089b33714a088c7e83c31b047774119823220241a7880909b2046400088450a062ca45d5857f289e1f5459f893925b2078491e8b8316a6014c96b484589b20ffc421c6e507c5136608c850310120f162408b5e82330f1408c84c98186173c26441198232202424080010d8213621e2c119101212046b14119878a20240008119108651cc36084811b79210e08c86c11765046624085cf0be218444739241108619e441186031b52173c30888eb101e030c08c4843a89e2d8a039c4070856180c03943c586260002039c3c52c66291c039837904422106995820a907f513c5b2483d8186315241dd44f19e920c641d8053106120ee2e7867928e633aa418d2d116bd010637b8040905718442f88d509047513c679481ba89e35b240ac2b31db9204ea118c6690130c440004807a89e36a208cc11901d258ca3f1c50316591bae0e887e28d531aa45c740d3881a034a1e1c39707850d3e3758ba886930d3c1a4424988620922255c481005901c6255807082eb1f340ba444f8806113a1c1c42f070508ae217822a900b0fc46c148038872210a10bc391042d200620b8f628ffb0eb442747f98bee2bea3f9c3f326891dce20a84131ba51ab620a8419082e341a0c4c41508322dc2032c4131ea900060328189000234f4337c5d10c950006032858f03120004094865d114e3bba032c189000213fc2c78ded0cde2e5c09484ff00ca0c3c6ca469b8ba21e0a338cd4f2cc63a02323c69b175518a62e983f30b510c961ca8670831300042c78ea309fe3a62003c15326110006000855f0d5a001c32385d10ff21fcc3fe85d10e3214d434385f30c22239491e92d711ce49042af8587031228cc6fa8c232a161b143a687350c52587a0c4c5d10e3214d434384170be6) (ReplayFast.packedGroup 6 0x72417a85cf0d7a03542f7860f11d20e6c20689c104aa179c10981451cbe064c41641c981aa10349b78755113221020bcc1c905ea05e20e4c02d167622245b941798b9e3ac42f7860f11ce209c32985cf0bde183c473882702f2239443886f103261f34a8d87611c5643cc1ba841b18f905e670d90f31939059e6038f0081a70bcc0e481890f52173c000824f02ce3ac41838b67037e034c5a64167849e072419384090b9e000475885ef0c1e239c0b38b3b048a05e20b3c1670311095669581bf1bc9059e18785cf0bde183c473882708121ea43368547048a0a7c3a1832702ce0e8c1a94179a482209cacb416782f2059c0c184a32679093e0e483270812062421987a9073a0954186877903ee0c2c12783eb053e1edc38f8b548ef3072412a830b031210241ce830d0b9e17bc30788e7064e1c7cb21942316611c7e2e78665837e2dba12ac00106162e920e4c2f303120004332830503921ec43f541c98b9e09540e48b67037e2d320e4c7810cda1f340e494028ccb06242e787790bde183c47388270e3e1bc433287ea8f6f060c9b746f18bde183c47388270de21af40df90f318f91c7e185871e8ef3000412a46bd9a1606fc6e0466d8b9e34c40df8de88ccb1f34329ce2f21e632c212acba506163ac20c4c0010ca619b40c4810d0a0600b430985ef11e2225435e8255077e0e5443c42558d7a194c0c48001021a00b4281861311e2225447392410b9e1fe43bc81f70cda1edc2178255064e102c44d883b077e0e3c33282a310f6000c09683548f6f1af432981890a06184c478889511ce4904336881a8e970e5c1df46bd8ca6062400085030c2623c444a866d0d7a1d2c17b87ee8f070184741474b821a00b42e7884f2cae20da35ec2f30ef2103432981890002043401685030c2623c444a88e71196173c33682552ac24b4c3db8e0e84ab194c3368255072e393a12ac6530312140c30981d991e222541df41898ef219b432985cf0002062441f86bd1e1a17bc30788e511d223c491e839b112a59243a5878303b22d9412a8b8883b310d407e821d248a061c2d99503028a0764427c3951d051e0e67a82551a491d2e2f7860f11e22254b2b87831b0e1f946ef46bd90961af42e78f0d0bde1d2c2d4484b87e20fbc6bd483f8b9e2144183802d17121e0e2f783950f0520de2f7878283131de433686530b9e00040c4883710963c342f7860f11ca239c91e92412c9220fc41d80fd029a079c7a885b30b7a06cc02d81de909706242e78f0d0bde183c47388f12482225440dd2d3103520de00086530cda1de40c485cf1e1a17bc30788f1112a20dc4258b7105fa2eca425c2fb1c0e20de20a87e50dea35ea0c4c5cf081a3c342f7860f11ce232c0c483072ac22ebc3dbc327073e09141a987b7284906260c482f505ee2eca0c4cf0d0b9e17bc30788f1112a20dc5bf81890de920de72786f5082a1d541e18e0e8ef319b432987790a06184c473882718c633323bcc0010ca619b43bc85cf1e1a17bc30788e7248220dca278c7a906f19b432980010ef23c3432985cf0bde183c47388270cda53046de883705fa35b241bc5ef0e471c8c30747798b9e1de441b85ef1096213c1f992db10a3104cb2b82f51711212e2f7884b07e60c2466f484b882a4b6a41bc3091e451de641b8f0d0b9e17bc3bc884b109f2d1417a8c8a9097173c2f7860f0ebe239a3bcc32706be183c20a88e724820ccc15487790c1e239c413840907e648a42d48145071e50ea41bcf0d199a173c2f7860f11ce209ca088e4e8e73239c9208738900f513c6bf47fb902e15d21bdc37b219119b645386538cda194c75b4665864e0e7c41b81832a81194e33686650ca608f4320c8e724821902332c6650cda000476286530b9e183c47392412c81194e332866d06122e4c28186090ca51d7e20482508cdb1994000875f005a17bc18287fb0a060c4c33647fb860a000401685ef0b9e2144307475f8cca1d7a3e1c4070fb6505c5c145698ed615a23afc75f060a0c4c28185f125a236a23c6c24b01ed1e1e9688ce08ebf173c2f8860f11ce490438f8739a89e2d7a38fc30d17511c66000802c8ccb199478987190cca3ad238cc665061617c42e7860f0dd7239c92088068d17513c6d246658b9e00041888ec50c1e239c920830f0c83513c6c444db884a2b4a1e2c76305a31d9c26d42478bde3c320dfc42115a5030e20c808d07ea1e1c1b6824729d50236445845a8003030c61880c3000202340418eec811b030c34583f5011a17440df8eef05a20e5473742d18be216a20dfc419082639e20dbc7450b7d023600086a10d16161c061800105a206dc3af84190ba206fc24086eb0f0a0d7c166855f000a02341cb8e3a811b1c7c2208e87111a490404641bf8d160b4406180010c8206fc04183f50e3e0f1432485d10e7216a21e2c71f010606dc2c383c5082e34fc1e18d0e878b17441fa86a31c8506fe425800105a2190434580c310da06fc1e28da107e219921e2c00101860b44345884b10da06fc32085f10e320fc46748587078a301c6cc471981860b4434580010c82212c43681bf1cde281469e41bf9dfe17c40db86eb0c8206fc22188931182301c2c38ee68ccb06fc6a38e7909e317cc2784661872e19920dfc419082e351a0dbc785085e07dc20583a304560c9c1958661037e226c04381b7025a))) (q (q (ReplayFast.packedGroup 6 0x489c75387d1212e4dbc8788899011506d61148001038a062406983610a6a151c0da841f0c92198429545478326064468e45359c3a382c687452b8bde0fbc2e885a8883f14d469343619ce6350471f83fb031e0e4c2f988011d4e06d63e89124800f08a406980010ba2001c19788e7104e06d4b3181bc800f39cc65f8d41000e38fa176cea71c52270475242298002062420f82290a5605cc01685ef08161ea42a380d30ba20d842b487810e4e55c417683f50ab64b6a2b4c5ad04510d8611483610312034c4998eaa82e74dbc0f39097036607a40b984a28a570d84114841f0312034c000852b09b2239c4789241112a3a8c2b485a78ba2308a2b4c9330ad20efc1cb82f3143115a672186f50ab710546fd452b805a38fc04f86bb1de10d860c496430453034c1b08d450a5608a40c480d30002214c2e881870ab62b4c20b8ea28ab72c04753452b831208a420f840b03ee42741b082df873a1f443c092c505be1b4c2ad44d98ba20cba1b0c52b0453174400080d30312107c1148ee906c20cbc472923d0ad108a60c480d300020c4c2d385d10bde0cbc472923d0f021f343e284d91a1e33ec69383fb072e08a22d3cea71a8238fc23fc5d107ea105c2f986a2883f06240698001083e3ba423f8ca90ba20cbc472923d2c9231744998cc088ff174400080d30312107c774832f0b4e11fc473875f1d5623c444a8d9f0fca09546fd45ad926606222d3c5d10002034c774832f11ce209ca088e3a88ff062449985d10002034c20f8ee9065e239c413941111ca48f423f852b0ad33514b248eaa8a5706240008609021f1f3408744d9ac9206fc6f0447f9c5259240da44618f0255c4393869d064e07e421987a924c5107e0c496430002034c774841f073a0c9c20185d1065e239ca118cc118ba0c040df8c7e883f174400080d303123ba419788e7104e06d40df84d90602174420f94111c85107e66087d528910d262f8841f0ed60d242d3951c888f034c751444181a60004774418981a63bb42e88188869350240c98568831311040fb80d3000206242238ef9065e0fd447288e711e248f492088952c9216fcad48d470e8a39e4218846108160e8c19381192872539c1aa8da106921f943318dfc88c3034c3a58e44888f229c0c4c0d3088e3ab40c48e4506f211820c4c00101a63be44e08ef508820004230830d06460c5c0c444618002034c77c8d47037e14aa223c4470881075e293832f11ce232c2a288e90736239446996590ec21d9c93685ad030e22a446f847f03ad111e0698001088e0cbc4728947281211841898e5c88c30c8c7514447805a0c5c753444181a6118422080d30002111c4538cc2888f0fd4223832f11ce23c44138895282256a43188e451cf21d7c6d087e505fa37f2318c3f50bde145a223c5191df111062e8844101a6111c1bc8ea28abb108cb2c88870ec61d9c3fd4447888e0cbc4739241104e23944a380d309ca1f6c2ae8cc3192250241fd8c9f0f660ea43a286310ec259641808c7e8abb0c5c18682332ab601ca272c6711951111e22080d300023be4753800101a632fc2f894a128220de471f44418882034c2e8832f088e2394473923d128e209ca0884e50aba349c6a3840304a2502468e455d865e239491e8459037e3ab4295c3011bf913960da84591c89111e66184db18b9110600080d31d4e0c5c38c437b904e58540a2881c867f100ca0b42d585aa44820cec19303223462003c5f3000d043e3c095df2b920e8c3838709033a168a04fc1e7067e03e408783d5013e0f3c06881e9030650aa0c4c4070856179c8f2958d101a087208cc40903f210c41d183272872539c1aa82a12bce0d2407b837a81a700040c480d3088e046478585cf0dd60cba08cc5cf08821f3408c87eb2a52173c272832f11ce4904913880689cb157495d41198b9e0464220c88d11264904460832f0d1504662e78119065e2394473923d24825924a278cea8233489c272922707ea0b042d28e7d08820e3c08c444786120c1c06981890f72182428f834f23521e8c3d0879b0f2645dc8cf91a5000a0e5439a86810ede231c481844682cf059c197c5ef0c1d059e160860e82331f342e7878105ba4b142dd87070e12067419787452a16250c460816681ab103406a811884ab0994393424f882a1bd2114c4150b51034e00080d3021a093c016852b0451093e0c482550002034c295810d005a17bc2e785030c1a239c9208827051e586c127455b8ab61c3c34e82a68c83181421c95cd212d14ae0c480d304aa0c1475a810d05eb1f34a9495b4853f064c2954255853e034c12a85cf021a1c6428185ef0c82183214fc0d304aa062475a82f7021a0d04aea425584aa0a7c0868001005a173c28185ef0dd6183214fc10d000200b412a83010a0617bc086829f10621e1a14fc5cf0a0617bc30688e5247a55b49688d6284ab04340c485030c120c343e89574849f513c63841c7aabe35f20bcc19303222d2a069c1c701a605e4114c5cf0bde190430741c78002034c758817980020c445d285ef0b9e1ce43074119a6de425c44c808b0415034e069811902f206243d485cf00020c1c5c09663169a07e421c860526de583492e81c7122105e622781888233034c0c485cf00020c140bc840d1d6217bc30788e90736093c5c08b730326598c08c8b4d172210e43028228849f) (ReplayFast.packedGroup 6 0x4efa340c41508c115ee2c38f05188210540aa857a84a704541db82528ce317bc61e432983660ca2243c39f090d19b61f896448c9307fc32446638ba6198a313c079060e189a331cf0b18820cbc1a488e704a23a020e5d25b28ce034406481ca8c4f189c329c8a71b55189e03c8627062a3c4a324c5d307ea105403f8443111a209cb3395f28c77140c61b4541a1e215048c746038ac646722b2c76b2812235c93340afa6de068484b88e10c0a1ea40fc85e90b36211c05785c90a7618dc31f86450eee045431d45238ba6148a03cc60300f2371c2b286610956198c3248ddd0826194a331d6570ca5198620483b703f210c419389932bce0a8407b45658aca2dbc6b585d12ace37ec8978c89245610642098e192a5e37722b2cb6b0aca1974499802d0bde1cac4b145658b2200b42f786610aca35b489794a31915198620c85f10ba2513401a95dd0f8e196c4458505128e1efc34786c50d0e1cd438285a1122628c42d542e18ef60b82324c605076e04543ad8cd70e1503660b594672a06036406685b302fa087caae81ec8c632ebca048b848c0f1e6c8978d0328cd180e03c83f5082a16d62c8802d0ba218c2230c5d30fa5062e6038f0480f316d41fa85d10c1201e40c58c0b17f60b2420a8648831724cc0c58279914e2ff20c5d2d31126230460285d10c120b24197801c80f316d42e8860900fe181c3018b6f1b960e8c1648661003a118442987270bde0cbc6b581b300f2239ca5188cb248232242d385bf29be102c2f48279087e1b5c3a28e0d031650e2301c4150ba21824969888b1126217c460832f136a007425582c92686180c6bc8e5b01d2067c37e93388c0f16d449986070cc6229c5b846638c0e16d44998dc70cc301fc2e8860907460c9c164801d065e239c41388cb2482169c2df86d70e8a046432984191ada556c6af8c8b29be102c43285e900422c1c7079439087e062e2608527028a062c27c46538bde258a303c6070b691926318801c8c0f174430492d31126230419794af003916d62da8c410b6a3a042da843b037a12ac18c45b585ea16d430388a71bbd18c62f792da8c4f1f9444988c11369181e9698893118226d474145b585ea16d20dec5ef082606f22dac5b5114e310a2dad227112623044da8bab0c121744913889311820cbc00e85ad8c26163c366437386e61ae2253c09b035207b40af8169094d068e0d1952283cb00e40f242c389ea4b0c23782c280bb01744464143879e050a2d4c125212d15be20783ea8ad30c54787413982724c3a244c121212d072e0be85b50b66088410f83d701f6128c0e5814283cf52ac0d481e7074212222adc87511b514d61e78f748a57032c23845298da213e2238c4f509ee11c4260802a89e30a5cad044e5872e21ac37a448981f2026c0b081ec888305a4106441f883234e2117c5dd0c0d067e219819e82df0244015416182c205bc015422d845a08bc43f43bf8332304a1dccbbd018e2f821ccc81700190db6372836d289d0e36b04944e806700cc19e893e86db558c4a0408b88724fb43c0808a86c3212404542dd8f9a0b721abc6c100590bb662182ab98261dac61e41b5836a0a561898c4084b702ac621424b885e09941d680f71d2506d66208309187e31040da8c31183a2f8418186c92ace2cbc20c85db1e9d06d66188bf517c230742ed81b484670b4c1b64229882a0e4418e871d0fbd07261c8831d04ed0706aaf8c4c82671774af940ab8fae17f426e87a903ee178c9fe8399272202ac2b74037826600da0dac4151e9d022e3e780e7071a178c045418580f20a4a045c60508721ea4155407f831218240008007003a034c114807300fe174419788f1112a489c751407f8bde39740f583f511ca23c491e889501163ccc6e995291d01001e00382290312034c000807300fe061406ac40b0f5210e430280d526de583484b925d1132287c57681c1015a039c1ab9570830b06142f7841f0c9206d40dec3950d3506d668e85d115a506167398ea71a8206141fa84f080ff11042e880730452034c19788e511e248f444a808b036a0cbc478889511ce209c003818901a6489c6549615028a01fc75541b581a608a403984410ba20cbc472923d11e2225404588e72482209c00381891cba327c2df92290e8a05141df838f06b2092c08a8e768117107c2a38615244e3472039c007089e0622003c001011600b42f782290312034c00381b500e6387471485d107ea06f2039c02d0bde01cc0c983930392018444988c109b1072601685d105da2e3419788e9073658842cb8e9680e739742e883fb0cc216a473b95290ee5001e0038189051e0004045802d0452062406981c50a8e14d43e88e6f07260ee2003c00701a6022c11481890002182400e85d1065e239c4788827112a08cc03984e505ea0fd4330834f2b22390c38b8c9e80e7174419788e7104e17bc0e48c9129460c1403941c98ba20cbc474839b1112327c0c986270726588465e8597196906f63308488811708a40c48001036a181404581c926de05340c3822903121ee40698001051e06f42f78ea30cc21dcc34d41bd959639cc71f8ea71b3637dc2e88393083652fc1a187c10dc21b6c3a4825b0a520a52045c5d10452034c045832f11ce23c441388950622139491381bc811700040698229036a06247398cbf1c7e43cc0a98827111a)) (q (ReplayFast.packedGroup 6 0x9a10cc4ff09ad082e92d85b902d607dc1d88403084e0c9c15d892c806f017c01b820283970ec410c818703b9043e30082dc81b31f3496c810e803b09444734007800e00741058007003a072c6e383251bc6553c016963901b20de415a866116de17442f7835b05b2184215ac2b519010c966f18325060a0ad615a8b6a864b44bc64041cb800e00740e5820b8622378a0e5c01d0396121c6e541cb8416121c00e84c1064a2dbc0e583051912174c285860f0be23862285c8e7104e52b46b141cb8806558411f81cb005a37fc7a582d991ca251c16c44c1889e082a243c20b06f200746e341cb8396047a105c01d000e378a0b2cd79289e390a01cc09f0072059410e95f5025d04ee0fc8659081a0164927960d19ae1ac433f820b07d655c409d8637022a4e3a21dd4a31ae90dbe99586752c0d007600e836f1c990dae351836a87bf19cc0ea81d321b10f66523967087170e2cb00913086df007400383131c550b5e03a94a4841f40dc82e81d12051007600e820f2c72001c75a801d041e04549b781e320a1083e00e800705ae113c10742d785ae113c00e436b9b520d96a518cca86bb2d0c3778bac85af007400382f51d690076003801d04730c44107c3151d690076003801d041e08e416b837917510b5e18282b5aa9e00b41bc82538bde528c6d44239800e3adc00e8007041e094c01682390cc2174c72f82798ed6596211cc239171d094e5c78481047317c4a518d88841f083c13c80d9885651bc1d8925b01b216cc3039632841f32ac1db912f01b2083c3c78b94841f1644762912f076e03642c8802d02d6540c2d9924f0296102c107912f2be205ee354860a829723944738947248250243fa8e5c803b001c00e814b062230740c480631955052e00e800704a63074129807f06ba32ac21d8487171e161c2e882c90902108c2f88a951cbe3abc6c48c07052e0ffcb2c87e711ca239c47483e30ed21d9437f885f24820e6c36b86e12caa164c2d587451202052c1ef80e905ae0d941b586ab10fe0ed435f8fe682970a5c14285e910ca052c07482d72a060d941b7925e82970f643a2885907fe0a5c2af814b056a08e40bd414b816602f405b93bf005601540a543df90ca161c2f4840b08aa033c26084f709f24efc28583df076a4dac1aa4487805a0d2403f85e910ca102c2e8832f2cb2239c3b088cb2ac22a5472f8eaf08620e8c864818303ae033c9db948c83af108c2e887e70dfe59643b187450e9a50e40a281d68877094c75a435d9d6e094e12983791881094e201807f04a609e41bc8099023e00b40e583491d0109e61898cca84a70de4789423f813208fa0e5c42b073a52eca5240998bd2494c04c8210826b1714ac9411d9d7a161c7614119a812303a00ec01d000e04641888c1c82330074003811d0be205841bc813506f21d742c38eb10692022472f81191b1105861888eb4826b1bbc757411d9e260de475b40b1810a141408e401d800e00740c48c43016200040168135164a2c9c2bf830d163904d621185d30fce596437f87010ec617c42e9860f11ce209ca51961b026902c661b856b1659007600380b1003a131421185f10ba607bc3f396590c1e1bfc38088e7104e49040b084ab03962ca44b28b5f08020f8c37795152c2a1ecc37080b9028e1cd42ba85b10a5e12f486241cb8be2174c30788e72482528c20087b30e6a04d20b0c5d308461f9c38086ff2cb21d8c04481358be2174c30788e724821f9c0f7840107c61ecc2a8857681ab36242738d7e803b2eac75b80d517561824255801d1b5652b441388e70b5903562f794a3061a36aa058cf13016217c4a518ba881633c4c75a8da908061204331408988460a5c1fe85d303de54ac3f3965907c6239447388f10dfe1dac370887f104e15442ae8135040501e6282949e800f001c03c83151c99001e00380790112025c05881cb0c12035413c8c8081ab166c0e581f90f5210e4302909726de583407c81a102c200ac1298a270bd64e3c39295fc8163025c058832501aa01fc5da432583122fd2058c07f17e62fec2bf830f17ad025e2c880008113001c03c8063011232040f38325212e4dbc47680f902fa025c05843258b2209e60f39657062a09e216cce192812377213ccf0b033f17bc230408980f2001c0448063190102260038079090e022418a819f087609e20cfc6050eba0b6442987270746067c19481b90d3a032c387835d0da61a2c0c142d9864a09e6a958e0081130b64044827888771af4473408987e6174c21d86090eba1c443248327074615ec47388272482081491480b3028a50e43f083d10b4e1b5c2e186d508de152407b80890f4d0b66289862705b209e62bd88e7104e48a4340815504f11a064538e0e85b30fcc2e9857b11ce209c920820501660ca434083290bca10c42d386d705b214ac0dc82248d03174c1f9857b11ce209c10280b32482179407d84710dae169a313d65707e64b242bd4487800e1a0424385870c4e1af6413922910322fd2340d4af0c9315ec192c8f1112a0c92313c88d064b2fd41928dd48af73d1c70341738be23332003c0790c4e001c9b7909701f205f404b95d311da02c61db89712485001e18383150162000406a80070c922ef206ac17301a902c6031857b016210544b185ef19b102c62bd80b1199515ee2bd86810d4717bc785468b8946) (q (ReplayFast.packedGroup 6 0x802115c5910059080617e8cf283af54ac7a58c72838320f4abb8ce8837f0664400416385f6058c84b82eb02c7000c2d0860914e60bf40eb412d8b9a3d2c293939e80070ccc00f82f3000504760e29124822f07c430788e5247a239c21287e72a3a510ca2f85510d8a1a1c3b185610b62431405384bc8007080400140918d0e49049288735007f490420094eb24a2154443f865b0d8a1fea00ecc6716ae484c67a4003807e000c03f801d01222f4a061d55f1d010076001807f007e0ccc00f8c3717a62f9c2f982ff022e4b42001cc41003a44b40b1826510ca102c0fb8333003e1744b318e81085e0c9c1d1889b025a000c1aa82a3005609bc3c68468803b00fc199801f003a04742e88bd317ce2f0461283ff082e023491e8615030e030c6298853182e07042f9877f000a59ec1b394c68187105c04680c3037e305a08ec01d0666007c08e822b0ba2091c66c8cb1082e2b4a123c5d10d5e3b0c26d96631d960954732422b8666007c01f811d044a319467994a305f62d5208ec01d0666007c132811d1962091c115411d8be6157c35786ef0239099601f8d4e837f10bc19386e2803b310401f844f0806099400e85d1037e337c791952b2cc6239c1288e94837f174426d8cd90512598c746401d98ca3564a95801d037d099601f844f04ca17cc1338cdf0dde161c78e4267807e113c13284250ba2598ca4a84cb1d0109966328d610be21bbc2c38d54848f1e141c1422b8be61abc20b8e81099231e2112c5ef0581077e2f486fb03bd000e193887b00060d5201fc333003e0bcc01f820186660bf400f411f8ba6173c5dd4101aad6239a01fc333003e0bec01f40d18be2091a01fc03f0c12040406887e1212e3a44513410186660be400f40d18b2e075a01fc333003e0bf401f81ca80d34f4cae8403f8666007c17e83490666007c01f832705920e8c11593272536467417d835f0666007c0eb848d04ca0e0c36191710f2246c403493cb237d025644d812c807f0ed41a48333003e0b3417980d100c6047c0eb810104ce025424686c322e2413c01f91b10d0a4da48df871329f1034617d81d70b1e00b41b580d083af182410040d186162cb202bc79d06b100fea0f87570eb62194068840b0c121e442d1805704d200fa02bc40b086a07e415280870f5a226c576834b2b6500fe30485a3098a10d431e92a5007e075c25c84b7044900fe33e848d086a07e414980030e7a0d441f582e50d4a12a42568057007d083e1ef820e86930d24199801f212e0bae1758a2686930ccc00f860905f21f8218bc1d10ea5046608c8c26861717bc1ae42258ee2089216fc3b918610a861f38b28851b39a40de8c2884f71cbc5c54233a28e47ec0e8910a83af0a1c1469552807f41e4814803f20cd015e02b91fb219e47f423191f080af08cc852805703ae4442119c1d51881075e88190f7256244320e5c07f1881045e3f1863b164d034621a828510ca045ca0f8454803f0344189801e81ef18dc319878a803f007c62040d98af22ca200fc03b0576014c0688007057600ec20181cb28b6182406c83270766100c2af80f70916537c00f85d10ec20cbcb2c881311cd03de30480d9064e109c03f83b30806157c2e8832f11ce508c0eb8c65064e0eccaf38427080607dc64382a101ee007a0ebcd551ac20cbc473924113fa33cc0eb965481b3100c3d480d905bd072e06880070076113c18981bf9a460d246b040d1837e00ec2f780d1057506fe60e8007057600ec2e8832f11e2225496980531a5106760e2819d2249034620a896281932f24aaf8c0e812319bc61240538ba206fa01dc053012200ec18b802c8053209c01481dc81233c2c01dc03b0626014a01dc0530466121c15d827b076200ec2e88ccb061610842f9860f1b52239c41388e5247a0ff40e582028077472c0b59467019203440f4803b012207b213dc0070576121c119839d199610842f9827b0796086a1cec48124b644bc2e586f70c120d3c28f8679105508ce15d8053090e00042a194530d82161c2e884210be6532c30788e511ce15246218bbd073a1fa42008233182515262f9860f11ce2394b318549073a39ea2a4c5f30c1e239c41388e52cc60e74aa18ca0873b100c2138327073a1ae4a118ccc8a87014c15d831309af17449d58ba8890f014c00383131a9d0e3e2f88b5519e6528c632403f807e4a02029c48700a60c540164219805a54d4a338d8d01661b9410c80978b423a72029c09700a60e3c3378eb0871f121c2a484d700a60aec1c785d10a85152618784aa8a8717cc30788f1112a1f94329438f86561f343bf81750cee1c1c04386b72b460e3c2f984210d35135e24380530576174418a84d68a5f17cc30788f1112a1f943f98c7089af4eac5c74053800e352c2438007057634a4029831509ad014e03180528a171f9467540539a52174496988931182183c30980530a0a163c69a44d7882a120462f85d308c2014c9168cea8983174c2e68c60890f001c75a866f1a9d09ee13d8ba888bf02cc336437980fe30821adc3f11eb10aee15d8325862638120e5c145039504a62d0812885bf214c6d7872705be170401742d98e8a117c2a142bb800e33f43378de2835b05ac0d69466856b166c67f4159ab3e214a013c5d3082e17cc47288e7247a209c30a821b004e48a20a7c7070f29009eaf98159029e) (ReplayFast.packedGroup 6 0x222c446885f075e2012065c117004e019c18880cb1d5e001c7838163072239ea0b1c5f1294e104431440cb800e3abc0f780cb1e2e3a146d681c91c11032e7838e7b01375024919806080cf045c6624027822e002c286809b1ea203f42778187034e06840b182ff0016009c72380cb1d0a3bc46d68eb90a62019a065ceaf0ba6032ca9588e511ce251c41394092be636040638e70819736cc7458ef50826019e1c8954c804f174c06880cb025e13f430888e511e2251c44a802707e611940338e52804f3afc0138e6080cf01840338e8a82c7325466a8ca3199e0c74299839105fe32b208bc2fb000e57bc18882fb022e52bc6638f4b11e231c444a8c810fca32aa08bc2fb022e001a0aec391064105664a394091cf5052e1c8841e822f31c408b81358eea223208bc3f71956320465083911275039eae98b85212e03a43e880e7286e1bf442a8b6c81e7002c5bc40ed8ec20ebca4040c591ca234c044c44b24cd00dea1e8006804f5024758401d83321592005c5d1003a0ccc00582bb006e009c01d85ef000e183c47888950fca34a200ec311089e009c199800b007617bc00380030c1e239c920801d062644bc0d7401d8666002c01d85ef0c1e239c41388e5128e100c01b80270006001c15d801d071e50243ed80892266316201bc0270666002c01d85ef000e0aec01b872319cd00de01383330016001c1898cf2804f000c01b83e5004e03b406280f2804f03b40628333000600dc0b5840b00160aec210803b0bde157c9d594950c1e066447388f1248222543f2811702ba2284013814a822f2e04233826281db03b4199800b0576108401d9495030e06644298d7e81db03141998003006e05ac00582bb08420edc9d59495030e07745b288a716b903161998003006e05ac00582bb08420edc01d8313035a03b40b5840b050e24b201bc5d1018a00dc09a80f38666002c15d8421007617bca4a860f030e06644788853112a1f9472f40c5800658ec01bc1350666002c15d803b000607340ac816306be17bc30788e711e2490444a87e5006e32ccb2783ff01770f8c3708116806f17bc30788e72482209c4728421292a065ca6580f3052e10043c48037018a49443a380ba82c7056409a8333001600ec15d84210bde5254307819911e222543f28e67011232720acc00b02b2109c193840306660aec00183b7007617bc9d5860f11ca239c35c831104a22d120acc1350666002c15d842100764eaca4a819906222ce40448b8881db108407641358666002c15d8421026a056409a81630666002c15d8003076e00ec2f7860f0a5e239c472832718da364c174825082c70c9c1998003076e002c01d840302e2075c2138403064e239447386b904a231ea09ac33300160aec01d8421032900de200803681bb1f94a72866c81ab171c09a40b5884252540cc8b82806f48f40f8821b045a00da005c0030b36002a04ac59701b9002e0b18003001605ac05a80950ba2035492d88a10b2216cc1008167038e356c30788e511ce251c920944f1a3a3504a048d4682cf058c05a8003001603540b588a10b2217440b388e7248206ba100cced19ca33bc7a588e5128e33cca0481c719e9035617e820102c602d4001800b012a33cc06a802d04063d2c6aa420391e2225422d84131a45080617e8163016a0be469841af904635120d6d59f03d9052e2f981af029606b473341c78f9a1f220d7c0031d4e086475c40b585fa02d20d6c41d2b05052e91d814b1e9639820cad495033235fa05ac003001602d406a809524b6172c785841701db52540cc8e80812b05ac20581f7064e10bc04a8f6081ab164400140b585f23ad2013c3a10359002e05a8201016a31c406a80ed016a002c2e882cd0666000c0e680270be6000c0ca82ff1b261c841e5954528be1d840c383b7239a35f4aaf85911b1906561808b5c81db02d400585d101aa0c040768c7318da105c3e6808328961f1463a8c6b0ec229a2076c33300060c0416681cd004e17cc1e580832896071c6c640d5816a31c400585d1059a0ccc00181cd01aa009e20b84010be607c4307931f292a239c4138551004e00da06ac0b500162d8c17f8d88816b0bf405a8264817717cc30788e711ca07c4a4a94cb0aa221fc02f8398816b0bf42e8800b07fe02d45a182ff268a32c205ac3ff0be6183c473882724821ed49a2962d028a594c15696550e8a239400180b505fe3ad205ac1f117260edc201882f2846350c5c3400b8ba20954134800b060231c42f9860f11ce490441388e503e2044420087891b16544410187b30f6a02d43a6853f110a1b1c37388691211002e1348c7104d209542f985d10c1e239c4728003021a0edc08880d5001600b405d832709ce10bc35c8d92817717cc30788e5247a557c6c2400b81aa095408882690ba2000c1db82cd0abe06bc6c884030be6183c4739241104e239491e8003039a4944a7584012a2a508c32d80bb016a0c6c0ca8d871b021094a8e87e72886517c3a380ed001506562f9860f11ce23940f8841d292a532c2a8887f032a15cc14d40d584aa09a42e885f30c1e239491e810d0222099c016955f01aa239a134c2550be6174430788f1112a528c6ae8269060232aa134c2550be60d92133c6c11b1109960b18d4e84ab043412a41af8f0a06ba12ac16318be000c10094a3048f17bc115420182c6))))) (q (q (q (ReplayFast.packedGroup 6 0x368a014c04f004e00ccae980370052001c9b781a1212e128c0b484390c0a58340f4967f00860c547578e8107220c846d8404f804e00cc01a80371dcd010e01380291bfe00de0198027051e00dc00395d311c2010c700865f1d61010e013803326de00dc0038035030e17bc00a943d1272234c9338761037604a201bc02700662384735802d0bde173401a9529069e182c4739241002a00cca948027006a002c0b24035878e016c05740338086009c01984d51e0900ce02780330456010c01a803700d617c403e842300ce4b3c757407d9aca13ec6fa406b9b663bd4a398e0e806b009c2f48037000e010c019807d00d600b4aa794a9294e52bc07483cd082239ec6d18eaf1bfe084418e8391006a0824059827703e651d436d86e10e9203740fa823b04b101ae03e85f1004e00dc00380430066002c304855f00d6368c75785d107ee145a035cc450bd201aa03ec0431e0d013e0218033174500de021802700b6013c01b80678a063b9a01bc043004e016c019850d005a002c2e88f071c8e0fec01b806701a21842033c8e511ce251c92094090f6a39c43728d80809f00cc021802700b614340168b61173e513c49c8947006e18c2021c04f00863cf4003404380ce013c01985cd00fa3cf40444037a49e06a41d780370b6605a4021820c811317c4005876d0c16239c92082f900164d2c28c844d289e35ba03ec07d173a16840f0407d80fa03ca033c591004e00cc033802c80d7101c944842b077651c4228925300b2033c21f8bd102fa0e2c327913080cf149c02d800700ce016c62285e91552111406783cd02fa0874b03806b077a07b203ec5f10029016e622805b034214f40be405b886a11dc110815f00b216ec0a1404f8066013c03e805b2a9e14347568b951b2651cc6f5405b809e00cc02d802c80fb00cc005884b00fa00b4a53850d0822001c09a844280fb013c019805b8bde191c00a8092809f00cc01385910bd200b4293804f00b6001c75b925300cf051449f405b8c863ada027c0d1188a173402780371c0e1054005884b25b5013e2e6804f287a251432b8e82809f002c425959b1c4900de92781a90a2900ce013807d009e368c78080270066013c01b83c71e0e016c0ac893880b7513c1888ea4809f00cc013807d009e0c44758404f8066009c01b804f00b60c4472f405b8b9a09e41888eb6809f009c01b80291baa00cc01380291bc6101c21580591c0e15940c3833b226205a42514033804e00cc6d180370052001c1e3807d009e3a14704815d1de1013e01b8029000e0f1c0278e7b07de0e440a583211de9013e1f78e0f0296375a019c02700fa00cc6d280370052001c6bf8dab0c9a5022019c027006e00a4003807d0066197c014807d1c0100ce01b8029000e0f1c293804f052e32bc73780330641013e01b8029078e381c6f9838d1ba900de1d784a6805305347a880fd0b6616f40d381a103d2016c220802a804f009c123803700ce00a46c583131b5100a60138029006e013c00380670112528c01b8067195a0c4c669408996c22d045c883f703de574c5c2831d01cd019e2c8804f006e009c0168da300ce33142e9922d1bfd019e5a08b6d0fca224c460952a809f009c2c8802d004e00a401b8ba32a52094c66940378b2200a421c8605004e00dc027802d0bde3d2c47288e711a6209caca80670195013e01484390c0a009c0278221005a061c0628f4a809f32ac01bc04f0052009c01685ef1e96239c41380372b2a528c003800b2a5235e201bc027005a3d2c4739241006e009c0168f4b11e2225404480610052153c6504089804e00b47a588f1112a00a40058c6908b6104c2a78c8c809f00a421c8605004e002c5d28f4b11ca239c4698827009e14e4033c221030e0222027c027174a3d2c478889511ce209c03380072b2a013a033c027174a3d2c4739241104e00a400580672b2a54a45be4067a87a2cda014c0bf2a9e019c01480ad1e0e03b475740bf80ce00a407f8117000e02b40b18f071b46174c05f8dff1e0a108c14b83bb0fb6081c8c14163800e0fe42e98ebf1bca362c7628423052e52b410a882506360c744a38e610f7a06a421883af27fd045e07f80291d5e0c0478240ff80ce00a40568f0701db148c6d140ad8052009c5d14067998a00a60138029015a57bc033800b16f217c4005843a8197002c5b994a31add019e033954f1d6d019e0058067104e239c7a5802c815b00a42e680ad000e565441388e72a6e001caca8827111a0fcc7998e06815b00a401380ad0352032c07f9595104a251c076868e81ff002c07985231ae9032e0058067104e239c7a586a1005902b605695ef0832173400580f3245635d2056c00b00ce209c44687830127002c7274067ab2a2dfca9d8d7a805300a400385cd02e61fda027cb330fca2cd2014c50d198e173428680d10c1e239c92088e5128e00a4a5580ff0352376c04983ab08ee07b402787fc8053002ca1e8c9b28123232013c31100ce00a40138eaf1cd6001cae983151bfe07bc74482291b61019e6628029804e39ac00395ef0622009c4708cc7004e425c9b781a1030e10e4ae98e6b0f5207e40058f4b062a239446992670ec255c4056938f066215ba013c027000e019c2e983f90196493c0d485ed022e0e9c307802911cd045e0658067004e045c75781ef1bfe52ac0748da30fca) (ReplayFast.packedGroup 6 0x6260c98393063a17bc1ba818910ee23043068eaf0b2e1cba0d1c7c528961d8460e8e5f06c634a20d0c483282618fc34f41958b42146a0c4d28b24cd05f61e7965082d34abc9fc8077043901ee03d951a82bf111c60e4135872e105434d4129862a047e0b88c4082331c0c6554039a84e0f3445080d7007102ee2e885ef017503ee0b88c1c81bf05c45fa404f87f6210a00ac31102e201fc60e817100fe000c602817100fe04a4027831102e201fc5e7817103960c0c0d0817100fe05f408f800101be057c00a80fb00d6307a00ac17100fe037c0af8169023e005404f81890231005600a811e81bf05a40b8807f02fa047c00080df17e630d45ef87e5112623047a58c3301f6027c09a40df82d205c403f80df17e905a608f87550029047e0d0817100fe0c3c181817d02e201fc0ca8bbd07f205a403f8bbd023e223441382df040905a660e807f0fca2f82030c07f17de01844998bec8053239c4788895034600a46138169178500a61fd8bbd005230720d1c8f1112a239c1fd8bef176a00a45fe41359872306c04d8c1081bb05c45e7401582e201fc0008c3d02e201fc0be81a302e201fc6188171000201fc3388135002a2fd45f08c3b183a0db429384cd01b9005600a92d117c5068e0b8807f035605145468c3a834305c40e5419580fe2fd207dc5e70f524dbc04f90970c0a10e492e80fb10720f549e89526831349e4924417d803e001c5e34173857657bc6f24171860e00da0b4c41502d105be36e8deb0836399a0b4c3f911ce23cc47841678cf607aa0b2cd1702ca17bc01d41659a661ab44b141638ba20fbcb3e415f80020de20aec5e508e1056e2f2852a8117167c045406780ce2e8a0acd56103bd0536203823e829718dc1254143854206d209ac2350369047e03f811e8133101c04c4073839a01ca094c5d10369045e0e68002803f0ccc00f403b866600ea080c333057503fe0e6818881a71314069407f839a01fa076c5f9099d031625988fc8127161c01640378b36031401b8da880fb0fe40804037806e0c4c08b807d01fe00dc049884d0ba22bf478e80ed0a0a1684772407d81fe01f2049c0ff0126009c5d18d490be63314a4f85050b423b5a08bc0ff01262e8a080c5cd02b6025a07fc0370626164404980370b9a009c005802d00d634545be93ab05f20aea062c313006d025e2f981010c1d024e1888037806e024c6c440378126025c2c48eaf006e024ca2786e51282250c45f88c1018a168474c4097806e024c01380fd012e4b4427f85a10b363a6a04bc027012603f401b944f25a2250c27f88c11e96025a07ec5ef0be634b2079c06b1d7903b62f98679099d00de04980371d450376140944e818b13fc2e7845d0d0616bc26940938b22166c33780271a96009c0058d1100d63522021cf4b1dcd00de0218d8901ba010c01380c5006e161c049860100163abc6948e2b07fe1f3416e81c7287a521c72f8de3068224e420884f0806f03b401b84d9005903b606e8043006e009c00588e511ce48f492080c501da03cc07e85870be657ac300800b038e38aca1e8de481fb162438d40f39a1650f42c48d2a81db00dc01688e5247a03cc005804301ba239c92080c501da17bcaf580fd2896378a07ed55f1c5601ac2cd8e6081e7010c013800b1a1601ac2cd8d2a81db166c38d40e78ba21ecc3a88ebc81bb002c01380370086481c0f58b8f240e131447288e7247a251c75b8d292bd6510caa2946b01d61a1c06881b10b12251c91e945f2a8a07c401685610ba2220a068c6cb0e0a219c48c40c580863ad2049c043006e2e3a021c59b0086009c675800b034a35d4a1e8da2808719bc021406b8f563d2a021c043006e009c0358093018a14146a485991a6903160138043012621cc11285d107e24b3420a82fd056902fe2cd8d568127002c2e68d110ea20d0c10495cf1a3e10546a8944b19f90226a258d0880d7009c5a94037806e54c403585d1004e1a240058eaf0fee38aa035c037284e0f441f688a102be311406b80890be6105c2e8806b01d2571410d406b80d613f49664089804e00dca9885d105f6002c6a48d110ea2024ca26407d804e3522035d3bf02de04ba02dc5cf0d1900de013803700b61a246558b8f017e01aa02dc03700b601f4044859b0189032e041802c818b04443674089822203ca03ec05b004e166c044807c80b7002c02d8c9318e2357444692410b36195205fcd89293e1cbcaf785991d5d00ce3c08032806f166c01b40af872206fa056c4150b4a043c67b4093882a33f2044d5ef1a91016e0138c5e8087009c6a74037808614840138d290be6183c473882700b600dc035405b9956010e021805b0086009c260808918be33ac05688e711e2209c44a95950fca0bf467f4089804e13040448093015b183c2c882248127239c4788827112a565467687e505f633fa044c02718c9010e0448315082e17cc23080428113009c03ec00b1a2101ae0058e2a80b717cc20b84610486013e1f793448087002c64c4037ab2a3aba019c3af23ce10bc0d1802a80534f2434c40278b36013c013803311c200a401a80372ba601ac01685ef051e016c73d807d1d5e0e44021407d80fa2db202dcb9f00ce016a035c027006623840148035006e574c01685ef051e54a41a7805b25a236c202dce7113323a92027c0370016391a021ceaf0642)) (q (ReplayFast.packedGroup 6 0x1034000802d247610942e885f303e23d2c29388e7218a532ca4a96590fce232c92080a70d96017c0cb87670ec604540b5866f171a2e044af82d91ec10456337871a81f7000401685d1000603cc5d78b71006e01ac7a58421081a2dfc473949502d649040cc8b8904163d840db8b9481e701fc0018c3917fa016c59740c38186353a073c0031aa1032e1f78f328187135c70240b5884e0dca057c06b17ed022615d806b190501ce0018e0680cf000c789406180062eaa019c7630ece1bfc3d987b50e9e18aa001c06100660224033800b00c20bdc033800b000605c42558033057601cc20a80af016a4b3c28285a11a6902d60578067000605c40308033057603c4aea40af80ce000c0b88b53015e174401982bb00ce002c0018171016a12aa057c067000601841d080ad8f9a1e040d8407380e6019c00181710185019e019806700c20226a94800680cf018418a8061015a032c01980e7015e2f1c03380ad00c206f404440e780ce02b405780610196105c01985d115a63012064c1bb164102be030803705ee02b601982bb00ce02b42588d10815b00cc5bc406180c202b4179800a815b00cc7264067806601cc71540618066019c0b8801f000e3444337806080cf00cc0038067022e344403381170159019e01980071a9e00cc15d8061096200cc15d806100ce02b424080330576018420a85d1292a061c4298aaa815b018401982bb09622de2033c5f3001600dc5ec835b16410186019807300c205c400f8e2a80c301cc0198007018500ce03387cd00c2039c1cb80330f8a1e648c1403380c2019c0e680c901ce019c03085d100662224357808f082602b2019c0610d76019c01980e7015e0c54019802d0b0e3312073c0670f9a01840e6807301ce0c0c04195292896067401640e780ce0c5403387cd00c2073403982f501e5019e03080670ba60a6407340af8bde0b8c09a8c5680f7055c669406180c201ec05780c9862a0bd2057cc4100f700dc18480670b3618b2033c03319950186030831500f5018603d87cd00c200cc05781bf01060bdca25802d00ce0722057c037095602bc035859b1a9102be01987cd006e0bdc08490c109020894255806b02ce07742cd8c8280f7047c03d84ab03ad01ee0308d4f006602bc03d8033167d02be0888cca80f719eca9540678bde0fbc0578bb702222c8a030c07301f601cc07387cd01e60bdc01b8c1c8067018418a8061002a019c35d803307d23c12019c03300ce0e5c03d8587044a03242b8869a8193018403d8587044a00cc03382e3026a0bec682407b80ce1aec6a4806708fe00ca033c11f00c3019c019811b0cba00b42e8816300ce046c32e802d0066032408a89330f9a01ac2e885ef0d6e01ec61d80610b2e1bb42378cd1049a23bc13a828c823700cc08d83970d763c1404985d10275046e03380c918810186a9483ef00e6050c30888f1112a3ccc03040fda54600da033c0670066174407e811b0b0e00b40e48163872e04ee0ec832e823719bc01940fd8ba203f4033803307de48c417b84ab00fe17bc09d811b0d22184447888951e66166c5e2413b80ce48c403f80fd05ee00cc08d84b10b362fd208dc067246201fc2cd8b2881fb019c07e8d4f006e00cc62082e3012503f60338033246201fc07e859b17a503f61a7816280cf0ccc03386010efe120400080370bd203f43e68677290e0f3446e84450cea4cac0c0813d0b02163c9d840fd80ce120401980fd03921aec6aa40fd834a50f47824067805a00cc033803700d635241718c3a80cf00cc07e802d24620bdc2f783ef0ba201ac033861111e222540b18f3319fd03f6016806b1e0900ce019831501cd00ce07e8587006601cc0648eaf0d76307207ec0330c0a01cc07e81c71d6903f601980c900e600b430280e70f9a0b74a8d876103122c945b38b8102361362073c0731d69032621c860506661ea401b829d027500ce064858700e603f401980e71d6a1f340d140e780e6030e08481ed0f9a0782019c07301fa00b406485e7006e05b4379840d0ba2313c10986a90c220334472923d01ce0bdc01980c31a61039e03986a90ba2182408480e7171e1f341a0819521a107b65c98d3101de37a20bdc07f0ba2306c5e48b250d1a2fba073cb931a6237a412b8678819301cc064848101ce1f3404180f382120782073c0371d5e1aec61240c980e61a242e8802d01ce183c472923d02f603cc3e6944b033a03220bdc07302f604241a090c10f9a03ca073c0e703d348c401b417b80d62e42073c0730ba201fc00080fd02f6239c92080e7006e4922073c0730666174400080fd02f6239c920871b005a1aa41fd806b01ce34ac17b86791bc9078639f8b8e83bf04f40c040018002120401b407385f201ca0eec0f1167d01ce188835703ba077c00385d1085a01cc302847b0626222419788e510e21f443f587bb0ec2322414f8e808237239418e83930836064c3ff40ef8ba24eaa040c08101de046a0efc1dd06261b0401685d103be0c4c6a7832f11ca48f412f8e0483bf17443328b5483bb0c1418981d7806e31020e5d4530029072601b8bce837f03641bb41bb80a62d220d8c4332bbe1c9c41087070d7e568c48341af872e225443783450de906b6b1f960483570df4167405983f21034b06865900b219fa0d3c06d0385062601685d1183a397c0c4841b1bc5) (q (ReplayFast.packedGroup 6 0xdc25580290196224c4608f531e96017c6628597196d00a60868037095632ac440859b1d5d0056000801d0016001c0018033002a17440149536802b002c003801d02e2596c00a9536806730740b88b8e804f0fec21188e511ce251c92087bf00661ef200fc1a90d6500561f7842325910006000801503d20a5200ac015021a002c000803b003a108c00f81431862173c34b8c4106460aaa00fc10d001600ec016842b000e4e9c03584511e09000600e80150016001c00081e9183a032c4469241287a30ec3e385050b2e30a2000c01d002a04342f8800b000e00040af81431862173c00f4001821a0004016801d0016001c07e802711e222540658f3d1d5d009e11e8042802b00540e58026802b174400e800b000e009c0b880151882144c60e804f0073079401c404f98761d44ae740278016001c013806b174603f4594403baa9e0532013c4ab004e2ca200ec01d0626019a00ec05b0016001c001803b009e007412788931182165c7a98ede80b7002c003803b0d76000c783805b0b0e01e202dc00b000e00ec02d80031112333202dc003007603fc02d9453175501860f285130071016e02785d1000600ec07f800b000e0074127889311820cbc03081e51e19013e005800700761aec0018f06807f10ac2f484072512494c46e836e807700fc01b83050016001c00e841507f605c42da401f882a044a005c003001605c401d801f0576341c5e285f1009e315c029c5d300f9013e01d8003003e341c2f8800b02e22f1415d81cb19f21ab41cb869a803f00ec0058171003e344401d805b00a6013c62f85d10be201f6a5082b680b700ec0058171003e344400581cb00a6013c2f8803b026a34a2029c00b00760372027c0e70077002c01d82bb0ba20fec06f804f00763204005803b01be072c15d847f1bc500ee2f981f1001610842e8803b00b610040948053012e1f9c30796632cb2532c0a388e511ce0b4c04840538016016c029812880b700ec2e8800b02e2007c02d807d00fe136c2c38cc680ff002c0b8801f0ba2072c03f800b02e2007c01d805b00fa17441fd85870396136c9a28eb080fb01f464986bb198901f62e881cb00fa01fe3258e2a80fb1aec23f8eae80b717440b8801f177a30140e583fb268a307201dc00b02e2007c001803b00b6014c727403b8016000c02d8ccd02e2007c001803b1c9e17cc09a40538ba6014a03cc0031e19016e0b8803f8006310a01dc1cb003b000c75b400b801633f406183130ba200ec00f800b003a01e4211807d007e12ac02d403f80be00fa03ecb1b16923c9c5a64079803e000c5ea8d171a661ab4047401d803a002c62f405b8ba634a49158cea807f2f244448d0a8077007400580c3007e166c01b84ab061a108c2f7805b00be34ac7a5872111ce502401d405f8846067a02dc5d11caa316a01dc03b18b61d7c68c403f8016000c05f80370956002c061800300d60c340b2401d81861744189801c8077342c0358d2a803b002c01f801d007617c430788f1112a142c694403b80762f3a00ec03f003a002c061859b006e12ac91880370be2016c7a588f1112a4b4c1868f4b11ce4904472894700d6149c2e88037081a000cb268d271a160ebc0b594390e8a1ecc3d7812d0782131a02dcd3f047a23c444a92d3061a34aa01fc00b01cd00ee001803e803b2d4c005c5f3003a002c01d805b00be01f4255802d1902358c2c280791bd901f62e8807d09b62fd203ec2bb0006322c4448bfc80bf03bc02dc00b0076007402d80932cb6136c594405bacb6007c0018b2f168a2dfc029c3fb009f054c04b403b8b360072005c01d001600ec5b5804f0b2e358c51b8ded0a0a03b2027c00b00e500ee00e800b0b3612ac02780732462109415d807f0ba22fcc01d823c809f000c5b88b1f0ba2136a01fd23101fd00ee1fd85f303e223944738947045a49043df87bd07c61ecc3b387630d8a1d3c317400b803a030c005803b0956042401f80f10b2e174425886790a0a211413d403f806e10842f981f100c217445af8b7916520fdc14b93450c1e598c5c788e517060ea405a400b803a00fc01b804f04be48f44728f5300be165c029825f247a23947a9805b006e002c600807d17b9017e001859700a630ba027c03f006e002c064804f098a017c0298037163a01f61fd80ba80bf000c0298b2e809f00dc03f80f3164e013c58e403f81860c3400e923100fe166c0bd80f308ae2ca200ec0c300be007401f82bb020201f4641811102e60c3401b817f17ee054c3ed90f080fb0aec03e84ab006e1aecaf78bb480fb0aec03e8088807f03bc00ec05f003a0aec5b695ef166900765d1805f014e030c00e800b006e1d0200ec4250ba207c42558f4b003a239447388f129965254b2c87e7112a065c3b3876305a601ac969803f061a2cea053c5f3000614dc5d78b450016102401d83cb1e96557c47382511711017e061805f015e029c6ff82bb0d762fd2053c1e9014d02be077805e814f01fc000802d01de0aec0578037061a0aec2e880a7084a03ec6fa8a3d1bca140c0d285a70b7e1fb434b86df0db21d24343862e81f701ac15d40a78ba2000c9d582bb00d6383a02fc0c300be07a400f87411745017e000802d01f6029c08a8037061a017a08ac001005a01fc00f8b2b00d62c82053c2bb00d62db202fc5d100be192c5c8405f806e) (ReplayFast.packedGroup 6 0xccc0d5841900be06c40478cb70bc60332047c5df011e57bc61541a585c606920dac1ab172d06c62ca805e83570c5476e41a988b23b620d2c5830059068e6e182f31ae106860c9839507910676241863f0c7a06720cfc1c110122d420ced2af0032006c16d413188a60c5c098416da1ba434c8508bb121d504760b69145227a12448a040398316105c08682e30dea024c01c408b8f9e022c2cf88490b16346c08e414d833a162c01688491cd21f3ca8d814d0ec20ac41788e4c833b0fd42c5802d1a6a212473483951c45065ea14805a832b177c1f98443289a22343a2837a815f0fd41ff80ae831b00d40054029805200ca0c5c035004d06260d583ea82db05b424d8495227505ae0c881931a3d054e0b585471ce501ee726815300f5060e8f691f309264162077d0ff03a244f2048c395072e03ba040c081012e108c048408188321054040405d882a0a5c02e87de83030e7c30d417b911a209c3e54173895e4f1a09cc555027105c61e693b882cf059c37486211cd9046ea6d811a82db45148a1848f227d05ae2a3818f1a81059e3748167093a123c8354167a0c6125c90041658b6e4e920b1c3f3082e58da03dc07b1c99057e203826082b3060ca91802a81ff01fc06180af1e4e03fa0a6d47d0bfa10e41b0960d02b105263ee881e8287063c10b413b87fa202c15c41378c663aa209ac2f9064904c6229902b03aa434a096c6e51dfd04a642e8d44823f06440c98d2282373d9c79781cf1ef9046611381178626007208ad17b208e075487441078fb60072066c40d018248bc22283dd019a19d408393c280030004ade4113800215a2088c0010369040600088c281ff00045f240fd800235a207dc0011dd503ce0008acc81df000471040ed8002398a073c0011aa5037e0008eba81bb00046da40d380023bda065c0011a2503260008d2e818700046bb40bf8002390205ec001181102ee0008e2c816f000460a40b580023142058c0011b3902be0008d8e814f000428340a580022b8204cc0011bf1025e0008de6812b000461f409180023b22044c0011df902060008e1680ff00046dd407d886e4fb203cc10d00b501ce31c829280d7178ca8140678002166c2cf831519b6395caf78f1880c30004664405f80023b6a02dc22b003f167c00f40598ed60012021c419246a510200fc01f007f0bf400e4039800200fc446403789061a540d0401f8b3e000400f8027014a002a01ac0010149009e0008e4a803f167c0008e030002007c0218039000200d4788401f806a010c00e8027249e16cc2f683090b36007c3b080011e06000420a8811287a24e44a0894710b651046dd80371519007e92785b3075e52ac0d48431003d014e0008f02806b00040058043003a009c19987a9006a574c9b790970c0a10e4a9387cd030e03a4aeb86fd2a3652143b080591e06000420a8751009e0a5c99f93390ab639d2027c0011b4d010e000801d0086009a00fc01f070e0b5c1e793290421010e26a8eb2807f490463b403b800239fa01cc09b1cfd009e2cf8027006500de0a2833d08be0832019c0011a99009e2cf80011c06009c01985f707f63d62019c0010b3e2e9a013c59f004e0c4c0014029800203c47014027804e0074014940b028a4e9c5468dfe8053378c013cd4f175200740f880f108423ad420387dd22660c14740831d2afe20cc4878da8803b000478740158002380a005c001174d001e0008f1080073acc000c00105fa000c00381171c99000e005800105f6000c00a800700ce1c0c44988c10be2174404a86108007001c00185f1002a1c0c44988c10315000e00386bb00063c7200ac01500163ad200ac2f90001001e003800b85fa0002003cc41006e0bcc000c0010626009a000c01d00521064005800700020e5c2f8869a8003000400a8bf5006e05c4255401580022fd42cd8014805300046f140278002381200ac015001600040038089110237fa00ac001002a03f45fa4015800200546ff401d800201ca00ac00b00d6001a000c0270626007400085f10016001c01980030016009c2158015021a000407f81cd000e0ccc2f48099080e00fc929821111ba4c74067838b0052165c0b481310f422052014c01d0016001c0008015021a009c00180ff013200b44319505074a3a02013c039003a0054000800b000e043404985f1026a073406984230be22a542e883fb07c6183c3f3965911ca23ac01387010dfe1d8c2cb880f0dc23a6439785930162020405e80b70bb20c7c2968149031a04da00ac0010016001c00e8029002a0c542f8965b0c1e239c41390f3167d00560148001002a002c00180ff003a001c04c9453174a218c3e14015800200740058007002a26d447388f1104e22548798118802b00a4001800101fe0734005803900c2000400e85f10016001c00a81ea8073000400e800b000e00e44da801c807323c444a870310ad005600a88f08053000400e85f10016001c014803380a6332a014c0290006000407f9453175100a6000801d0016001c0148ccb0846174c0478eb48053000c00080ff039a00740058007175248c475a8da90ba21aec11b8f0509fa00e200ac8950e062e3a000c01d0be2000400a803300522ef4a518be1061a3102019c01500520c445944029806e0c1400ac001003a108c2f88015005230742308bbc80530074086800b000e)))) (q (q (ReplayFast.packedGroup 6 0xbe04681ff022617fc04781f906220c1c2f08511113e02941588f390b3a162c2ca87a10f461e6c2cf80f5188202b4218893d044205a4091812101f201cc124936b2bb20a4c207813f005e035415f84f6815b0ff40748eb502f6110a052c1130bfe227c3ec809b860e36a2046c1130bfe07e405280ad0bc2144444f80f50162026c450806301ae5a2c16284f3011a59cc25f872d0acd02c608980ad0562332a056c0a5062a332c08985ff0bc6065c157809b0b2a1e84268968b00e6048c0938ed4814b1674089408d8136044ca1388a100c60234111409b82264f0c37c81210699023609182c500e5019e18883071b221b94776403390524dec1534029834a00a48c48139232500a60ac814b230900968ba9173028245e200ac5df07e607bc221944d0052222c446865b045a209cb1180150162037436c83c528f500561f98443111a209cb1181ef111608b42ef944d0cb615fc36d829701a621fca3d873705a1003604d800100c20fcc1af81ef014a001c02785df083248ac0058067066600cc04781e7002a007404a8297088651347a0857f011a223436b80fb10fe209c2898737004a5854a8a805302a2051c05c832902b6205c02a800c806700040038067083201842ef80a507e60d7c019808d08d648f44a387bf28821a1c3b080ad012a59240b192510f6a196c39a86db046102b620c808d247a517c0c3832707420a2c35c8015079a57ec3f24067883201842ef922b0016009c79380670129026e000800700c2026c0138f27012a57bc2cd8052805302641b880fc8003000400e89330f9a512c05680670016042401490c080030004a25801c80031ee403e81b500c206c400180011c2a009a0dac933003906c600e80ad874602b20d7c05903b506ae8fb91ed028247ca0d4d2e30f4d06968c891870282467a076d0750286486206cc66700e501f662180ed012a036403e87610d9221240418595182e2f4c6268a7d188d03662fe87cf0222227c041802d109203641df8bce81b303640418849038a5862076c0ed188506260fc840f031103b604a84390c0a58341109097010604442f088491e720cdc92e88a28123024407683930175068e001803900650686832813920d9067e9059217028641ca00fc59f021a0634013810d0b3e1644016801f0b36014c440806080fb1f3c03e4199801e11e209dd1a9231e056409c813b2361065e08985e30bfe04ac0928ed4832b177c7a041838b2a1674a19418185de58fc1a34177803e1634016415580b240aa09dd65d233901fe03f857f0111038e0aa813a819b038c06640a7891a029a011c4a5004505d624f802282df14040114167893a008a0acc49b0045053e24c8022829b125c011414b892a008a0a1c4930045050624880228273123c011412988fa008a08ec4a10045043e1f781ae820f10c40ac40eb83c604e2074d65702dd039e322814a81a315f40a040b78bc624d402288f88107162c06880830039024604880b681a31b040018591002a0fd407580e9000203442c38095004e0c740a180e70ea2055c27240eb8076043c00e40e98cba0072068c3b50b1603443e6801c81a3521c1e683d70cee162c195877f01a21e9c00e8175029d03463498669010e1c1c00e40ab8b2a187430b9398810b04642c5815f03890166042802280930444024850f188101262c580d104b60d7c9fe811101ae502c0248119015600b40e2859d0b2a2f3c011835f0332016407b934f0f2e11e408e40d182be304a066c6f7033e04a4847406d80da57d44a481c2817b02f401140c19a9e064478540178046005c8c740bd8306524c82a849723d502de05b83910179023ea0383030039022e159802280e712ec0b3802280bf1174011405b8fba041a011c02306263b72011ce990116016c02f8023109239a46e88073196e0fcc04780c102220e542ca858b005a06845cc94011d9d03062cf805e811f01cc65b83f300be008c4248e690116023c2ca858b0b3e3b9401681a11859023ea2c805e80e7008c02f859f011601cc0a69459185901ce011805f0b3e01ca045c05f0b2a008c76e805b00be21246e88e690f9e167c1208cb707ea162c614805b072a121421e8def1dc2222c711885f10e2200c69b40738116044202dc05f00461b2476e40239dbe06ac5cb805b004601ccaa28951112a35746ca40738046017c69a80731b29016e0478d35036a017c0d580c1196e016c3b083f5083207c42fc8457019a559caee888b111a30a46f6923d128e06a4502944328be1efc2fd8e6901d203ac0c386fd0d0e49dc068858325423b5c2c085251ebd03360118d94818306d401184190bbe48ac6ca408f83562e5c0118d9500be01ceab38edd05623b32011c0cd196e48c40668cb70832023c0118e69064e0e7c0c0942502ee1d14a2685d70bb63b3a011c08f00be033465b819702220fd40d59227140a222c4a39409005a008c1848d3a80470e54122805f032e06ac14280c1245e008c1ee93c307b201d41da8072811f017c0668cb7032e044404781951cd1023e04781b50552017c23681a308ae34320cac05f0356489c44589472812162c01640cd8612023c20c81951c99026e1cf825c811f017c2cf83ef011e026c1e18d350356017c0d28ed6813706d46168bcb05ee17e47ac8bf0811f017c0d58419019a00b404d8e6908da32dc2ca808e819b) (ReplayFast.packedGroup 6 0x74481a814b2061029605280d9220e053488440ff809a138c23c94e30c6e012a07dc111004e10a2069c0d309d6045a068c5c90ab203443d340d9814a03ec08e910481af03fc06b409b81b2026c0ba811d227903e609080f90236053483c4121a44248640a790748237052c07c4119a0b2415c0a5905a822f0bbc08ac06500c1043e0d5810f027205648fa410fa3de052c8f540c5809e018202bc057020501fe01a805901024ae4028855509d2137c06280e30c6e043c09e807f0a75044e02c808108ea11cc00886370c6a066c26180e2821f014409e88f92c4d043695784830c660662083d2af0906006ca5e40ff81fe052c0ac90fc81ff441c09c9100814b029481240fd833e06840b3814d240503ee0a7814b204903e690d811d20dd03ce98580e281e3439c871814121c103b6139809681d301747e340e3806a172206fd11d223604e488c40dd8236044206bc0d72211036e89d814b227d0366819902f02b240d203bc1f90126088403b8c97086a4ea42b640d7a20a050487f40d5a82e109c91c4069809e07f4938400180d20002046c08d0001034e0c18000810b021400040b7816e0002036c06d000102ae0558000819f052400040cb82be0002064c165000101ae0358000818f134400040a981520002061cf39000102fe15780008177092400040b98562000205ac7d7000102ce7ab80008163502c00040afacea0002053c5090001028eaa88000813f4fec0004099a7fa000204bc93d00010256a2c800081274f0c0004091926a0002044c4dd0001020e30c80008103185c000407f8b1a000203cc58b0001019e3ec800080cb17fc00040638a1e0002030c62500010176311800080b3187400040538bc60002027c5e1000101262ca80008087010c024907302b241da024c17502ce487a021d20f20ca0474905403f8b3e000201cc039175100ee2ce8000806b00042ce80f4803b17242a581de801750b400040078d7e1472001d13d228205048a24001800200bc0054001822e00fc021801d021a0bd4001801d012a00d4048810d000200ec0c5831d000e54f40494043807e068c04a403f803a04342cd80008073043401f802d022e4ff405983130072046409a8d4f01e2414cab6403f8b16045a01cc117021a00e40bb80488073167402c402780ce2ea200fc06500c50056a76938a801b446c88f81412231000e0da8117007e020401c800d0222000c029801f0b0e009c005809f00c2385403f80150329009e006800300a600d401380c32ace02fa013c00300720034088803f01020eb400e8053021a1afc00f8587005a02bc218804f0dea223c1cd888b128e22341cb956701320224079805d0bea009c3df86e10db61d843b387630b56231448088611fce47f4398890f23ee0c6c0538387030e06ba006c01d05fa007401c8053001a007c001800b031a0fd40408443111a020c0308431008601e404b81b9036610fc394873102b9025e1d682e107120e1c136826b065a028c21f87310585010e00f8003001a161c01687610085021eb02896a8107209caad80fe801b000c00f809f001901e635f83ad0bce0b843d387590aa6155c04183cf065a084c06d843f019e06e403c40838862357c1c2838704da06cc04380a3087e153203cd491020d014e184801c808751ec00340398b36007a013c5f50085007e00e83130006003408c802f00030634013800300a6000400f8039078602d201cc3350129007e0c68027001601e403095ef00a5000600f8313010600bc0168001031a025401c80bb01be03240ab85d70ea20bf441a8421012d007e017801f001500e6000802f031a020c016800b012a00e46a480cb0bae1d444cf8157021e2342000c02f05ea0c4c017800b031a01e4000860508721ea43e695292a36190418481888067247401940698bc24eb2033c16f1dd9018e076920c805f044c2ca806701620c4475880630162019c01783151ab1018e18a81130172031c49b812b00c601a4058802f060e105c2f18f391b520fc422d888b111a48f492080d30182517a069c12d04e1031e05880671c9201a41e180c681730bec11c802f0162019c2d2831500d202e478a40c78162019c78040b987ea110c44688272c463362058c58b022502b681f815920890296813814b20450276052809d02ce056482d40a5a3da41640ba91f6813b415408e91ee813745140b3913e811f017c8c34067862a019a046c59d09ea4a5409b8369097e120c06c808680af1e9402b4067862201a40338eb52c920fd491e888b2b0901a6089859f062a3102033c02f1a9d01960328139029a419a032d06f02ce4812020d04f231e050c8ce402f862a044c017859f188100be034802f0622023c0468307008216a407481611dda01940638da880cb08bc776404180d200bc776808d0226165404d80c700ce0194099954d0082209c1ca8489111a577474a4067811a00bc77680c70bba023c1888de91d7a019c14b80e2808302340178eed0136031c02080a5025d01060898595005e3bb4183809d14f20102052c113211616540178123203616740b3811d210e00248464069822610c449e8121011a00bc77683071b52031c034861f212901a60898431127a03e412485ff024a1654091802f283604441d694af011a3bb42ee83070c4a16743d0879b02d201cc03486f722d6393408a829900cd)) (q (ReplayFast.packedGroup 6 0x444000803b0a3a00240458025000e03c40e8800c800f00bc01d803f00920ce400a80450032006c00980b68007000401d8003005e0044003808a80270c240704011805e00ec03c803f23be004c036851d05fa0f62004c03b005e001a001c001007600bc01486bf004e00ec01487a1235100060198011007601e401f8049000200bc02e807f005a000c0048039003a1e5c00280478c06449201cc11114f204c200ec001006a0164040805d006601e402484df0b920074009853b28c61cec3d3401d800200d4019808100b2137c2e48063009200fc03c803b0006002403f802f08f218dc29d801b014204c46204009806a016404082ef08f211d431b84df0095000e000803500b2020402e8033007601e402480030862088404b80090226137c0684009806a0164040802f00760124335800909be291c2e480e72615000e0008081005e00ec03c803f0092000c01c866a800700fc01d8001005e020400180470d69000e000805d007601249b58079007e0a4c001801d012622649908116803b0174017803b00924c8c3d38a472499000e17380b2800300fc03c801d0002019401780030073226410f8221086a291a001c049007e01e401d8033003a00040328039005e03d49b5800308f250cc23a863301720134028960d112e05c418c405181420a4c95382e701d90136027863700ca138c2768839261614ec21a82cb043d000600e8065007200bc01d8049000100e601d80490f42031400440018002011c218809726d61fc45234001a86611d405d80a90001007601780490076015c02684790c6e19ac02980c701ea00cc0088079007e00b402880670f26020c02a801b0142007447d8038804301f43b58b22803b004401d8049009a19ac926803f00f200cc07a80c708f218dc02a80210036014c27180ff003a03646204055809a014c47c853b09d90146024803b00ae013423c86350c66194433580530186004401f80510e1a03e40508055236246748d491c92375014602684790c6a18cca19866b00b61cca026c04d00a2024202bc0570d7e015c03380110076018402380f880c3015c033803b009211e4a1984750c6618d4399809500b70bf438a4057807e000c0178079005a00ec07a8033002201249b580570f421e4c041879b007203ac17781c523be02941ac847908ea1fc414981030c6e0c6409f837f26160af40348075203900e600280390ac645d48c8919306ce04748208047014201bc1c4816b1825015e01f802f002200ec024936b00b6013402380511e3e4074030805721c6407c0a690e480c300ec07c405b805e01e40168011007601243358475098a46c48ce91a90252040201cd11b223e052c88e4033806600fc163803b00924dac03c81f9038a0f4c1f083531efa3d9c7c989b91f3500ce0fd81f9007601249b58079007e00cc17781a7038619ac0c2403387b60f841c387931f8d004603c804900760432001c03b00f2012401c810d00b60c440018061002200ec019809a80b700e403c803b2cb900ce189831100c202bc01f8079052a00b408f803b00f200e402d8049006600da01cc05b0622000c008803b003e016c188800300c200fc14a8039096a083a01cc03b00924dac02d831100060184008803f00f20a5406c8051250611e43d3803901962b4407b403982fe4c3c201950e8007021401d803f002201e414a804906260be41488003007204140b9807a8073014c0434003862600e403c803b007e0a44024801502e60184008803f052a00ec024905125f2035c08781d101b6000c0ac81392285021602d8061010901ee0bf807b01ad021613e80ee80c3004402d803f00f200ec0248085011201942158061089200bc02783cf007a29e4a23829100510226177831123bd021601f80850022016c01d8079009203241898099005e05fc07d804f00c201940e29417080a060404680d309ed004617c803f0112012403c803b00b60044b45802f014e4c8413f87a7016204649268a47014502c601d808a814f016c01f8089009201e401d80112d1600d402c8081005e02c405a81c501aa1e5c14980a7011502d60fc80a308562f4416588390b92518c06a40b1862600bc01d851c8133016c03c803f019e0cfc0e24011805e0be4008408985f200bc01d83130a3a016401f8295009202640588ad1089e02243be95ff02fe4aa49c28ec1080a04c497c81ad09f102c604c879100f200eca098797015e016c1898059005e00fc14a8049016a0a1c13e81352cca03bc08280e5019a021e05884070cea021a04cc0af00b60c4c017803f00f20a5401d80b504fa03bc04c40b5818205545d44099862602d4017803b0a3a02bc02d803500b2020401f8079052a0a4413e8173026a1e9c08280e5019a07dc058809909c24b8c05540cd805e00ec01f830504fa0a440248015019903963888109004a074488a82d5214d033603c802d007600fc0d680af218e0c4c02c8081052a033408280e5016a1c440b640e5815e0c4c08d80e5213205b2072c05b25aa022408580e50a51046e9c2808901ed041602d807900924be49b086370c664e143d380890f1503368698191019903be29a9416802302048ef803d00220bbc213891081b7035c07781d101b501d603a810481b30364052411985de07141c08117a49a1e9a06cc0d91ed2073c0ea814d2269036605281191ed2) (q (ReplayFast.packedGroup 5 0x148d491b102b204748c78071209d001600180010f461e9401d91a92362052c8ce4003807601e401f80490102016401a800302e600140318c41007600043d2803f00065a2c024807902e64abc00784830c6611e4004801b00b2020401a8005020e03a407184e111f253b4017802d0f3e01dc3d180068013447c88c81752055001e0c88d490a8246fa002d2af001e06740fe81f703f60374a76802a8007000c0008799000a00bc3d18079008e00b2001c02f00021e9401d8079007e0124001808b000e01640408899038a11e423a81f90c6e137c0794007875a0002001c001007601e41d6803c800300ec000800700ba003400b8007000601e401d8001001a004400584e1001200bc016805d007e012448e81732d164abc64b941329da0e24002813100620082008cfb11f4205040ba8fa702e63cba005c00d0006001c040805d009e000401d80790092038c083801680130044001800700ba07dc006802f000200ec03c803f00920024270809f081600dc005808a8023001c02e800d000200ec03c804900d600dc00b4009800e0204001804f01c6003401a805d00f20124004400d80f200ec003965d00ba00041488040801719d49c54007800e00ec03c87a1000204ea003c0010076001c039968b0136004c01d80790002001c01f807d0f7201cc48e941300860e241764007800200ec03c81730051000e000803b00f200fc0888003001a001c0088059001605cc009c09d03a602b48214011800601e40b98011010200d40068007000600fc088803b00f201240ce8f9b03a63cba008c003007601e4a098011006a0034003803b00f2000c48e803f0222012400981f900ca0672009c389023e3a340c78d588023019c08a800d000e00ec03c8003007e04440008049282624741c48153005e00b40c881791a9205bc047400d80765a2c001400b807601e4001891b278a00fc024805300b253b401786bf01f5001e03c80070076597400140078006000401d80790092001c04d808100b200d47be819c801302ac09e94630351001e001807902e5000e01d80070006000406f80090076000400387a1003e002401f811100161e8400380030076012435f802f002a009c119400b80121e843cb8007000600fc0888001007601e402480bf001a06446a4800b00be054c1c48283003d002e00487a1000e02fc024803f022201e400681911a921e5c0018001007600440a985d700150046000879700f200343d080bf009206446a481930076175468f800b8a4e1a9c1c4817d0016151446788af050602f407e81d30ac6008a005c14500150036017802c8013001c000803b0051001e0178003007e) (ReplayFast.packedGroup 0 0x180010f461e9401d80790092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33805 : (runProg 6 (evenMask 217) (s33805,get4 s33805 0) p33805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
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
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z6584,(R u1 Z3 1)⟩,⟨(R Z692 u16 16),Z4250,Z7735,(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4981,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2420 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z146,Z3591,(R (R Z6932 u16 16) u80 80),Z146⟩,⟨(R u84 Z1023 84),Z4487,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,(R (R Z5107 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R (R Z5683 u39 39) u56 56) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z3794,Z7251,Z343⟩,⟨(R u88 Z1236 88),(R Z4660 u56 56),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2043,Z5229,Z2043,Z2043⟩,⟨Z2805,(R (R Z5817 u39 39) u103 103),Z2805,Z2805⟩⟩,⟨⟨Z509,Z4062,(R (R Z7442 u16 16) u80 80),Z509⟩,⟨Z1406,Z4838,Z1406,Z1406⟩,⟨Z2241,Z5447,Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z6244,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z6754,(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4351,(R Z7807 u64 64),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),Z5006,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2475,Z5593,Z2475,Z2475⟩⟩,⟨⟨Z189,Z3641,(R (R Z7038 u16 16) u80 80),Z189⟩,⟨(R u93 Z1077 93),Z4530,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R Z5130 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z5716,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3847,(R (R Z7303 u16 16) u80 80),(R u88 Z382 88)⟩,⟨(R u29 Z1261 29),Z4738,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2081 u103 103),Z5252,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u88 Z2875 88),Z5856,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z539,Z4104,(R (R Z7463 u16 16) u80 80),Z539⟩,⟨Z1442,(R Z4872 u56 56),Z1442,Z1442⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5480,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R (R Z6784 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z4399,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5032 u39 39) u56 56) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z5620,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3677,(R (R (R Z7081 u16 16) u64 64) u80 80),Z262⟩,⟨(R u88 Z1132 88),(R (R Z4592 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1906 109),(R Z5161 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2673 84),Z5738,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,Z7362,(R u65 Z447 65)⟩,⟨Z1323,Z4761,Z1323,Z1323⟩,⟨Z2156,Z5279,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6016,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,Z4148,(R (R (R Z7488 u16 16) u64 64) u80 80),Z559⟩,⟨(R u29 Z1471 29),(R Z4917 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z5510,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3237 u61 61),(R (R Z6342 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,Z6840,(R u1 Z100 1)⟩,⟨(R Z959 u20 20),Z4442,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1730,Z5066,Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z5656,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z296,Z3741,(R (R Z7192 u16 16) u80 80),Z296⟩,⟨(R u88 Z1175 88),(R (R Z4629 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1954,Z5208,Z1954,Z1954⟩,⟨(R u62 Z2752 62),Z5768,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z488,Z4010,(R (R Z7413 u16 16) u80 80),Z488⟩,⟨Z1362,Z4806,Z1362,Z1362⟩,⟨Z2205,(R Z5309 u56 56),Z2205,Z2205⟩,⟨Z2999,Z6148,Z2999,Z2999⟩⟩,⟨⟨Z594,Z4206,Z7554,Z594⟩,⟨(R u93 Z1494 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z5533,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u126 126),(R Z6448 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z6616,(R u1 Z11 1)⟩,⟨Z714,Z4318,Z7743,Z714⟩,⟨(R u93 Z1531 93),Z4986,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z5566,Z2435,Z2435⟩⟩,⟨⟨(R Z164 u20 20),Z3613,(R (R Z6937 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4510,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1815,(R Z5111 u56 56),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z5689 u56 56),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3810,Z7266,(R Z350 u103 103)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4676,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2067,Z5235,Z2067,Z2067⟩,⟨Z2818,(R (R Z5823 u39 39) u103 103),Z2818,Z2818⟩⟩,⟨⟨Z513,Z4078,(R (R Z7447 u16 16) u80 80),Z513⟩,⟨Z1410,Z4848,Z1410,Z1410⟩,⟨(R u108 Z2272 108),(R (R Z5456 u39 39) u103 103),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3044,Z6272,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z6763 u64 64),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4366,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5013 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z5599,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7054,(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4557 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z5139,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z5720,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z392,Z3853,Z7309,Z392⟩,⟨(R u93 Z1286 93),(R (R Z4743 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),(R (R Z5260 u39 39) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2881 88),Z5960,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z544,Z4118,(R (R (R Z7467 u16 16) u64 64) u80 80),Z544⟩,⟨(R u124 Z1446 124),(R (R (R Z4879 u39 39) u56 56) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),(R (R (R Z5484 u39 39) u56 56) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R (R Z6789 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),Z4418,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1655 u80 80),Z5041,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R (R Z5626 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z3707,Z7086,Z275⟩,⟨(R u88 Z1137 88),Z4596,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1934,(R (R Z5167 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u49 Z2688 49),Z5746,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z462,Z3881,(R (R Z7398 u16 16) u80 80),Z462⟩,⟨Z1341,Z4771,Z1341,Z1341⟩,⟨(R u108 Z2164 108),(R (R Z5285 u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z2953 62),Z6032,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z563,(R (R Z4159 u39 39) u103 103),Z7512,Z563⟩,⟨(R u29 Z1477 29),Z4926,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z5516,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R (R (R Z6348 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,Z6848,(R u1 Z104 1)⟩,⟨(R u84 Z969 84),Z4452,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1737,Z5089,Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R (R Z5664 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3760,(R (R Z7197 u16 16) u80 80),Z300⟩,⟨(R u88 Z1181 88),(R (R (R Z4634 u39 39) u56 56) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1963,Z5213,Z1963,Z1963⟩,⟨Z2763,(R (R Z5790 u39 39) u103 103),Z2763,Z2763⟩⟩,⟨⟨Z496,(R (R Z4019 u39 39) u103 103),(R (R Z7418 u16 16) u80 80),Z496⟩,⟨Z1374,Z4817,Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z5426,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3017,(R (R Z6176 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R u108 Z607 108),Z4218,(R Z7611 u64 64),(R u108 Z607 108)⟩,⟨(R u93 Z1498 93),Z4965,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R Z5538 u56 56),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3321,Z6512,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z6672 u64 64),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4331,(R Z7758 u64 64),(R Z721 u80 80)⟩,⟨Z1553,Z4993,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z5572,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3617,(R (R Z6943 u16 16) u80 80),Z172⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4516,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1821,Z5118,Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z5698 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z357,Z3818,(R Z7292 u64 64),Z357⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z4694 u56 56),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2071,(R (R Z5239 u39 39) u103 103),Z2071,Z2071⟩,⟨(R Z2837 u103 103),(R (R Z5831 u39 39) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z519,Z4087,(R (R Z7453 u16 16) u80 80),Z519⟩,⟨Z1414,Z4852,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z5460 u56 56),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6293 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z6770,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4381,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5607,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3661,(R (R Z7072 u16 16) u80 80),Z244⟩,⟨Z1113,Z4562,Z1113,Z1113⟩,⟨Z1854,(R Z5144 u56 56),Z1854,Z1854⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z5726 u39 39) u103 103),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z406,Z3857,Z7318,Z406⟩,⟨Z1304,Z4751,Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R Z5264 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2886 88),(R (R Z5972 u16 16) u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z548,Z4123,(R (R (R Z7478 u16 16) u64 64) u80 80),Z548⟩,⟨Z1451,(R Z4890 u56 56),Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5490 u56 56),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6326 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z6807,(R u65 Z70 65)⟩,⟨Z927,Z4427,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z5632,Z2522,Z2522⟩⟩,⟨⟨Z284,Z3715,(R Z7151 u64 64),Z284⟩,⟨Z1161,Z4604,Z1161,Z1161⟩,⟨Z1943,Z5173,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z5755,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z470,Z3886,(R (R Z7403 u16 16) u80 80),Z470⟩,⟨Z1353,Z4775,Z1353,Z1353⟩,⟨(R u108 Z2175 108),(R (R Z5291 u39 39) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z2965 62),Z6080,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z568,(R Z4174 u56 56),(R Z7521 u64 64),Z568⟩,⟨(R u93 Z1486 93),Z4932,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5522,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3297 124),Z6412,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z6857,(R u65 Z118 65)⟩,⟨Z980,Z4467,Z980,Z980⟩,⟨Z1756,(R (R Z5094 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z5673,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3764,(R (R (R Z7201 u16 16) u64 64) u80 80),Z308⟩,⟨Z1200,(R (R Z4647 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1971,Z5217,Z1971,Z1971⟩,⟨(R Z2781 u126 126),Z5796,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z501,Z4024,(R (R (R Z7422 u16 16) u64 64) u80 80),Z501⟩,⟨Z1381,Z4825,Z1381,Z1381⟩,⟨(R u108 Z2219 108),Z5433,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3022 u60 60),Z6200,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4224 u39 39) u103 103),(R Z7696 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z4969,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z5545,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3326,Z6536,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z6712 u64 64),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R (R Z4340 u39 39) u103 103),(R Z7775 u64 64),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5001,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2467 108),(R Z5583 u56 56),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3632,Z6949,(R u84 Z181 84)⟩,⟨(R u29 Z1057 29),(R (R Z4523 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,(R Z5123 u56 56),Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3824,(R (R Z7297 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1251 88),Z4733,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2076,Z5247,Z2076,Z2076⟩,⟨Z2868,(R Z5843 u56 56),Z2868,Z2868⟩⟩,⟨⟨Z531,(R (R Z4092 u39 39) u103 103),(R (R Z7458 u16 16) u80 80),Z531⟩,⟨(R (R Z1437 u20 20) u60 60),Z4861,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2283 108),Z5474,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6305 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R (R Z6779 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4390 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1595 93),Z5028,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z5616,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,Z3671,(R (R Z7077 u16 16) u80 80),Z255⟩,⟨(R Z1119 u24 24),Z4568,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1862 108),Z5150,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2667 84),Z5732,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7352 u64 64),(R u65 Z434 65)⟩,⟨Z1316,Z4756,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5271,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2916 u61 61),Z5996,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z555,Z4136,(R (R Z7484 u16 16) u80 80),Z555⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4911,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),(R Z5499 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z6337 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,Z6831,(R u1 Z90 1)⟩,⟨Z953,Z4434,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5061,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z5646,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3722,(R Z7187 u64 64),Z290⟩,⟨(R Z1170 u24 24),(R (R Z4624 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1948,(R Z5179 u56 56),Z1948,Z1948⟩,⟨(R u62 Z2742 62),(R (R Z5762 u39 39) u103 103),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z477,Z3983,(R (R Z7408 u16 16) u80 80),Z477⟩,⟨Z1357,Z4799,Z1357,Z1357⟩,⟨Z2180,(R Z5299 u56 56),Z2180,Z2180⟩,⟨(R u124 Z2986 124),Z6104,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4194,Z7529,(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z4953,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5526,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3307 124),Z6432,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3581,(R Z6873 u64 64),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),Z4476,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1762,(R Z5098 u56 56),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z5679,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3771,Z7240,Z328⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4655,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1975,Z5224,Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z5806,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,Z4046,(R (R Z7438 u16 16) u80 80),Z505⟩,⟨Z1396,(R (R Z4830 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u108 Z2224 108),(R Z5439 u56 56),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3028 124),Z6224,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4232,Z7707,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z4974,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),Z5554,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3333,Z6564,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,Z6596,(R u1 Z5 1)⟩,⟨(R Z694 u16 16),Z4251,Z7739,(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z4982,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z148,Z3594,(R (R Z6933 u16 16) u80 80),Z148⟩,⟨(R u84 Z1025 84),Z4490,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1812 u103 103),Z5108,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z347,Z3797,(R Z7256 u64 64),Z347⟩,⟨(R u88 Z1237 88),Z4670,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2045,Z5230,Z2045,Z2045⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z5818 u39 39) u103 103),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z510,Z4070,(R (R (R Z7443 u16 16) u64 64) u80 80),Z510⟩,⟨Z1407,(R (R Z4841 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u108 Z2269 108),Z5449,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3034 124),Z6252,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z6755,(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4352,Z7809,(R Z774 u80 80)⟩,⟨(R u29 Z1568 29),Z5007,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2478 108),(R Z5594 u56 56),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7039,(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1840 u44 44),Z5131,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2617 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3848,(R (R Z7305 u16 16) u80 80),(R u88 Z385 88)⟩,⟨(R u29 Z1266 29),Z4739,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2082,(R Z5254 u56 56),Z2082,Z2082⟩,⟨(R u88 Z2876 88),(R Z5859 u56 56),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z541,(R Z4106 u56 56),(R (R Z7464 u16 16) u80 80),Z541⟩,⟨(R u124 Z1443 124),(R (R Z4876 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2290 108),(R (R Z5481 u39 39) u103 103),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6312 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R (R Z6785 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z908,Z4402,Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5035 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z5621 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3689,Z7082,Z263⟩,⟨(R u88 Z1133 88),Z4593,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1920 u103 103),Z5164,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z5739 u56 56),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z455,Z3878,Z7364,Z455⟩,⟨Z1327,(R Z4764 u56 56),Z1327,Z1327⟩,⟨(R Z2157 u44 44),Z5280,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,Z6020,Z2942,Z2942⟩⟩,⟨⟨Z560,Z4154,Z7491,Z560⟩,⟨(R u29 Z1473 29),Z4920,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z5511,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,(R (R Z6344 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z6842,(R u1 Z101 1)⟩,⟨(R Z960 u20 20),Z4446,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1734,Z5068,Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z5658,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z297,Z3756,(R (R Z7193 u16 16) u80 80),Z297⟩,⟨(R u88 Z1177 88),(R (R Z4630 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1957,Z5209,Z1957,Z1957⟩,⟨Z2753,Z5769,Z2753,Z2753⟩⟩,⟨⟨Z491,Z4012,(R (R Z7414 u16 16) u80 80),Z491⟩,⟨Z1368,(R Z4809 u56 56),Z1368,Z1368⟩,⟨Z2209,(R (R Z5423 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3011,Z6172,Z3011,Z3011⟩⟩,⟨⟨(R u108 Z595 108),Z4207,Z7555,(R u108 Z595 108)⟩,⟨(R u93 Z1495 93),Z4959,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R (R Z5534 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z6496,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,Z6620,(R u1 Z15 1)⟩,⟨(R Z718 u80 80),Z4319,Z7746,(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R Z4987 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5567,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z165 u20 20),Z3614,(R (R Z6938 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),Z4511,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1817 u103 103),Z5114,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z5692,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3811,(R Z7271 u64 64),(R Z351 u103 103)⟩,⟨(R u88 Z1241 88),(R Z4679 u56 56),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2068,Z5236,Z2068,Z2068⟩,⟨Z2822,(R (R (R Z5824 u39 39) u56 56) u103 103),Z2822,Z2822⟩⟩,⟨⟨Z515,Z4082,(R (R Z7448 u16 16) u80 80),Z515⟩,⟨Z1411,Z4849,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5457,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3051,Z6284,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R (R Z6764 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4370,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5014,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R (R Z5600 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,(R (R Z7068 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1102,(R (R Z4558 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1848,(R (R Z5140 u39 39) u103 103),Z1848,Z1848⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z5721 u56 56),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u88 Z395 88),Z3854,Z7310,(R u88 Z395 88)⟩,⟨(R u93 Z1287 93),Z4744,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2090 45),Z5261,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u88 Z2882 88),Z5964,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z545,Z4119,(R (R Z7474 u16 16) u80 80),Z545⟩,⟨(R u84 Z1447 84),(R (R Z4882 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2301 45),(R (R Z5487 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R (R Z6790 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z4420,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5042,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z5627 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3708,Z7089,Z277⟩,⟨Z1146,Z4597,Z1146,Z1146⟩,⟨Z1936,(R (R (R Z5168 u39 39) u56 56) u103 103),Z1936,Z1936⟩,⟨(R u49 Z2693 49),(R Z5749 u56 56),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z463,Z3882,(R (R Z7400 u16 16) u80 80),Z463⟩,⟨Z1342,Z4772,Z1342,Z1342⟩,⟨(R u108 Z2166 108),(R (R Z5286 u39 39) u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2956,Z6036,Z2956,Z2956⟩⟩,⟨⟨Z564,(R (R Z4160 u39 39) u103 103),Z7513,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),Z4927,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,(R Z5517 u56 56),Z2329,Z2329⟩,⟨Z3263,Z6360,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,Z6850,(R u65 Z115 65)⟩,⟨(R u84 Z970 84),(R Z4454 u56 56),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1749,Z5090,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z5666,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,Z3761,(R (R Z7198 u16 16) u80 80),Z302⟩,⟨(R u88 Z1184 88),(R (R (R Z4635 u39 39) u56 56) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1967,(R (R Z5214 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2764,(R (R Z5791 u39 39) u103 103),Z2764,Z2764⟩⟩,⟨⟨Z497,(R (R Z4020 u39 39) u103 103),(R (R Z7419 u16 16) u80 80),Z497⟩,⟨Z1375,(R (R Z4818 u39 39) u103 103),Z1375,Z1375⟩,⟨(R Z2213 u44 44),(R Z5427 u56 56),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3018,Z6180,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z611 108),Z4219,Z7688,(R u108 Z611 108)⟩,⟨(R u93 Z1499 93),Z4966,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2381 u126 126),Z5541,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3323,Z6516,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z6680,(R u65 Z21 65)⟩,⟨Z722,Z4332,Z7770,Z722⟩,⟨(R u29 Z1554 29),(R (R Z4994 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5576,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z175 84),Z3618,(R (R Z6944 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1039 84),Z4518,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,(R (R Z5119 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z5701,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3820,(R (R Z7293 u16 16) u80 80),Z360⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4696 u56 56),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2072,Z5242,Z2072,Z2072⟩,⟨(R Z2838 u103 103),(R (R (R Z5834 u39 39) u56 56) u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z522,Z4088,(R (R Z7455 u16 16) u80 80),Z522⟩,⟨Z1416,(R Z4855 u56 56),Z1416,Z1416⟩,⟨(R u108 Z2279 108),Z5463,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6294 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z6771,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4385,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5022,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),(R (R Z5609 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3663,(R (R Z7073 u16 16) u80 80),Z247⟩,⟨Z1114,Z4563,Z1114,Z1114⟩,⟨(R u108 Z1855 108),Z5147,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z5727 u39 39) u103 103),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7323,(R u1 Z408 1)⟩,⟨Z1307,Z4753,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5267,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2887,Z5980,Z2887,Z2887⟩⟩,⟨⟨Z550,Z4131,(R (R Z7479 u16 16) u80 80),Z550⟩,⟨(R u124 Z1452 124),(R Z4900 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z5493,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6328 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z6809,(R u65 Z71 65)⟩,⟨Z929,Z4430,Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5053 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z5637,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3716,(R (R Z7173 u16 16) u80 80),Z286⟩,⟨Z1164,(R Z4608 u56 56),Z1164,Z1164⟩,⟨Z1945,(R Z5174 u56 56),Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z5756,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,Z3923,(R (R Z7405 u16 16) u80 80),Z471⟩,⟨Z1354,(R (R Z4776 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u108 Z2176 108),Z5293,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2970 u60 60),Z6084,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z573,(R Z4175 u56 56),Z7522,Z573⟩,⟨(R u93 Z1487 93),(R Z4933 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z5523,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3298,Z6416,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z6861,(R u65 Z125 65)⟩,⟨Z988,Z4468,Z988,Z988⟩,⟨Z1759,Z5095,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z5674,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z3765,Z7209,Z314⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4648 u39 39) u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1972,(R Z5218 u56 56),Z1972,Z1972⟩,⟨(R Z2782 u126 126),Z5797,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,Z4027,(R (R Z7434 u16 16) u80 80),Z502⟩,⟨Z1382,Z4827,Z1382,Z1382⟩,⟨(R u108 Z2220 108),Z5434,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3023 u60 60),Z6212,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4226,Z7697,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z4970,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3327,Z6540,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R (R Z6716 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z4342,(R Z7786 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5003,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z5587,Z2469,Z2469⟩⟩,⟨⟨(R u84 Z184 84),Z3633,Z6950,(R u84 Z184 84)⟩,⟨Z1065,(R (R Z4524 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1830,Z5126,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z5710,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3830,(R (R Z7298 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1254,Z4734,Z1254,Z1254⟩,⟨(R Z2078 u103 103),Z5248,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u88 Z2870 88),Z5846,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z535,Z4094,(R (R Z7459 u16 16) u80 80),Z535⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4864 u56 56),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5475,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6306 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R (R Z6780 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z900,(R (R Z4392 u39 39) u103 103),Z900,Z900⟩,⟨Z1606,(R (R Z5029 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z5617 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3672,(R (R Z7078 u16 16) u80 80),Z258⟩,⟨(R u88 Z1122 88),(R Z4574 u56 56),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,(R (R Z5157 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u124 (R u84 Z2669 84) 124),Z5733,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7353,(R u65 Z440 65)⟩,⟨Z1317,Z4757,Z1317,Z1317⟩,⟨Z2133,(R Z5273 u56 56),Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6000,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4138,(R (R (R Z7485 u16 16) u64 64) u80 80),Z556⟩,⟨(R u124 Z1458 124),Z4912,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z5502,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6338 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,Z6833,(R u1 Z91 1)⟩,⟨Z954,Z4435,Z954,Z954⟩,⟨Z1712,Z5062,Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z5649 u56 56),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3733,(R (R Z7188 u16 16) u80 80),Z291⟩,⟨(R Z1171 u24 24),(R (R Z4626 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1949,(R Z5183 u56 56),Z1949,Z1949⟩,⟨(R u62 Z2743 62),(R (R Z5763 u39 39) u103 103),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z478,Z3990,(R (R Z7409 u16 16) u80 80),Z478⟩,⟨Z1358,Z4801,Z1358,Z1358⟩,⟨Z2182,Z5302,Z2182,Z2182⟩,⟨(R u124 Z2987 124),(R (R Z6112 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4199,Z7533,(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1491 93),Z4955,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5527,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3308 124),Z6436,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3582,(R (R Z6886 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4482 u39 39) u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1763,Z5101,Z1763,Z1763⟩,⟨Z2574,(R (R Z5680 u39 39) u103 103),Z2574,Z2574⟩⟩,⟨⟨Z331,Z3773,(R Z7247 u64 64),Z331⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4656,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1976,Z5226,Z1976,Z1976⟩,⟨(R Z2786 u126 126),(R Z5807 u56 56),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z506,Z4050,(R (R Z7439 u16 16) u80 80),Z506⟩,⟨Z1400,Z4831,Z1400,Z1400⟩,⟨(R u108 Z2225 108),Z5442,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3029 124),Z6228,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4235,(R Z7711 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z4975 u56 56),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),(R Z5555 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z6568 u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z6600 u64 64),(R u1 Z9 1)⟩,⟨(R Z695 u16 16),Z4252,(R Z7740 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z4983 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z5562 u39 39) u56 56) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z159,Z3595,(R (R Z6935 u16 16) u80 80),Z159⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4491,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1813 u103 103),Z5109,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z5687,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3799,Z7257,(R Z348 u103 103)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4671,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2048,(R Z5231 u56 56),Z2048,Z2048⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z5819 u39 39) u56 56) u103 103),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z511,Z4071,(R (R Z7444 u16 16) u80 80),Z511⟩,⟨Z1408,Z4842,Z1408,Z1408⟩,⟨(R u108 Z2270 108),(R Z5450 u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3035 124),Z6256,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z6756,(R u65 Z30 65)⟩,⟨Z776,(R Z4354 u56 56),(R Z7811 u64 64),Z776⟩,⟨(R u29 Z1569 29),(R Z5008 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2485 u80 80),Z5597,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z7052 u64 64),(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),Z4552,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1842 u44 44),Z5133,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2626,Z5718,Z2626,Z2626⟩⟩,⟨⟨(R u88 Z389 88),Z3849,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u88 Z389 88)⟩,⟨Z1278,Z4740,Z1278,Z1278⟩,⟨Z2083,Z5257,Z2083,Z2083⟩,⟨(R u88 Z2879 88),(R Z5865 u56 56),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z542,(R Z4107 u56 56),(R (R Z7465 u16 16) u80 80),Z542⟩,⟨(R u84 Z1444 84),(R (R Z4877 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),(R (R Z5482 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6313 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R (R Z6787 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4403,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5037,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z5624,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3690,Z7084,Z264⟩,⟨(R u88 Z1134 88),Z4594,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1924,(R (R Z5165 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z5742,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3879,Z7371,Z459⟩,⟨Z1330,Z4767,Z1330,Z1330⟩,⟨(R Z2158 u44 44),(R Z5281 u56 56),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,Z6024,Z2946,Z2946⟩⟩,⟨⟨Z561,Z4155,Z7492,Z561⟩,⟨(R u29 Z1474 29),Z4923,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z5512,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,(R (R (R Z6345 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,Z6846,(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z4450,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1735,(R Z5069 u56 56),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z5659 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3758,(R (R Z7194 u16 16) u80 80),Z298⟩,⟨(R u88 Z1178 88),(R (R Z4631 u39 39) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1961,Z5210,Z1961,Z1961⟩,⟨(R u62 Z2754 62),(R Z5770 u56 56),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z492,(R (R Z4017 u39 39) u103 103),(R (R Z7415 u16 16) u80 80),Z492⟩,⟨Z1369,Z4812,Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z5424,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3012,(R (R Z6173 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u108 Z600 108),Z4210,Z7578,(R u108 Z600 108)⟩,⟨(R u93 Z1496 93),Z4961,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z5535,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z6500,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,Z6664,(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4322,(R Z7747 u64 64),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z4990,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5568 u56 56),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z166 u20 20),Z3615,(R (R Z6940 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4512,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1818,Z5115,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z5694 u56 56),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z3813,(R Z7282 u64 64),Z353⟩,⟨(R u88 Z1242 88),Z4690,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2069,Z5237,Z2069,Z2069⟩,⟨(R Z2834 u103 103),(R (R Z5827 u39 39) u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z516,Z4083,(R (R Z7451 u16 16) u80 80),Z516⟩,⟨Z1412,Z4850,Z1412,Z1412⟩,⟨(R u108 Z2275 108),Z5458,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3079 124),Z6288,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6766,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4373,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5017 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2500 49),Z5603,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R (R Z7069 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1105,(R (R Z4559 u39 39) u103 103),Z1105,Z1105⟩,⟨(R u108 Z1849 108),Z5141,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5724,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u88 Z398 88),Z3855,Z7311,(R u88 Z398 88)⟩,⟨(R u93 Z1292 93),(R Z4747 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2096 45),Z5262,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u88 Z2884 88),Z5968,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z546,Z4120,(R (R Z7476 u16 16) u80 80),Z546⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4885 u56 56),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2302 45),Z5488,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6320 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R (R Z6791 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z925 84),Z4422,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5043 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R (R (R Z5628 u39 39) u56 56) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3710,Z7092,Z281⟩,⟨Z1148,Z4601,Z1148,Z1148⟩,⟨Z1937,(R (R Z5171 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,Z3883,(R (R Z7401 u16 16) u80 80),Z465⟩,⟨Z1345,Z4773,Z1345,Z1345⟩,⟨Z2171,(R (R Z5287 u39 39) u103 103),Z2171,Z2171⟩,⟨(R u62 Z2963 62),Z6052,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z565,Z4162,Z7516,Z565⟩,⟨(R u93 Z1484 93),Z4928,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z5520,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3295 124),Z6392,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,Z6854,(R u65 Z116 65)⟩,⟨(R u84 Z971 84),(R Z4455 u56 56),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1750,Z5091,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R Z5668 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,Z3762,(R (R Z7199 u16 16) u80 80),Z305⟩,⟨Z1187,(R (R (R Z4636 u39 39) u56 56) u103 103),Z1187,Z1187⟩,⟨Z1968,Z5215,Z1968,Z1968⟩,⟨Z2772,(R (R (R Z5792 u39 39) u56 56) u103 103),Z2772,Z2772⟩⟩,⟨⟨Z498,Z4022,(R (R Z7420 u16 16) u80 80),Z498⟩,⟨Z1376,Z4819,Z1376,Z1376⟩,⟨(R u108 Z2217 108),Z5430,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3020 u60 60),Z6184,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4222 u39 39) u103 103),Z7689,(R Z612 u80 80)⟩,⟨Z1500,Z4967,Z1500,Z1500⟩,⟨Z2382,(R (R Z5543 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3324,Z6524,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3401,Z6692,(R u65 Z22 65)⟩,⟨Z724,(R (R Z4338 u39 39) u103 103),Z7771,Z724⟩,⟨(R u29 Z1555 29),Z4997,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5577 u56 56),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3619,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u84 Z177 84)⟩,⟨Z1042,(R (R Z4521 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1824,Z5120,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z5704 u56 56),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3821,(R (R Z7294 u16 16) u80 80),Z366⟩,⟨(R u88 (R u84 Z1246 84) 88),Z4707,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2073,(R Z5243 u56 56),Z2073,Z2073⟩,⟨(R Z2839 u103 103),(R Z5839 u56 56),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z524,(R (R Z4090 u39 39) u103 103),(R (R Z7456 u16 16) u80 80),Z524⟩,⟨Z1419,Z4858,Z1419,Z1419⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5465 u39 39) u103 103),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3085 124),(R (R Z6296 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z6773,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4386,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5023,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z5610,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z249,Z3665,(R (R Z7074 u16 16) u80 80),Z249⟩,⟨(R Z1116 u24 24),Z4564,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1858 108),Z5148,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R (R Z5728 u39 39) u56 56) u103 103),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7344,(R u1 Z414 1)⟩,⟨Z1309,Z4754,Z1309,Z1309⟩,⟨(R u109 Z2116 109),(R (R Z5269 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z5988,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4132,(R (R Z7480 u16 16) u80 80),Z551⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4907,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),Z5494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6330 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z6829,Z88⟩,⟨Z934,Z4431,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5639 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z3718,Z7180,Z287⟩,⟨Z1167,Z4618,Z1167,Z1167⟩,⟨Z1946,Z5177,Z1946,Z1946⟩,⟨Z2731,(R Z5757 u56 56),Z2731,Z2731⟩⟩,⟨⟨Z472,(R (R Z3943 u39 39) u103 103),(R (R Z7406 u16 16) u80 80),Z472⟩,⟨Z1355,(R Z4780 u56 56),Z1355,Z1355⟩,⟨(R u108 Z2177 108),(R Z5294 u56 56),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2975 124),Z6092,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z579,Z4186,Z7525,Z579⟩,⟨(R u93 Z1488 93),Z4936,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3299,Z6420,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R Z6862 u64 64),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4471,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1760,Z5096,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z5675,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3767,Z7224,(R Z322 u39 39)⟩,⟨(R u88 Z1230 88),Z4650,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1973,Z5221,Z1973,Z1973⟩,⟨Z2783,Z5801,Z2783,Z2783⟩⟩,⟨⟨Z503,Z4032,(R (R Z7435 u16 16) u80 80),Z503⟩,⟨Z1383,Z4828,Z1383,Z1383⟩,⟨(R u108 Z2222 108),(R (R Z5435 u39 39) u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3024 u60 60),Z6216,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4227,Z7699,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z4971 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2394 45),Z5552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,Z6548,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R (R Z6733 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4343,Z7803,(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5004 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z5589,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3637,Z6953,(R u84 Z186 84)⟩,⟨(R u93 Z1070 93),Z4525,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5127,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z5711,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3841,(R (R Z7299 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z4736,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2079 u103 103),Z5249,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2872,(R Z5849 u56 56),Z2872,Z2872⟩⟩,⟨⟨Z536,Z4099,(R (R (R Z7460 u16 16) u64 64) u80 80),Z536⟩,⟨Z1440,(R (R Z4868 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5476,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6308 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R (R Z6782 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z901,Z4393,Z901,Z901⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5030 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),Z5618,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z259,Z3674,(R (R Z7079 u16 16) u80 80),Z259⟩,⟨(R u88 Z1124 88),Z4588,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1894 u39 39),Z5158,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2671 124),(R Z5734 u56 56),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7354,(R u65 Z441 65)⟩,⟨Z1321,Z4759,Z1321,Z1321⟩,⟨Z2136,(R (R Z5277 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6008,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4142,(R (R Z7486 u16 16) u80 80),Z557⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z4913 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2319 109),(R Z5505 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6340 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R Z6838 u64 64),(R u1 Z92 1)⟩,⟨(R Z957 u20 20),(R (R Z4438 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z5064,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z5654,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3735,(R (R Z7189 u16 16) u80 80),Z293⟩,⟨(R Z1172 u24 24),(R (R Z4627 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1950,Z5186,Z1950,Z1950⟩,⟨Z2744,(R (R (R Z5764 u39 39) u56 56) u103 103),Z2744,Z2744⟩⟩,⟨⟨Z483,Z3998,(R (R (R Z7410 u16 16) u64 64) u80 80),Z483⟩,⟨Z1359,Z4802,Z1359,Z1359⟩,⟨Z2187,(R Z5303 u56 56),Z2187,Z2187⟩,⟨(R u124 Z2988 124),Z6120,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4202,Z7552,(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1492 93),Z4956,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R Z5528 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3309 124),Z6440,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,Z6887,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4484 u39 39) u103 103),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1774,Z5104,Z1774,Z1774⟩,⟨Z2575,(R (R Z5681 u39 39) u103 103),Z2575,Z2575⟩⟩,⟨⟨Z334,Z3774,Z7248,Z334⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4657 u56 56),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2030,(R (R Z5227 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2787,Z5810,Z2787,Z2787⟩⟩,⟨⟨Z507,Z4051,(R (R Z7440 u16 16) u80 80),Z507⟩,⟨Z1402,(R Z4834 u56 56),Z1402,Z1402⟩,⟨Z2231,Z5443,Z2231,Z2231⟩,⟨(R u124 Z3030 124),(R (R Z6234 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4237 u56 56),(R Z7722 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z4978,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z5558,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,Z6572,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3359,Z6612,(R u1 Z10 1)⟩,⟨Z696,Z4314,Z7742,Z696⟩,⟨(R u93 Z1529 93),Z4985,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2433 u103 103),(R (R Z5565 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z162 u20 20),Z3596,(R (R Z6936 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4498 u56 56),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1814 u103 103),Z5110,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z5688,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3800,Z7259,(R Z349 u103 103)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4672,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5234,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2815,(R (R Z5822 u39 39) u103 103),Z2815,Z2815⟩⟩,⟨⟨Z512,Z4075,(R (R Z7445 u16 16) u80 80),Z512⟩,⟨Z1409,(R Z4845 u56 56),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5453,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3041,Z6260,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6758,(R u65 Z31 65)⟩,⟨Z830,(R Z4356 u56 56),Z830,Z830⟩,⟨(R u93 Z1580 93),Z5011,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z5598,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R (R Z7053 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1091,Z4556,Z1091,Z1091⟩,⟨Z1845,Z5137,Z1845,Z1845⟩,⟨Z2628,Z5719,Z2628,Z2628⟩⟩,⟨⟨(R u88 Z391 88),Z3852,Z7307,(R u88 Z391 88)⟩,⟨(R u93 Z1281 93),Z4742,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5259,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,Z5956,Z2880,Z2880⟩⟩,⟨⟨Z543,(R Z4108 u56 56),(R (R Z7466 u16 16) u80 80),Z543⟩,⟨Z1445,(R (R Z4878 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R (R Z5483 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3100 124),(R (R Z6314 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z6788 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z922 84),Z4404,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5038 u56 56),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z5625 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3703,Z7085,Z267⟩,⟨(R u88 Z1135 88),Z4595,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1930,(R (R Z5166 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u49 Z2687 49),(R Z5743 u56 56),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z460,Z3880,(R Z7376 u64 64),Z460⟩,⟨Z1336,Z4769,Z1336,Z1336⟩,⟨(R Z2159 u44 44),Z5284,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z2952 62),(R Z6028 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z562,(R (R Z4158 u39 39) u103 103),Z7495,Z562⟩,⟨(R u29 Z1475 29),Z4924,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R (R (R Z6346 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,(R Z6847 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z4451,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1736,Z5072,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z5662,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,Z3759,(R (R Z7196 u16 16) u80 80),Z299⟩,⟨(R u88 Z1180 88),(R (R Z4632 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1962,Z5211,Z1962,Z1962⟩,⟨(R Z2757 u56 56),(R (R Z5789 u39 39) u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z495,(R (R Z4018 u39 39) u103 103),(R (R Z7417 u16 16) u80 80),Z495⟩,⟨Z1370,Z4815,Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z5425,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3016,(R (R Z6174 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u108 Z606 108),Z4215,Z7582,(R u108 Z606 108)⟩,⟨(R u93 Z1497 93),(R Z4962 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z5537,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z6509,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z6668,(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4326,Z7757,(R Z720 u80 80)⟩,⟨(R Z1552 u126 126),Z4991,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5571,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z167 u20 20),Z3616,(R (R Z6941 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4514,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1819,Z5117,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z5697,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z3817,Z7290,Z354⟩,⟨(R u88 Z1243 88),Z4692,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2070,Z5238,Z2070,Z2070⟩,⟨(R Z2836 u103 103),(R (R (R Z5828 u39 39) u56 56) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z518,Z4086,(R (R (R Z7452 u16 16) u64 64) u80 80),Z518⟩,⟨Z1413,(R (R Z4851 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5459,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3080 124),(R Z6292 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z6769,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4374,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5020,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),(R Z5604 u56 56),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R (R Z7071 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1112,(R (R Z4560 u39 39) u103 103),Z1112,Z1112⟩,⟨(R u108 Z1853 108),Z5143,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z5725 u39 39) u103 103),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z3856,Z7314,(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z4750,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2107,Z5263,Z2107,Z2107⟩,⟨(R u88 Z2885 88),(R (R Z5970 u16 16) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z547,Z4122,(R (R Z7477 u16 16) u80 80),Z547⟩,⟨(R u124 Z1449 124),Z4888,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z5489,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6325 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z926,Z4423,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5047 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z5631 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3712,(R Z7127 u64 64),Z282⟩,⟨Z1160,Z4603,Z1160,Z1160⟩,⟨Z1940,Z5172,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z5754,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z3885,(R (R Z7402 u16 16) u80 80),Z466⟩,⟨Z1350,Z4774,Z1350,Z1350⟩,⟨(R u108 Z2173 108),(R (R (R Z5288 u39 39) u56 56) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z2964 62),Z6068,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z567,Z4166,Z7520,Z567⟩,⟨(R u93 Z1485 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z5521,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3296 124),Z6408,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R Z6855 u64 64),(R u65 Z117 65)⟩,⟨Z979,Z4466,Z979,Z979⟩,⟨Z1755,Z5093,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z306,Z3763,(R (R Z7200 u16 16) u80 80),Z306⟩,⟨Z1190,(R (R Z4646 u39 39) u103 103),Z1190,Z1190⟩,⟨Z1969,Z5216,Z1969,Z1969⟩,⟨Z2773,(R (R Z5795 u39 39) u103 103),Z2773,Z2773⟩⟩,⟨⟨Z499,Z4023,(R (R Z7421 u16 16) u80 80),Z499⟩,⟨Z1380,(R Z4822 u56 56),Z1380,Z1380⟩,⟨(R u108 Z2218 108),Z5432,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3021 u60 60),Z6192,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4223 u39 39) u103 103),Z7691,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z4968,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z5544,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z6528,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,Z6704,(R u65 Z23 65)⟩,⟨(R Z745 u16 16),(R (R Z4339 u39 39) u103 103),Z7774,(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R Z4998 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2466 108),Z5580,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z178,Z3620,Z6946,Z178⟩,⟨(R u29 Z1044 29),(R (R Z4522 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5122,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z5708,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3823,(R (R Z7296 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1247 88),(R Z4719 u56 56),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2075,Z5246,Z2075,Z2075⟩,⟨Z2867,Z5842,Z2867,Z2867⟩⟩,⟨⟨Z525,(R (R Z4091 u39 39) u103 103),(R (R Z7457 u16 16) u80 80),Z525⟩,⟨Z1425,(R (R Z4860 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5473 u39 39) u103 103),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6300 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R Z6778 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4389 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5025 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R Z5613 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z250,Z3668,(R (R Z7076 u16 16) u80 80),Z250⟩,⟨(R Z1117 u24 24),Z4567,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1859 108),(R (R Z5149 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 Z2665 124),(R (R Z5731 u39 39) u103 103),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z429,Z3868,Z7345,Z429⟩,⟨Z1310,Z4755,Z1310,Z1310⟩,⟨(R u109 Z2121 109),Z5270,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z5992,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z554,Z4134,(R (R Z7481 u16 16) u80 80),Z554⟩,⟨(R u124 Z1455 124),Z4909,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z5498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,Z6830,(R u1 Z89 1)⟩,⟨Z936,Z4432,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5059,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5643 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z288,Z3719,Z7185,Z288⟩,⟨(R Z1169 u24 24),(R (R Z4623 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,Z5178,Z1947,Z1947⟩,⟨Z2734,(R (R Z5761 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨Z475,Z3974,(R (R Z7407 u16 16) u80 80),Z475⟩,⟨Z1356,Z4783,Z1356,Z1356⟩,⟨(R u108 Z2178 108),Z5297,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2976 124),Z6096,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4188,Z7528,(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z4952,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5525,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3300,Z6428,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z6872,(R u65 Z127 65)⟩,⟨(R u84 Z1017 84),Z4475,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1761,Z5097,Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R Z5676 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3769,(R Z7226 u64 64),(R Z323 u39 39)⟩,⟨(R u88 Z1231 88),Z4654,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1974,Z5223,Z1974,Z1974⟩,⟨(R Z2784 u126 126),Z5802,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z504,(R Z4034 u56 56),(R (R Z7436 u16 16) u80 80),Z504⟩,⟨Z1394,Z4829,Z1394,Z1394⟩,⟨(R u108 Z2223 108),Z5438,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3026 124),Z6220,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4230,Z7706,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z4972,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z5553,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3331,Z6552,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,(R (R Z6749 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4350,Z7806,(R Z772 u80 80)⟩,⟨(R u29 Z1566 29),Z5005,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2473 108),(R (R Z5590 u39 39) u103 103),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3639,Z7011,(R u84 Z187 84)⟩,⟨(R u93 Z1076 93),Z4526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5129,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z5713 u56 56),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3843,(R (R Z7301 u16 16) u80 80),Z380⟩,⟨(R u29 Z1260 29),Z4737,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2080 u103 103),(R (R Z5250 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2874,(R Z5853 u56 56),Z2874,Z2874⟩⟩,⟨⟨Z537,Z4103,(R (R Z7462 u16 16) u80 80),Z537⟩,⟨(R u84 Z1441 84),Z4869,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z5477 u56 56),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6309 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R (R Z6783 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4396,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5031 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z5619,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3675,(R (R Z7080 u16 16) u80 80),Z261⟩,⟨(R u88 Z1125 88),(R (R Z4591 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1905 109),Z5159,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z5737,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,Z7356,(R u65 Z446 65)⟩,⟨Z1322,(R (R Z4760 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2146,Z5278,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z6012,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,Z4146,(R (R (R Z7487 u16 16) u64 64) u80 80),Z558⟩,⟨(R u29 Z1468 29),Z4916,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z5509,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6341 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,Z6839,(R u1 Z99 1)⟩,⟨(R Z958 u20 20),(R (R Z4439 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1729,(R (R Z5065 u39 39) u103 103),Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R (R Z5655 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z3737,(R (R Z7191 u16 16) u80 80),Z294⟩,⟨(R Z1173 u24 24),(R (R Z4628 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1951,(R Z5189 u56 56),Z1951,Z1951⟩,⟨(R u62 Z2751 62),(R (R Z5767 u39 39) u103 103),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z486,Z4005,(R (R Z7412 u16 16) u80 80),Z486⟩,⟨Z1360,(R (R Z4805 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2189,Z5306,Z2189,Z2189⟩,⟨(R Z2997 u126 126),Z6140,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z593,Z4203,Z7553,Z593⟩,⟨(R u93 Z1493 93),Z4957,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5531,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3310,Z6444,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z141,Z3589,(R (R Z6902 u16 16) u80 80),Z141⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4486,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1788 u39 39),Z5106,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z5682 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3793,Z7249,Z340⟩,⟨(R u88 Z1235 88),(R Z4659 u56 56),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2041,Z5228,Z2041,Z2041⟩,⟨Z2802,(R Z5813 u56 56),Z2802,Z2802⟩⟩,⟨⟨Z508,Z4055,(R (R Z7441 u16 16) u80 80),Z508⟩,⟨Z1403,Z4837,Z1403,Z1403⟩,⟨Z2235,(R (R Z5446 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z3031 124),(R (R Z6236 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z671,(R Z4239 u56 56),Z7733,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4979,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3341,Z6580,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33805 ok33805)
